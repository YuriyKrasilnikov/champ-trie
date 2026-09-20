//! Arrival-stable ordering of entries by their route hash, and the collapse
//! of repeated keys that order makes a single pass.

use crate::node::{self, Entry};
use crate::ops::trace::TraceCounters;
use crate::ops::tree_builder::PreparedEntry;

/// An item CHAMP places in the trie by a 64-bit route hash.
pub trait Routed {
    /// The route hash this item is placed by.
    fn route_hash(&self) -> u64;

    /// The key this item's place in the trie ascends by, which is
    /// [`node::trie_order_key`] of its route hash.
    ///
    /// An ordering asks for it once per comparison, so an item type that
    /// already holds it answers with that instead of reordering the route
    /// hash's fragments again.
    fn order_key(&self) -> u64 {
        node::trie_order_key(self.route_hash())
    }

    /// The position this item arrived in, for an item type that carries one.
    ///
    /// Every item of a type that carries it holds a distinct ordinal,
    /// ascending in arrival order; every item of a type that does not
    /// answers `None`.
    fn arrival(&self) -> Option<usize> {
        None
    }
}

/// A routed item that carries the key its route hash comes from, so repeats
/// of one key can be found among the items that share its route hash.
pub trait Keyed: Routed {
    /// The key type this item is placed by.
    type Key: Eq;

    /// The key this item holds.
    fn key(&self) -> &Self::Key;
}

impl<K, V> Routed for Entry<K, V> {
    fn route_hash(&self) -> u64 {
        self.route_hash
    }
}

impl<K: Eq, V> Keyed for Entry<K, V> {
    type Key = K;

    fn key(&self) -> &K {
        &self.key
    }
}

impl<K, V> Routed for PreparedEntry<K, V> {
    fn route_hash(&self) -> u64 {
        self.route_hash
    }

    fn order_key(&self) -> u64 {
        self.order_key
    }

    fn arrival(&self) -> Option<usize> {
        Some(Self::arrival(self))
    }
}

impl<K: Eq, V> Keyed for PreparedEntry<K, V> {
    type Key = K;

    fn key(&self) -> &K {
        &self.key
    }
}

/// Longest slice ordered by moving items one position at a time, where a
/// materialized sort key costs more than the moves it saves.
const IN_PLACE_LEN: usize = 20;

/// Puts `items` in [`node::trie_order_key`] order, leaving items that share a
/// route hash in the order they arrived in.
///
/// Arrival order is what decides a full-hash collision bucket's contents, so
/// the ordering has to keep it. An item that carries its own arrival
/// position sorts on the pair (order key, arrival), which is a strict total
/// order over the items themselves. An item that does not — a stored entry,
/// which would pay for those bytes per key for as long as the arena holds
/// it — is ordered through a separate permutation: an unstable sort of such
/// items would lose arrival order as soon as it moved two tied items past
/// each other, and a stable sort would take a merge buffer of whole items.
///
/// Items already in that order — a range handed over by a caller that took it
/// from an ordered sequence — cost one comparison per item and no move at
/// all.
pub fn sort_by_trie_order<T: Routed>(items: &mut [T]) {
    debug_assert!(
        items.windows(2).all(|pair| {
            match (pair[0].arrival(), pair[1].arrival()) {
                (Some(earlier), Some(later)) => earlier < later,
                _ => true,
            }
        }),
        "items carrying an arrival ordinal reach the ordering in the order they were handed over"
    );
    if is_in_trie_order(items) {
        return;
    }
    if items.len() <= IN_PLACE_LEN {
        order_in_place(items);
    } else if items.first().is_some_and(|item| item.arrival().is_some()) {
        sort_by_carried_arrival(items);
    } else {
        permute_into_trie_order(items);
    }
}

/// Orders items that carry their arrival position by sorting the items
/// themselves on (order key, arrival), each move taking one whole item to
/// its place and nothing else: no key array beside them, no permutation to
/// follow afterwards. No two items share that pair, so the sequence this
/// leaves is the one every sort of it leaves.
fn sort_by_carried_arrival<T: Routed>(items: &mut [T]) {
    items.sort_unstable_by_key(|item| (item.order_key(), item.arrival()));
}

/// Collapses `items`, in [`node::trie_order_key`] order with items that share
/// a route hash still in the order they arrived in, to one item per key: the
/// position of a key's first occurrence, holding the key and value of its last
/// one — what a sequence of inserts of the same occurrences leaves behind.
///
/// Two items with the same key always share a route hash, so every key's
/// occurrences fall inside one contiguous run of equal route hashes, in
/// arrival order within that run. This walks each run once, comparing every
/// occurrence against the keys the run has kept so far — at most one
/// comparison per key already kept — and moving a repeat's key and value into
/// the position its first occurrence already holds. Every superseded key and
/// value ends up past the collapsed length and is destroyed at the truncation
/// below: still inside preparation, so a panic from a superseded value's own
/// `Drop` surfaces before any arena write.
///
/// Items that arrived before `distinct_arrivals` are already known to hold
/// pairwise distinct keys — a whole map's live entries seeding a rebuild —
/// so none of them is compared against anything; every later item is
/// compared against the keys its run has kept, those included.
///
/// What comes back keeps each surviving key's first position, and with it
/// the place its route hash's bucket gives that key, and the key and value
/// of the occurrence that won. What it does not keep is the ordinal at that
/// position: the winner's ordinal travels with the key and value, so the
/// sequence is still in [`node::trie_order_key`] order but no longer in
/// (order key, arrival) order. Ordering it by that pair again would carry a
/// collapsed key past the keys its first occurrence was kept ahead of, which
/// is why nothing orders it again: the builder takes it as it is left here.
///
/// Returns the longest run of items that share a route hash once the repeats
/// are gone — the size of the largest full-hash collision bucket these items
/// form.
pub fn collapse_duplicate_keys<T: Keyed>(
    items: &mut Vec<T>,
    distinct_arrivals: usize,
    tracer: &mut TraceCounters,
) -> usize {
    let len = items.len();
    let mut longest_run = 0_usize;
    let mut write = 0_usize;
    let mut run_start = 0_usize;
    while run_start < len {
        let route_hash = items[run_start].route_hash();
        let kept_start = write;
        let mut index = run_start;
        while index < len && items[index].route_hash() == route_hash {
            let known_distinct = items[index]
                .arrival()
                .is_some_and(|arrival| arrival < distinct_arrivals);
            let first = if known_distinct {
                None
            } else {
                (kept_start..write).find(|&kept| {
                    tracer.compare_key();
                    items[kept].key() == items[index].key()
                })
            };
            if let Some(kept) = first {
                // The repeat carries the representation that wins; the
                // superseded one takes its place past the kept prefix.
                items.swap(kept, index);
            } else {
                if write != index {
                    items.swap(write, index);
                }
                write += 1;
            }
            index += 1;
        }
        longest_run = longest_run.max(write - kept_start);
        run_start = index;
    }
    items.truncate(write);
    longest_run
}

/// Whether every item's order key is at least its predecessor's.
pub fn is_in_trie_order<T: Routed>(items: &[T]) -> bool {
    items
        .windows(2)
        .all(|pair| pair[0].order_key() <= pair[1].order_key())
}

/// Orders a short slice by moving each item back past every item that sorts
/// after it, which leaves tied items as they were and needs no storage of its
/// own.
fn order_in_place<T: Routed>(items: &mut [T]) {
    for position in 1..items.len() {
        let key = items[position].order_key();
        let mut at = position;
        while at > 0 && items[at - 1].order_key() > key {
            items.swap(at - 1, at);
            at -= 1;
        }
    }
}

/// Orders a long slice by sorting one 128-bit key per item — the order key
/// above the item's arrival index, so tied items sort by arrival — inverting
/// the sorted keys into the destination of each arrival position, and moving
/// every item there directly by following that permutation's cycles.
///
/// The sort itself therefore compares one integer per step over a contiguous
/// array rather than reaching back into the items, and each item moves
/// exactly once. Sixty-four bits below the order key hold any index a slice
/// can have, so no length beyond the slice's own is ruled out.
///
/// The destination array is written once and read once per item, both at
/// positions the permutation scatters, so it is held in the narrowest index
/// the slice's own length allows — chosen once here, for the whole array.
fn permute_into_trie_order<T: Routed>(items: &mut [T]) {
    if u32::try_from(items.len()).is_ok() {
        permute_through::<T, u32>(items);
    } else {
        permute_through::<T, usize>(items);
    }
}

/// An index into the slice a permutation orders, held in a destination array
/// one entry wide per item.
trait Position: Copy {
    /// The index `position` names, which the caller has checked fits.
    fn narrow(position: usize) -> Self;

    /// The index this names.
    fn widen(self) -> usize;
}

impl Position for u32 {
    fn narrow(position: usize) -> Self {
        Self::try_from(position).expect("a checked slice index fits u32")
    }

    fn widen(self) -> usize {
        Self::try_into(self).expect("a u32 index fits usize")
    }
}

impl Position for usize {
    fn narrow(position: usize) -> Self {
        position
    }

    fn widen(self) -> usize {
        self
    }
}

/// Orders `items` through a destination array of `P`, which must be wide
/// enough for every index of `items`.
fn permute_through<T: Routed, P: Position>(items: &mut [T]) {
    let len = items.len();

    let mut destination = {
        let mut order: Vec<u128> = items
            .iter()
            .enumerate()
            .map(|(index, item)| {
                let index = u128::try_from(index).expect("a slice index fits u128");
                (u128::from(item.order_key()) << u64::BITS) | index
            })
            .collect();
        order.sort_unstable();

        // `order[new]` carries, in its low 64 bits, the arrival position of
        // the item that belongs at sorted position `new`. Inverted,
        // `destination[arrival]` names where that item must end up — the
        // form the swap loop below needs to walk each permutation cycle and
        // place every item directly.
        let mut destination = vec![P::narrow(0); len];
        for (new, packed) in order.iter().enumerate() {
            let arrival = usize::try_from(packed & u128::from(u64::MAX))
                .expect("an index packed from a slice index fits usize");
            destination[arrival] = P::narrow(new);
        }
        destination
    };

    for index in 0..len {
        loop {
            let target = destination[index].widen();
            if target == index {
                break;
            }
            items.swap(index, target);
            destination.swap(index, target);
        }
    }
}

#[cfg(test)]
mod tests {
    use std::fmt::Debug;

    use super::{IN_PLACE_LEN, Position, Routed, permute_through, sort_by_trie_order};
    use crate::node;

    /// Item built from a route hash and the position it arrived in.
    trait Arrived: Routed + Clone + Debug + PartialEq {
        fn new(route_hash: u64, position: usize) -> Self;
        fn position(&self) -> usize;
    }

    /// Item that keeps its arrival position to itself, the shape of a stored
    /// entry: the ordering has to keep tied items in order without reading
    /// it.
    #[derive(Clone, Debug, PartialEq, Eq)]
    struct Silent {
        route_hash: u64,
        position: usize,
    }

    impl Routed for Silent {
        fn route_hash(&self) -> u64 {
            self.route_hash
        }
    }

    impl Arrived for Silent {
        fn new(route_hash: u64, position: usize) -> Self {
            Self {
                route_hash,
                position,
            }
        }

        fn position(&self) -> usize {
            self.position
        }
    }

    /// Item that answers with its arrival position, the shape of a prepared
    /// entry.
    #[derive(Clone, Debug, PartialEq, Eq)]
    struct Carried {
        route_hash: u64,
        position: usize,
    }

    impl Routed for Carried {
        fn route_hash(&self) -> u64 {
            self.route_hash
        }

        fn arrival(&self) -> Option<usize> {
            Some(self.position)
        }
    }

    impl Arrived for Carried {
        fn new(route_hash: u64, position: usize) -> Self {
            Self {
                route_hash,
                position,
            }
        }

        fn position(&self) -> usize {
            self.position
        }
    }

    fn arrivals<T: Arrived>(route_hashes: &[u64]) -> Vec<T> {
        route_hashes
            .iter()
            .enumerate()
            .map(|(position, &route_hash)| T::new(route_hash, position))
            .collect()
    }

    fn assert_one_shape_matches_a_stable_sort<T: Arrived>(route_hashes: &[u64]) {
        let mut expected: Vec<T> = arrivals(route_hashes);
        expected.sort_by_key(|item| (node::trie_order_key(item.route_hash()), item.position()));
        let mut actual: Vec<T> = arrivals(route_hashes);
        sort_by_trie_order(&mut actual);
        assert_eq!(actual, expected, "over route hashes {route_hashes:?}");
    }

    /// Both item shapes owe the caller the same sequence: the one a stable
    /// sort by order key leaves behind.
    fn assert_matches_a_stable_sort(route_hashes: &[u64]) {
        assert_one_shape_matches_a_stable_sort::<Silent>(route_hashes);
        assert_one_shape_matches_a_stable_sort::<Carried>(route_hashes);
    }

    fn assert_one_width_matches_a_stable_sort<P: Position>(route_hashes: &[u64], width: &str) {
        let mut expected: Vec<Silent> = arrivals(route_hashes);
        expected.sort_by_key(|item| (node::trie_order_key(item.route_hash()), item.position()));
        let mut actual: Vec<Silent> = arrivals(route_hashes);
        permute_through::<Silent, P>(&mut actual);
        assert_eq!(
            actual, expected,
            "{width} destination over route hashes {route_hashes:?}"
        );
    }

    /// A permutation holds one destination index per item, in the narrowest
    /// type the slice's own length allows. Only a slice longer than
    /// `u32::MAX` would reach the machine-width form in a running map, so
    /// the width is chosen here instead and both forms answer for the same
    /// ordinary inputs.
    fn assert_both_widths_match_a_stable_sort(route_hashes: &[u64]) {
        assert_one_width_matches_a_stable_sort::<u32>(route_hashes, "narrow");
        assert_one_width_matches_a_stable_sort::<usize>(route_hashes, "machine-width");
    }

    #[test]
    fn ties_keep_their_arrival_order_on_both_sides_of_the_in_place_length() {
        // A deliberately small route-hash domain forces repeated ties, which
        // is exactly the case an arrival-stable ordering must get right.
        for len in [0_usize, 1, 2, 8, IN_PLACE_LEN, IN_PLACE_LEN + 1, 500] {
            let descending: Vec<u64> = (0..len)
                .map(|index| u64::try_from(len - index).expect("test size fits u64") % 7)
                .collect();
            assert_matches_a_stable_sort(&descending);
            assert_both_widths_match_a_stable_sort(&descending);

            let mut state = 0x243F_6A88_85A3_08D3_u64;
            let scattered: Vec<u64> = (0..len)
                .map(|_| {
                    state = state
                        .wrapping_mul(6_364_136_223_846_793_005)
                        .wrapping_add(1);
                    state % 11
                })
                .collect();
            assert_matches_a_stable_sort(&scattered);
            assert_both_widths_match_a_stable_sort(&scattered);
        }
    }

    #[test]
    fn an_already_ordered_slice_is_left_exactly_as_it_is() {
        let scattered: Vec<u64> = (0..64_u64)
            .map(|index| index.wrapping_mul(0x9E37))
            .collect();
        let mut silent: Vec<Silent> = arrivals(&scattered);
        sort_by_trie_order(&mut silent);
        let ordered = silent.clone();
        sort_by_trie_order(&mut silent);
        assert_eq!(silent, ordered);

        // An item that carries its ordinal reaches the ordering in the
        // order it was handed over, so an already-ordered input of that
        // shape is one whose route hashes ascend from the start.
        let mut ascending = scattered;
        ascending.sort_by_key(|&route_hash| node::trie_order_key(route_hash));
        let mut carried: Vec<Carried> = arrivals(&ascending);
        let handed_over = carried.clone();
        sort_by_trie_order(&mut carried);
        assert_eq!(carried, handed_over);
    }

    #[test]
    fn a_full_hash_collision_group_sorts_by_arrival_beside_distinct_hashes() {
        let mut route_hashes: Vec<u64> = (0..40_u64)
            .map(|index| index.wrapping_mul(0x9E37))
            .collect();
        for index in (0..route_hashes.len()).step_by(3) {
            route_hashes[index] = 0xFEED;
        }
        assert_matches_a_stable_sort(&route_hashes);
        assert_both_widths_match_a_stable_sort(&route_hashes);
    }
}
