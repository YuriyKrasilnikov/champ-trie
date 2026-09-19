//! Arrival-stable ordering of entries by their route hash, and the collapse
//! of repeated keys that order makes a single pass.

use crate::node::{self, Entry};
use crate::ops::trace::TraceCounters;
use crate::ops::tree_builder::PreparedEntry;

/// An item CHAMP places in the trie by a 64-bit route hash.
pub trait Routed {
    /// The route hash this item is placed by.
    fn route_hash(&self) -> u64;

    /// The position this item arrived in, for an item type that carries one.
    ///
    /// Every item of a type that carries it holds a distinct ordinal,
    /// ascending in arrival order; every item of a type that does not
    /// answers `None`.
    fn arrival(&self) -> Option<u32> {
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

    fn arrival(&self) -> Option<u32> {
        Some(self.arrival)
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
/// the ordering has to keep it; an unstable sort of the items themselves
/// would lose it as soon as it moved two tied items past each other, and a
/// stable sort would carry a merge buffer of whole items.
///
/// Items already in that order — a range handed over by a caller that took it
/// from an ordered sequence — cost one comparison per item and no move at
/// all.
pub fn sort_by_trie_order<T: Routed>(items: &mut [T]) {
    if is_in_trie_order(items) {
        return;
    }
    if items.len() <= IN_PLACE_LEN {
        order_in_place(items);
    } else {
        permute_into_trie_order(items);
    }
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
/// Returns the longest run of items that share a route hash once the repeats
/// are gone — the size of the largest full-hash collision bucket these items
/// form.
pub fn collapse_duplicate_keys<T: Keyed>(
    items: &mut Vec<T>,
    distinct_arrivals: u32,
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
    items.windows(2).all(|pair| {
        node::trie_order_key(pair[0].route_hash()) <= node::trie_order_key(pair[1].route_hash())
    })
}

/// Orders a short slice by moving each item back past every item that sorts
/// after it, which leaves tied items as they were and needs no storage of its
/// own.
fn order_in_place<T: Routed>(items: &mut [T]) {
    for position in 1..items.len() {
        let key = node::trie_order_key(items[position].route_hash());
        let mut at = position;
        while at > 0 && node::trie_order_key(items[at - 1].route_hash()) > key {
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
/// The sort itself therefore reads one contiguous array of plain integers
/// rather than reaching back into the items for every comparison, and each
/// item moves exactly once.
fn permute_into_trie_order<T: Routed>(items: &mut [T]) {
    let len = items.len();
    let to_u32 = |index: usize| u32::try_from(index).expect("batch length fits u32");
    let to_usize = |index: u32| usize::try_from(index).expect("u32 index fits usize");

    let mut destination = {
        let mut order: Vec<u128> = items
            .iter()
            .enumerate()
            .map(|(index, item)| {
                let key = u128::from(node::trie_order_key(item.route_hash()));
                (key << u32::BITS) | u128::from(to_u32(index))
            })
            .collect();
        order.sort_unstable();

        // `order[new]` carries, in its low 32 bits, the arrival position of
        // the item that belongs at sorted position `new`. Inverted,
        // `destination[arrival]` names where that item must end up — the form
        // the swap loop below needs to walk each permutation cycle and place
        // every item directly.
        let mut destination = vec![0_u32; len];
        for (new, packed) in order.iter().enumerate() {
            let arrival = u32::try_from(packed & u128::from(u32::MAX))
                .expect("an arrival index packed from u32 fits u32");
            destination[to_usize(arrival)] = to_u32(new);
        }
        destination
    };

    for index in 0..len {
        loop {
            let target = to_usize(destination[index]);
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
    use super::{IN_PLACE_LEN, Routed, sort_by_trie_order};
    use crate::node;

    /// Item carrying its arrival position, so a test can see which of two
    /// tied items came first.
    #[derive(Clone, Debug, PartialEq, Eq)]
    struct Arrival {
        route_hash: u64,
        position: u32,
    }

    impl Routed for Arrival {
        fn route_hash(&self) -> u64 {
            self.route_hash
        }
    }

    fn arrivals(route_hashes: &[u64]) -> Vec<Arrival> {
        route_hashes
            .iter()
            .enumerate()
            .map(|(position, &route_hash)| Arrival {
                route_hash,
                position: u32::try_from(position).expect("test size fits u32"),
            })
            .collect()
    }

    fn assert_matches_a_stable_sort(route_hashes: &[u64]) {
        let mut expected = arrivals(route_hashes);
        expected.sort_by_key(|item| (node::trie_order_key(item.route_hash), item.position));
        let mut actual = arrivals(route_hashes);
        sort_by_trie_order(&mut actual);
        assert_eq!(actual, expected, "over route hashes {route_hashes:?}");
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
        }
    }

    #[test]
    fn an_already_ordered_slice_is_left_exactly_as_it_is() {
        let scattered: Vec<u64> = (0..64_u64)
            .map(|index| index.wrapping_mul(0x9E37))
            .collect();
        let mut items = arrivals(&scattered);
        sort_by_trie_order(&mut items);
        let ordered = items.clone();
        sort_by_trie_order(&mut items);
        assert_eq!(items, ordered);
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
    }
}
