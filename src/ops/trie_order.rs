//! Arrival-stable ordering of entries by their route hash.

use crate::node::{self, Entry};
use crate::ops::tree_builder::PreparedEntry;

/// An item CHAMP places in the trie by a 64-bit route hash.
pub trait Routed {
    /// The route hash this item is placed by.
    fn route_hash(&self) -> u64;
}

impl<K, V> Routed for Entry<K, V> {
    fn route_hash(&self) -> u64 {
        self.route_hash
    }
}

impl<K, V> Routed for PreparedEntry<K, V> {
    fn route_hash(&self) -> u64 {
        self.route_hash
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

/// Whether every item's order key is at least its predecessor's.
fn is_in_trie_order<T: Routed>(items: &[T]) -> bool {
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
