//! Insertion order and write path — byte-level canonicity.

use crate::ChampMap;
use crate::adhash;
use crate::node;

use super::support::{assert_witnesses_eq, insert_loop, witnesses};

/// Insertion order must not affect the resulting structure: three orders of
/// the same three entries agree on every witness, byte-for-byte.
#[test]
fn insert_order_permutations_share_structure() {
    let orders: [&[(i32, i32)]; 3] = [
        &[(1, 10), (2, 20), (3, 30)],
        &[(3, 30), (2, 20), (1, 10)],
        &[(2, 20), (3, 30), (1, 10)],
    ];

    let expected = witnesses(&insert_loop(orders[0]));
    assert_eq!(expected.len, 3);
    for pairs in &orders[1..] {
        assert_witnesses_eq(
            "permuted insert order",
            &witnesses(&insert_loop(pairs)),
            &expected,
        );
    }
}

/// 100 entries built forward, backward, interleaved and via bulk build from
/// a rotated order — all four ways land on the same bytes. Hash-distinct
/// keys make the whole `iter()` sequence canonical, so it is compared
/// exactly.
#[test]
fn insert_order_100_entries_share_structure() {
    let entries: Vec<(u64, u64)> = (0..100_u64).map(|i| (i, i * 7)).collect();

    let forward = insert_loop(&entries);
    let mut reversed = entries.clone();
    reversed.reverse();
    let backward = insert_loop(&reversed);
    let interleaved_pairs: Vec<(u64, u64)> = entries
        .iter()
        .step_by(2)
        .chain(entries.iter().skip(1).step_by(2))
        .copied()
        .collect();
    let interleaved = insert_loop(&interleaved_pairs);
    let mut rotated = entries;
    rotated.rotate_left(37);
    let bulk = ChampMap::build_from_iter(rotated);

    let expected = witnesses(&forward);
    assert_eq!(expected.len, 100);
    assert_witnesses_eq("backward insert order", &witnesses(&backward), &expected);
    assert_witnesses_eq(
        "interleaved insert order",
        &witnesses(&interleaved),
        &expected,
    );
    assert_witnesses_eq("bulk build of rotated order", &witnesses(&bulk), &expected);
}

/// An overwrite must leave no structural trace: insert-then-overwrite is
/// byte-identical to inserting the final value directly and to a bulk build.
#[test]
fn overwrite_path_matches_direct_build() {
    let mut overwritten = ChampMap::new();
    overwritten.insert(1, 10);
    overwritten.insert(2, 20);
    overwritten.insert(1, 11);

    let direct = insert_loop(&[(2, 20), (1, 11)]);
    let bulk = ChampMap::build_from_iter([(2, 20), (1, 11)]);

    let expected = witnesses(&direct);
    assert_witnesses_eq(
        "overwrite vs direct insert",
        &witnesses(&overwritten),
        &expected,
    );
    assert_witnesses_eq("overwrite vs bulk build", &witnesses(&bulk), &expected);
}

/// A map that went through inserts and removes must be byte-identical to a
/// garbage-free bulk build of the surviving contents — remove has to restore
/// the canonical shape (inlining one-entry subtrees back into parents), and
/// dead COW nodes must stay invisible.
#[test]
fn remove_path_matches_bulk_of_survivors() {
    let mut churned = ChampMap::new();
    for k in 0_u64..96 {
        churned.insert(k, k ^ 0xA5);
    }
    for k in (0_u64..96).step_by(3) {
        assert_eq!(churned.remove(&k), Some(k ^ 0xA5));
    }

    let survivors: Vec<(u64, u64)> = (0_u64..96)
        .filter(|k| k % 3 != 0)
        .map(|k| (k, k ^ 0xA5))
        .collect();
    let bulk = ChampMap::build_from_iter(survivors);

    // Sanity: the insert+remove history really left dead COW nodes behind.
    assert!(churned.arena_len().0 > bulk.arena_len().0);
    assert_witnesses_eq(
        "insert+remove vs bulk of survivors",
        &witnesses(&churned),
        &witnesses(&bulk),
    );
}

/// Deterministic inline witness: two keys sharing the root fragment force a
/// subtree; removing one leaves that subtree with a single entry, which the
/// remove path must inline back into the parent. The result has to be
/// byte-identical to a directly built singleton — a canonical tree cannot
/// contain a one-entry childless subtree.
#[test]
fn remove_collapses_split_subtree_to_inline_entry() {
    let k1 = 0_u64;
    let frag_of = |k: &u64| node::fragment(adhash::route_hash(k), 0);
    let k2 = (1_u64..=4096)
        .find(|k| frag_of(k) == frag_of(&k1) && adhash::route_hash(k) != adhash::route_hash(&k1))
        .expect("some key in 1..=4096 shares the root fragment with key 0");

    let mut map = ChampMap::new();
    map.insert(k1, 10_u64);
    map.insert(k2, 20_u64);
    assert_eq!(map.remove(&k2), Some(20));

    let singleton = ChampMap::build_from_iter([(k1, 10_u64)]);
    assert_witnesses_eq(
        "post-remove inline vs singleton",
        &witnesses(&map),
        &witnesses(&singleton),
    );
}
