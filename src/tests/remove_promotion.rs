//! Regression tests for remove-promotion and public build/extension paths.

use std::collections::HashMap;
use std::hash::{Hash, Hasher};

use crate::adhash;
use crate::node;
use crate::{ChampMap, ChampMapSync};

/// Key whose every instance shares one full 64-bit hash.
#[derive(Clone, Debug, Eq, PartialEq)]
struct FullCollider(u32);

impl Hash for FullCollider {
    fn hash<H: Hasher>(&self, state: &mut H) {
        0xFEED_5EED_u64.hash(state);
    }
}

fn hash_frag(id: u64, shift: u32) -> u32 {
    node::fragment(adhash::route_hash(&id), shift)
}

const fn arena_total(len: (usize, usize, usize)) -> usize {
    len.0 + len.1 + len.2
}

/// Finds two keys whose hashes share the fragments at shifts 0 and 5 and
/// split at shift 10, with every candidate also satisfying `candidate_ok`.
fn shared_prefix_pair_where(candidate_ok: impl Fn(u64) -> bool) -> (u64, u64) {
    let mut first_by_prefix: HashMap<(u32, u32), u64> = HashMap::new();
    for id in 0_u64..1_000_000 {
        if !candidate_ok(id) {
            continue;
        }
        let prefix = (hash_frag(id, 0), hash_frag(id, 5));
        if let Some(&other) = first_by_prefix.get(&prefix) {
            if hash_frag(other, 10) != hash_frag(id, 10) {
                return (other, id);
            }
        } else {
            first_by_prefix.insert(prefix, id);
        }
    }
    panic!("no shared-prefix pair found");
}

fn shared_prefix_pair() -> (u64, u64) {
    shared_prefix_pair_where(|_| true)
}

/// Finds `(a, b, c)`: all three share the shift-0 fragment; `a` and `b` also
/// share the shift-5 fragment and split at shift 10; `c` splits at shift 5.
///
/// Extra constraints make a wrong-shift inline observable: the removal path
/// has different fragments at shifts 0 and 5, and the shift-0 fragment does
/// not collide with `c`'s shift-5 fragment.
fn depth_one_promo_triple() -> (u64, u64, u64) {
    let (a, b) = shared_prefix_pair_where(|id| hash_frag(id, 0) != hash_frag(id, 5));
    for id in 0_u64..1_000_000 {
        if id == a || id == b {
            continue;
        }
        if hash_frag(id, 0) == hash_frag(a, 0)
            && hash_frag(id, 5) != hash_frag(a, 5)
            && hash_frag(id, 5) != hash_frag(a, 0)
        {
            return (a, b, id);
        }
    }
    panic!("no third key splitting at depth 1 found");
}

/// Finds two keys whose hashes differ already at the root fragment.
fn distinct_root_fragment_pair() -> (u64, u64) {
    let first = 0_u64;
    for id in 1_u64..1_000_000 {
        if hash_frag(id, 0) != hash_frag(first, 0) {
            return (first, id);
        }
    }
    panic!("no distinct-root-fragment pair found");
}

// ---------------------------------------------------------------------------
// Promotion: collision nodes
// ---------------------------------------------------------------------------

#[test]
fn collision_pair_remove_promotes_without_intermediate_nodes() {
    let mut map = ChampMap::new();
    map.insert(FullCollider(1), 10_u32);
    map.insert(FullCollider(2), 20);
    let (nodes_before, _, _) = map.arena_len();

    assert_eq!(map.remove(&FullCollider(1)), Some(10));

    let (nodes_after, _, _) = map.arena_len();
    assert_eq!(
        nodes_after, nodes_before,
        "the materialized root reuses the collapsed collision node's slot"
    );
    assert_eq!(map.len(), 1);
    assert_eq!(map.get(&FullCollider(2)), Some(&20));
    assert_eq!(map.get(&FullCollider(1)), None);

    let expected = ChampMap::build_from_iter([(FullCollider(2), 20_u32)]);
    assert_eq!(map.adhash(), expected.adhash());
    assert_eq!(map.structural_bytes(), expected.structural_bytes());
}

#[test]
fn collision_triple_remove_walks_the_trichotomy() {
    let entries = [
        (FullCollider(1), 10_u32),
        (FullCollider(2), 20),
        (FullCollider(3), 30),
    ];
    let mut map = ChampMap::build_from_iter(entries);

    // 3 → 2: the collision node shrinks but survives.
    assert_eq!(map.remove(&FullCollider(2)), Some(20));
    let expected_two =
        ChampMap::build_from_iter([(FullCollider(1), 10_u32), (FullCollider(3), 30)]);
    assert_eq!(map.adhash(), expected_two.adhash());
    assert_eq!(map.structural_bytes(), expected_two.structural_bytes());

    // 2 → 1: the survivor is promoted into a fresh singleton root.
    assert_eq!(map.remove(&FullCollider(1)), Some(10));
    let expected_one = ChampMap::build_from_iter([(FullCollider(3), 30_u32)]);
    assert_eq!(map.adhash(), expected_one.adhash());
    assert_eq!(map.structural_bytes(), expected_one.structural_bytes());

    // 1 → 0: the root vanishes.
    assert_eq!(map.remove(&FullCollider(3)), Some(30));
    assert!(map.is_empty());
    assert_eq!(map.adhash(), 0);
    assert_eq!(map.get(&FullCollider(3)), None);

    // The emptied map accepts new inserts.
    map.insert(FullCollider(7), 70);
    assert_eq!(map.get(&FullCollider(7)), Some(&70));
}

#[test]
fn remove_missing_key_from_collision_pair_is_not_found() {
    let mut map = ChampMap::build_from_iter([(FullCollider(1), 10_u32), (FullCollider(2), 20)]);
    assert_eq!(map.remove(&FullCollider(3)), None);
    assert_eq!(map.len(), 2);
    assert_eq!(map.get(&FullCollider(1)), Some(&10));
    assert_eq!(map.get(&FullCollider(2)), Some(&20));
}

/// A singleton lives inline rather than in a collision node.  A different
/// key with the same complete hash must not be accepted by the hash match
/// alone, and a miss must not allocate unpublished COW blocks.
#[test]
fn singleton_full_hash_collision_miss_preserves_map() {
    let mut map = ChampMap::build_from_iter([(FullCollider(1), 10_u32)]);
    let arena_before = map.arena_len();
    let adhash_before = map.adhash();
    let structure_before = map.structural_bytes();

    assert_eq!(map.remove(&FullCollider(2)), None);

    assert_eq!(map.len(), 1);
    assert_eq!(map.get(&FullCollider(1)), Some(&10));
    assert_eq!(map.get(&FullCollider(2)), None);
    assert_eq!(map.arena_len(), arena_before);
    assert_eq!(map.adhash(), adhash_before);
    assert_eq!(map.structural_bytes(), structure_before);
}

#[test]
fn sync_singleton_full_hash_collision_miss_preserves_map() {
    let mut map = ChampMapSync::build_from_iter([(FullCollider(1), 10_u32)]);
    let arena_before = map.arena_len();
    let adhash_before = map.adhash();
    let structure_before = map.structural_bytes();

    assert_eq!(map.remove(&FullCollider(2)), None);

    assert_eq!(map.len(), 1);
    assert_eq!(map.get(&FullCollider(1)), Some(&10));
    assert_eq!(map.get(&FullCollider(2)), None);
    assert_eq!(map.arena_len(), arena_before);
    assert_eq!(map.adhash(), adhash_before);
    assert_eq!(map.structural_bytes(), structure_before);
}

// ---------------------------------------------------------------------------
// Promotion: inner nodes at depth
// ---------------------------------------------------------------------------

#[test]
fn promotion_inlines_survivor_in_deep_parent() {
    let (a, b, c) = depth_one_promo_triple();
    let mut map = ChampMap::build_from_iter([(a, 1_u32), (b, 2), (c, 3)]);
    let (nodes_before, _, _) = map.arena_len();

    assert_eq!(map.remove(&a), Some(1));

    let (nodes_after, _, _) = map.arena_len();
    assert_eq!(
        nodes_after - nodes_before,
        0,
        "without a live checkpoint the depth-1 node and the root are rewritten in place"
    );
    assert_eq!(map.len(), 2);
    assert_eq!(
        map.get(&b),
        Some(&2),
        "survivor must sit at its depth-1 fragment position"
    );
    assert_eq!(map.get(&c), Some(&3));

    let expected = ChampMap::build_from_iter([(b, 2_u32), (c, 3)]);
    assert_eq!(map.adhash(), expected.adhash());
    assert_eq!(map.structural_bytes(), expected.structural_bytes());
}

#[test]
fn promotion_cascades_to_root_through_shared_prefix() {
    let (a, b) = shared_prefix_pair();
    let mut map = ChampMap::build_from_iter([(a, 1_u32), (b, 2)]);
    let (nodes_before, _, _) = map.arena_len();

    assert_eq!(map.remove(&a), Some(1));

    let (nodes_after, _, _) = map.arena_len();
    assert_eq!(
        nodes_after, nodes_before,
        "the materialized root reuses one collapsed chain node's slot, \
         and no singleton chain node is allocated"
    );
    assert_eq!(map.get(&b), Some(&2));

    let expected = ChampMap::build_from_iter([(b, 2_u32)]);
    assert_eq!(map.adhash(), expected.adhash());
    assert_eq!(map.structural_bytes(), expected.structural_bytes());
}

#[test]
fn root_pair_remove_promotes_survivor() {
    let (a, b) = distinct_root_fragment_pair();
    let mut map = ChampMap::build_from_iter([(a, 1_u32), (b, 2)]);
    let (nodes_before, _, _) = map.arena_len();

    assert_eq!(map.remove(&a), Some(1));

    let (nodes_after, _, _) = map.arena_len();
    assert_eq!(
        nodes_after, nodes_before,
        "the materialized root reuses the collapsed root's slot"
    );
    assert_eq!(map.get(&b), Some(&2));

    let expected = ChampMap::build_from_iter([(b, 2_u32)]);
    assert_eq!(map.adhash(), expected.adhash());
    assert_eq!(map.structural_bytes(), expected.structural_bytes());
}

// ---------------------------------------------------------------------------
// Promotion: compatibility facade
// ---------------------------------------------------------------------------

#[test]
fn sync_collision_pair_remove_promotes_without_intermediate_nodes() {
    let mut map = ChampMapSync::new();
    map.insert(FullCollider(1), 10_u32);
    map.insert(FullCollider(2), 20);
    let (nodes_before, _, _) = map.arena_len();

    assert_eq!(map.remove(&FullCollider(1)), Some(10));

    let (nodes_after, _, _) = map.arena_len();
    assert_eq!(
        nodes_after, nodes_before,
        "the materialized root reuses the collapsed collision node's slot"
    );
    assert_eq!(map.get(&FullCollider(2)), Some(&20));

    let expected = ChampMapSync::build_from_iter([(FullCollider(2), 20_u32)]);
    assert_eq!(map.adhash(), expected.adhash());
    assert_eq!(map.structural_bytes(), expected.structural_bytes());
}

#[test]
fn sync_promotion_inlines_survivor_in_deep_parent() {
    let (a, b, c) = depth_one_promo_triple();
    let mut map = ChampMapSync::build_from_iter([(a, 1_u32), (b, 2), (c, 3)]);

    assert_eq!(map.remove(&a), Some(1));

    assert_eq!(map.get(&b), Some(&2));
    assert_eq!(map.get(&c), Some(&3));
    let expected = ChampMapSync::build_from_iter([(b, 2_u32), (c, 3)]);
    assert_eq!(map.adhash(), expected.adhash());
    assert_eq!(map.structural_bytes(), expected.structural_bytes());
}

// ---------------------------------------------------------------------------
// Public build and extension paths
// ---------------------------------------------------------------------------

#[test]
fn public_build_paths_keep_equal_contents() {
    let mut entries: Vec<(u64, u64)> = (0_u64..64)
        .map(|i| (i, i.wrapping_mul(7).wrapping_add(1)))
        .collect();
    entries.push((5, 999));
    let direct = ChampMap::build_from_iter(entries.iter().copied());

    let mut inserted = ChampMap::new();
    for entry in entries.iter().copied() {
        inserted.insert(entry.0, entry.1);
    }
    let mut batched = ChampMap::new();
    batched.batch_extend(entries);

    for map in [&inserted, &batched] {
        assert_eq!(map.len(), direct.len());
        assert_eq!(map.adhash(), direct.adhash());
        assert_eq!(map.structural_bytes(), direct.structural_bytes());
        assert_eq!(map.get(&5), Some(&999));
    }
}

#[cfg(test)]
#[test]
fn batch_extension_uses_one_batch_pass() {
    let base: Vec<(u64, u64)> = (0_u64..512).map(|i| (i, i)).collect();
    let batch: Vec<(u64, u64)> = (512_u64..768).map(|i| (i, i)).collect();

    let mut batched = ChampMap::build_from_iter(base.iter().copied());
    let before = *batched.tracer();
    batched.batch_extend(batch.clone());
    let batched_delta = batched.tracer().subtract(&before);

    let mut inserted = ChampMap::build_from_iter(base);
    let before = *inserted.tracer();
    for (key, value) in batch {
        inserted.insert(key, value);
    }
    let inserted_delta = inserted.tracer().subtract(&before);

    assert_eq!(batched.adhash(), inserted.adhash());
    assert_eq!(batched.structural_bytes(), inserted.structural_bytes());
    assert_eq!(batched_delta.batch_dedup, 1);
    assert_eq!(inserted_delta.batch_dedup, 0);
    assert!(
        batched_delta.visit_node < inserted_delta.visit_node,
        "one batch pass visits each node once, the insert loop once per key"
    );
    assert!(batched_delta.alloc_entry_block < inserted_delta.alloc_entry_block);
}

#[test]
fn rebuild_whole_map_extend_actually_rebuilds() {
    let base: Vec<(u64, u64)> = (0_u64..128).map(|i| (i, i)).collect();
    let mut map = ChampMap::build_from_iter(base.iter().copied());
    // A live checkpoint keeps every overwrite on the copy-on-write path, so
    // each one retains garbage the rebuild can reclaim.
    let held = map.checkpoint();
    for i in 0_u64..128 {
        map.insert(i, i.wrapping_add(1_000));
    }
    let polluted = arena_total(map.arena_len());
    drop(held);

    map.extend_rebuild_whole_map([(9_999_u64, 1_u64)]);

    let compacted = arena_total(map.arena_len());
    assert!(
        compacted < polluted,
        "whole-map rebuild must compact retained COW garbage \
         (before={polluted}, after={compacted})"
    );

    let mut expected: Vec<(u64, u64)> = (0_u64..128).map(|i| (i, i.wrapping_add(1_000))).collect();
    expected.push((9_999, 1));
    let expected = ChampMap::build_from_iter(expected);
    assert_eq!(map.len(), expected.len());
    assert_eq!(map.adhash(), expected.adhash());
    assert_eq!(map.structural_bytes(), expected.structural_bytes());
}

#[test]
#[should_panic(expected = "stale checkpoint")]
fn rebuild_extend_invalidates_prior_checkpoints() {
    let mut map = ChampMap::build_from_iter((0_u64..8).map(|i| (i, i)));
    let checkpoint = map.checkpoint();
    map.extend_rebuild_whole_map([(100_u64, 1_u64)]);
    map.rollback(checkpoint);
}

#[test]
fn compatibility_facade_matches_primary_paths() {
    let entries: Vec<(u64, u64)> = (0_u64..48).map(|i| (i, i ^ 0x5A)).collect();
    let batch: Vec<(u64, u64)> = (32_u64..80).map(|i| (i, i.wrapping_mul(3))).collect();

    let mut single = ChampMap::build_from_iter(entries.clone());
    let mut sync = ChampMapSync::build_from_iter(entries);
    single.extend(batch.clone());
    sync.extend(batch);
    assert_eq!(single.len(), sync.len());
    assert_eq!(single.adhash(), sync.adhash());
    assert_eq!(single.structural_bytes(), sync.structural_bytes());
}
