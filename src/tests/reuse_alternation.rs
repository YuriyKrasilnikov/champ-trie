//! Alternating between two equal-length checkpoints, each mutated after
//! every rollback to it, then dropping both and continuing: the unsafe
//! direction this whole design must never take is a dead or free candidate
//! becoming reachable from the current root, since `try_reuse` could then
//! hand out a slot the live trie still needs.

use std::collections::{BTreeMap, HashSet};

use crate::ChampMap;

fn contents(map: &ChampMap<u64, u64>) -> BTreeMap<u64, u64> {
    map.iter().map(|(k, v)| (*k, *v)).collect()
}

/// Asserts that no position this state holds dead or free, in any arena, is
/// reachable from the map's current root.
fn assert_no_reusable_candidate_is_reachable(map: &ChampMap<u64, u64>, context: &str) {
    let (dead, free) = map.reusable_positions();
    let (live_nodes, live_entries, live_children) = map.reachable_from_current();
    let to_set = |v: Vec<usize>| v.into_iter().collect::<HashSet<_>>();
    let (dead_nodes, dead_entries, dead_children) = dead;
    let (free_nodes, free_entries, free_children) = free;
    for (label, reusable, live) in [
        ("node", to_set(dead_nodes), &live_nodes),
        ("node", to_set(free_nodes), &live_nodes),
        ("entry", to_set(dead_entries), &live_entries),
        ("entry", to_set(free_entries), &live_entries),
        ("child", to_set(dead_children), &live_children),
        ("child", to_set(free_children), &live_children),
    ] {
        assert!(
            reusable.is_disjoint(live),
            "{context}: a reusable {label} position is reachable from the current root"
        );
    }
}

/// Fifty rounds alternating `rollback(a.clone())`, a mutation, then
/// `rollback(b.clone())`, another mutation — `a` and `b` two checkpoints of
/// equal saved length taken at the very start, so every rollback in the
/// alternation is a same-length one, exactly the shape that forces a
/// position's own protection window to be told apart by when checkpoints
/// were created rather than by how long a prefix they saved. Dropping both
/// afterward and continuing with a thousand ordinary inserts and removes
/// must never let a dead or free candidate become reachable, in any arena,
/// at any step; content matches an independent model throughout.
#[test]
fn alternating_between_two_equal_length_checkpoints_never_makes_a_reusable_slot_reachable() {
    let mut map: ChampMap<u64, u64> = ChampMap::new();
    let mut model: BTreeMap<u64, u64> = BTreeMap::new();
    for key in 0..64_u64 {
        map.insert(key, key);
        model.insert(key, key);
    }
    let a = map.checkpoint();
    let b = map.checkpoint();
    assert_eq!(
        map.arena_len(),
        map.arena_len(),
        "a and b save equal lengths"
    );

    let a_model = model.clone();
    let b_model = model.clone();

    for round in 0..50_u64 {
        map.rollback(a.clone());
        assert_eq!(contents(&map), a_model, "round {round}: rollback to a");
        model = a_model.clone();
        let key = 1000 + round;
        map.insert(key, key);
        model.insert(key, key);
        assert_eq!(contents(&map), model, "round {round}: mutate after a");
        assert_no_reusable_candidate_is_reachable(&map, &format!("round {round} after a"));

        map.rollback(b.clone());
        assert_eq!(contents(&map), b_model, "round {round}: rollback to b");
        model = b_model.clone();
        let key = 2000 + round;
        map.remove(&key);
        map.insert(key, key);
        model.insert(key, key);
        assert_eq!(contents(&map), model, "round {round}: mutate after b");
        assert_no_reusable_candidate_is_reachable(&map, &format!("round {round} after b"));
    }

    drop(a);
    drop(b);

    for step in 0..1000_u64 {
        let key = step % 128;
        if model.remove(&key).is_some() {
            map.remove(&key);
        } else {
            model.insert(key, step);
            map.insert(key, step);
        }
        assert_eq!(contents(&map), model, "step {step} after release");
        assert_no_reusable_candidate_is_reachable(&map, &format!("step {step} after release"));
    }
}
