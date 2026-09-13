//! The memory policy's retained-scratch ceiling: what a mutation keeps warm
//! and what it releases; and its dead-tracking ceiling: how much of a held
//! checkpoint's protected deaths a map's bookkeeping tracks for reuse.

use std::collections::HashMap;

use crate::{ArenaCounts, ChampMap, ChampMapSync, MemoryPolicy};

fn overwrite_batch(n: u64) -> Vec<(u64, u64)> {
    (0..n).map(|k| (k, k + 1)).collect()
}

fn scratch_bytes(map: &ChampMap<u64, u64>) -> usize {
    map.memory_report().scratch.scratch_bytes()
}

/// Bytes of the buffers `retained_scratch_bytes` actually governs, excluding
/// the three per-arena distinctness bitmaps.
fn plan_scratch_bytes(map: &ChampMap<u64, u64>) -> usize {
    map.memory_report().scratch.plan_scratch_bytes()
}

#[test]
fn the_default_policy_keeps_a_one_mebibyte_ceiling() {
    let policy = MemoryPolicy::default();
    assert_eq!(policy.retained_scratch_bytes, 1024 * 1024);
    assert_eq!(policy, MemoryPolicy::new());
}

#[test]
fn a_fresh_map_reports_zero_scratch() {
    let map: ChampMap<u64, u64> = ChampMap::new();
    assert_eq!(scratch_bytes(&map), 0);
}

#[test]
fn a_large_batch_settles_at_or_under_the_default_ceiling() {
    let keys: Vec<(u64, u64)> = (0..100_000_u64).map(|k| (k, k)).collect();
    let mut map: ChampMap<u64, u64> = ChampMap::build_from_iter(keys);
    map.batch_extend(overwrite_batch(100_000));
    let policy = map.memory_policy().retained_scratch_bytes;
    assert!(
        scratch_bytes(&map) <= policy,
        "scratch bytes {} exceed the default policy {policy}",
        scratch_bytes(&map)
    );
}

#[test]
fn usize_max_retention_keeps_the_batch_peak() {
    let keys: Vec<(u64, u64)> = (0..100_000_u64).map(|k| (k, k)).collect();
    let mut map: ChampMap<u64, u64> =
        ChampMap::with_policy(MemoryPolicy::new().with_retained_scratch_bytes(usize::MAX));
    map.extend(keys);
    map.batch_extend(overwrite_batch(100_000));
    let peak = scratch_bytes(&map);
    assert!(peak > 0, "a 100 000-entry batch should retain some scratch");

    // A further no-op-shaped operation does not shrink what usize::MAX
    // never asked to release, and the report's scratch bytes match the
    // measured capacities exactly.
    map.batch_extend(overwrite_batch(100_000));
    assert_eq!(scratch_bytes(&map), peak);
}

#[test]
fn zero_retention_frees_every_plan_scratch_buffer_after_every_operation() {
    let mut map: ChampMap<u64, u64> =
        ChampMap::with_policy(MemoryPolicy::new().with_retained_scratch_bytes(0));
    map.insert(1, 10);
    assert_eq!(plan_scratch_bytes(&map), 0);
    map.insert(1, 11);
    assert_eq!(plan_scratch_bytes(&map), 0);

    let keys: Vec<(u64, u64)> = (0..1_000_u64).map(|k| (k, k)).collect();
    map.extend(keys);
    assert_eq!(plan_scratch_bytes(&map), 0);
    map.batch_extend(overwrite_batch(1_000));
    assert_eq!(plan_scratch_bytes(&map), 0);

    let held = map.checkpoint();
    map.insert(2_000, 1);
    map.rollback(held);
    assert_eq!(plan_scratch_bytes(&map), 0);

    // The distinctness bitmaps are the one part of `scratch_bytes` a zero
    // ceiling never frees: their size follows the arena, not the plan.
    assert!(
        map.memory_report().scratch.distinctness_bitmap_bytes() > 0,
        "the distinctness bitmaps must survive a zero-retention ceiling"
    );
}

#[test]
fn set_memory_policy_takes_effect_on_the_next_mutation() {
    let mut map: ChampMap<u64, u64> = ChampMap::new();
    assert_eq!(map.memory_policy(), MemoryPolicy::default());
    map.set_memory_policy(MemoryPolicy::new().with_retained_scratch_bytes(0));
    assert_eq!(map.memory_policy().retained_scratch_bytes, 0);

    map.insert(1, 10);
    assert_eq!(scratch_bytes(&map), 0);
}

#[test]
fn with_policy_through_the_sync_facade_is_observed_in_its_report() {
    let mut map: ChampMapSync<u64, u64> =
        ChampMapSync::with_policy(MemoryPolicy::new().with_retained_scratch_bytes(0));
    assert_eq!(map.memory_policy().retained_scratch_bytes, 0);

    let keys: Vec<(u64, u64)> = (0..1_000_u64).map(|k| (k, k)).collect();
    map.extend(keys);
    map.batch_extend(overwrite_batch(1_000));
    assert_eq!(
        map.memory_report().scratch.plan_scratch_bytes(),
        0,
        "a zero-retention policy set through the sync facade's constructor \
         frees plan-proportional scratch after every mutation, same as the \
         primary facade"
    );
}

#[test]
fn a_rebuild_carries_the_policy_to_its_replacement_storage() {
    let policy = MemoryPolicy::new().with_retained_scratch_bytes(0);
    let mut map: ChampMap<u64, u64> = ChampMap::with_policy(policy);
    map.insert(1, 10);
    map.extend_rebuild_whole_map(std::iter::empty());
    assert_eq!(map.memory_policy(), policy);
}

#[test]
fn the_default_policy_keeps_an_eight_mebibyte_dead_tracking_ceiling() {
    let policy = MemoryPolicy::default();
    assert_eq!(policy.dead_tracking_bytes, 8 * 1024 * 1024);
    assert_eq!(policy, MemoryPolicy::new());
}

#[test]
fn with_dead_tracking_bytes_replaces_the_ceiling() {
    let policy = MemoryPolicy::new().with_dead_tracking_bytes(256);
    assert_eq!(policy.dead_tracking_bytes, 256);
    assert_eq!(
        policy.retained_scratch_bytes,
        MemoryPolicy::default().retained_scratch_bytes,
        "the other field is untouched"
    );
}

#[test]
fn a_small_dead_tracking_ceiling_undercounts_reusable_but_stays_correct() {
    // Built in bulk so construction itself leaves no dead slots (see
    // `bulk_construction_leaves_no_dead_slots`): every death measured below
    // comes from the checkpoint-held overwrite loop, not from splitting
    // colliding keys apart while the map was first built. A checkpoint held
    // for the whole loop protects every position below the front, so each
    // key's first overwrite dies "protected" rather than free — the capped
    // path `ReuseState::die` guards. A 256-byte ceiling holds at most 8 node
    // deaths (32 B each) or 6 entry/child-block deaths (40 B each) per
    // arena, and 64 distinct keys each first-touched once comfortably
    // exceeds both for nodes and entries.
    let policy = MemoryPolicy::new().with_dead_tracking_bytes(256);
    let mut map: ChampMap<u64, u64> = ChampMap::build_from_iter((0..64_u64).map(|k| (k, k)));
    map.set_memory_policy(policy);
    let mut expected: HashMap<u64, u64> = (0..64_u64).map(|k| (k, k)).collect();
    let checkpoint = map.checkpoint();

    for round in 0..200_u64 {
        let key = round % 64;
        let value = round + 1000;
        map.insert(key, value);
        expected.insert(key, value);
    }

    let report = map.memory_report();
    assert!(
        report.dead_tracking_bytes.nodes <= policy.dead_tracking_bytes,
        "nodes dead-tracking bytes {} exceed the ceiling {}",
        report.dead_tracking_bytes.nodes,
        policy.dead_tracking_bytes
    );
    assert!(
        report.dead_tracking_bytes.entries <= policy.dead_tracking_bytes,
        "entries dead-tracking bytes {} exceed the ceiling {}",
        report.dead_tracking_bytes.entries,
        policy.dead_tracking_bytes
    );
    assert!(
        report.dead_tracking_bytes.children <= policy.dead_tracking_bytes,
        "children dead-tracking bytes {} exceed the ceiling {}",
        report.dead_tracking_bytes.children,
        policy.dead_tracking_bytes
    );

    let dead = report.dead();
    assert!(
        report.reusable.nodes <= dead.nodes,
        "nodes: reusable > dead"
    );
    assert!(
        report.reusable.entries <= dead.entries,
        "entries: reusable > dead"
    );
    assert!(
        report.reusable.children <= dead.children,
        "children: reusable > dead"
    );
    assert!(
        report.reusable.nodes < dead.nodes
            || report.reusable.entries < dead.entries
            || report.reusable.children < dead.children,
        "the ceiling never actually engaged: reusable {:?} == dead {:?}",
        report.reusable,
        dead
    );

    for (&key, &value) in &expected {
        assert_eq!(map.get(&key), Some(&value), "key {key} under the cap");
    }

    map.rollback(checkpoint);
    assert_eq!(
        map.len(),
        64,
        "rollback past every capped death is unaffected"
    );
    for key in 0..64_u64 {
        assert_eq!(map.get(&key), Some(&key), "key {key} after rollback");
    }
}

/// A zero dead-tracking ceiling means every addition — a free entry, a
/// protected dead one, a journaled reuse — is over budget the moment it is
/// attempted, so the report reads zero after every single operation, not
/// just in aggregate; the map stays fully correct throughout.
#[test]
fn a_zero_dead_tracking_ceiling_keeps_the_report_at_zero_through_every_operation() {
    let policy = MemoryPolicy::new().with_dead_tracking_bytes(0);
    let mut map: ChampMap<u64, u64> = ChampMap::with_policy(policy);
    let zero = ArenaCounts::default();

    for round in 0..500_u64 {
        map.insert(1, round);
        assert_eq!(
            map.memory_report().dead_tracking_bytes,
            zero,
            "after insert at round {round}"
        );
        map.insert(1, round + 1);
        assert_eq!(
            map.memory_report().dead_tracking_bytes,
            zero,
            "after overwrite at round {round}"
        );
        map.remove(&1);
        assert_eq!(
            map.memory_report().dead_tracking_bytes,
            zero,
            "after remove at round {round}"
        );
    }

    assert!(map.is_empty());
    assert_eq!(map.get(&1), None);
}

/// Lowering `dead_tracking_bytes` after tracking has already accumulated
/// trims every arena's bookkeeping to the new ceiling immediately, before
/// the next mutation ever runs.
#[test]
fn lowering_the_dead_tracking_ceiling_trims_the_report_at_once() {
    let mut map: ChampMap<u64, u64> = ChampMap::build_from_iter((0..64_u64).map(|k| (k, k)));
    let checkpoint = map.checkpoint();
    for round in 0..200_u64 {
        map.insert(round % 64, round + 1000);
    }

    let before = map.memory_report();
    let ceiling: usize = 256;
    assert!(
        before.dead_tracking_bytes.nodes > ceiling || before.dead_tracking_bytes.entries > ceiling,
        "setup must accumulate more tracking than the ceiling under test: {:?}",
        before.dead_tracking_bytes
    );

    map.set_memory_policy(MemoryPolicy::new().with_dead_tracking_bytes(ceiling));
    let after = map.memory_report();
    assert!(after.dead_tracking_bytes.nodes <= ceiling);
    assert!(after.dead_tracking_bytes.entries <= ceiling);
    assert!(after.dead_tracking_bytes.children <= ceiling);

    for key in 0..64_u64 {
        assert!(map.get(&key).is_some(), "key {key} survives trimming");
    }
    drop(checkpoint);
}
