//! The memory policy's retained-scratch ceiling: what a mutation keeps warm
//! and what it releases.

use crate::{ChampMap, ChampMapSync, MemoryPolicy};

fn overwrite_batch(n: u64) -> Vec<(u64, u64)> {
    (0..n).map(|k| (k, k + 1)).collect()
}

fn scratch_bytes(map: &ChampMap<u64, u64>) -> usize {
    map.memory_report().scratch.scratch_bytes()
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
fn zero_retention_frees_every_scratch_buffer_after_every_operation() {
    let mut map: ChampMap<u64, u64> =
        ChampMap::with_policy(MemoryPolicy::new().with_retained_scratch_bytes(0));
    map.insert(1, 10);
    assert_eq!(scratch_bytes(&map), 0);
    map.insert(1, 11);
    assert_eq!(scratch_bytes(&map), 0);

    let keys: Vec<(u64, u64)> = (0..1_000_u64).map(|k| (k, k)).collect();
    map.extend(keys);
    assert_eq!(scratch_bytes(&map), 0);
    map.batch_extend(overwrite_batch(1_000));
    assert_eq!(scratch_bytes(&map), 0);

    let held = map.checkpoint();
    map.insert(2_000, 1);
    map.rollback(held);
    assert_eq!(scratch_bytes(&map), 0);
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
        map.memory_report().scratch.scratch_bytes(),
        0,
        "a zero-retention policy set through the sync facade's constructor \
         frees scratch after every mutation, same as the primary facade"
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
