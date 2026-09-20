use std::collections::HashSet;
use std::fmt::Debug;
use std::hash::{Hash, Hasher};
use std::panic::{AssertUnwindSafe, catch_unwind};

use crate::adhash;
use crate::{ChampMap, ChampMapSync};

#[derive(Debug, Clone, PartialEq, Eq)]
struct ControlledHashKey {
    id: u32,
    forced: u64,
}

impl ControlledHashKey {
    const fn new(id: u32, forced: u64) -> Self {
        Self { id, forced }
    }
}

fn u32_from_u64(value: u64) -> u32 {
    u32::try_from(value).expect("test value fits u32")
}

fn usize_from_u64(value: u64) -> usize {
    usize::try_from(value).expect("test value fits usize")
}

impl Hash for ControlledHashKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.forced.hash(state);
    }
}

fn naive_map<K, V>(entries: &[(K, V)]) -> ChampMap<K, V>
where
    K: Hash + Eq + Clone,
    V: Hash + Clone,
{
    let mut map = ChampMap::new();
    for (key, value) in entries {
        map.insert(key.clone(), value.clone());
    }
    map
}

fn map_after_rebuild<K, V>(base: &[(K, V)], batch: &[(K, V)]) -> ChampMap<K, V>
where
    K: Hash + Eq + Clone,
    V: Hash + Clone,
{
    let mut map = naive_map(base);
    map.extend_rebuild_whole_map(batch.iter().cloned());
    map
}

fn map_after_insert_loop<K, V>(base: &[(K, V)], batch: &[(K, V)]) -> ChampMap<K, V>
where
    K: Hash + Eq + Clone,
    V: Hash + Clone,
{
    let mut map = naive_map(base);
    for (key, value) in batch {
        map.insert(key.clone(), value.clone());
    }
    map
}

fn iter_set<K, V>(map: &ChampMap<K, V>) -> HashSet<(K, V)>
where
    K: Hash + Eq + Clone,
    V: Hash + Eq + Clone,
{
    map.iter()
        .map(|(key, value)| (key.clone(), value.clone()))
        .collect()
}

fn assert_same_map<K, V>(actual: &ChampMap<K, V>, expected: &ChampMap<K, V>)
where
    K: Hash + Eq + Clone + Debug,
    V: Hash + Eq + Clone + Debug,
{
    assert_eq!(actual.len(), expected.len());
    assert_eq!(actual.adhash(), expected.adhash());
    assert_eq!(iter_set(actual), iter_set(expected));
    for (key, value) in expected {
        assert_eq!(actual.get(key), Some(value));
    }
}

fn workload(seed: u64, len: usize, modulo: u32) -> Vec<(u32, u32)> {
    let mut state = seed;
    let mut out = Vec::with_capacity(len);
    for _ in 0..len {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1);
        let key = u32_from_u64(state >> 32) % modulo;
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1);
        let value = u32_from_u64(state >> 32);
        out.push((key, value));
    }
    out
}

fn find_same_prefix_pair() -> (ControlledHashKey, ControlledHashKey) {
    let mut seen: [Option<(u64, u32)>; 32] = [None; 32];
    for forced in 0_u64..100_000 {
        let key = ControlledHashKey::new(u32_from_u64(forced), forced);
        let hash = adhash::route_hash(&key);
        let frag0 = usize_from_u64(hash & 0x1F);
        let frag1 = u32_from_u64((hash >> 5) & 0x1F);
        if let Some((prev_forced, prev_frag1)) = seen[frag0] {
            if prev_frag1 != frag1 {
                return (
                    ControlledHashKey::new(u32_from_u64(prev_forced), prev_forced),
                    key,
                );
            }
        } else {
            seen[frag0] = Some((forced, frag1));
        }
    }
    panic!("failed to find same-prefix non-full collision test keys");
}

fn full_collision_entries(count: u32) -> Vec<(ControlledHashKey, u32)> {
    (0..count)
        .map(|id| (ControlledHashKey::new(id, 0xC011_1510), id))
        .collect()
}

fn total_arena_items(len: (usize, usize, usize)) -> usize {
    len.0 + len.1 + len.2
}

#[test]
fn random_differential_against_insert_loop() {
    for seed in 0_u64..500 {
        let base = workload(seed, (usize_from_u64(seed) % 60) + 1, 149);
        let batch = workload(
            seed.wrapping_add(90_000),
            (usize_from_u64(seed) % 45) + 1,
            149,
        );
        let actual = map_after_rebuild(&base, &batch);
        let expected = map_after_insert_loop(&base, &batch);
        assert_same_map(&actual, &expected);
    }
}

#[test]
fn empty_iter_matrix_and_compaction_semantics() {
    let mut pristine = ChampMap::<u32, u32>::new();
    let cp = pristine.checkpoint();
    pristine.extend_rebuild_whole_map([]);
    pristine.rollback(cp);
    assert!(pristine.is_empty());
    assert_eq!(pristine.arena_len(), (0, 0, 0));

    let mut empty_to_non_empty = ChampMap::new();
    empty_to_non_empty.extend_rebuild_whole_map([(1_u32, 10_u32), (2, 20)]);
    let expected = naive_map(&[(1_u32, 10_u32), (2, 20)]);
    assert_same_map(&empty_to_non_empty, &expected);

    let base = workload(7, 80, 151);
    let mut non_empty = naive_map(&base);
    let expected_base = naive_map(&base);
    let before = total_arena_items(non_empty.arena_len());
    non_empty.extend_rebuild_whole_map([]);
    let after = total_arena_items(non_empty.arena_len());
    assert_same_map(&non_empty, &expected_base);
    assert!(after <= before);

    let mut logically_empty = naive_map(&[(1_u32, 10_u32), (2, 20)]);
    logically_empty.remove(&1);
    logically_empty.remove(&2);
    assert!(logically_empty.is_empty());
    assert!(total_arena_items(logically_empty.arena_len()) > 0);
    logically_empty.extend_rebuild_whole_map([]);
    assert_eq!(logically_empty.arena_len(), (0, 0, 0));
}

#[test]
fn rebuild_reduces_retained_arena_pressure() {
    let mut map = ChampMap::new();
    for i in 0_u32..120 {
        map.insert(i, i);
    }
    for i in 0_u32..80 {
        map.insert(i, i + 10_000);
    }
    for i in 20_u32..60 {
        map.remove(&i);
    }

    let before = total_arena_items(map.arena_len());
    let expected: HashSet<(u32, u32)> = map.iter().map(|(k, v)| (*k, *v)).collect();
    map.extend_rebuild_whole_map([]);
    let after = total_arena_items(map.arena_len());
    let actual: HashSet<(u32, u32)> = map.iter().map(|(k, v)| (*k, *v)).collect();
    assert_eq!(actual, expected);
    assert!(after < before);
}

#[test]
fn checkpoints_before_rebuild_are_stale_and_after_rebuild_work() {
    let mut map = naive_map(&[(1_u32, 10_u32), (2, 20)]);
    let before = map.checkpoint();
    map.extend_rebuild_whole_map([(3_u32, 30_u32)]);

    let stale = catch_unwind(AssertUnwindSafe(|| map.rollback(before)));
    assert!(stale.is_err());
    assert_eq!(map.get(&3), Some(&30));

    let expected = map_after_insert_loop(&[(1_u32, 10_u32), (2, 20)], &[(3_u32, 30_u32)]);
    let after = map.checkpoint();
    map.insert(4, 40);
    map.rollback(after);
    assert_same_map(&map, &expected);
}

#[test]
fn foreign_checkpoints_are_rejected_without_mutating_target() {
    let source = naive_map(&[(1_u32, 10_u32)]);
    let cp = source.checkpoint();

    let mut target = naive_map(&[(2_u32, 20_u32)]);
    let before_len = target.len();
    let before_adhash = target.adhash();
    let result = catch_unwind(AssertUnwindSafe(|| target.rollback(cp)));
    assert!(result.is_err());
    assert_eq!(target.len(), before_len);
    assert_eq!(target.adhash(), before_adhash);
    assert_eq!(target.get(&2), Some(&20));
}

#[test]
fn cross_backend_checkpoints_are_rejected() {
    let source = naive_map(&[(1_u32, 10_u32)]);
    let cp = source.checkpoint();

    let mut target = ChampMapSync::new();
    target.insert(2_u32, 20_u32);
    let result = catch_unwind(AssertUnwindSafe(|| target.rollback(cp)));
    assert!(result.is_err());
    assert_eq!(target.len(), 1);
    assert_eq!(target.get(&2), Some(&20));
}

#[test]
fn collisions_and_same_prefix_cases_match_insert_loop() {
    let collision_base = full_collision_entries(12);
    let collision_batch = full_collision_entries(20);
    let actual = map_after_rebuild(&collision_base, &collision_batch);
    let expected = map_after_insert_loop(&collision_base, &collision_batch);
    assert_same_map(&actual, &expected);

    let (k1, k2) = find_same_prefix_pair();
    let base = vec![(k1, 10_u32)];
    let batch = vec![(k2, 20_u32)];
    let actual = map_after_rebuild(&base, &batch);
    let expected = map_after_insert_loop(&base, &batch);
    assert_same_map(&actual, &expected);
}

#[test]
fn rebuild_absorbs_collision_bucket_past_the_old_byte_ceiling() {
    let base = vec![(ControlledHashKey::new(999, 0xBEEF), 999_u32)];
    let batch = full_collision_entries(256);
    let actual = map_after_rebuild(&base, &batch);
    let expected = map_after_insert_loop(&base, &batch);
    assert_same_map(&actual, &expected);
    assert_eq!(actual.len(), 257);
    assert_eq!(actual.get(&ControlledHashKey::new(999, 0xBEEF)), Some(&999));
}

#[test]
fn compatibility_facade_rebuild_matches_insert_loop() {
    let base = workload(12, 50, 113);
    let batch = workload(13, 35, 113);
    let expected = map_after_insert_loop(&base, &batch);
    let mut sync = ChampMapSync::new();
    sync.extend(base);
    sync.extend_rebuild_whole_map(batch);

    assert_eq!(sync.len(), expected.len());
    assert_eq!(sync.adhash(), expected.adhash());
    for (key, value) in &expected {
        assert_eq!(sync.get(key), Some(value));
    }
}

#[cfg(test)]
mod with_test_counters {
    use super::*;

    #[test]
    fn actual_rebuild_trace_shape_has_no_cow_events() {
        let mut map = naive_map(&[(1_u32, 10_u32), (2, 20), (3, 30)]);
        let before = *map.tracer();
        map.extend_rebuild_whole_map([(2_u32, 21_u32), (4, 40)]);
        let delta = map.tracer().subtract(&before);

        assert_eq!(delta.rebuild_subtree, 1);
        assert_eq!(delta.copy_node, 0);
        assert_eq!(delta.copy_entry_block, 0);
        assert_eq!(delta.copy_child_block, 0);
        assert_eq!(delta.retain_dead_node, 0);
        assert_eq!(delta.retain_dead_entry, 0);
        assert_eq!(delta.retain_dead_child, 0);
        assert_eq!(delta.update_root, 1);
        assert_eq!(delta.update_adhash, 1);
    }

    /// A live entry already holds the route hash and the `AdHash`
    /// contribution of its key and value, so a rebuild owes user `Hash`
    /// nothing for it: the only keys and values hashed are the incoming
    /// ones. Live keys are distinct from one another, so seeding costs no
    /// comparison either; each incoming key that repeats a live one costs
    /// exactly one.
    #[test]
    fn rebuild_observes_user_code_only_for_incoming_pairs() {
        let base: Vec<(u64, u64)> = (0..96).map(|key| (key, key + 1)).collect();

        let mut empty_input = ChampMap::build_from_iter(base.clone());
        empty_input.tracer_mut().reset();
        empty_input.extend_rebuild_whole_map([]);
        assert_eq!(empty_input.tracer().hash_key, 0);
        assert_eq!(empty_input.tracer().hash_value, 0);
        assert_eq!(empty_input.tracer().compare_key, 0);
        assert_eq!(empty_input.len(), 96);

        let mut five_pairs = ChampMap::build_from_iter(base);
        five_pairs.tracer_mut().reset();
        five_pairs.extend_rebuild_whole_map([
            (3_u64, 300_u64),
            (7, 700),
            (1_000, 1),
            (1_001, 2),
            (1_002, 3),
        ]);
        assert_eq!(five_pairs.tracer().hash_key, 5);
        assert_eq!(five_pairs.tracer().hash_value, 5);
        assert_eq!(five_pairs.tracer().compare_key, 2);
        assert_eq!(five_pairs.len(), 99);
        assert_eq!(five_pairs.get(&3), Some(&300));
        assert_eq!(five_pairs.get(&1_000), Some(&1));
    }

    /// Every key of this map shares one route hash, so preparation gathers
    /// all of them into a single run and a rebuild that compared live keys
    /// with each other would pay one comparison per pair of them. It
    /// compares a live key only against an incoming key that shares its
    /// route hash: none at all for an incoming key of another hash, and one
    /// per key the bucket already holds, up to the one it repeats, for an
    /// incoming key inside the bucket.
    #[test]
    fn a_rebuild_compares_no_two_live_keys_with_each_other() {
        let bucket = full_collision_entries(64);
        let mut map = ChampMap::build_from_iter(bucket);
        assert_eq!(map.len(), 64);

        map.tracer_mut().reset();
        map.extend_rebuild_whole_map([(ControlledHashKey::new(1, 0x0BAD_0BAD), 1_u32)]);
        assert_eq!(map.tracer().compare_key, 0);
        assert_eq!(map.tracer().hash_key, 1);
        assert_eq!(map.len(), 65);

        map.tracer_mut().reset();
        map.extend_rebuild_whole_map([(ControlledHashKey::new(7, 0xC011_1510), 700_u32)]);
        assert_eq!(map.tracer().compare_key, 8);
        assert_eq!(map.len(), 65);
        assert_eq!(map.get(&ControlledHashKey::new(7, 0xC011_1510)), Some(&700));
    }

    #[test]
    fn pristine_empty_noop_records_no_rebuild_trace() {
        let mut map = ChampMap::<u32, u32>::new();
        let before = *map.tracer();
        map.extend_rebuild_whole_map([]);
        let delta = map.tracer().subtract(&before);

        assert_eq!(delta.rebuild_subtree, 0);
        assert_eq!(delta.batch_dedup, 0);
        assert_eq!(delta.update_root, 0);
        assert_eq!(delta.update_adhash, 0);
    }

    #[test]
    fn logical_empty_compaction_records_rebuild_without_root_update() {
        let mut map = naive_map(&[(1_u32, 10_u32)]);
        map.remove(&1);
        let before = *map.tracer();
        map.extend_rebuild_whole_map([]);
        let delta = map.tracer().subtract(&before);

        assert_eq!(delta.rebuild_subtree, 1);
        assert_eq!(delta.batch_dedup, 0);
        assert_eq!(delta.copy_node, 0);
        assert_eq!(delta.copy_entry_block, 0);
        assert_eq!(delta.copy_child_block, 0);
        assert_eq!(delta.update_root, 0);
        assert_eq!(delta.update_adhash, 0);
    }

    #[test]
    fn invalid_rollback_records_no_rollback_trace() {
        let source = naive_map(&[(1_u32, 10_u32)]);
        let cp = source.checkpoint();
        let mut target = naive_map(&[(2_u32, 20_u32)]);
        let before = *target.tracer();
        let result = catch_unwind(AssertUnwindSafe(|| target.rollback(cp)));
        let delta = target.tracer().subtract(&before);

        assert!(result.is_err());
        assert_eq!(delta.rollback_arena, 0);
    }
}
