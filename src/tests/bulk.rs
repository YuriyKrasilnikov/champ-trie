use std::collections::HashSet;
use std::fmt::Debug;
use std::hash::{Hash, Hasher};

use crate::adhash;
use crate::{ChampMap, ChampMapSync};

#[derive(Debug, Clone, PartialEq, Eq)]
struct ControlledHashKey {
    id: u32,
    forced: u64,
}

#[derive(Debug, Clone)]
struct EquivalentKey {
    id: u32,
    generation: u32,
}

impl ControlledHashKey {
    const fn new(id: u32, forced: u64) -> Self {
        Self { id, forced }
    }
}

impl EquivalentKey {
    const fn new(id: u32, generation: u32) -> Self {
        Self { id, generation }
    }
}

fn u32_from_u64(value: u64) -> u32 {
    u32::try_from(value).expect("test value fits u32")
}

fn usize_from_u64(value: u64) -> usize {
    usize::try_from(value).expect("test value fits usize")
}

#[cfg(test)]
fn u32_from_usize(value: usize) -> u32 {
    u32::try_from(value).expect("test value fits u32")
}

impl Hash for ControlledHashKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.forced.hash(state);
    }
}

impl PartialEq for EquivalentKey {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}

impl Eq for EquivalentKey {}

impl Hash for EquivalentKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.id.hash(state);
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

fn workload(seed: u64, len: usize) -> Vec<(u32, u32)> {
    let mut state = seed;
    let mut out = Vec::with_capacity(len);
    for _ in 0..len {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1);
        let key = u32_from_u64(state >> 32) % 97;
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

#[cfg(test)]
fn distinct_root_fragment_entries(count: usize) -> Vec<(ControlledHashKey, u32)> {
    let mut seen = [false; 32];
    let mut out = Vec::with_capacity(count);
    for forced in 0_u64..100_000 {
        let key = ControlledHashKey::new(u32_from_u64(forced), forced);
        let frag0 = usize::try_from(adhash::route_hash(&key) & 0x1F)
            .expect("a five-bit root fragment fits usize");
        if !seen[frag0] {
            seen[frag0] = true;
            out.push((key, u32_from_usize(out.len())));
            if out.len() == count {
                return out;
            }
        }
    }
    panic!("failed to find distinct root fragment test keys");
}

#[cfg(test)]
fn full_collision_node_bound() -> u64 {
    u64::from(crate::node::MAX_SHIFT / crate::node::BITS_PER_LEVEL + 1) + 1
}

#[test]
fn build_empty_matches_new_for_single_and_sync() {
    let map = ChampMap::<u32, u32>::build_from_iter([]);
    assert!(map.is_empty());
    assert_eq!(map.len(), 0);
    assert_eq!(map.adhash(), 0);
    assert_eq!(map.get(&1), None);

    let sync = ChampMapSync::<u32, u32>::build_from_iter([]);
    assert!(sync.is_empty());
    assert_eq!(sync.len(), 0);
    assert_eq!(sync.adhash(), 0);
    assert_eq!(sync.get(&1), None);
}

#[test]
fn build_single_matches_insert_loop_for_single_and_sync() {
    let map = ChampMap::build_from_iter([(1_u32, 10_u32)]);
    let expected = naive_map(&[(1_u32, 10_u32)]);
    assert_same_map(&map, &expected);

    let sync = ChampMapSync::build_from_iter([(1_u32, 10_u32)]);
    assert_eq!(sync.len(), 1);
    assert_eq!(sync.adhash(), expected.adhash());
    assert_eq!(sync.get(&1), Some(&10));
}

#[test]
fn duplicate_keys_keep_last_value() {
    let entries = [(1_u32, 10_u32), (2, 20), (1, 11), (3, 30), (2, 22)];
    let map = ChampMap::build_from_iter(entries);
    let expected = naive_map(&entries);
    assert_same_map(&map, &expected);
    assert_eq!(map.get(&1), Some(&11));
    assert_eq!(map.get(&2), Some(&22));
}

#[test]
fn duplicate_equivalent_key_keeps_last_key_representation() {
    let entries = [
        (EquivalentKey::new(7, 1), 10_u32),
        (EquivalentKey::new(8, 1), 80_u32),
        (EquivalentKey::new(7, 2), 11_u32),
    ];
    let map = ChampMap::build_from_iter(entries.clone());
    let expected = naive_map(&entries);
    assert_same_map(&map, &expected);

    let bulk_key = map.iter().find(|(key, _)| key.id == 7).unwrap().0;
    let expected_key = expected.iter().find(|(key, _)| key.id == 7).unwrap().0;
    assert_eq!(bulk_key.generation, 2);
    assert_eq!(bulk_key.generation, expected_key.generation);
}

#[test]
fn random_differential_against_insert_loop() {
    for seed in 0_u64..1_000 {
        let entries = workload(seed, (usize_from_u64(seed) % 65) + 1);
        let map = ChampMap::build_from_iter(entries.clone());
        let expected = naive_map(&entries);
        assert_same_map(&map, &expected);
    }
}

#[test]
fn remove_after_build_matches_insert_loop() {
    for seed in 0_u64..100 {
        let entries = workload(seed.wrapping_add(10_000), 80);
        let mut map = ChampMap::build_from_iter(entries.clone());
        let mut expected = naive_map(&entries);
        let keys: Vec<u32> = expected.iter().map(|(key, _)| *key).collect();
        for key in keys.iter().step_by(2) {
            assert_eq!(map.remove(key), expected.remove(key));
        }
        assert_same_map(&map, &expected);
    }
}

#[test]
fn checkpoint_rollback_after_build_restores_state() {
    let entries = workload(42, 64);
    let expected = naive_map(&entries);
    let mut map = ChampMap::build_from_iter(entries);
    let cp = map.checkpoint();

    map.insert(10_000, 1);
    map.insert(10_001, 2);
    assert_ne!(map.len(), expected.len());

    map.rollback(cp);
    assert_same_map(&map, &expected);
}

#[test]
fn forced_full_hash_collisions_match_insert_loop() {
    let entries = vec![
        (ControlledHashKey::new(1, 0xA11C_E000), 10_u32),
        (ControlledHashKey::new(2, 0xA11C_E000), 20),
        (ControlledHashKey::new(3, 0xA11C_E000), 30),
        (ControlledHashKey::new(1, 0xA11C_E000), 11),
        (ControlledHashKey::new(4, 0xBEEF), 40),
    ];
    let mut map = ChampMap::build_from_iter(entries.clone());
    let mut expected = naive_map(&entries);
    assert_same_map(&map, &expected);
    assert_eq!(map.get(&ControlledHashKey::new(1, 0xA11C_E000)), Some(&11));

    assert_eq!(
        map.remove(&ControlledHashKey::new(2, 0xA11C_E000)),
        expected.remove(&ControlledHashKey::new(2, 0xA11C_E000))
    );
    assert_same_map(&map, &expected);
}

#[test]
fn same_prefix_non_full_collision_recurses_before_inline() {
    let (k1, k2) = find_same_prefix_pair();
    let h1 = adhash::route_hash(&k1);
    let h2 = adhash::route_hash(&k2);
    assert_eq!(h1 & 0x1F, h2 & 0x1F);
    assert_ne!((h1 >> 5) & 0x1F, (h2 >> 5) & 0x1F);

    let entries = vec![(k1, 10_u32), (k2, 20_u32)];
    let map = ChampMap::build_from_iter(entries.clone());
    let expected = naive_map(&entries);
    assert_same_map(&map, &expected);
}

#[cfg(test)]
mod with_test_counters {
    use super::*;

    #[test]
    fn bulk_trace_has_no_cow_copy_events() {
        let entries = [(1_u32, 10_u32), (2, 20), (1, 11), (3, 30)];
        let map = ChampMap::build_from_iter(entries);
        let trace = map.tracer();
        assert_eq!(trace.batch_dedup, 1);
        assert_eq!(trace.copy_node, 0);
        assert_eq!(trace.copy_entry_block, 0);
        assert_eq!(trace.copy_child_block, 0);
        assert_eq!(trace.retain_dead_node, 0);
        assert_eq!(trace.retain_dead_entry, 0);
        assert_eq!(trace.retain_dead_child, 0);
        assert_eq!(trace.update_root, 1);
        assert_eq!(trace.update_adhash, 1);
        assert!(trace.alloc_node <= u64::try_from(map.len()).expect("a map length fits u64"));
    }

    #[test]
    fn bulk_trace_allocates_single_node_for_distinct_root_fragments() {
        let entries = distinct_root_fragment_entries(8);
        let map = ChampMap::build_from_iter(entries);
        let trace = map.tracer();
        assert_eq!(trace.alloc_node, 1);
        assert_eq!(trace.create_inner_node, 1);
        assert_eq!(trace.create_collision_node, 0);
    }

    #[test]
    fn same_prefix_bulk_allocates_nested_inner_nodes() {
        let (k1, k2) = find_same_prefix_pair();
        let map = ChampMap::build_from_iter([(k1, 10_u32), (k2, 20_u32)]);
        let trace = map.tracer();
        assert_eq!(trace.alloc_node, 2);
        assert_eq!(trace.create_inner_node, 2);
        assert_eq!(trace.create_collision_node, 0);
    }

    #[test]
    fn full_hash_collision_allocation_is_depth_bounded() {
        let entries = [
            (ControlledHashKey::new(1, 0xA11C_E000), 10_u32),
            (ControlledHashKey::new(2, 0xA11C_E000), 20_u32),
        ];
        let map = ChampMap::build_from_iter(entries);
        let trace = map.tracer();
        assert_eq!(trace.alloc_node, full_collision_node_bound());
        assert_eq!(trace.create_inner_node, full_collision_node_bound() - 1);
        assert_eq!(trace.create_collision_node, 1);
    }
}
