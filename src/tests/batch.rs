use std::collections::HashSet;
use std::fmt::Debug;
use std::hash::{Hash, Hasher};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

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

#[derive(Debug)]
struct CloneProbeValue {
    id: u32,
    panic_on_clone: Arc<AtomicBool>,
    clone_calls: Arc<AtomicUsize>,
}

impl CloneProbeValue {
    fn disarmed(id: u32) -> Self {
        Self {
            id,
            panic_on_clone: Arc::new(AtomicBool::new(false)),
            clone_calls: Arc::new(AtomicUsize::new(0)),
        }
    }

    fn arm(&self) {
        self.clone_calls.store(0, Ordering::Relaxed);
        self.panic_on_clone.store(true, Ordering::Relaxed);
    }
}

impl Clone for CloneProbeValue {
    fn clone(&self) -> Self {
        self.clone_calls.fetch_add(1, Ordering::Relaxed);
        assert!(
            !self.panic_on_clone.load(Ordering::Relaxed),
            "an entry whose value need not be copied must not be cloned"
        );
        Self {
            id: self.id,
            panic_on_clone: Arc::clone(&self.panic_on_clone),
            clone_calls: Arc::clone(&self.clone_calls),
        }
    }
}

impl Hash for CloneProbeValue {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.id.hash(state);
    }
}

#[cfg(test)]
type ControlledEntry = (ControlledHashKey, u32);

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

fn map_after_batch<K, V>(base: &[(K, V)], batch: &[(K, V)]) -> ChampMap<K, V>
where
    K: Hash + Eq + Clone,
    V: Hash + Clone,
{
    let mut map = naive_map(base);
    map.batch_extend(batch.iter().cloned());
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

fn key_with_other_root_fragment(reference: &ControlledHashKey) -> ControlledHashKey {
    let reference_fragment = adhash::route_hash(reference) & 0x1F;
    for forced in 100_000_u64..200_000 {
        let key = ControlledHashKey::new(u32_from_u64(forced), forced);
        if adhash::route_hash(&key) & 0x1F != reference_fragment {
            return key;
        }
    }
    panic!("failed to find a key in another root fragment");
}

fn keys_for_root_fragment(count: usize) -> Vec<ControlledHashKey> {
    let first = ControlledHashKey::new(0, 0);
    let target = adhash::route_hash(&first) & 0x1F;
    let mut out = vec![first];
    for forced in 1_u64..200_000 {
        let key = ControlledHashKey::new(u32_from_u64(forced), forced);
        if adhash::route_hash(&key) & 0x1F == target {
            out.push(key);
            if out.len() == count {
                return out;
            }
        }
    }
    panic!("failed to find same-root-fragment keys");
}

#[cfg(test)]
fn two_child_groups() -> (Vec<ControlledEntry>, Vec<ControlledEntry>) {
    let mut groups: [Vec<ControlledHashKey>; 32] = std::array::from_fn(|_| Vec::new());
    for forced in 0_u64..200_000 {
        let key = ControlledHashKey::new(u32_from_u64(forced), forced);
        let frag = usize::try_from(adhash::route_hash(&key) & 0x1F)
            .expect("a five-bit root fragment fits usize");
        if groups[frag].len() < 3 {
            groups[frag].push(key);
        }
        let ready: Vec<_> = groups
            .iter()
            .filter(|group| group.len() >= 3)
            .take(2)
            .collect();
        if ready.len() == 2 {
            let base = vec![
                (ready[0][0].clone(), 1),
                (ready[0][1].clone(), 2),
                (ready[1][0].clone(), 3),
                (ready[1][1].clone(), 4),
            ];
            let batch = vec![(ready[0][2].clone(), 5)];
            return (base, batch);
        }
    }
    panic!("failed to find two child groups");
}

#[test]
fn empty_iter_matrix_is_noop() {
    let mut empty = ChampMap::<u32, u32>::new();
    empty.batch_extend([]);
    assert!(empty.is_empty());
    assert_eq!(empty.adhash(), 0);

    let base = [(1_u32, 10_u32), (2, 20)];
    let mut non_empty = naive_map(&base);
    let expected = naive_map(&base);
    non_empty.batch_extend([]);
    assert_same_map(&non_empty, &expected);
}

#[test]
fn empty_root_batch_matches_direct_bulk_build_for_single_and_sync() {
    let entries = [(1_u32, 10_u32), (2, 20), (1, 11), (3, 30)];
    let mut map = ChampMap::new();
    map.batch_extend(entries);
    let expected = ChampMap::build_from_iter(entries);
    assert_same_map(&map, &expected);

    let mut sync = ChampMapSync::new();
    sync.batch_extend(entries);
    assert_eq!(sync.len(), expected.len());
    assert_eq!(sync.adhash(), expected.adhash());
    assert_eq!(sync.get(&1), Some(&11));
}

#[test]
fn random_differential_against_insert_loop() {
    for seed in 0_u64..1_000 {
        let base = workload(seed, (usize_from_u64(seed) % 40) + 1, 127);
        let batch = workload(
            seed.wrapping_add(50_000),
            (usize_from_u64(seed) % 31) + 1,
            127,
        );
        let actual = map_after_batch(&base, &batch);
        let expected = map_after_insert_loop(&base, &batch);
        assert_same_map(&actual, &expected);
    }
}

#[test]
fn duplicate_equivalent_key_replaces_existing_representation() {
    let base = [(EquivalentKey::new(7, 1), 10_u32)];
    let batch = [
        (EquivalentKey::new(8, 1), 80_u32),
        (EquivalentKey::new(7, 2), 11_u32),
        (EquivalentKey::new(7, 3), 12_u32),
    ];
    let actual = map_after_batch(&base, &batch);
    let expected = map_after_insert_loop(&base, &batch);
    assert_same_map(&actual, &expected);

    let actual_key = actual.iter().find(|(key, _)| key.id == 7).unwrap().0;
    assert_eq!(actual_key.generation, 3);
}

#[test]
fn child_only_batch_does_not_clone_unaffected_parent_entries() {
    let (child_a, child_b) = find_same_prefix_pair();
    let parent_inline = key_with_other_root_fragment(&child_a);
    let protected = CloneProbeValue::disarmed(10);
    let clone_calls = Arc::clone(&protected.clone_calls);
    let mut map = ChampMap::build_from_iter([
        (parent_inline.clone(), protected),
        (child_a.clone(), CloneProbeValue::disarmed(20)),
        (child_b, CloneProbeValue::disarmed(30)),
    ]);

    map.get(&parent_inline)
        .expect("protected entry exists")
        .arm();
    map.batch_extend([(child_a, CloneProbeValue::disarmed(21))]);

    assert_eq!(clone_calls.load(Ordering::Relaxed), 0);
    assert_eq!(map.get(&parent_inline).map(|value| value.id), Some(10));
}

#[test]
fn collision_batch_does_not_clone_the_entry_it_overwrites() {
    let forced = 0xA11C_E000;
    let replaced_key = ControlledHashKey::new(1, forced);
    let survivor_key = ControlledHashKey::new(2, forced);
    let replaced = CloneProbeValue::disarmed(10);
    let clone_calls = Arc::clone(&replaced.clone_calls);
    let mut map = ChampMap::build_from_iter([
        (replaced_key.clone(), replaced),
        (survivor_key, CloneProbeValue::disarmed(20)),
    ]);

    map.get(&replaced_key).expect("replaced entry exists").arm();
    map.batch_extend([(replaced_key.clone(), CloneProbeValue::disarmed(11))]);

    assert_eq!(clone_calls.load(Ordering::Relaxed), 0);
    assert_eq!(map.get(&replaced_key).map(|value| value.id), Some(11));
}

#[test]
fn full_hash_match_without_key_equality_splits_an_inline_entry() {
    let forced = 0xA11C_E000;
    let old_key = ControlledHashKey::new(1, forced);
    let new_key = ControlledHashKey::new(2, forced);
    let mut map = ChampMap::build_from_iter([(old_key.clone(), 10_u32)]);

    map.batch_extend([(new_key.clone(), 20_u32)]);

    assert_eq!(map.len(), 2, "a shared hash is not an overwrite witness");
    assert_eq!(map.get(&old_key), Some(&10));
    assert_eq!(map.get(&new_key), Some(&20));
}

#[test]
fn forced_full_hash_collisions_match_insert_loop_and_remove() {
    let base = vec![
        (ControlledHashKey::new(1, 0xA11C_E000), 10_u32),
        (ControlledHashKey::new(2, 0xA11C_E000), 20),
        (ControlledHashKey::new(9, 0xBEEF), 90),
    ];
    let batch = vec![
        (ControlledHashKey::new(3, 0xA11C_E000), 30),
        (ControlledHashKey::new(1, 0xA11C_E000), 11),
    ];
    let mut actual = map_after_batch(&base, &batch);
    let mut expected = map_after_insert_loop(&base, &batch);
    assert_same_map(&actual, &expected);

    let key = ControlledHashKey::new(2, 0xA11C_E000);
    assert_eq!(actual.remove(&key), expected.remove(&key));
    assert_same_map(&actual, &expected);
}

#[test]
fn same_prefix_non_full_split_and_deeper_merge() {
    let (k1, k2) = find_same_prefix_pair();
    let h1 = adhash::route_hash(&k1);
    let h2 = adhash::route_hash(&k2);
    assert_eq!(h1 & 0x1F, h2 & 0x1F);
    assert_ne!((h1 >> 5) & 0x1F, (h2 >> 5) & 0x1F);

    let keys = keys_for_root_fragment(5);
    let base = vec![(k1, 10_u32), (keys[0].clone(), 50)];
    let batch = vec![(k2, 20_u32), (keys[1].clone(), 51), (keys[2].clone(), 52)];
    let actual = map_after_batch(&base, &batch);
    let expected = map_after_insert_loop(&base, &batch);
    assert_same_map(&actual, &expected);
}

#[test]
fn checkpoint_rollback_after_batch_restores_states() {
    let base = workload(42, 64, 97);
    let batch = workload(99, 40, 97);
    let expected_base = naive_map(&base);
    let mut map = naive_map(&base);
    let cp = map.checkpoint();

    map.batch_extend(batch.clone());
    assert_ne!(map.adhash(), expected_base.adhash());
    map.rollback(cp);
    assert_same_map(&map, &expected_base);

    map.batch_extend(batch.clone());
    let expected_after = map_after_insert_loop(&base, &batch);
    let cp_after = map.checkpoint();
    map.insert(10_000, 1);
    map.remove(&10_000);
    map.rollback(cp_after);
    assert_same_map(&map, &expected_after);
}

#[test]
fn compatibility_facade_matches_insert_loop() {
    let base = workload(7, 50, 101);
    let batch = workload(8, 35, 101);
    let expected = map_after_insert_loop(&base, &batch);
    let mut sync = ChampMapSync::new();
    sync.extend(base);
    sync.batch_extend(batch);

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
    fn empty_batch_is_an_exact_trace_noop_on_both_backends() {
        let mut map = ChampMap::build_from_iter([(1_u32, 10_u32), (2, 20)]);
        let before = *map.tracer();
        map.batch_extend([]);
        assert_eq!(*map.tracer(), before);

        let mut sync = ChampMapSync::build_from_iter([(1_u32, 10_u32), (2, 20)]);
        let before = *sync.tracer();
        sync.batch_extend([]);
        assert_eq!(*sync.tracer(), before);
    }

    #[test]
    fn empty_root_batch_uses_bulk_trace_shape() {
        let mut map = ChampMap::new();
        map.batch_extend([(1_u32, 10_u32), (2, 20), (1, 11)]);
        let trace = map.tracer();
        assert_eq!(trace.batch_dedup, 1);
        assert_eq!(trace.copy_node, 0);
        assert_eq!(trace.copy_entry_block, 0);
        assert_eq!(trace.copy_child_block, 0);
        assert_eq!(trace.update_root, 1);
        assert_eq!(trace.update_adhash, 1);
    }

    #[test]
    fn non_empty_batch_trace_has_cow_bounds() {
        let base = [(1_u32, 10_u32), (2, 20), (3, 30)];
        let batch = [(2_u32, 21_u32), (4, 40), (5, 50)];
        let mut map = naive_map(&base);
        let before = *map.tracer();
        map.batch_extend(batch);
        let delta = map.tracer().subtract(&before);

        assert_eq!(delta.batch_dedup, 1);
        assert!(delta.group_by_path > 0);
        assert!(delta.copy_node <= delta.visit_node);
        assert_eq!(delta.update_root, 1);
        assert_eq!(delta.update_adhash, 1);
        assert_eq!(delta.retain_dead_node, 0);
        assert_eq!(delta.retain_dead_entry, 0);
        assert_eq!(delta.retain_dead_child, 0);
    }

    #[test]
    fn shared_prefix_batch_visits_less_than_insert_loop() {
        let keys = keys_for_root_fragment(6);
        let base = vec![(keys[0].clone(), 1_u32), (keys[1].clone(), 2)];
        let batch = vec![
            (keys[2].clone(), 3_u32),
            (keys[3].clone(), 4),
            (keys[4].clone(), 5),
        ];

        let mut batched = naive_map(&base);
        let batched_before = *batched.tracer();
        batched.batch_extend(batch.clone());
        let batched_delta = batched.tracer().subtract(&batched_before);

        let mut insert_loop = naive_map(&base);
        let insert_before = *insert_loop.tracer();
        for (key, value) in batch {
            insert_loop.insert(key, value);
        }
        let insert_delta = insert_loop.tracer().subtract(&insert_before);

        assert!(
            batched_delta.visit_node < insert_delta.visit_node,
            "one batch pass visits the shared prefix once, the insert loop once per key"
        );
        assert!(batched_delta.alloc_entry_block < insert_delta.alloc_entry_block);
    }

    #[test]
    fn untouched_child_sibling_records_reuse() {
        let (base, batch) = two_child_groups();
        let mut map = naive_map(&base);
        let before = *map.tracer();
        map.batch_extend(batch);
        let delta = map.tracer().subtract(&before);
        assert!(delta.reuse_unaffected_child > 0);
    }
}
