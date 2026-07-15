//! Deterministic non-functional witnesses: routed work, memory and COW sharing.
//!
//! Wall-clock ratios do not prove asymptotic complexity and are unstable under
//! scheduler and cache interference. These tests therefore assert structural
//! events from the exact production traversal instead:
//! - collision-free lookup visits at most the 13 inner hash levels;
//! - insert/remove trace work is bounded by the fixed route depth;
//! - a true full-hash collision bucket contributes an explicit linear `c` term;
//! - total arena storage is linear on the representative build family;
//! - one COW mutation allocates `O(d)` items;
//! - checkpointing leaves every arena cursor unchanged;
//! - iteration yields every live entry exactly once.
//!
//! Here `d <= 13` for the 64-bit/5-bit route and `c` is the number of keys in
//! the selected full-hash collision bucket. The implementation contract is
//! therefore `O(d + c)`, not an unconditional `O(log n)` claim.

use std::hash::{Hash, Hasher};

use crate::ops::get::LookupWork;
use crate::ops::trace::TraceCounters;
use crate::{ChampMap, ChampMapSync};

fn inner_level_bound() -> u64 {
    u64::from(crate::node::MAX_SHIFT / crate::node::BITS_PER_LEVEL + 1)
}

fn routed_node_bound() -> u64 {
    inner_level_bound()
        .checked_add(1)
        .expect("one collision-node level fits u64")
}

fn assert_collision_free_lookup_bound(work: LookupWork, context: &str) {
    assert!(
        work.visit_node <= inner_level_bound(),
        "{context}: {} node visits exceed the 13-level route bound",
        work.visit_node
    );
    assert!(
        work.read_entry <= 1,
        "{context}: a collision-free route read {} entries",
        work.read_entry
    );
    assert!(
        work.compare_key <= work.read_entry,
        "{context}: key comparisons cannot exceed entry reads: {work:?}"
    );
    assert_eq!(
        work.read_child.checked_add(1),
        Some(work.visit_node),
        "{context}: every non-root node visit must follow exactly one child read: {work:?}"
    );
}

#[cfg(test)]
fn assert_routed_mutation_bound(trace: &TraceCounters, operations: u64, context: &str) {
    let event_bound = operations
        .checked_mul(routed_node_bound())
        .expect("test operation bound fits u64");
    assert_eq!(
        trace.hash_key, operations,
        "{context}: every operation hashes its key exactly once"
    );
    assert!(
        trace.visit_node <= event_bound,
        "{context}: {} node visits exceed {event_bound}",
        trace.visit_node
    );
    assert!(
        trace.read_entry <= event_bound,
        "{context}: {} entry reads exceed {event_bound}",
        trace.read_entry
    );
    assert!(
        trace.read_child <= event_bound,
        "{context}: {} child reads exceed {event_bound}",
        trace.read_child
    );
    assert!(
        trace.compare_key <= event_bound,
        "{context}: {} key comparisons exceed {event_bound}",
        trace.compare_key
    );
}

fn scaled_per_entry(total: usize, n: u64) -> u128 {
    u128::try_from(total).expect("arena item count fits u128") * 1_000 / u128::from(n)
}

macro_rules! nfr_tests {
    ($mod_name:ident, $map_type:ty) => {
        mod $mod_name {
            use super::*;

            // =============================================================
            // Routed operations: O(d + c), d <= 13
            // =============================================================

            /// The exact production lookup stays inside the fixed route depth
            /// when the representative map has no full-hash collision node.
            #[test]
            fn lookup_work_is_hash_depth_bounded() {
                for &n in &[1_000_u64, 100_000] {
                    let map = build_map::<$map_type>(n);
                    assert!(
                        !map.has_full_hash_collision(),
                        "the collision-free premise must be witnessed for n={n}"
                    );

                    for key in 0_u64..1_000 {
                        let (value, work) = map.get_with_lookup_work(&key);
                        assert_eq!(value.copied(), Some(key), "missing key {key} at n={n}");
                        assert_eq!(work.read_entry, 1, "found key must read one entry");
                        assert_eq!(work.compare_key, 1, "found key must compare once");
                        assert_collision_free_lookup_bound(
                            work,
                            &format!("present key {key}, n={n}"),
                        );
                    }

                    let missing = n
                        .checked_add(1_000_000)
                        .expect("test key range fits u64");
                    let (value, work) = map.get_with_lookup_work(&missing);
                    assert!(value.is_none());
                    assert_collision_free_lookup_bound(work, &format!("missing key, n={n}"));
                }
            }

            /// A large collision-free base does not make insert traversal
            /// exceed one fixed hash route per operation.
            #[cfg(test)]
            #[test]
            fn insert_work_is_hash_depth_bounded() {
                const OPERATIONS: u64 = 1_000;
                let mut map = build_map::<$map_type>(100_000);
                assert!(!map.has_full_hash_collision());
                map.tracer_mut().reset();

                for key in 100_000_u64..101_000 {
                    assert!(map.insert(key, key).is_none());
                }

                assert!(!map.has_full_hash_collision());
                assert_routed_mutation_bound(map.tracer(), OPERATIONS, "insert");
                assert_eq!(map.tracer().hash_value, OPERATIONS);
            }

            /// A large collision-free base does not make remove traversal
            /// exceed one fixed hash route per operation.
            #[cfg(test)]
            #[test]
            fn remove_work_is_hash_depth_bounded() {
                const OPERATIONS: u64 = 1_000;
                let mut map = build_map::<$map_type>(101_000);
                assert!(!map.has_full_hash_collision());
                map.tracer_mut().reset();

                for key in 0_u64..OPERATIONS {
                    assert_eq!(map.remove(&key), Some(key));
                }

                assert!(!map.has_full_hash_collision());
                assert_routed_mutation_bound(map.tracer(), OPERATIONS, "remove");
                assert_eq!(map.tracer().hash_value, 0);
            }

            // =============================================================
            // Memory: O(n) total arena size on the build family
            // =============================================================

            /// Total arena allocations grow linearly with entry count.
            #[test]
            fn memory_linear() {
                let sizes = [1_000_u64, 10_000, 50_000];
                let mut ratios = Vec::new();

                for &n in &sizes {
                    let map = build_map::<$map_type>(n);
                    let (nodes, entries, children) = map.arena_len();
                    let total = nodes + entries + children;
                    ratios.push(scaled_per_entry(total, n));
                }

                let min = ratios.iter().copied().min().expect("sizes is nonempty");
                let max = ratios.iter().copied().max().expect("sizes is nonempty");
                assert!(
                    max < min.saturating_mul(2),
                    "memory ratio not constant: scaled ratios={ratios:?} (min={min}, max={max})"
                );
            }

            // =============================================================
            // COW: O(d) allocations per single collision-free mutation
            // =============================================================

            /// Single insert allocates route-bounded storage, not `O(n)`.
            #[test]
            fn cow_single_insert() {
                let mut map = build_map::<$map_type>(100_000);
                assert!(!map.has_full_hash_collision());
                let before = map.arena_len();
                map.insert(999_999, 999_999);
                let after = map.arena_len();

                let delta_nodes = after.0 - before.0;
                let delta_entries = after.1 - before.1;
                let delta_children = after.2 - before.2;
                let total_delta = delta_nodes + delta_entries + delta_children;

                assert!(
                    total_delta < 200,
                    "single insert allocated {total_delta} items \
                     (nodes=+{delta_nodes}, entries=+{delta_entries}, children=+{delta_children})"
                );
            }

            /// Single remove allocates route-bounded storage, not `O(n)`.
            #[test]
            fn cow_single_remove() {
                let mut map = build_map::<$map_type>(100_000);
                assert!(!map.has_full_hash_collision());
                let before = map.arena_len();
                map.remove(&50_000);
                let after = map.arena_len();

                let delta_nodes = after.0 - before.0;
                let delta_entries = after.1 - before.1;
                let delta_children = after.2 - before.2;
                let total_delta = delta_nodes + delta_entries + delta_children;

                assert!(
                    total_delta < 200,
                    "single remove allocated {total_delta} items \
                     (nodes=+{delta_nodes}, entries=+{delta_entries}, children=+{delta_children})"
                );
            }

            // =============================================================
            // Checkpoint: fixed state projection, zero arena allocation
            // =============================================================

            /// Both checkpoint entry points preserve all arena cursors. The
            /// traced entry point records exactly its one instrumentation event.
            #[test]
            fn checkpoint_has_constant_structural_work() {
                for &n in &[0_u64, 1_000, 100_000] {
                    let mut map = build_map::<$map_type>(n);
                    let before = map.arena_len();

                    let plain = map.checkpoint();
                    assert_eq!(map.arena_len(), before, "plain checkpoint allocated at n={n}");
                    assert!(map.has_live_checkpoints());
                    drop(plain);
                    assert!(!map.has_live_checkpoints());

                    map.tracer_mut().reset();
                    let traced = map.checkpoint_traced();
                    assert_eq!(map.arena_len(), before, "traced checkpoint allocated at n={n}");
                    assert!(map.has_live_checkpoints());

                    let mut expected = TraceCounters::new();
                    expected.checkpoint_create();
                    assert_eq!(
                        *map.tracer(),
                        expected,
                        "checkpoint emitted non-constant executor work at n={n}"
                    );
                    drop(traced);
                    assert!(!map.has_live_checkpoints());
                }
            }

            // =============================================================
            // Iteration: exact O(n) output witness
            // =============================================================

            /// The eager DFS iterator yields each live entry exactly once and
            /// its exact-size witness decreases by one per yielded entry.
            #[test]
            fn iteration_covers_every_entry_once() {
                for &n in &[0_u64, 1, 10, 1_000, 10_000] {
                    let map = build_map::<$map_type>(n);
                    let expected_len = usize::try_from(n).expect("test size fits usize");
                    let mut seen = vec![false; expected_len];
                    let mut iter = map.iter();
                    assert_eq!(iter.len(), expected_len);
                    assert_eq!(iter.size_hint(), (expected_len, Some(expected_len)));

                    let mut yielded = 0_usize;
                    while let Some((key, value)) = iter.next() {
                        let index = usize::try_from(*key).expect("test key fits usize");
                        assert!(index < expected_len, "iterator yielded foreign key {key}");
                        assert_eq!(*value, *key);
                        assert!(!seen[index], "iterator yielded duplicate key {key}");
                        seen[index] = true;
                        yielded += 1;
                        assert_eq!(iter.len(), expected_len - yielded);
                    }

                    assert_eq!(yielded, expected_len);
                    assert!(seen.into_iter().all(|entry_seen| entry_seen));
                    assert_eq!(iter.size_hint(), (0, Some(0)));
                }
            }

            fn build_map<M>(n: u64) -> M
            where
                M: Default + MapInsert,
            {
                let mut map = M::default();
                for key in 0..n {
                    map.map_insert(key, key);
                }
                map
            }
        }
    };
}

/// Trait used only to construct both facade types in the shared witnesses.
trait MapInsert {
    fn map_insert(&mut self, key: u64, value: u64);
}

impl MapInsert for ChampMap<u64, u64> {
    fn map_insert(&mut self, key: u64, value: u64) {
        self.insert(key, value);
    }
}

impl MapInsert for ChampMapSync<u64, u64> {
    fn map_insert(&mut self, key: u64, value: u64) {
        self.insert(key, value);
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct FullCollisionKey(u32);

impl Hash for FullCollisionKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        0xC011_1DE5_u64.hash(state);
    }
}

macro_rules! collision_lookup_case {
    ($map_type:ty) => {{
        const BUCKET_LEN: u32 = 256;
        let mut map = <$map_type>::new();
        for key in 0..BUCKET_LEN {
            assert!(map.insert(FullCollisionKey(key), key).is_none());
        }
        assert!(map.has_full_hash_collision());

        let (first, first_work) = map.get_with_lookup_work(&FullCollisionKey(0));
        assert_eq!(first.copied(), Some(0));
        assert_eq!(first_work.read_entry, 1);
        assert_eq!(first_work.compare_key, 1);

        let last_key = BUCKET_LEN - 1;
        let (last, last_work) = map.get_with_lookup_work(&FullCollisionKey(last_key));
        assert_eq!(last.copied(), Some(last_key));
        assert_eq!(last_work.read_entry, u64::from(BUCKET_LEN));
        assert_eq!(last_work.compare_key, u64::from(BUCKET_LEN));
        assert_eq!(last_work.visit_node, routed_node_bound());

        let (missing, missing_work) = map.get_with_lookup_work(&FullCollisionKey(BUCKET_LEN));
        assert!(missing.is_none());
        assert_eq!(missing_work.read_entry, u64::from(BUCKET_LEN));
        assert_eq!(missing_work.compare_key, u64::from(BUCKET_LEN));
        assert_eq!(missing_work.visit_node, routed_node_bound());
    }};
}

/// Pins the `+ c` term so future documentation or tests cannot silently turn
/// the collision-free route bound into a false worst-case `O(log n)` claim.
#[test]
fn full_hash_collision_lookup_has_explicit_linear_bucket_term() {
    collision_lookup_case!(ChampMap<FullCollisionKey, u32>);
    collision_lookup_case!(ChampMapSync<FullCollisionKey, u32>);
}

nfr_tests!(primary, ChampMap<u64, u64>);
nfr_tests!(compatibility, ChampMapSync<u64, u64>);
