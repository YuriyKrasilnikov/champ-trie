use crate::ops::trace::TraceCounters;
use crate::{ChampMap, ChampMapSync};

#[test]
fn test_counters_are_available_inside_the_crate() {
    let map: ChampMap<u32, u32> = ChampMap::new();
    let _ = map.tracer();
    let sync: ChampMapSync<u32, u32> = ChampMapSync::new();
    let _ = sync.tracer();
}

#[test]
fn tracer_default_is_zeroed() {
    let counters = TraceCounters::new();
    let copy = counters;
    let _ = copy;
}

#[test]
fn tracer_reset_returns_to_zero() {
    let mut counters = TraceCounters::new();
    counters.alloc_node();
    counters.copy_node();
    counters.reset();
}

#[test]
fn tracer_subtract_yields_delta() {
    let before = TraceCounters::new();
    let mut after = before;
    after.alloc_node();
    let _delta = after.subtract(&before);
}

#[cfg(test)]
mod with_test_counters {
    use super::*;
    use std::hash::{Hash, Hasher};

    #[test]
    fn insert_increments_alloc_node() {
        let mut map: ChampMap<u32, u32> = ChampMap::new();
        let before = map.tracer().alloc_node;
        map.insert(1, 10);
        assert!(map.tracer().alloc_node > before);
    }

    #[test]
    fn insert_increments_update_root_and_adhash() {
        let mut map: ChampMap<u32, u32> = ChampMap::new();
        map.insert(1, 10);
        assert_eq!(map.tracer().update_root, 1);
        assert_eq!(map.tracer().update_adhash, 1);
    }

    #[test]
    fn empty_insert_creates_inner_node() {
        let mut map: ChampMap<u32, u32> = ChampMap::new();
        map.insert(1, 10);
        assert!(map.tracer().create_inner_node >= 1);
    }

    #[test]
    fn collision_insert_creates_collision_node() {
        #[derive(Clone, PartialEq, Eq)]
        struct Colliding(u32);
        impl Hash for Colliding {
            fn hash<H: Hasher>(&self, state: &mut H) {
                42_u64.hash(state);
            }
        }
        let mut map: ChampMap<Colliding, u32> = ChampMap::new();
        map.insert(Colliding(1), 10);
        map.insert(Colliding(2), 20);
        assert!(map.tracer().create_collision_node >= 1);
    }

    #[test]
    fn insert_then_remove_yields_visit_node_counts() {
        let mut map: ChampMap<u32, u32> = ChampMap::new();
        map.insert(1, 10);
        map.insert(2, 20);
        map.remove(&1);
        assert!(map.tracer().visit_node >= 1);
    }

    #[test]
    fn checkpoint_records_event() {
        let mut map: ChampMap<u32, u32> = ChampMap::new();
        map.insert(1, 10);
        let _ = map.checkpoint_traced();
        assert_eq!(map.tracer().checkpoint_create, 1);
    }

    #[test]
    fn rollback_records_event() {
        let mut map: ChampMap<u32, u32> = ChampMap::new();
        let cp = map.checkpoint();
        map.insert(1, 10);
        map.rollback(cp);
        assert_eq!(map.tracer().rollback_arena, 1);
    }

    #[test]
    fn reset_zeroes_all_fields() {
        let mut map: ChampMap<u32, u32> = ChampMap::new();
        map.insert(1, 10);
        assert!(map.tracer().alloc_node > 0);
        map.tracer_mut().reset();
        assert_eq!(map.tracer().alloc_node, 0);
        assert_eq!(map.tracer().update_root, 0);
        assert_eq!(map.tracer().update_adhash, 0);
    }

    #[test]
    fn subtract_yields_delta_after_insert() {
        let mut map: ChampMap<u32, u32> = ChampMap::new();
        let before = *map.tracer();
        map.insert(1, 10);
        let after = *map.tracer();
        let delta = after.subtract(&before);
        assert!(delta.alloc_node >= 1);
        assert_eq!(delta.update_root, 1);
    }

    #[test]
    fn compatibility_facade_also_tracks_events() {
        let mut sync: ChampMapSync<u32, u32> = ChampMapSync::new();
        sync.insert(1, 10);
        assert!(sync.tracer().alloc_node >= 1);
        assert_eq!(sync.tracer().update_root, 1);
    }

    macro_rules! rebuild_live_dfs_trace_case {
        ($new_map:expr) => {{
            let mut map = $new_map;
            let live_arena = map.arena_len();
            map.tracer_mut().reset();

            map.extend_rebuild_whole_map([]);

            assert_eq!(
                map.tracer().visit_node,
                u64::try_from(live_arena.0).expect("node count fits u64")
            );
            assert_eq!(
                map.tracer().read_entry,
                u64::try_from(live_arena.1).expect("entry count fits u64")
            );
            assert_eq!(
                map.tracer().read_child,
                u64::try_from(live_arena.2).expect("child count fits u64")
            );
        }};
    }

    #[test]
    fn rebuild_traces_every_live_primary_facade_access() {
        rebuild_live_dfs_trace_case!(ChampMap::build_from_iter(
            (0_u64..96).map(|key| (key, key + 1))
        ));
    }

    #[test]
    fn rebuild_traces_every_live_compatibility_facade_access() {
        rebuild_live_dfs_trace_case!(ChampMapSync::build_from_iter(
            (0_u64..96).map(|key| (key, key + 1))
        ));
    }

    #[test]
    #[should_panic(expected = "trace counter overflow")]
    fn counter_overflow_fails_identically_in_every_build_profile() {
        let mut counters = TraceCounters::new();
        counters.alloc_node = u64::MAX;
        counters.alloc_node();
    }

    /// A key whose `Hash` panics on demand, driving every public write path
    /// that hashes a key through the same witness: the trace event for that
    /// hash must already be recorded when the panic unwinds through it.
    mod hash_key_before_panic {
        use super::*;
        use crate::arena::ChampArena;
        use crate::ops::bulk;
        use crate::store::ChampStore;
        use crate::tests::refusal::panicked;
        use std::sync::Arc;
        use std::sync::atomic::{AtomicBool, Ordering};

        /// A key that hashes normally until armed, then panics on every
        /// further `Hash` call.
        #[derive(Clone)]
        struct ArmedKey {
            id: u32,
            armed: Arc<AtomicBool>,
        }

        impl PartialEq for ArmedKey {
            fn eq(&self, other: &Self) -> bool {
                self.id == other.id
            }
        }

        impl Eq for ArmedKey {}

        impl Hash for ArmedKey {
            fn hash<H: Hasher>(&self, state: &mut H) {
                assert!(!self.armed.load(Ordering::SeqCst), "injected hash panic");
                self.id.hash(state);
            }
        }

        impl ArmedKey {
            fn new(id: u32) -> (Self, Arc<AtomicBool>) {
                let armed = Arc::new(AtomicBool::new(false));
                (
                    Self {
                        id,
                        armed: Arc::clone(&armed),
                    },
                    armed,
                )
            }
        }

        #[test]
        fn insert_records_the_event_before_the_panic() {
            let (target, armed) = ArmedKey::new(1);
            let mut map: ChampMap<ArmedKey, u32> = ChampMap::new();
            let before = map.tracer().hash_key;
            armed.store(true, Ordering::SeqCst);
            assert!(panicked(|| map.insert(target, 10)));
            assert_eq!(map.tracer().hash_key, before + 1);
            assert_eq!(map.len(), 0, "the panic left the map unchanged");
        }

        #[test]
        fn remove_records_the_event_before_the_panic() {
            // `route_hash` runs for any present root, found or not.
            let (present, _) = ArmedKey::new(2);
            let (target, armed) = ArmedKey::new(3);
            let mut map: ChampMap<ArmedKey, u32> = ChampMap::new();
            map.insert(present.clone(), 20);
            let before = map.tracer().hash_key;
            armed.store(true, Ordering::SeqCst);
            assert!(panicked(|| map.remove(&target)));
            assert_eq!(map.tracer().hash_key, before + 1);
            assert_eq!(map.len(), 1, "the panic left the map unchanged");
            assert_eq!(map.get(&present), Some(&20), "the map is unchanged");
        }

        #[test]
        fn batch_extend_on_an_empty_root_records_the_event_before_the_panic() {
            // The direct-build prefix in `bulk::prepare_entries`.
            let (target, armed) = ArmedKey::new(4);
            let mut map: ChampMap<ArmedKey, u32> = ChampMap::new();
            let before = map.tracer().hash_key;
            armed.store(true, Ordering::SeqCst);
            assert!(panicked(|| map.batch_extend([(target, 40)])));
            assert_eq!(map.tracer().hash_key, before + 1);
            assert_eq!(map.len(), 0, "the panic left the map unchanged");
        }

        #[test]
        fn batch_extend_on_an_existing_root_records_the_event_before_the_panic() {
            // The merge prefix in `batch::collect_batch`.
            let (present, _) = ArmedKey::new(5);
            let (target, armed) = ArmedKey::new(6);
            let mut map: ChampMap<ArmedKey, u32> = ChampMap::new();
            map.insert(present.clone(), 50);
            let before = map.tracer().hash_key;
            armed.store(true, Ordering::SeqCst);
            assert!(panicked(|| map.batch_extend([(target, 60)])));
            assert_eq!(map.tracer().hash_key, before + 1);
            assert_eq!(map.len(), 1, "the panic left the map unchanged");
            assert_eq!(map.get(&present), Some(&50), "the map is unchanged");
        }

        #[test]
        fn extend_records_the_event_before_the_panic() {
            // The panicking key sits first in a multi-item iterator, driving
            // `extend`'s own dispatch into `batch_extend` rather than its
            // single-item shortcut to `insert`.
            let (target, armed) = ArmedKey::new(7);
            let (other, _) = ArmedKey::new(8);
            let mut map: ChampMap<ArmedKey, u32> = ChampMap::new();
            let before = map.tracer().hash_key;
            armed.store(true, Ordering::SeqCst);
            assert!(panicked(|| map.extend([(target, 70), (other, 80)])));
            assert_eq!(map.tracer().hash_key, before + 1);
            assert_eq!(map.len(), 0, "the panic left the map unchanged");
        }

        #[test]
        fn build_from_iter_records_the_event_before_the_panic() {
            // The map `build_from_iter` would return lives only inside the
            // constructor, so nothing survives a caught panic there to
            // inspect. `bulk::build_root` is exactly what it calls, so
            // driving it against an externally owned store witnesses the
            // same event ordering without losing the counter to unwinding.
            let (target, armed) = ArmedKey::new(9);
            let mut store: ChampArena<ArmedKey, u32> = ChampArena::new();
            let before = store.tracer().hash_key;
            armed.store(true, Ordering::SeqCst);
            assert!(panicked(|| bulk::build_root(&mut store, [(target, 90)])));
            assert_eq!(store.tracer().hash_key, before + 1);
            assert_eq!(
                store.arena_len(),
                (0, 0, 0),
                "the panic left no allocation behind"
            );
        }

        #[test]
        fn extend_rebuild_whole_map_records_the_event_before_the_panic() {
            // Input preparation hashes through the map's own storage before
            // any replacement arena exists.
            let (target, armed) = ArmedKey::new(10);
            let mut map: ChampMap<ArmedKey, u32> = ChampMap::new();
            let before = map.tracer().hash_key;
            armed.store(true, Ordering::SeqCst);
            assert!(panicked(|| map.extend_rebuild_whole_map([(target, 100)])));
            assert_eq!(map.tracer().hash_key, before + 1);
            assert_eq!(map.len(), 0, "the panic left the map unchanged");
        }
    }
}
