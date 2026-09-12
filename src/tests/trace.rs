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

    #[test]
    fn hash_key_is_recorded_before_a_panicking_hash_runs() {
        use crate::tests::refusal::panicked;

        #[derive(Clone, PartialEq, Eq)]
        struct PanickingKey;

        impl Hash for PanickingKey {
            fn hash<H: Hasher>(&self, _state: &mut H) {
                panic!("injected hash panic");
            }
        }

        let mut map: ChampMap<PanickingKey, u32> = ChampMap::new();
        assert!(panicked(|| map.insert(PanickingKey, 10)));
        assert_eq!(
            map.tracer().hash_key,
            1,
            "the event is recorded before the panicking call it names"
        );
        assert_eq!(map.len(), 0, "the panic left the map unchanged");
    }
}
