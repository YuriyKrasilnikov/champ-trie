//! In-place mutation above the checkpoint front: what it allocates, what it
//! copies, when displaced values are dropped, and what a panic leaves behind.

use std::hash::{Hash, Hasher};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use crate::arena::ChampArena;
use crate::ops::insert::{insert_root, prepare_entry};
use crate::ops::trace::TraceCounters;
use crate::store::ChampStore;
use crate::{ArenaCounts, ChampMap};

fn keys(n: u64) -> impl Iterator<Item = u64> {
    (0..n).map(|k| k.wrapping_mul(0x9E37_79B9_7F4A_7C15))
}

fn grown(n: u64) -> ChampMap<u64, u64> {
    let mut map = ChampMap::new();
    for key in keys(n) {
        map.insert(key, key);
    }
    map
}

fn delta(map: &ChampMap<u64, u64>, before: &TraceCounters) -> TraceCounters {
    map.tracer().subtract(before)
}

#[test]
fn overwrites_without_a_live_checkpoint_allocate_nothing() {
    let mut map = grown(10_000);
    let allocated = map.memory_report().allocated;
    let before = *map.tracer();

    for key in keys(10_000) {
        assert_eq!(map.insert(key, key + 1), Some(key));
    }

    assert_eq!(map.memory_report().allocated, allocated);
    let trace = delta(&map, &before);
    assert_eq!(
        trace.write_entry, 10_000,
        "every overwrite rewrites its entry in place"
    );
    assert_eq!(
        trace.write_node, trace.visit_node,
        "every node on the route is rewritten in place for its new fingerprint"
    );
    assert_eq!(
        (
            trace.copy_node,
            trace.copy_entry_block,
            trace.copy_child_block
        ),
        (0, 0, 0)
    );
    assert_eq!(
        (
            trace.alloc_node,
            trace.alloc_entry_block,
            trace.alloc_child_block
        ),
        (0, 0, 0)
    );
    for key in keys(10_000) {
        assert_eq!(map.get(&key), Some(&(key + 1)));
    }
}

#[test]
fn inserts_without_a_live_checkpoint_allocate_no_nodes_on_the_route() {
    let mut map = grown(10_000);
    let before = *map.tracer();
    let allocated = map.memory_report().allocated;

    for key in keys(10_000).map(|k| k ^ 0xFFFF) {
        map.insert(key, 0);
    }

    let trace = delta(&map, &before);
    assert_eq!(trace.copy_node, 0, "no node on any route is copied");
    assert_eq!(
        trace.write_child, 0,
        "no child pointer changes: every child on a route keeps its slot"
    );
    let now = map.memory_report().allocated;
    assert_eq!(
        u64::try_from(now.nodes - allocated.nodes).expect("node count fits u64"),
        trace.create_inner_node + trace.create_collision_node,
        "nodes are allocated only for new subtrees, never for the route"
    );
}

#[test]
fn removals_without_a_live_checkpoint_allocate_no_nodes() {
    let mut map = grown(10_000);
    let before = *map.tracer();
    let nodes = map.memory_report().allocated.nodes;

    for key in keys(5_000) {
        assert_eq!(map.remove(&key), Some(key));
    }

    let trace = delta(&map, &before);
    assert_eq!(trace.copy_node, 0);
    assert_eq!(trace.alloc_node, 0, "a removal never allocates a node");
    assert_eq!(map.memory_report().allocated.nodes, nodes);
    assert_eq!(map.len(), 5_000);
}

#[test]
fn a_live_checkpoint_costs_one_copy_per_node_and_then_none() {
    let mut map = grown(1_000);
    let key = keys(1_000).nth(500).expect("key exists");
    let held = map.checkpoint();
    let front = map.checkpoint_front();
    assert_eq!(front, map.memory_report().allocated);

    let before = *map.tracer();
    map.insert(key, 1);
    let first = delta(&map, &before);
    assert!(
        first.copy_node >= 1,
        "the route below the front is copied once"
    );
    assert_eq!(first.copy_node, first.visit_node);
    assert_eq!(first.write_node, 0);
    assert_eq!(
        first.write_entry, 0,
        "an entry below the front is never rewritten"
    );

    let before = *map.tracer();
    let allocated = map.memory_report().allocated;
    map.insert(key, 2);
    let second = delta(&map, &before);
    assert_eq!(second.copy_node, 0, "the copied route lies above the front");
    assert_eq!(second.write_node, second.visit_node);
    assert_eq!(second.write_entry, 1);
    assert_eq!(map.memory_report().allocated, allocated);

    assert_eq!(
        map.checkpoint_front(),
        front,
        "the front does not move while `held` lives"
    );
    map.rollback(held);
    assert_eq!(map.get(&key), Some(&key));
    assert_eq!(map.memory_report().allocated, front);
}

/// Value whose drops are counted and whose drop panics on demand. A clone
/// shares the counter but never panics: only the original instance is armed.
struct Tracked {
    id: u64,
    drops: Arc<AtomicUsize>,
    panic_on_drop: Arc<AtomicBool>,
}

impl Clone for Tracked {
    fn clone(&self) -> Self {
        Self {
            id: self.id,
            drops: Arc::clone(&self.drops),
            panic_on_drop: Arc::new(AtomicBool::new(false)),
        }
    }
}

impl Hash for Tracked {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.id.hash(state);
    }
}

impl Drop for Tracked {
    fn drop(&mut self) {
        self.drops.fetch_add(1, Ordering::SeqCst);
        assert!(
            !self.panic_on_drop.load(Ordering::SeqCst),
            "injected destructor panic"
        );
    }
}

fn tracked(id: u64) -> (Tracked, Arc<AtomicUsize>, Arc<AtomicBool>) {
    let drops = Arc::new(AtomicUsize::new(0));
    let panic_on_drop = Arc::new(AtomicBool::new(false));
    (
        Tracked {
            id,
            drops: Arc::clone(&drops),
            panic_on_drop: Arc::clone(&panic_on_drop),
        },
        drops,
        panic_on_drop,
    )
}

#[test]
fn an_overwrite_above_the_front_drops_the_displaced_value_before_returning() {
    let (old, drops, _) = tracked(1);
    let mut map: ChampMap<u64, Tracked> = ChampMap::new();
    map.insert(7, old);
    assert_eq!(drops.load(Ordering::SeqCst), 0);

    let (new, _, _) = tracked(2);
    let returned = map.insert(7, new).expect("the key was present");
    assert_eq!(
        drops.load(Ordering::SeqCst),
        1,
        "the displaced original is dropped at the end of the same operation"
    );
    assert_eq!(
        returned.id, 1,
        "the caller receives a clone of the old value"
    );
    drop(returned);
    assert_eq!(drops.load(Ordering::SeqCst), 2);
}

#[test]
fn an_overwrite_below_the_front_keeps_the_displaced_value_until_truncation() {
    let (old, drops, _) = tracked(1);
    let mut map: ChampMap<u64, Tracked> = ChampMap::new();
    map.insert(7, old);
    let held = map.checkpoint();

    let (new, _, _) = tracked(2);
    let returned = map.insert(7, new).expect("the key was present");
    drop(returned);
    assert_eq!(
        drops.load(Ordering::SeqCst),
        1,
        "only the returned clone is dropped; the original stays in the saved prefix"
    );

    map.rollback(held);
    assert_eq!(map.get(&7).map(|v| v.id), Some(1));
    drop(map);
    assert_eq!(drops.load(Ordering::SeqCst), 2);
}

#[test]
fn a_panicking_destructor_of_a_displaced_value_runs_after_publication() {
    let (old, drops, panic_on_drop) = tracked(1);
    let mut map: ChampMap<u64, Tracked> = ChampMap::new();
    map.insert(8, tracked(8).0);
    // Inserted last, so the armed original itself sits in the live block
    // and is the instance the overwrite displaces.
    map.insert(7, old);
    let allocated = map.memory_report().allocated;

    let (new, _, _) = tracked(2);
    panic_on_drop.store(true, Ordering::SeqCst);
    let result = catch_unwind(AssertUnwindSafe(|| map.insert(7, new)));
    panic_on_drop.store(false, Ordering::SeqCst);
    assert!(result.is_err(), "the destructor panic surfaces from insert");

    assert_eq!(
        drops.load(Ordering::SeqCst),
        2,
        "the displaced original was dropped, then the unwinding dropped the clone \
         prepared for the caller"
    );
    assert_eq!(
        map.get(&7).map(|v| v.id),
        Some(2),
        "the new value was published first"
    );
    assert_eq!(map.len(), 2);
    assert_eq!(map.memory_report().allocated, allocated);
    assert_eq!(
        map.remove(&7).map(|v| v.id),
        Some(2),
        "the map stays usable"
    );
    assert_eq!(map.len(), 1);
}

/// Key whose clone panics on demand; equality and hashing are by id.
struct CloneBomb {
    id: u64,
    armed: Arc<AtomicBool>,
}

impl PartialEq for CloneBomb {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}

impl Eq for CloneBomb {}

impl Clone for CloneBomb {
    fn clone(&self) -> Self {
        assert!(!self.armed.load(Ordering::SeqCst), "injected clone panic");
        Self {
            id: self.id,
            armed: Arc::clone(&self.armed),
        }
    }
}

impl Hash for CloneBomb {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.id.hash(state);
    }
}

fn snapshot(
    map: &ChampMap<CloneBomb, u64>,
) -> (usize, u64, ArenaCounts, ArenaCounts, Vec<(u64, u64)>) {
    let mut pairs: Vec<(u64, u64)> = map.iter().map(|(k, v)| (k.id, *v)).collect();
    pairs.sort_unstable();
    (
        map.len(),
        map.adhash(),
        map.memory_report().allocated,
        map.checkpoint_front(),
        pairs,
    )
}

#[test]
fn a_clone_panic_during_preparation_leaves_the_map_untouched_in_both_regimes() {
    let armed = Arc::new(AtomicBool::new(false));
    let bomb = |id: u64| CloneBomb {
        id,
        armed: Arc::clone(&armed),
    };
    for hold_checkpoint in [false, true] {
        let mut map: ChampMap<CloneBomb, u64> = ChampMap::new();
        for id in 0..64 {
            map.insert(bomb(id), id);
        }
        let held = hold_checkpoint.then(|| map.checkpoint());
        let before = snapshot(&map);

        // Inserting a new key into a populated node clones its neighbours.
        armed.store(true, Ordering::SeqCst);
        let result = catch_unwind(AssertUnwindSafe(|| map.insert(bomb(1_000), 1)));
        armed.store(false, Ordering::SeqCst);
        assert!(result.is_err(), "the clone panic surfaces from insert");

        assert_eq!(snapshot(&map), before, "checkpoint held: {hold_checkpoint}");
        assert_eq!(map.has_live_checkpoints(), hold_checkpoint);
        if let Some(held) = held {
            assert_eq!(map.validate_checkpoint(&held), Ok(()));
        }
        map.insert(bomb(1_000), 1);
        assert_eq!(map.len(), 65);
    }
}

#[test]
fn a_front_that_falls_during_an_operation_only_saves_copies() {
    fn run(release_before_begin: bool) -> TraceCounters {
        let mut store: ChampArena<u64, u64> = ChampArena::new();
        let mut root = None;
        for key in keys(64) {
            let entry = prepare_entry(&mut store, key, key);
            store.begin_operation();
            root = Some(insert_root(&mut store, root, entry).node);
            store.commit();
            store.end_write();
        }
        let ticket = store.registry().register(store.checkpoint().lengths());
        let registry = Arc::clone(store.registry());
        let key = keys(64).nth(10).expect("key exists");
        let entry = prepare_entry(&mut store, key, 1);

        let saved = store.checkpoint().lengths();
        if release_before_begin {
            registry.release(ticket);
        }
        store.begin_operation();
        let expected_front = if release_before_begin {
            ArenaCounts::default()
        } else {
            saved
        };
        assert_eq!(
            store.front(),
            expected_front,
            "the snapshot is taken at begin"
        );
        if !release_before_begin {
            registry.release(ticket);
        }
        let before = *store.tracer();
        let outcome = insert_root(&mut store, root, entry);
        store.commit();
        store.end_write();
        assert_eq!(outcome.old_value, Some(key));
        let trace = store.tracer().subtract(&before);
        assert_eq!(
            store.displaced_len(),
            usize::try_from(trace.write_entry).expect("count fits usize"),
            "an entry rewritten in place waits in the buffer until the facade drops it"
        );
        store.drop_displaced();
        assert_eq!(store.displaced_len(), 0);
        trace
    }

    let early = run(true);
    let late = run(false);
    assert_eq!(
        early.copy_node, 0,
        "a front released before the snapshot permits in-place writes"
    );
    assert!(
        late.copy_node > 0,
        "a front released after the snapshot is honoured: the route is copied"
    );
    assert_eq!(early.write_entry + early.copy_entry_block, 1);
    assert_eq!(late.write_entry + late.copy_entry_block, 1);
}

#[test]
fn no_user_callback_runs_inside_a_write_window() {
    let mut map = grown(2_000);
    let held = map.checkpoint();
    for key in keys(2_000).step_by(3) {
        map.insert(key, key + 1);
    }
    for key in keys(2_000).step_by(7) {
        map.remove(&key);
    }
    map.batch_extend(keys(2_000).map(|k| (k ^ 0xABCD, k)));
    map.rollback(held);
    map.extend_rebuild_whole_map(std::iter::empty());
    let trace = map.tracer();
    assert!(trace.hash_key > 0 && trace.compare_key > 0 && trace.create_entry > 0);
    assert_eq!(
        trace.user_code_in_write, 0,
        "user callbacks stayed outside every window"
    );

    // The detector itself is live: a user event inside a window is counted.
    let tracer = map.tracer_mut();
    tracer.enter_write();
    tracer.compare_key();
    tracer.leave_write();
    tracer.compare_key();
    assert_eq!(map.tracer().user_code_in_write, 1);
}
