//! The checkpoint registry: front, discarding, handle counting, record
//! reuse, concurrency and auto-traits.

use std::collections::HashSet;
use std::hash::{Hash, Hasher};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;

use crate::registry::{Registry, Seq};
use crate::{ArenaCounts, ChampCheckpoint, ChampMap, CheckpointArena};

fn allocated(map: &ChampMap<u64, u64>) -> ArenaCounts {
    map.memory_report().allocated
}

const NONE: ArenaCounts = ArenaCounts {
    nodes: 0,
    entries: 0,
    children: 0,
};

#[test]
fn the_front_follows_the_longest_live_checkpoint() {
    let mut map = ChampMap::new();
    assert_eq!(map.checkpoint_front(), NONE);
    map.insert(1_u64, 10_u64);
    assert_eq!(
        map.checkpoint_front(),
        NONE,
        "allocation alone never moves the front"
    );

    let a = map.checkpoint();
    let at_a = allocated(&map);
    assert_eq!(map.checkpoint_front(), at_a);
    map.insert(2, 20);
    assert_eq!(map.checkpoint_front(), at_a);

    let b = map.checkpoint();
    let at_b = allocated(&map);
    assert!(at_b.nodes > at_a.nodes || at_b.entries > at_a.entries);
    assert_eq!(map.checkpoint_front(), at_b);

    drop(b);
    assert_eq!(
        map.checkpoint_front(),
        at_a,
        "the front falls back to the longest remaining handle"
    );
    drop(a);
    assert_eq!(map.checkpoint_front(), NONE);
    assert!(!map.has_live_checkpoints());
}

#[test]
fn a_rollback_discards_longer_checkpoints_and_lowers_the_front() {
    let mut map = ChampMap::new();
    map.insert(1_u64, 10_u64);
    let a = map.checkpoint();
    let at_a = allocated(&map);
    map.insert(2, 20);
    let b = map.checkpoint();
    map.insert(3, 30);
    let c = map.checkpoint();

    map.rollback(a.clone());

    assert!(map.registry_holds(&a));
    assert!(!map.registry_holds(&b));
    assert!(!map.registry_holds(&c));
    assert!(map.validate_checkpoint(&b).is_err());
    assert!(map.validate_checkpoint(&c).is_err());
    assert_eq!(map.checkpoint_front(), at_a);
    assert!(map.has_live_checkpoints());

    drop(b);
    assert_eq!(
        map.checkpoint_front(),
        at_a,
        "dropping a discarded handle leaves the front alone"
    );
    drop(c);
    assert!(map.has_live_checkpoints(), "`a` is still held");

    // A checkpoint taken at the same lengths names the same prefix: rolling
    // back to the older handle leaves it valid, and the front where it was.
    let a_again = map.checkpoint();
    assert_eq!(allocated(&map), at_a);
    map.rollback(a);
    assert!(map.registry_holds(&a_again));
    assert_eq!(map.validate_checkpoint(&a_again), Ok(()));
    assert_eq!(map.checkpoint_front(), at_a);
    drop(a_again);
    assert_eq!(map.checkpoint_front(), NONE);
}

#[test]
fn a_whole_map_rebuild_starts_a_new_registry() {
    let mut map = ChampMap::new();
    map.insert(1_u64, 10_u64);
    let before = map.checkpoint();
    map.extend_rebuild_whole_map(std::iter::once((2, 20)));

    assert!(!map.registry_holds(&before));
    assert!(map.validate_checkpoint(&before).is_err());
    assert!(
        !map.has_live_checkpoints(),
        "handles of the replaced storage do not count"
    );
    assert_eq!(map.checkpoint_front(), NONE);

    let after = map.checkpoint();
    assert_eq!(map.registry_slots(), 1, "the new registry starts empty");
    assert!(map.registry_holds(&after));
    drop(before);
    assert!(map.has_live_checkpoints());
}

#[test]
fn clones_share_one_record_until_the_last_one_is_gone() {
    let mut map = ChampMap::new();
    map.insert(1_u64, 10_u64);
    let a = map.checkpoint();
    let clones: Vec<ChampCheckpoint<u64, u64>> = (0..3).map(|_| a.clone()).collect();
    assert_eq!(map.registry_slots(), 1);
    assert!(
        clones
            .iter()
            .all(|c| c.registration.ticket() == a.registration.ticket())
    );

    map.insert(2, 20);
    map.rollback(a);
    assert!(map.has_live_checkpoints(), "clones keep the record held");
    for clone in clones {
        assert_eq!(map.validate_checkpoint(&clone), Ok(()));
        drop(clone);
    }
    assert!(!map.has_live_checkpoints());
    assert_eq!(map.checkpoint_front(), NONE);
}

#[test]
fn records_are_reused_once_every_handle_of_a_checkpoint_is_gone() {
    let mut map = ChampMap::new();
    map.insert(1_u64, 10_u64);
    for _ in 0..1000 {
        let cp = map.checkpoint();
        map.insert(2, 20);
        map.rollback(cp);
    }
    assert_eq!(
        map.registry_slots(),
        0,
        "the last handle of an apply-and-drop loop gives the record storage back"
    );

    let a = map.checkpoint();
    let b = map.checkpoint();
    assert_eq!(map.registry_slots(), 2);
    let a_clone = a.clone();
    drop(a);
    let c = map.checkpoint();
    assert_eq!(
        map.registry_slots(),
        3,
        "a record with a live clone is not free"
    );
    drop(a_clone);
    let d = map.checkpoint();
    assert_eq!(map.registry_slots(), 3, "the freed record is reused");
    for handle in [&b, &c, &d] {
        assert!(map.registry_holds(handle));
        assert_eq!(map.validate_checkpoint(handle), Ok(()));
    }
    assert_ne!(
        c.registration.ticket(),
        d.registration.ticket(),
        "a reused slot carries a new sequence number"
    );
}

#[test]
fn checkpoints_registered_concurrently_are_distinct_and_all_valid() {
    let mut map = ChampMap::new();
    for i in 0..64_u64 {
        map.insert(i, i);
    }
    let handles: Vec<ChampCheckpoint<u64, u64>> = thread::scope(|scope| {
        let map = &map;
        // Spawn every worker before joining any, so the registrations race.
        let workers: Vec<_> = (0..8)
            .map(|_| scope.spawn(move || (0..100).map(|_| map.checkpoint()).collect::<Vec<_>>()))
            .collect();
        let mut handles = Vec::new();
        for worker in workers {
            handles.extend(worker.join().expect("registration does not panic"));
        }
        handles
    });
    assert_eq!(handles.len(), 800);
    let tickets: HashSet<_> = handles.iter().map(|h| h.registration.ticket()).collect();
    assert_eq!(tickets.len(), 800, "every registration gets its own ticket");
    assert_eq!(map.registry_slots(), 800);
    assert_eq!(map.checkpoint_front(), allocated(&map));
    for handle in &handles {
        assert_eq!(map.validate_checkpoint(handle), Ok(()));
    }
    drop(handles);
    assert!(!map.has_live_checkpoints());
    assert_eq!(
        map.registry_slots(),
        0,
        "no handle left: the record storage is given back"
    );
    let _again = map.checkpoint();
    assert_eq!(map.registry_slots(), 1);
}

#[test]
fn releasing_many_checkpoints_touches_a_constant_number_of_records_each() {
    let mut map = ChampMap::new();
    map.insert(1_u64, 10_u64);
    for reversed in [false, true] {
        let mut handles: Vec<ChampCheckpoint<u64, u64>> =
            (0..10_000).map(|_| map.checkpoint()).collect();
        if reversed {
            handles.reverse();
        }
        let before = map.registry_visits();
        for handle in handles {
            drop(handle);
        }
        assert_eq!(
            map.registry_visits() - before,
            10_000,
            "each release touches its own record only, in either drop order"
        );
        assert_eq!(map.checkpoint_front(), ArenaCounts::default());
    }
}

#[test]
fn a_rollback_after_a_large_history_visits_only_the_records_it_discards() {
    let mut map = ChampMap::new();
    map.insert(1_u64, 10_u64);
    let many: Vec<ChampCheckpoint<u64, u64>> = (0..10_000).map(|_| map.checkpoint()).collect();
    drop(many);
    let target = map.checkpoint();
    let later = map.checkpoint();
    map.insert(2, 20);
    let latest = map.checkpoint();

    let before = map.registry_visits();
    map.rollback(target);
    let visits = map.registry_visits() - before;
    assert!(
        visits <= 3,
        "a rollback walks the discarded suffix plus one: {visits} visits"
    );
    assert!(
        map.registry_holds(&later),
        "an equal-length later checkpoint stays"
    );
    assert!(!map.registry_holds(&latest));
    assert_eq!(map.checkpoint_front(), map.memory_report().allocated);
}

#[test]
fn a_handle_dropped_on_another_thread_lowers_the_front() {
    let mut map = ChampMap::new();
    map.insert(1_u64, 10_u64);
    let cp = map.checkpoint();
    let at_cp = allocated(&map);
    map.insert(2, 20);
    assert_eq!(map.checkpoint_front(), at_cp);

    thread::spawn(move || drop(cp))
        .join()
        .expect("dropping a checkpoint does not panic");
    assert_eq!(map.checkpoint_front(), NONE);
    assert!(!map.has_live_checkpoints());
}

#[test]
fn checkpoints_and_maps_are_send_and_sync() {
    fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<ChampCheckpoint<String, i32>>();
    assert_send_sync::<ChampMap<String, i32>>();
    // A checkpoint carries no key or value, so it crosses threads even when
    // the map's keys and values could not.
    assert_send_sync::<ChampCheckpoint<std::rc::Rc<()>, std::cell::Cell<u8>>>();
}

/// A value whose destructor panics while `armed` is set.
#[derive(Clone)]
struct Bomb {
    armed: Arc<AtomicBool>,
}

impl Hash for Bomb {
    fn hash<H: Hasher>(&self, _: &mut H) {}
}

impl Drop for Bomb {
    fn drop(&mut self) {
        assert!(
            !self.armed.load(Ordering::SeqCst),
            "injected destructor panic"
        );
    }
}

#[test]
fn a_destructor_panic_during_rollback_leaves_registry_and_arenas_agreeing() {
    let armed = Arc::new(AtomicBool::new(false));
    let bomb = || Bomb {
        armed: Arc::clone(&armed),
    };
    let mut map: ChampMap<u64, Bomb> = ChampMap::new();
    map.insert(1, bomb());
    let target = map.checkpoint();
    let at_target = map.memory_report().allocated;
    map.insert(2, bomb());
    let later = map.checkpoint();
    map.insert(3, bomb());

    armed.store(true, Ordering::SeqCst);
    let interrupted = catch_unwind(AssertUnwindSafe(|| map.rollback(target.clone())));
    armed.store(false, Ordering::SeqCst);
    assert!(
        interrupted.is_err(),
        "the rollback must surface the destructor panic"
    );

    // The registry discarded `later` before the truncation started, and the
    // arenas, truncated nodes and children first, reject it as well.
    assert!(!map.registry_holds(&later));
    assert!(map.validate_checkpoint(&later).is_err());
    assert!(map.registry_holds(&target));
    assert_eq!(map.validate_checkpoint(&target), Ok(()));
    assert_eq!(map.checkpoint_front(), at_target);
    assert!(map.has_live_checkpoints());
    assert_eq!(
        map.len(),
        1,
        "the target state was published before the truncation"
    );

    // A retry finishes what the interrupted truncation left behind.
    map.rollback(target);
    assert_eq!(map.len(), 1);
    assert_eq!(map.memory_report().allocated, at_target);
    drop(later);
    assert!(!map.has_live_checkpoints());
    assert_eq!(map.checkpoint_front(), NONE);
}

#[test]
#[should_panic(expected = "a new checkpoint saves at least the lengths of the newest held one")]
fn register_panics_on_lengths_smaller_than_the_newest_held() {
    let registry = Registry::new();
    let held = ArenaCounts {
        nodes: 5,
        entries: 5,
        children: 5,
    };
    let _ = registry.register(held);
    let smaller = ArenaCounts {
        nodes: 4,
        entries: 5,
        children: 5,
    };
    let _ = registry.register(smaller);
}

#[test]
#[should_panic(expected = "a storage epoch stays within u64::MAX checkpoints")]
fn register_refuses_a_sequence_number_beyond_the_u64_bound() {
    let registry = Registry::new();
    registry.force_next_seq_for_test(Seq(u64::MAX));
    let _ = registry.register(ArenaCounts::default());
}

#[test]
#[should_panic(expected = "the tail's saved length covers idx, so some held record's does too")]
fn protection_at_asserts_the_nondecreasing_length_invariant_before_indexing() {
    let registry = Registry::new();
    let held = ArenaCounts {
        nodes: 5,
        entries: 5,
        children: 5,
    };
    let _ = registry.register(held);
    registry.clear_by_len_for_test();
    let _ = registry.protection_at(CheckpointArena::Nodes, 0);
}

#[test]
fn a_refused_registration_changes_nothing_observable() {
    let registry = Registry::new();
    let held = ArenaCounts {
        nodes: 5,
        entries: 5,
        children: 5,
    };
    let _ = registry.register(held);

    let before_counts = registry.counts();
    let before_front = registry.front();
    let before_slot_count = registry.slot_count();
    let before_slot_capacity = registry.slot_capacity();

    let smaller = ArenaCounts {
        nodes: 4,
        entries: 5,
        children: 5,
    };
    let refused = catch_unwind(AssertUnwindSafe(|| registry.register(smaller)));
    assert!(refused.is_err(), "a smaller length must be refused");

    assert_eq!(
        registry.counts(),
        before_counts,
        "a refused registration must not change held/record counts"
    );
    assert_eq!(
        registry.front(),
        before_front,
        "a refused registration must not move the front"
    );
    assert_eq!(
        registry.slot_count(),
        before_slot_count,
        "a refused registration must not add a record slot"
    );
    assert_eq!(
        registry.slot_capacity(),
        before_slot_capacity,
        "a refused registration must not grow record storage"
    );
}

#[test]
fn an_empty_registry_keeps_a_small_capacity_and_gives_a_large_peak_back() {
    let mut map = ChampMap::new();
    map.insert(1_u64, 10_u64);
    for _ in 0..3 {
        let one = map.checkpoint();
        drop(one);
    }
    let small = map.registry_capacity();
    assert!(
        small <= 64,
        "a drop loop keeps at most a few records: {small}"
    );
    let peak: Vec<ChampCheckpoint<u64, u64>> = (0..10_000).map(|_| map.checkpoint()).collect();
    assert!(map.registry_capacity() >= 10_000);
    drop(peak);
    assert!(map.registry_capacity() <= 64, "the peak is given back");
    assert_eq!(map.registry_slots(), 0);
}
