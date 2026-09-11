//! The write window: an internal failure between the first structural write
//! and the publication leaves the storage unusable, and every later operation
//! that touches it is refused. A panicking user destructor after the window
//! has closed is a different outcome: the map stays usable.
//!
//! Internal failures are injected through the test-only trace counters: a
//! counter set to `u64::MAX` panics on its next event, and each event sits at
//! a known point of the protocol.

use std::panic::{AssertUnwindSafe, catch_unwind};

use crate::ChampMap;

fn refused<T>(operation: impl FnOnce() -> T) -> bool {
    catch_unwind(AssertUnwindSafe(operation)).is_err()
}

fn assert_every_operation_is_refused(map: &mut ChampMap<u64, u64>) {
    assert!(refused(|| map.len()), "len must be refused");
    assert!(refused(|| map.is_empty()), "is_empty must be refused");
    assert!(refused(|| map.adhash()), "adhash must be refused");
    assert!(refused(|| format!("{map:?}")), "Debug must be refused");
    assert!(refused(|| map.get(&1)), "get must be refused");
    assert!(
        refused(|| map.contains_key(&1)),
        "contains_key must be refused"
    );
    assert!(refused(|| map.iter().count()), "iter must be refused");
    assert!(
        refused(|| map.memory_report()),
        "memory_report must be refused"
    );
    assert!(refused(|| map.checkpoint()), "checkpoint must be refused");
    assert!(refused(|| map.insert(9, 9)), "insert must be refused");
    assert!(refused(|| map.remove(&1)), "remove must be refused");
    assert!(
        refused(|| map.batch_extend([(9, 9)])),
        "batch_extend must be refused"
    );
    assert!(
        refused(|| map.extend_rebuild_whole_map([(9, 9)])),
        "rebuild must be refused"
    );
}

#[test]
fn a_panic_between_two_planned_writes_leaves_the_storage_unusable() {
    let mut map = ChampMap::new();
    let empty = map.checkpoint();
    map.insert(1_u64, 10_u64);
    let lens = map.arena_len();

    // Overwriting key 1 plans an entry write and then a node write; the
    // node counter panics after the entry has been replaced.
    map.tracer_mut().write_node = u64::MAX;
    assert!(refused(|| map.insert(1, 20)));
    map.tracer_mut().write_node = 0;

    assert_every_operation_is_refused(&mut map);
    assert!(
        refused(|| map.rollback(empty.clone())),
        "rollback must be refused"
    );
    assert!(
        refused(|| map.validate_checkpoint(&empty)),
        "validation must be refused"
    );
    assert_eq!(
        map.arena_len(),
        lens,
        "a refused operation touches no arena"
    );
    let _ = map.has_live_checkpoints();
}

#[test]
fn an_internal_failure_before_the_truncation_leaves_the_rollback_unusable() {
    let mut map = ChampMap::new();
    map.insert(1_u64, 10_u64);
    let target = map.checkpoint();
    map.insert(2, 20);
    let later = map.checkpoint();

    // The counter panics after the registry was pruned and the target
    // published, before any arena was truncated.
    map.tracer_mut().rollback_arena = u64::MAX;
    assert!(refused(|| map.rollback(target.clone())));
    map.tracer_mut().rollback_arena = 0;

    assert_every_operation_is_refused(&mut map);
    assert!(
        refused(|| map.validate_checkpoint(&later)),
        "a pruned checkpoint over intact arenas is never judged: the map refuses first"
    );
    assert!(refused(|| map.try_rollback(target)));
}

#[test]
fn a_panic_after_the_commit_and_before_the_publication_leaves_the_storage_unusable() {
    let mut map = ChampMap::new();
    map.insert(1_u64, 10_u64);

    // The root counter panics after the plan was applied and the root
    // stored, before the length was published.
    map.tracer_mut().update_root = u64::MAX;
    assert!(refused(|| map.insert(2, 20)));
    map.tracer_mut().update_root = 0;

    assert_every_operation_is_refused(&mut map);
}

#[test]
fn a_destructor_panic_after_the_window_closes_keeps_the_map_usable() {
    use std::hash::{Hash, Hasher};
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, Ordering};

    struct Bomb(Arc<AtomicBool>);
    impl Clone for Bomb {
        fn clone(&self) -> Self {
            Self(Arc::new(AtomicBool::new(false)))
        }
    }
    impl Hash for Bomb {
        fn hash<H: Hasher>(&self, _: &mut H) {}
    }
    impl Drop for Bomb {
        fn drop(&mut self) {
            assert!(!self.0.load(Ordering::SeqCst), "injected destructor panic");
        }
    }

    let armed = Arc::new(AtomicBool::new(false));
    let mut map: ChampMap<u64, Bomb> = ChampMap::new();
    map.insert(1, Bomb(Arc::clone(&armed)));
    let target = map.checkpoint();
    map.insert(2, Bomb(Arc::clone(&armed)));

    // The destructor of the discarded entry panics during the truncation of
    // the entries arena, after nodes and children were truncated and the
    // window closed.
    armed.store(true, Ordering::SeqCst);
    assert!(refused(|| map.rollback(target.clone())));
    armed.store(false, Ordering::SeqCst);

    assert_eq!(map.len(), 1);
    assert!(map.get(&1).is_some(), "reads go on");
    let after = map.checkpoint();
    assert_eq!(map.validate_checkpoint(&after), Ok(()));
    map.rollback(target);
    assert_eq!(map.len(), 1);
    map.insert(3, Bomb(Arc::clone(&armed)));
    assert_eq!(map.len(), 2);
}

#[test]
fn a_removal_of_an_absent_key_closes_the_window_it_opened() {
    let mut map = ChampMap::new();
    map.insert(1_u64, 10_u64);
    assert_eq!(map.remove(&2), None);
    assert_eq!(map.get(&1), Some(&10));
    map.insert(2, 20);
    assert_eq!(map.len(), 2);
}

#[test]
fn no_user_destructor_runs_inside_an_open_window_on_an_internal_panic() {
    use std::hash::{Hash, Hasher};
    use std::sync::Arc;
    use std::sync::atomic::{AtomicUsize, Ordering};

    /// Value whose drops are counted.
    struct Spy(Arc<AtomicUsize>);
    impl Clone for Spy {
        fn clone(&self) -> Self {
            Self(Arc::clone(&self.0))
        }
    }
    impl Hash for Spy {
        fn hash<H: Hasher>(&self, _: &mut H) {}
    }
    impl Drop for Spy {
        fn drop(&mut self) {
            self.0.fetch_add(1, Ordering::SeqCst);
        }
    }

    let drops = Arc::new(AtomicUsize::new(0));
    let mut map: ChampMap<u64, Spy> = ChampMap::new();
    map.insert(1, Spy(Arc::clone(&drops)));
    assert_eq!(drops.load(Ordering::SeqCst), 0);

    // The entry write itself panics while the window is open: the prepared
    // entry, the displaced entry and the clone prepared for the caller must
    // all survive the unwinding inside the adapter.
    map.tracer_mut().write_entry = u64::MAX;
    assert!(refused(|| map.insert(1, Spy(Arc::clone(&drops)))));
    map.tracer_mut().write_entry = 0;
    assert_eq!(
        drops.load(Ordering::SeqCst),
        0,
        "no user destructor ran while the write window was open"
    );

    drop(map);
    assert_eq!(
        drops.load(Ordering::SeqCst),
        3,
        "the stored, the prepared and the parked values are dropped with the map"
    );
}
