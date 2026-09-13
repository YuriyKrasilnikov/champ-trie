//! A leftover from an earlier commit's interrupted cleanup panics again when
//! the next `batch_extend` drains it, before that call ever builds its own
//! batch — so a batch whose own values also panic on drop never gets the
//! chance to run any of them during the leftover's unwind.

use std::hash::Hasher;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use crate::ChampMap;

/// A value whose drop panics every call while `armed`, and counts every
/// call it makes, panicking or not.
struct PanicWhileArmed {
    drops: Arc<AtomicUsize>,
    armed: Arc<AtomicBool>,
}

impl PanicWhileArmed {
    fn new(drops: &Arc<AtomicUsize>, armed: &Arc<AtomicBool>) -> Self {
        Self {
            drops: Arc::clone(drops),
            armed: Arc::clone(armed),
        }
    }
}

impl Clone for PanicWhileArmed {
    fn clone(&self) -> Self {
        Self {
            drops: Arc::clone(&self.drops),
            armed: Arc::clone(&self.armed),
        }
    }
}

impl std::hash::Hash for PanicWhileArmed {
    fn hash<H: Hasher>(&self, _state: &mut H) {}
}

impl Drop for PanicWhileArmed {
    fn drop(&mut self) {
        self.drops.fetch_add(1, Ordering::SeqCst);
        assert!(
            !self.armed.load(Ordering::SeqCst),
            "injected drop panic while armed"
        );
    }
}

fn key(index: u64) -> u64 {
    index
}

#[test]
fn a_leftover_drop_panic_precedes_the_next_batch_with_zero_fresh_drops() {
    const LEN: u64 = 8;
    let leftover_drops = Arc::new(AtomicUsize::new(0));
    let leftover_armed = Arc::new(AtomicBool::new(false));
    let mut map: ChampMap<u64, PanicWhileArmed> = ChampMap::build_from_iter((0..LEN).map(|i| {
        (
            key(i),
            PanicWhileArmed::new(&leftover_drops, &leftover_armed),
        )
    }));

    // Overwrite every key so the eight original values become displaced,
    // with the first displaced drop panicking: the rest are stranded as
    // this call's leftover, still tied to `leftover_armed`.
    let stranding_drops = Arc::new(AtomicUsize::new(0));
    let stranding_armed = Arc::new(AtomicBool::new(false));
    leftover_armed.store(true, Ordering::SeqCst);
    let stranding = catch_unwind(AssertUnwindSafe(|| {
        map.batch_extend((0..LEN).map(|i| {
            (
                key(i),
                PanicWhileArmed::new(&stranding_drops, &stranding_armed),
            )
        }));
    }));
    assert!(stranding.is_err(), "the first displaced drop panics");
    assert_eq!(
        map.displaced_len(),
        usize::try_from(LEN - 1).expect("small test size fits usize"),
        "seven original values are stranded as the leftover"
    );

    // A fresh batch whose own values also panic on drop.
    let fresh_drops = Arc::new(AtomicUsize::new(0));
    let fresh_armed = Arc::new(AtomicBool::new(true));
    let expected_len = map.len();
    let expected_adhash = map.adhash();

    let result = catch_unwind(AssertUnwindSafe(|| {
        map.batch_extend(
            (0..LEN).map(|i| (key(i), PanicWhileArmed::new(&fresh_drops, &fresh_armed))),
        );
    }));

    assert!(
        result.is_err(),
        "draining the stranded leftover panics again"
    );
    assert_eq!(
        fresh_drops.load(Ordering::SeqCst),
        0,
        "no fresh value's destructor runs while the leftover panic unwinds"
    );
    assert_eq!(map.len(), expected_len, "the map is unchanged");
    assert_eq!(map.adhash(), expected_adhash, "the map is unchanged");
    assert_eq!(
        map.displaced_len(),
        usize::try_from(LEN - 2).expect("small test size fits usize"),
        "the leftover shrinks by exactly the one value whose drop just panicked"
    );

    // The next operation succeeds once the leftover no longer panics.
    leftover_armed.store(false, Ordering::SeqCst);
    fresh_armed.store(false, Ordering::SeqCst);
    map.batch_extend((0..LEN).map(|i| (key(i), PanicWhileArmed::new(&fresh_drops, &fresh_armed))));
    assert_eq!(
        map.displaced_len(),
        0,
        "the drained leftover and this call's own displaced values are gone"
    );
    assert_eq!(
        leftover_drops.load(Ordering::SeqCst),
        usize::try_from(LEN).expect("small test size fits usize"),
        "every original value is eventually dropped exactly once"
    );
}
