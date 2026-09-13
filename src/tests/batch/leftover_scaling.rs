//! Operation-level witnesses that adopting a fresh batch never has to work
//! around an earlier commit's undropped leftover: the leftover is fully
//! gone, and every value in it dropped, before `batch_extend` runs any user
//! code of its own preparation, and no `take_prepared_entry` call pays for
//! it either.

use std::hash::{Hash, Hasher};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use crate::ChampMap;

/// A value whose drop panics on its very first call while `armed`, and is
/// silent afterward; used to strand every value but one of a batch overwrite
/// in the entry buffer, and — through the shared `drops` counter — to let a
/// later observer see how many of them have been dropped so far.
struct PanicOnFirstDrop {
    drops: Arc<AtomicUsize>,
    armed: Arc<AtomicBool>,
}

impl PanicOnFirstDrop {
    fn silent() -> Self {
        Self {
            drops: Arc::new(AtomicUsize::new(0)),
            armed: Arc::new(AtomicBool::new(false)),
        }
    }
}

impl Clone for PanicOnFirstDrop {
    fn clone(&self) -> Self {
        Self {
            drops: Arc::clone(&self.drops),
            armed: Arc::clone(&self.armed),
        }
    }
}

impl Hash for PanicOnFirstDrop {
    fn hash<H: Hasher>(&self, _: &mut H) {}
}

impl Drop for PanicOnFirstDrop {
    fn drop(&mut self) {
        let call = self.drops.fetch_add(1, Ordering::SeqCst) + 1;
        assert!(
            !(call == 1 && self.armed.load(Ordering::SeqCst)),
            "injected first-drop panic"
        );
    }
}

/// A key that, once armed, records on its first `Hash` call how many of a
/// stranded leftover's values had already been dropped at that moment. A
/// passing assertion that this equals the leftover's full size is direct
/// evidence that the whole leftover was dropped before this batch's own
/// preparation ever hashed a key.
struct TracedKey {
    value: u64,
    leftover_drops: Arc<AtomicUsize>,
    armed: Arc<AtomicBool>,
    hashed: Arc<AtomicBool>,
    drops_seen_at_first_hash: Arc<AtomicUsize>,
}

impl TracedKey {
    fn new(
        value: u64,
        leftover_drops: &Arc<AtomicUsize>,
        armed: &Arc<AtomicBool>,
        hashed: &Arc<AtomicBool>,
        drops_seen_at_first_hash: &Arc<AtomicUsize>,
    ) -> Self {
        Self {
            value,
            leftover_drops: Arc::clone(leftover_drops),
            armed: Arc::clone(armed),
            hashed: Arc::clone(hashed),
            drops_seen_at_first_hash: Arc::clone(drops_seen_at_first_hash),
        }
    }
}

impl Clone for TracedKey {
    fn clone(&self) -> Self {
        Self {
            value: self.value,
            leftover_drops: Arc::clone(&self.leftover_drops),
            armed: Arc::clone(&self.armed),
            hashed: Arc::clone(&self.hashed),
            drops_seen_at_first_hash: Arc::clone(&self.drops_seen_at_first_hash),
        }
    }
}

impl PartialEq for TracedKey {
    fn eq(&self, other: &Self) -> bool {
        self.value == other.value
    }
}

impl Eq for TracedKey {}

impl Hash for TracedKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        if self.armed.load(Ordering::SeqCst) && !self.hashed.swap(true, Ordering::SeqCst) {
            self.drops_seen_at_first_hash
                .store(self.leftover_drops.load(Ordering::SeqCst), Ordering::SeqCst);
        }
        self.value.hash(state);
    }
}

#[test]
fn a_leftover_is_fully_dropped_before_the_next_batchs_first_hash() {
    const LEN: usize = 8;
    let leftover_drops = Arc::new(AtomicUsize::new(0));
    let leftover_armed = Arc::new(AtomicBool::new(false));
    let hash_armed = Arc::new(AtomicBool::new(false));
    let hashed = Arc::new(AtomicBool::new(false));
    let drops_seen_at_first_hash = Arc::new(AtomicUsize::new(usize::MAX));

    let key = |i: usize| {
        TracedKey::new(
            u64::try_from(i).expect("test size fits u64"),
            &leftover_drops,
            &hash_armed,
            &hashed,
            &drops_seen_at_first_hash,
        )
    };
    let original_value = || PanicOnFirstDrop {
        drops: Arc::clone(&leftover_drops),
        armed: Arc::clone(&leftover_armed),
    };

    let mut map: ChampMap<TracedKey, PanicOnFirstDrop> =
        ChampMap::build_from_iter((0..LEN).map(|i| (key(i), original_value())));

    // Overwrite every key with the first displaced drop panicking, stranding
    // the other `LEN - 1` original values in the entry buffer.
    leftover_armed.store(true, Ordering::SeqCst);
    let stranding = catch_unwind(AssertUnwindSafe(|| {
        map.batch_extend((0..LEN).map(|i| (key(i), PanicOnFirstDrop::silent())));
    }));
    leftover_armed.store(false, Ordering::SeqCst);
    assert!(stranding.is_err(), "the first displaced drop panics");
    assert_eq!(
        map.displaced_len(),
        LEN - 1,
        "every displaced value but the first stays buffered"
    );
    assert_eq!(
        leftover_drops.load(Ordering::SeqCst),
        1,
        "only the panicking drop has run so far"
    );

    // A fresh batch, its keys now armed to record the leftover's drop count
    // the moment any of them is first hashed.
    hash_armed.store(true, Ordering::SeqCst);
    map.batch_extend((0..LEN).map(|i| (key(i), PanicOnFirstDrop::silent())));

    assert_eq!(
        map.entry_buffer_len_at_adopt(),
        Some(0),
        "adopt_entries must see the buffer already empty"
    );
    assert!(
        hashed.load(Ordering::SeqCst),
        "the batch's key type must be hashed during preparation"
    );
    assert_eq!(
        drops_seen_at_first_hash.load(Ordering::SeqCst),
        LEN,
        "every leftover value must already be dropped before the batch's first Hash call"
    );
    assert_eq!(
        map.displaced_len(),
        0,
        "this call's own displaced values are drained by its own end-of-call drop"
    );
    assert_eq!(
        map.entry_take_shift_total(),
        0,
        "every take_prepared_entry call stays O(1): none shifts an element, \
         whether or not a leftover ever sat ahead of the adopted batch"
    );
}
