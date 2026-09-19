//! What a panicking destructor may take with it. A value the map still owes
//! a destructor to is cleanup debt, and debt is destroyed one value at a
//! time: the first destructor that panics leaves every other value right
//! where it was, for a later call to finish. A container emptied in bulk
//! breaks exactly that rule — the destructors of everything after the
//! panicking one run while its panic unwinds, and a second panic there
//! aborts the process.
//!
//! Every value here counts its own destruction and whether it ran while
//! another panic was unwinding, and records it rather than panicking a
//! second time, so a run that would abort in the wild is observable instead.

use std::hash::{Hash, Hasher};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use crate::ChampMap;

use super::discard_plan_order::{ForcedKey, fragment_buckets};

/// What one run's values and panic payloads record between them.
#[derive(Default)]
struct Ledger {
    values_made: AtomicUsize,
    values_dropped: AtomicUsize,
    values_during_unwind: AtomicUsize,
    markers_dropped: AtomicUsize,
    markers_during_unwind: AtomicUsize,
}

impl Ledger {
    fn new() -> Arc<Self> {
        Arc::new(Self::default())
    }

    fn values_during_unwind(&self) -> usize {
        self.values_during_unwind.load(Ordering::SeqCst)
    }

    /// Values made and values destroyed so far, which must agree once
    /// nothing holds a value any more.
    fn values(&self) -> (usize, usize) {
        (
            self.values_made.load(Ordering::SeqCst),
            self.values_dropped.load(Ordering::SeqCst),
        )
    }
}

/// The payload of an injected panic, carrying a destructor of its own.
struct Marker(Arc<Ledger>);

impl Drop for Marker {
    fn drop(&mut self) {
        self.0.markers_dropped.fetch_add(1, Ordering::SeqCst);
        if std::thread::panicking() {
            self.0.markers_during_unwind.fetch_add(1, Ordering::SeqCst);
        }
    }
}

/// A value that can be armed to panic once when it is cloned — with a
/// [`Marker`] as the panic payload — and, independently, once when it is
/// destroyed.
struct Tracked {
    ledger: Arc<Ledger>,
    armed_clone: Arc<AtomicBool>,
    armed_drop: Arc<AtomicBool>,
}

impl Tracked {
    fn new(ledger: &Arc<Ledger>) -> Self {
        ledger.values_made.fetch_add(1, Ordering::SeqCst);
        Self {
            ledger: Arc::clone(ledger),
            armed_clone: Arc::new(AtomicBool::new(false)),
            armed_drop: Arc::new(AtomicBool::new(false)),
        }
    }

    fn arm_clone(&self) -> Arc<AtomicBool> {
        Arc::clone(&self.armed_clone)
    }

    fn arm_drop(&self) -> Arc<AtomicBool> {
        Arc::clone(&self.armed_drop)
    }
}

impl Clone for Tracked {
    fn clone(&self) -> Self {
        if self.armed_clone.swap(false, Ordering::SeqCst) {
            std::panic::panic_any(Marker(Arc::clone(&self.ledger)));
        }
        Self::new(&self.ledger)
    }
}

impl Hash for Tracked {
    fn hash<H: Hasher>(&self, _state: &mut H) {}
}

impl Drop for Tracked {
    fn drop(&mut self) {
        self.ledger.values_dropped.fetch_add(1, Ordering::SeqCst);
        if std::thread::panicking() {
            self.ledger
                .values_during_unwind
                .fetch_add(1, Ordering::SeqCst);
            return;
        }
        assert!(
            !self.armed_drop.swap(false, Ordering::SeqCst),
            "injected drop panic"
        );
    }
}

/// Three keys at distinct top-level route-hash fragments, ascending, so all
/// three live side by side as inline entries of one root block.
fn three_inline_keys() -> (ForcedKey, ForcedKey, ForcedKey) {
    let buckets = fragment_buckets(4_096);
    let mut fragments: Vec<u32> = buckets.keys().copied().collect();
    fragments.sort_unstable();
    assert!(
        fragments.len() >= 3,
        "need three distinct top-level fragments within the scan window"
    );
    (
        buckets[&fragments[0]][0].clone(),
        buckets[&fragments[1]][0].clone(),
        buckets[&fragments[2]][0].clone(),
    )
}

/// The state both witnesses below start from: a map whose root block holds
/// three inline entries, a checkpoint covering that block so the next write
/// to it has to copy it, and the third entry's value armed to panic when
/// that copy clones it.
struct Staged {
    map: ChampMap<ForcedKey, Tracked>,
    ledger: Arc<Ledger>,
    first: ForcedKey,
    second: ForcedKey,
    checkpoint: crate::ChampCheckpoint<ForcedKey, Tracked>,
}

fn stage_a_copying_write() -> Staged {
    let (first, second, third) = three_inline_keys();
    let ledger = Ledger::new();
    let mut map: ChampMap<ForcedKey, Tracked> = ChampMap::new();

    let third_value = Tracked::new(&ledger);
    let armed_clone = third_value.arm_clone();
    map.batch_extend([
        (first.clone(), Tracked::new(&ledger)),
        (second.clone(), Tracked::new(&ledger)),
        (third, third_value),
    ]);

    // A held checkpoint covers the root block, so writing two of its three
    // entries copies the block and clones the third entry on the way.
    let checkpoint = map.checkpoint();
    armed_clone.store(true, Ordering::SeqCst);
    Staged {
        map,
        ledger,
        first,
        second,
        checkpoint,
    }
}

/// A plan interrupted between staging its entries for a copied block and
/// allocating that block leaves them staged. Discarding the plan must file
/// them as cleanup debt and destroy them one at a time: emptying the
/// staging buffer in bulk runs the destructor of every entry after the
/// first panicking one while that panic unwinds.
#[test]
fn a_discarded_plan_destroys_its_staged_entries_one_at_a_time() {
    let staged = stage_a_copying_write();
    let mut map = staged.map;
    let ledger = staged.ledger;

    let first_value = Tracked::new(&ledger);
    let armed_drop = first_value.arm_drop();
    armed_drop.store(true, Ordering::SeqCst);

    let interrupted = catch_unwind(AssertUnwindSafe(|| {
        map.batch_extend([
            (staged.first, first_value),
            (staged.second, Tracked::new(&ledger)),
        ]);
    }));
    assert!(
        interrupted.is_err(),
        "copying the root block clones the third entry, whose value panics"
    );
    armed_drop.store(false, Ordering::SeqCst);

    assert_eq!(
        ledger.values_during_unwind(),
        0,
        "a staged entry was destroyed while another entry's destructor panicked"
    );

    drop(staged.checkpoint);
    drop(map);
    let (made, dropped) = ledger.values();
    assert_eq!(made, dropped, "every value must be destroyed exactly once");
}
