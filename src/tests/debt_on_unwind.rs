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

    fn markers(&self) -> (usize, usize) {
        (
            self.markers_dropped.load(Ordering::SeqCst),
            self.markers_during_unwind.load(Ordering::SeqCst),
        )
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
    alive: Arc<AtomicBool>,
}

impl Tracked {
    fn new(ledger: &Arc<Ledger>) -> Self {
        ledger.values_made.fetch_add(1, Ordering::SeqCst);
        Self {
            ledger: Arc::clone(ledger),
            armed_clone: Arc::new(AtomicBool::new(false)),
            armed_drop: Arc::new(AtomicBool::new(false)),
            alive: Arc::new(AtomicBool::new(true)),
        }
    }

    fn arm_clone(&self) -> Arc<AtomicBool> {
        Arc::clone(&self.armed_clone)
    }

    fn arm_drop(&self) -> Arc<AtomicBool> {
        Arc::clone(&self.armed_drop)
    }

    /// Reads `false` once this exact value has been destroyed.
    fn alive(&self) -> Arc<AtomicBool> {
        Arc::clone(&self.alive)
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
        self.alive.store(false, Ordering::SeqCst);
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

/// A plan whose own discarding panics leaves two panics in hand: the one
/// that interrupted the plan and the one its cleanup raised. Only one can
/// continue, and destroying the other while it does would run that
/// payload's destructor during an unwind.
#[test]
fn a_superseded_panic_payload_is_destroyed_outside_the_unwind() {
    let staged = stage_a_copying_write();
    let mut map = staged.map;
    let ledger = staged.ledger;

    // This value is staged for the copied block and armed to panic when the
    // discarded plan destroys it, so discarding panics in its turn and the
    // payload of the clone panic above is superseded.
    let first_value = Tracked::new(&ledger);
    let armed_drop = first_value.arm_drop();
    armed_drop.store(true, Ordering::SeqCst);

    let interrupted = catch_unwind(AssertUnwindSafe(|| {
        map.batch_extend([
            (staged.first, first_value),
            (staged.second, Tracked::new(&ledger)),
        ]);
    }));
    assert!(interrupted.is_err());
    armed_drop.store(false, Ordering::SeqCst);

    let (dropped, during_unwind) = ledger.markers();
    assert_eq!(
        during_unwind, 0,
        "the superseded payload was destroyed while the cleanup's own panic unwound"
    );
    assert_eq!(dropped, 1, "the superseded payload must be destroyed once");

    let report = map.memory_report();
    assert_eq!(
        report.live.nodes + report.reusable.nodes,
        report.allocated.nodes,
        "nodes: live plus reusable must equal allocated"
    );
    assert_eq!(
        report.live.entries + report.reusable.entries,
        report.allocated.entries,
        "entries: live plus reusable must equal allocated"
    );
    assert_eq!(
        report.live.children + report.reusable.children,
        report.allocated.children,
        "children: live plus reusable must equal allocated"
    );

    drop(staged.checkpoint);
    drop(map);
    let (made, dropped) = ledger.values();
    assert_eq!(made, dropped, "every value must be destroyed exactly once");
}

/// Keys of the map the debt witness below builds.
const STRANDED: u64 = 8;

/// A map whose every key has just been overwritten, with the value the
/// drain pops first armed to panic: what it leaves behind is cleanup debt,
/// one value per key that has not been destroyed yet. Returns the map and
/// one arming switch per value still waiting there.
fn map_owing_cleanup_debt(ledger: &Arc<Ledger>) -> (ChampMap<u64, Tracked>, Vec<Arc<AtomicBool>>) {
    let mut map: ChampMap<u64, Tracked> = ChampMap::new();
    let mut values = Vec::new();
    // Every one of these is armed, so whichever the drain reaches first
    // panics there and strands the rest, wherever in the buffer they sit.
    map.batch_extend((0..STRANDED).map(|key| {
        let value = Tracked::new(ledger);
        let arm = value.arm_drop();
        arm.store(true, Ordering::SeqCst);
        values.push((arm, value.alive()));
        (key, value)
    }));

    let overwrite = catch_unwind(AssertUnwindSafe(|| {
        map.batch_extend((0..STRANDED).map(|key| (key, Tracked::new(ledger))));
    }));
    assert!(
        overwrite.is_err(),
        "the first displaced value the drain pops panics"
    );
    for (arm, _) in &values {
        arm.store(false, Ordering::SeqCst);
    }
    let stranded: Vec<Arc<AtomicBool>> = values
        .into_iter()
        .filter(|(_, alive)| alive.load(Ordering::SeqCst))
        .map(|(arm, _)| arm)
        .collect();
    assert_eq!(
        map.displaced_len(),
        stranded.len(),
        "every displaced value but the one that panicked stays as cleanup debt"
    );
    assert!(stranded.len() > 1, "the debt must hold more than one value");
    (map, stranded)
}

/// A whole-map rebuild retires the storage the map was using, cleanup debt
/// and all. The replacement drains that debt only after retired storage has
/// gone away, one value at a time. Checked with every debt position armed to
/// panic without assuming a destructor order.
#[test]
fn a_rebuild_drains_inherited_cleanup_debt_one_value_at_a_time() {
    let positions = {
        let ledger = Ledger::new();
        let (_, arms) = map_owing_cleanup_debt(&ledger);
        arms.len()
    };
    for position in 0..positions {
        let ledger = Ledger::new();
        let (mut map, arms) = map_owing_cleanup_debt(&ledger);
        let owed = arms.len();
        arms[position].store(true, Ordering::SeqCst);

        let rebuilt = catch_unwind(AssertUnwindSafe(|| {
            map.extend_rebuild_whole_map(std::iter::empty());
        }));
        assert!(
            rebuilt.is_err(),
            "position {position}: the armed inherited value must panic while draining"
        );
        assert_eq!(
            ledger.values_during_unwind(),
            0,
            "position {position}: a value owed a destructor was destroyed while a panic unwound"
        );
        assert!(
            map.displaced_len() < owed,
            "position {position}: the panicking drain must remove a value first"
        );

        arms[position].store(false, Ordering::SeqCst);
        map.batch_extend(std::iter::empty());
        assert_eq!(
            map.displaced_len(),
            0,
            "position {position}: a later successful call drains the remainder"
        );
        drop(map);
        let (made, dropped) = ledger.values();
        assert_eq!(
            made, dropped,
            "position {position}: every value must be destroyed exactly once"
        );
    }
}
