//! A rollback must not destroy cleanup debt held in the entry buffer in
//! bulk. `enforce_scratch_retention` resets every plan-proportional scratch
//! buffer once their combined capacity crosses the retained-scratch
//! ceiling, and used to reset the entry buffer unconditionally along with
//! the rest — even while it still held values an earlier interrupted
//! cleanup left behind, destroying every one of them in the same drop call
//! instead of one at a time. A destructor that panics partway through that
//! bulk drop then runs the rest of the values while its own panic unwinds.
//!
//! `try_rollback` also skipped `drop_displaced` entirely, unlike every
//! other mutating path, so a rollback was the one place
//! `enforce_scratch_retention` ever ran against a buffer nothing had tried
//! to drain first.

use std::hash::{Hash, Hasher};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::{ChampMap, MemoryPolicy};

/// A value that counts every drop, counts every drop that runs while a
/// panic is already unwinding, and panics on drop while a shared budget of
/// panics remains, consuming one unit per panic. Values that share the same
/// budget stand in for one interrupted cleanup pass: whichever of them
/// `drop_displaced` happens to reach first consumes the unit and panics,
/// halting the pass immediately and leaving the rest of the group behind —
/// so the outcome does not depend on the trie's own internal processing
/// order. Cloning a value — the map's own machinery may do this to keep a
/// survivor reachable while it builds a replacement — counts as building
/// one more, since the clone is a distinct value with its own drop to
/// account for, sharing every counter of the value it was cloned from.
struct Tracked {
    drops: Arc<AtomicUsize>,
    during_unwind: Arc<AtomicUsize>,
    constructed: Arc<AtomicUsize>,
    panics_left: Arc<AtomicUsize>,
}

impl Clone for Tracked {
    fn clone(&self) -> Self {
        self.constructed.fetch_add(1, Ordering::SeqCst);
        Self {
            drops: Arc::clone(&self.drops),
            during_unwind: Arc::clone(&self.during_unwind),
            constructed: Arc::clone(&self.constructed),
            panics_left: Arc::new(AtomicUsize::new(0)),
        }
    }
}

impl Hash for Tracked {
    fn hash<H: Hasher>(&self, _state: &mut H) {}
}

impl Drop for Tracked {
    fn drop(&mut self) {
        self.drops.fetch_add(1, Ordering::SeqCst);
        if std::thread::panicking() {
            self.during_unwind.fetch_add(1, Ordering::SeqCst);
            return;
        }
        if self.panics_left.load(Ordering::SeqCst) > 0 {
            self.panics_left.fetch_sub(1, Ordering::SeqCst);
            panic!("injected drop panic");
        }
    }
}

/// Shared counters one scenario tracks from construction to the final
/// check: every value built anywhere in the scenario counts once here, so
/// the end can assert every one of them was eventually dropped exactly
/// once, and never while a panic unwound.
struct Counters {
    drops: Arc<AtomicUsize>,
    during_unwind: Arc<AtomicUsize>,
    constructed: Arc<AtomicUsize>,
}

impl Counters {
    fn new() -> Self {
        Self {
            drops: Arc::new(AtomicUsize::new(0)),
            during_unwind: Arc::new(AtomicUsize::new(0)),
            constructed: Arc::new(AtomicUsize::new(0)),
        }
    }

    /// A value sharing `budget`'s panic count.
    fn sharing(&self, budget: &Arc<AtomicUsize>) -> Tracked {
        self.constructed.fetch_add(1, Ordering::SeqCst);
        Tracked {
            drops: Arc::clone(&self.drops),
            during_unwind: Arc::clone(&self.during_unwind),
            constructed: Arc::clone(&self.constructed),
            panics_left: Arc::clone(budget),
        }
    }

    /// A value that never panics on drop.
    fn calm(&self) -> Tracked {
        self.sharing(&Arc::new(AtomicUsize::new(0)))
    }

    /// Asserts every value built through this scenario has by now been
    /// dropped exactly once, and never while a panic unwound.
    fn assert_fully_and_cleanly_dropped(&self) {
        assert_eq!(
            self.during_unwind.load(Ordering::SeqCst),
            0,
            "a value was destroyed while a panic unwound"
        );
        assert_eq!(
            self.drops.load(Ordering::SeqCst),
            self.constructed.load(Ordering::SeqCst),
            "every value must be dropped exactly once by the end"
        );
    }
}

/// Fills `map` (assumed empty) with keys `0..len` sharing one panic budget,
/// then interrupts cleanup `1 + extra_rounds` times total: once via a batch
/// overwrite with calm replacement values — `extra_rounds == 0` names this
/// case, debt left by `batch_extend` alone — then once per further plain
/// `insert` of a brand-new key, each such round the case of debt left by
/// `insert` instead. Each interruption consumes exactly one budget unit and
/// destroys exactly one of the original values — whichever `drop_displaced`
/// reaches first — leaving `len - 1 - extra_rounds` of them stranded in the
/// entry buffer, regardless of the trie's own internal processing order. One
/// more unit of budget is left armed, shared by every value still stranded,
/// so the caller's own next interruption of the buffer is deterministic
/// too, rather than only ever draining a buffer nothing can panic on
/// anymore.
fn strand_debt(map: &mut ChampMap<u64, Tracked>, counters: &Counters, len: u64, extra_rounds: u64) {
    assert!(extra_rounds < len);
    let budget = Arc::new(AtomicUsize::new(
        usize::try_from(2 + extra_rounds).expect("test-sized length fits usize"),
    ));
    // Nothing exists yet to overwrite, so this fill cannot itself displace
    // anything or panic.
    map.batch_extend((0..len).map(|key| (key, counters.sharing(&budget))));

    let overwrite = catch_unwind(AssertUnwindSafe(|| {
        map.batch_extend((0..len).map(|key| (key, counters.calm())));
    }));
    assert!(
        overwrite.is_err(),
        "the shared panic budget strands the batch's own debt"
    );

    for round in 0..extra_rounds {
        let key = len + 5000 + round;
        let attempt = catch_unwind(AssertUnwindSafe(|| {
            map.insert(key, counters.calm());
        }));
        assert!(attempt.is_err(), "round {round} strands one more value");
    }

    let expected = usize::try_from(len - 1 - extra_rounds).expect("test-sized length fits usize");
    assert_eq!(
        map.displaced_len(),
        expected,
        "unexpected stranded debt count"
    );
}

/// The witness at the heart of this file: overwriting every key of an
/// eight-entry map, sharing two units of panic budget, strands seven values
/// behind one more still-armed unit once the first one popped consumes the
/// other. A rollback that follows must not destroy that debt in bulk while
/// trimming scratch capacity down to the zero ceiling: whichever one of the
/// seven the rollback's own cleanup eventually reaches consumes the last
/// unit and panics, but the other six must stay behind exactly as
/// `drop_displaced` always leaves a destructor's siblings, not be swept
/// away in the same drop call. At the identity this fails: the un-drained
/// buffer is replaced by a fresh one in a single drop call, which runs
/// every remaining destructor while the still-armed value's panic unwinds,
/// and leaves nothing behind afterward.
#[test]
fn rollback_does_not_bulk_drop_cleanup_debt_from_a_batch() {
    const LEN: u64 = 8;
    let counters = Counters::new();
    let mut map: ChampMap<u64, Tracked> = ChampMap::new();
    map.set_memory_policy(MemoryPolicy::new().with_retained_scratch_bytes(0));

    let budget = Arc::new(AtomicUsize::new(2));
    map.batch_extend((0..LEN).map(|key| (key, counters.sharing(&budget))));
    let overwrite = catch_unwind(AssertUnwindSafe(|| {
        map.batch_extend((0..LEN).map(|key| (key, counters.calm())));
    }));
    assert!(overwrite.is_err(), "the first popped value panics on drop");
    assert_eq!(
        map.displaced_len(),
        7,
        "seven original values are stranded, one more panic still armed"
    );

    let cp = map.checkpoint();
    let rollback = catch_unwind(AssertUnwindSafe(|| map.rollback(cp)));
    assert!(
        rollback.is_err(),
        "the one remaining armed value panics somewhere in this rollback"
    );
    assert_eq!(
        counters.during_unwind.load(Ordering::SeqCst),
        0,
        "a value waiting in the cleanup buffer was destroyed while a panic unwound"
    );
    assert_eq!(
        map.displaced_len(),
        6,
        "only the value whose own turn came up is gone; the rest stay stranded, not bulk-dropped"
    );
}

/// One matrix cell: strand debt via a batch overwrite, shrink it further by
/// `extra_rounds` separate interrupted inserts, then roll back — to a
/// checkpoint taken before any of this scenario's own keys existed when
/// `truncate_suffix` is set, so the rollback must also truncate the whole
/// arena suffix those keys occupy, or to one taken right after the debt
/// exists otherwise, a no-op truncation. `strand_debt` leaves one more unit
/// of panic budget armed, shared by whatever it stranded, so — unless
/// nothing was left to strand at all — the rollback's own cleanup pass
/// consumes exactly one more of it and panics; the rest must still not be
/// bulk-dropped alongside it, and must drain cleanly on the next mutation.
fn assert_batch_debt_survives_rollback(
    len: u64,
    extra_rounds: u64,
    retained: usize,
    truncate_suffix: bool,
) {
    let counters = Counters::new();
    let mut map: ChampMap<u64, Tracked> = ChampMap::new();
    map.set_memory_policy(MemoryPolicy::new().with_retained_scratch_bytes(retained));
    // Taken before any key exists: still valid however much unrelated
    // content later work adds above it, and rolling back to it truncates
    // that content in full — a real, non-trivial truncated suffix.
    let genesis = truncate_suffix.then(|| map.checkpoint());

    strand_debt(&mut map, &counters, len, extra_rounds);
    let before = usize::try_from(len - 1 - extra_rounds).expect("test-sized length fits usize");
    assert_eq!(map.displaced_len(), before);

    let target = genesis.unwrap_or_else(|| map.checkpoint());
    let rollback = catch_unwind(AssertUnwindSafe(|| map.rollback(target)));
    let after = if before == 0 {
        // Nothing was left to strand, so the still-armed unit has nothing
        // left to consume: the rollback's own cleanup finds an already-empty
        // buffer and returns normally.
        assert!(
            rollback.is_ok(),
            "rollback itself must not panic in this cell"
        );
        0
    } else {
        // Every remaining value shares the one still-armed unit, so
        // whichever one the rollback's own cleanup reaches first panics.
        assert!(
            rollback.is_err(),
            "the one remaining armed value panics somewhere in this rollback"
        );
        before - 1
    };
    assert_eq!(
        map.displaced_len(),
        after,
        "rollback must not destroy cleanup debt in bulk"
    );
    assert_eq!(
        counters.during_unwind.load(Ordering::SeqCst),
        0,
        "no value was destroyed while a panic unwound"
    );

    // A further drop_displaced path (the next insert) drains what remains.
    map.insert(len + 1000, counters.calm());
    assert_eq!(
        map.displaced_len(),
        0,
        "the next mutation's own cleanup drains the remaining debt"
    );

    drop(map);
    counters.assert_fully_and_cleanly_dropped();
}

#[test]
fn batch_debt_survives_rollback_at_every_stranded_position() {
    // `extra_rounds == 0` is debt left by `batch_extend` alone; every
    // higher round is debt a further plain `insert` leaves instead, down
    // to the last position where nothing remains at all.
    const LEN: u64 = 8;
    for extra_rounds in 0..LEN {
        for truncate_suffix in [false, true] {
            assert_batch_debt_survives_rollback(LEN, extra_rounds, 0, truncate_suffix);
        }
    }
}

#[test]
fn debt_survives_rollback_under_the_default_ceiling_after_a_large_batch() {
    // Large enough that the entry buffer's own capacity alone crosses the
    // default one-mebibyte retained-scratch ceiling, so the same reset
    // branch fires without lowering the ceiling by hand.
    const LEN: u64 = 60_000;
    // `extra_rounds` 0 and 1 cover debt left by the batch alone and debt a
    // further plain `insert` leaves instead.
    for extra_rounds in [0, 1] {
        for truncate_suffix in [false, true] {
            assert_batch_debt_survives_rollback(
                LEN,
                extra_rounds,
                MemoryPolicy::new().retained_scratch_bytes,
                truncate_suffix,
            );
        }
    }
}
