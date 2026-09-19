//! Free lists and the dead-block deque: which arena slots a mutation left
//! unreferenced, when one becomes safe to write again, and how a rollback
//! finds a position live or dead under the version it restores.
//!
//! Whether a position is live under a rollback target is a function of one
//! fact: the target's own place, `t`, on the registry's single sequence
//! line. A block below its arena's checkpoint front cannot be reclaimed by
//! truncation the way a rollback reclaims the suffix above the front: some
//! held checkpoint's saved length may still include the block's position.
//! Whether it actually does depends on when that checkpoint was created
//! relative to the block's own lifetime, not on the checkpoint's saved
//! length alone — a checkpoint created before the block existed restores a
//! prefix a rollback truncates the block away from; one created after the
//! block died can never reach it, however long a prefix it saved. [`die`]
//! and [`try_reuse`](ReuseState::try_reuse) implement exactly that rule.
//!
//! A handle at or above its arena's front when it dies needs none of this:
//! no held checkpoint's saved length reaches that far, so it is free the
//! moment it dies.
//!
//! A position can die, come back live under an earlier rollback, and die
//! again — reusing a slot is exactly this shape, an ordinary revival at the
//! moment the reuse settles. [`die`]'s own `death_seq` alone answers
//! whether a target predates the *current* lifetime, but a position that
//! has already revived at least once carries a second fact — `live_from`,
//! the sequence its current lifetime began at — and, for each earlier
//! lifetime a revival has since closed off, a stretch of sequence numbers
//! [`discard_deaths_after`](ReuseState::discard_deaths_after) must still
//! read as dead: those registered while that earlier lifetime was already
//! over but no rollback had yet found a later one live again. These
//! stretches live apart from the dead deque's own entries, in a table only
//! the rare position with one ever occupies, and are pruned losslessly
//! whenever touched: a future rollback only ever targets a sequence number
//! some currently held checkpoint already carries, so a stretch no held
//! checkpoint's own sequence number falls inside can never be asked about
//! again.
//!
//! A position currently read as live carries the same two facts —
//! `live_from` and its own stretches — in a second table, indexed for a
//! rollback to find every position not live under its own target: one
//! whose `live_from` is later than the target, or whose stretches cover
//! it, returns to the dead deque, its `death_seq` set to the rollback's
//! own moment and a protection window rebuilt from the surviving
//! checkpoints. A position with neither fact recorded reads as live since
//! before any checkpoint existed: exact for one truly allocated that early,
//! and merely conservative for a fresh allocation, whose position no
//! earlier checkpoint's saved length reaches, so a rollback to one such
//! checkpoint truncates it away before the question can arise.
//!
//! Tracking a death or a live position costs bytes of its own — bookkeeping,
//! logically sized entries rather than live data or a container's own
//! reserved capacity — so every addition is checked against one byte budget
//! (see [`die`], [`try_reuse`](ReuseState::try_reuse), and
//! [`ReuseState::trim_to_budget`], which re-applies the same budget after it
//! is lowered): past it, the addition is dropped and the block stays
//! allocated but untracked, exactly as it would without this bookkeeping at
//! all. This is always the same safe direction: `reusable` only ever
//! undercounts `dead`, never overcounts it.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use safe_bump::{Arena, Block, Idx};

use crate::CheckpointArena;
use crate::registry::{Protection, Registry, Seq};

mod claim;
mod gaps;
mod history;
#[cfg(test)]
mod history_tests;
#[cfg(test)]
mod identity_tests;
#[cfg(test)]
mod introspect;
#[cfg(test)]
pub(in crate::arena) mod regimes;
#[cfg(test)]
mod sweep_tests;
#[cfg(test)]
mod tests;
mod trim;

use gaps::{DeadGaps, dead_gaps_bytes, live_entry_bytes};
use history::{LiveEntry, SweepLap};
#[cfg(test)]
use regimes::{REGIME_COUNT, Regime};

/// A capability naming one already-allocated slot ([`Idx`]) or a contiguous
/// run of them (a [`Block`]).
pub(super) trait Handle: Copy {
    /// The arena element type the handle names.
    type Item;

    /// Number of slots the handle covers.
    fn width(self) -> usize;

    /// One slot of the handle, valid exactly when the whole handle is:
    /// every slot of a block was allocated together under one stamp, so
    /// checking the first stands for checking them all.
    fn probe(self) -> Idx<Self::Item>;
}

impl<T> Handle for Idx<T> {
    type Item = T;

    fn width(self) -> usize {
        1
    }

    fn probe(self) -> Self {
        self
    }
}

impl<T> Handle for Block<T> {
    type Item = T;

    fn width(self) -> usize {
        self.len()
    }

    fn probe(self) -> Idx<T> {
        self.first()
            .expect("a dead or free block handle is never empty")
    }
}

/// Sequence numbers naming the checkpoints held around a block's death: the
/// oldest and newest one whose saved length reached its position, and the
/// registry's next sequence number at that moment (see [`DeadBlock`]).
type DeathWindow = (Seq, Seq, Seq);

/// Where a handle joining the dead deque belongs among the entries already
/// holding its own `death_seq` — the deque's nondecreasing order leaves
/// that one choice open, and the two callers of
/// [`push_dead_ordered`](ReuseState::push_dead_ordered) want opposite ends
/// of it.
#[derive(Clone, Copy)]
enum AmongEqualDeaths {
    /// Ahead of them, which for a claim returning unclaimed is exactly
    /// where [`try_reuse`](ReuseState::try_reuse) found it: at the front of
    /// the round it was inspected in, reachable again by the next call's
    /// own bounded inspection.
    Ahead,
    /// Behind them, which for an entry a rollback rebuilt is the back of
    /// the deque: it died at that rollback's own moment, at or past every
    /// death already recorded, so nothing has to move to make room.
    Behind,
}

/// A dead handle still possibly reachable from a held checkpoint's version.
/// Carries no stretch table of its own — see [`ReuseState::dead_gaps`],
/// keyed the same way, for the rare entry that needs one.
struct DeadBlock<H> {
    handle: H,
    /// Sequence number of the oldest held checkpoint, at the moment this
    /// block died, whose saved length exceeded the block's position.
    first: Seq,
    /// Sequence number of the newest held checkpoint at the same moment.
    last: Seq,
    /// The registry's next sequence number at the moment this block died:
    /// every checkpoint created afterward has a sequence number at or
    /// beyond this value, and every one held at the time of death has a
    /// smaller one.
    death_seq: Seq,
    /// The registry's next sequence number at the moment this position last
    /// became part of the live trie, continuously (modulo its own entry in
    /// [`ReuseState::dead_gaps`]), up to `death_seq`: zero for a position
    /// that has never been anything but freshly allocated, or the target of
    /// a rollback that found this exact position still reachable from the
    /// checkpoint it restored.
    live_from: Seq,
}

/// A handle [`try_reuse`](ReuseState::try_reuse) removed from the free list
/// or the dead deque, on loan to the plan that claimed it until that plan
/// either commits, settling the claim into `live_history` with
/// [`ReuseState::settle_claim`], or discards, returning the handle to
/// exactly where it came from with [`ReuseState::restore_claim`].
///
/// Discarding undoes the claim itself: the
/// [`reusable`](crate::MemoryReport::reusable) and
/// [`allocated`](crate::MemoryReport::allocated) slots a memory report
/// counts end exactly where they started. It does not undo [`try_reuse`]'s
/// own reclassification of the other candidates it inspected in the same
/// call — a still-dead one promoted to the free list, or a still-protected
/// one moved to the deferred deque — since neither one is this claim.
#[derive(Clone)]
pub(super) struct Claim<H> {
    handle: H,
    /// `None` when claimed from the free list, having died with no held
    /// checkpoint reaching its position; `Some` with the window that
    /// protected it at its original death, paired with that death's own
    /// `live_from` and stretch table, when claimed from the dead deque.
    window: Option<(DeathWindow, Seq, DeadGaps)>,
}

impl<H: Handle> Claim<H> {
    /// The claimed handle, for the caller's own plan to write into.
    pub(super) const fn handle(&self) -> H {
        self.handle
    }
}

/// Per-arena bookkeeping of handles no longer reachable from the live trie,
/// and of positions this state itself still needs to tell a future rollback
/// apart from one another.
pub(super) struct ReuseState<H: Handle> {
    /// Handles possibly still protected by a held checkpoint, nondecreasing
    /// `death_seq` from front to back: [`try_reuse`] always inspects from
    /// here, and a fresh death always joins the back, newer than anything
    /// already inspected this round.
    dead: VecDeque<DeadBlock<H>>,
    /// Candidates [`try_reuse`] has already inspected this round and found
    /// still protected, in the same nondecreasing `death_seq` order it met
    /// them in: swapped into `dead` once `dead` itself runs out, starting
    /// the next round.
    deferred: VecDeque<DeadBlock<H>>,
    /// Handles free for immediate reuse, grouped by width, most recently
    /// freed last. An emptied width key can stay mapped to an empty `Vec`
    /// until `empty_free_buckets` exceeds `EMPTY_BUCKET_RETENTION`.
    free: BTreeMap<usize, Vec<H>>,
    /// Count of keys in `free` currently mapped to an empty `Vec`: lets
    /// [`try_reuse`] decide when to sweep them out without scanning `free`
    /// itself. Updated wherever a pop empties a bucket, a push fills one back
    /// in, or [`trim_to_budget`](Self::trim_to_budget) removes one that was
    /// already empty.
    empty_free_buckets: usize,
    /// Out-of-line stretch tables for the rare dead or deferred entry that
    /// carries one, keyed by the same stamped `Idx` its own [`DeadBlock`]
    /// uses: most positions never revive even once, so most `DeadBlock`s
    /// never need a row here at all.
    dead_gaps: BTreeMap<Idx<H::Item>, DeadGaps>,
    /// Positions this state currently reads as part of the live trie whose
    /// alive stretch is not simply "since before any checkpoint existed":
    /// written when a reuse settles (live from that exact moment, with no
    /// stretches of its own) or when a rollback finds a dead position live
    /// again (that position's own `live_from` and stretch table carried
    /// forward, with the lifetime the rollback just closed folded in).
    /// Consulted and removed by the next [`die`](Self::die) of the same
    /// position, and re-examined by every later rollback in turn: a
    /// position read as live under one target is not, in general, live
    /// under a different one.
    ///
    /// Keyed by the stamped `Idx` the entry names rather than a bare slot
    /// number, so a slot a later truncation and regrowth reuses under a
    /// fresh stamp can never dequeue an entry left behind by an earlier,
    /// unrelated generation at the same position.
    live_history: BTreeMap<Idx<H::Item>, LiveEntry<H>>,
    /// The same membership as `live_history`, grouped by `live_from` and,
    /// inside one `live_from`, in the order an `Idx` itself imposes — slot
    /// first, then the stamp telling two generations of one slot apart — so
    /// a rollback can find every position whose `live_from` is later than
    /// its own target with one range query over the outer map, inserting or
    /// removing within one `live_from` costs O(log n) rather than a walk of
    /// the whole group, and [`sweep`](Self::sweep) has one order to resume
    /// its own walk in.
    ///
    /// Keyed by the same stamped `Idx` `live_history` itself is keyed by, so
    /// an index entry and the record it names are one record: a slot a
    /// truncation and a later regrowth hand out again files an entry of its
    /// own rather than taking over the entry of the generation before it.
    live_from_index: BTreeMap<Seq, BTreeSet<Idx<H::Item>>>,
    /// The positions in `live_history` currently carrying a nonempty
    /// stretch table: checked individually by a rollback, rather than
    /// scanned for, since most positions in `live_history` never accumulate
    /// one.
    gapped: BTreeSet<Idx<H::Item>>,
    /// The release epoch the stretches `gapped` names were last pruned at,
    /// so a rollback that follows another at one epoch asks the registry
    /// nothing about them again: a stretch loses its audience only when a
    /// checkpoint leaves the held list, and every stretch filed since that
    /// pruning was pruned as it was filed.
    gapped_pruned_epoch: Option<u64>,
    /// Where [`sweep`](Self::sweep) stands in its walk of `live_history`:
    /// the record it last examined, so the next call resumes after it
    /// rather than starting from the front — a record a held checkpoint
    /// still legitimately needs must not be able to block every record
    /// behind it from ever being examined, and a group larger than one step
    /// must be crossed a step at a time — together with what the current
    /// lap of that walk has already proved.
    sweep: SweepLap<H::Item>,
    /// Running total [`tracking_bytes`](Self::tracking_bytes) returns:
    /// updated by the same amount as `dead`, `deferred`, `free`,
    /// `dead_gaps` or `live_history` on every push, pop or removal, so
    /// reading it costs none of them a walk.
    tracked_bytes: usize,
    /// Dead entries [`discard_deaths_after`](Self::discard_deaths_after) has
    /// popped so far, summed over every call: the oracle a test checks
    /// against how many a rollback should need to visit, never read by
    /// production code.
    #[cfg(test)]
    discard_visited: u64,
    /// `live_history` entries a rollback reconcile has examined so far —
    /// candidates for demotion, whether or not it actually moved any of
    /// them back to the dead deque — summed over every call: the oracle a
    /// test checks stays a small constant per rollback rather than growing
    /// with the table.
    #[cfg(test)]
    reconcile_visited: u64,
    /// Records [`sweep`](Self::sweep) has examined so far, summed over
    /// every call: the oracle a test checks against how much work one
    /// sweep step actually does.
    #[cfg(test)]
    sweep_visits: u64,
    /// Entries an ordered reinsertion into the dead deque has had to shift
    /// along to keep the deque's nondecreasing order, summed over every
    /// call: the oracle a test checks against how much a reinsertion
    /// actually moves.
    #[cfg(test)]
    ordered_insert_moves: u64,
    /// Additions this state has turned away for exceeding `budget`, summed
    /// over every call: the oracle a test checks a randomized schedule's
    /// own accounting against, since a budget-driven refusal is the one
    /// case an otherwise-exact model must allow to undercount.
    #[cfg(test)]
    budget_evictions: u64,
    /// Visits to each named [`Regime`] this state's own branches can enter,
    /// summed over every call since construction: the oracle a test checks
    /// a randomized schedule actually reaches every one of them, not just
    /// some.
    #[cfg(test)]
    regime_counts: [u64; REGIME_COUNT],
}

/// Candidates [`try_reuse`](ReuseState::try_reuse) inspects at the head of
/// the dead deque before giving up and asking the caller to allocate fresh.
///
/// Each inspection costs one registry probe, and a candidate found still
/// protected moves to the deferred deque, so this width trades probes per
/// allocation against reuse found behind a run of protected candidates. A
/// checkpoint held only briefly, then released once a new one takes its
/// place, leaves recent deaths at the head of the deque, still protected by
/// whichever checkpoint is current; a width of one or two keeps finding
/// those without ever reaching an older, already free candidate behind
/// them. A checkpoint held for a long time is the opposite case: every
/// death it protects stays a candidate for as long as it is held, the
/// deferred deque hands all of them back whenever the dead deque runs
/// empty, and each allocation spends part of this width on them again, so
/// claimable candidates behind them can go uninspected. On a build of
/// 100 000 keys, a checkpoint held from there on, and 300 further windows
/// of 1000 inserts under a second, rolling checkpoint, this width leaves
/// (3 143, 17, 813) claimable node, entry and child candidates uninspected
/// and allocates 8.6 % more entry slots than a width of 64 does; measured
/// on one host. The cost is bounded by what the held checkpoint protects,
/// and it only ever delays reuse.
const DEAD_INSPECTION_BUDGET: usize = 8;

impl<H: Handle> ReuseState<H> {
    pub(super) const fn new() -> Self {
        Self {
            dead: VecDeque::new(),
            deferred: VecDeque::new(),
            free: BTreeMap::new(),
            empty_free_buckets: 0,
            dead_gaps: BTreeMap::new(),
            live_history: BTreeMap::new(),
            live_from_index: BTreeMap::new(),
            gapped: BTreeSet::new(),
            gapped_pruned_epoch: None,
            sweep: SweepLap::new(),
            tracked_bytes: 0,
            #[cfg(test)]
            discard_visited: 0,
            #[cfg(test)]
            reconcile_visited: 0,
            #[cfg(test)]
            sweep_visits: 0,
            #[cfg(test)]
            ordered_insert_moves: 0,
            #[cfg(test)]
            budget_evictions: 0,
            #[cfg(test)]
            regime_counts: [0; REGIME_COUNT],
        }
    }

    /// Logical bookkeeping payload this state holds: the dead deque, the
    /// free lists, the stretch tables and `live_history`, each counted at
    /// one entry's logical size times how many are held. This is the
    /// entries themselves, not a container's own reserved capacity, which
    /// can exceed it, and not heap payloads inside `H` itself, if any,
    /// which belong to the arena rather than to this count. O(1):
    /// `tracked_bytes` is kept current by every push, pop and removal below
    /// rather than summed here.
    pub(super) const fn tracking_bytes(&self) -> usize {
        self.tracked_bytes
    }

    /// Removes and returns `probe`'s own stretch table, if any, crediting
    /// its bytes back.
    fn take_dead_gaps(&mut self, probe: Idx<H::Item>) -> DeadGaps {
        match self.dead_gaps.remove(&probe) {
            Some(gaps) => {
                self.tracked_bytes -= dead_gaps_bytes::<H>(gaps.len());
                gaps
            }
            None => DeadGaps::none(),
        }
    }

    /// Records `probe`'s own nonempty stretch table, unless doing so would
    /// push this state's tracking bytes past `budget` — the same safe
    /// direction as every other addition: a position dropped here is read
    /// as live across a stretch of history it did not actually cross,
    /// never the reverse.
    fn set_dead_gaps(&mut self, probe: Idx<H::Item>, gaps: DeadGaps, budget: usize) {
        debug_assert!(!gaps.is_empty(), "an empty stretch table needs no row");
        let cost = dead_gaps_bytes::<H>(gaps.len());
        if self.tracked_bytes + cost > budget {
            #[cfg(test)]
            {
                self.budget_evictions += 1;
                self.note(Regime::RefusedDeadGaps);
            }
            return;
        }
        self.dead_gaps.insert(probe, gaps);
        self.tracked_bytes += cost;
    }

    /// Records `handle` as dead, protected by the checkpoints in
    /// `protection`'s own window `(first, last, death_seq)` (see
    /// [`DeadBlock`]), or, when that window is `None`, free at once: the
    /// handle's position was already at or beyond its arena's front, so no
    /// held checkpoint's saved length reaches it.
    ///
    /// Consumes this position's own `live_history` entry, if any, into the
    /// new `DeadBlock`'s `live_from` and stretch table: a position
    /// [`discard_deaths_after`](Self::discard_deaths_after) found live
    /// again has been live, continuously, since the recorded `live_from`,
    /// modulo the stretches it carries. A position with no such entry has
    /// been live since before any checkpoint existed, with no stretches.
    ///
    /// Also runs one step of [`sweep`](Self::sweep) over `live_history`, the
    /// same incremental step [`settle_claim`](Self::settle_claim) runs: a
    /// workload that never rolls back still wants `live_history` bounded by
    /// how much of it a held checkpoint could still ask about, not by
    /// however many reuses have ever settled. `protection` carries the
    /// release epoch that step needs beside the window itself, both read
    /// from one look at the registry.
    pub(super) fn die(
        &mut self,
        handle: H,
        protection: Protection,
        arena: CheckpointArena,
        registry: Option<&Registry>,
        budget: usize,
    ) {
        let Protection { window, epoch } = protection;
        #[cfg(test)]
        let had_record = self.live_history.contains_key(&handle.probe());
        let (live_from, gaps) = self
            .live_history_remove(handle.probe())
            .map_or((Seq(0), DeadGaps::none()), |(_, live_from, gaps)| {
                (live_from, gaps)
            });
        #[cfg(test)]
        match (window, had_record) {
            (None, false) => self.note(Regime::DiesFreeNoRecord),
            (None, true) => self.note(Regime::DiesFreeWithRecord),
            (Some(_), false) => self.note(Regime::DiesProtectedNoRecord),
            (Some(_), true) => self.note(Regime::DiesProtectedWithRecord),
        }
        match window {
            None => self.push_free(handle, budget),
            Some(window) => self.push_dead(handle, window, live_from, gaps, budget),
        }
        self.sweep(arena, registry, epoch);
    }

    /// Total slots held dead or free that are still part of `arena`: a
    /// rollback can truncate away a slot this state has not yet visited to
    /// notice, and such a stale entry is no longer allocated at all, so it
    /// does not belong in the count. What remains is exactly the slack
    /// [`MemoryReport::reusable`](crate::MemoryReport::reusable) reports for
    /// this arena.
    pub(super) fn reusable_slots(&self, arena: &Arena<H::Item>) -> usize {
        let dead: usize = self
            .dead
            .iter()
            .chain(self.deferred.iter())
            .filter(|d| arena.is_valid(d.handle.probe()))
            .map(|d| d.handle.width())
            .sum();
        let free: usize = self
            .free
            .values()
            .flatten()
            .filter(|h| arena.is_valid(h.probe()))
            .map(|h| h.width())
            .sum();
        dead + free
    }
}
