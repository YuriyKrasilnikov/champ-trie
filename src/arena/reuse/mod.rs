//! Free lists, the dead-block deque, and the journal of blocks already
//! reused: which arena slots a mutation left unreferenced, when one becomes
//! safe to write again, and how a rollback undoes a reuse that happened
//! after the checkpoint it restores.
//!
//! A block below its arena's checkpoint front cannot be reclaimed by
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
//! Reusing a dead or free handle writes new content into a slot some older,
//! still-held checkpoint's saved length may reach. Rolling back to a
//! checkpoint created before that reuse must undo it — the restored version
//! never asked for the new content — so every reuse is journaled in the
//! order it happened, and [`undo_reuses_after`](ReuseState::undo_reuses_after)
//! replays that journal backward. A handle whose original death postdates
//! the rollback target is simply dropped from the journal: the target's own
//! version already held it live, and the ordinary live-trie count already
//! reports it. Otherwise, once the registry has pruned every checkpoint the
//! rollback discards, a checkpoint that survives with a sequence number at
//! or after the reuse's may still reference the content the reuse wrote, so
//! the handle returns to the dead deque under a window rebuilt from the
//! surviving checkpoints; when none of them reaches that far, the handle
//! returns to the free list regardless of where it came from — no
//! checkpoint held at the moment of its original claim can reappear.
//!
//! A rollback can also find a dead position live again: [`die`]'s own
//! `death_seq` alone answers whether a target predates it, but a position
//! that has already died, revived and died again carries a second fact —
//! `live_from`, the point its current lifetime began — and, for each
//! earlier lifetime a revival has since closed off, a range of targets
//! [`discard_deaths_after`](ReuseState::discard_deaths_after) must still
//! read as dead: those registered while that earlier lifetime was already
//! over but no rollback had yet found a later one live again. Up to two
//! such ranges are kept, oldest first; a third folds in by forgetting the
//! oldest of the two, which can then leave the position dead but untracked
//! rather than restored for a target that names only that forgotten range
//! — the same safe direction `dead_tracking_bytes` already allows, never a
//! wrongly live entry.
//!
//! Tracking a death or a reuse costs bytes of its own — the dead deque, the
//! free lists and the journal are all bookkeeping, logically sized entries
//! rather than live data or the containers' own reserved capacity — so
//! every addition to any of the three is checked against one byte budget
//! (see [`die`], [`try_reuse`](ReuseState::try_reuse), and
//! [`ReuseState::trim_to_budget`], which re-applies the same budget after it
//! is lowered): past it, the addition is dropped and the block stays
//! allocated but untracked, exactly as it would without this bookkeeping at
//! all. This holds however the block would have been tracked — dead,
//! free, or as a completed reuse a rollback could otherwise undo — and is
//! always the same safe direction the model already allows for a
//! truncated-away entry: `reusable` only ever undercounts `dead`, never
//! overcounts it.

use std::collections::{BTreeMap, VecDeque};
use std::mem::size_of;

use safe_bump::{Arena, Block, Idx};

use crate::registry::Seq;

use journal::{ReuseRecord, UndoneReuse};

mod claim;
#[cfg(test)]
mod introspect;
mod journal;
#[cfg(test)]
mod tests;
mod trim;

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

/// Logical byte cost of one entry in a state's `revived` map: the stamped
/// position it names, its own handle (needed to rebuild a dead entry for it
/// without rereading the arena), the sequence it has been live from, and
/// its own dead ranges — the same per-entry accounting
/// [`tracking_bytes`](ReuseState::tracking_bytes) and its budget check
/// already give every other kind of entry.
const fn revived_entry_bytes<H: Handle>() -> usize {
    size_of::<Idx<H::Item>>() + size_of::<(H, Seq, DeadGaps)>()
}

/// Stretches of sequence numbers a rollback target must not read as
/// reaching a position whose current lifetime a revival already restored:
/// each one spans an earlier lifetime's own `death_seq` and the registry's
/// `next_seq()` at the revival that later found a subsequent lifetime live
/// again. A checkpoint registered inside such a stretch was registered
/// while that earlier lifetime was already over but no rollback had yet
/// found the later one, so its own root reaches neither.
///
/// Empty (`(Seq(u64::MAX), Seq(u64::MAX))` in every slot) for a position on
/// its first lifetime. Beyond [`DEAD_GAP_SLOTS`] stretches, folding one more
/// in forgets the oldest already kept to make room: a target naming only a
/// forgotten stretch is then read as reaching the position after all, the
/// same safe direction `dead_tracking_bytes` already allows elsewhere,
/// never a target that truly reaches the position read as one that does
/// not.
#[derive(Clone, Copy, PartialEq, Debug)]
struct DeadGaps {
    /// Oldest stretch first.
    slots: [(Seq, Seq); DEAD_GAP_SLOTS],
}

/// Stretches [`DeadGaps`] keeps at once.
const DEAD_GAP_SLOTS: usize = 2;

impl DeadGaps {
    const EMPTY: (Seq, Seq) = (Seq(u64::MAX), Seq(u64::MAX));

    /// No stretch recorded yet: the state of a position still on its first
    /// lifetime.
    const fn none() -> Self {
        Self {
            slots: [Self::EMPTY; DEAD_GAP_SLOTS],
        }
    }

    /// Whether `target` falls inside any stretch.
    fn contains(self, target: Seq) -> bool {
        self.slots
            .iter()
            .any(|&(start, ceiling)| start <= target && target < ceiling)
    }

    /// Whether two non-empty stretches touch or overlap: their union is then
    /// itself one contiguous stretch, not two.
    fn touches(a: (Seq, Seq), b: (Seq, Seq)) -> bool {
        a != Self::EMPTY && b != Self::EMPTY && a.0 <= b.1 && b.0 <= a.1
    }

    /// Folds a newly closed stretch in. One touching or overlapping an
    /// already-kept stretch extends it in place rather than taking a slot
    /// of its own — the common shape for a position repeatedly found dead
    /// and live again with no checkpoint registered in between, since every
    /// such fold closes a stretch immediately following the newest one
    /// already kept. Otherwise the new stretch takes an empty slot, or,
    /// once every slot already holds one it neither touches, the oldest is
    /// forgotten and every other stretch shifts down to make room for it at
    /// the newest position.
    fn push(mut self, gap: (Seq, Seq)) -> Self {
        for slot in self.slots.iter_mut().rev() {
            if Self::touches(*slot, gap) {
                *slot = (slot.0.min(gap.0), slot.1.max(gap.1));
                return self;
            }
        }
        for slot in &mut self.slots {
            if *slot == Self::EMPTY {
                *slot = gap;
                return self;
            }
        }
        self.slots.rotate_left(1);
        *self.slots.last_mut().expect("DEAD_GAP_SLOTS is nonzero") = gap;
        self
    }
}

/// A dead handle still possibly reachable from a held checkpoint's version.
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
    /// became part of the live trie, continuously, up to `death_seq`: zero
    /// for a position that has never been anything but freshly allocated or
    /// reused through this state's own journal, or the target of a rollback
    /// that found this exact position still reachable from the checkpoint it
    /// restored. A version at or after this point and before `death_seq`
    /// reaches this position; a version before it does not, whether the
    /// position had yet to exist or was already dead under an earlier
    /// lifetime — either way a rollback to it leaves this entry a candidate
    /// for reuse rather than resurrecting it.
    live_from: Seq,
    /// Stretches of sequence numbers no rollback may name and still have
    /// this entry read as live even though `live_from <= target <
    /// death_seq` holds numerically: a position's history can revive more
    /// than once, and `death_seq` and `live_from` alone describe only its
    /// current lifetime, not an earlier one some still-held checkpoint was
    /// registered while it was already over. See [`DeadGaps`].
    gaps: DeadGaps,
}

/// A handle [`try_reuse`](ReuseState::try_reuse) removed from the free list
/// or the dead deque, on loan to the plan that claimed it until that plan
/// either commits, settling the claim into the persistent reuse journal with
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
/// [`dead_tracking_bytes`](crate::MemoryReport::dead_tracking_bytes) can
/// therefore come out of a discarded plan lower than it went in, never
/// higher. Repeating the same failing operation reclassifies up to
/// [`DEAD_INSPECTION_BUDGET`] more candidates per arena each time — except
/// when the operation's own claim keeps matching the same still-eligible
/// candidate: restoring it on every repetition puts it back at the front,
/// where it occupies one of the budget's own inspection slots the next
/// time too, leaving only `DEAD_INSPECTION_BUDGET - 1` fresh candidates
/// examined per repetition in that case. The count stops falling once
/// every candidate that operation can reach has been reclassified: at most
/// `⌈dead entries / (DEAD_INSPECTION_BUDGET - 1)⌉` repetitions for a dead
/// deque of that length.
#[derive(Clone, Copy)]
pub(super) struct Claim<H> {
    handle: H,
    /// `None` when claimed from the free list, having died with no held
    /// checkpoint reaching its position, or from the undone list; `Some`
    /// with the window that protected it at its original death, paired with
    /// that death's own `live_from` and [`DeadGaps`], when claimed from the
    /// dead deque.
    window: Option<(DeathWindow, Seq, DeadGaps)>,
    /// Set when this claim came from the undone list instead of the free
    /// list or the dead deque: the `(reuse_seq, first, last)` to rebuild
    /// the entry there from if the claiming plan discards instead of
    /// committing.
    undone_origin: Option<(Seq, Seq, Seq)>,
}

impl<H: Handle> Claim<H> {
    /// The claimed handle, for the caller's own plan to write into.
    pub(super) const fn handle(&self) -> H {
        self.handle
    }
}

/// Per-arena bookkeeping of handles no longer reachable from the live trie.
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
    /// Handles this state has already handed back to an allocation, oldest
    /// first: [`try_reuse`] always appends, so a rollback undoes the newest
    /// ones first by popping from the back.
    reused: VecDeque<ReuseRecord<H>>,
    /// Reuses a rollback has undone because their own checkpoint still
    /// needed the content they wrote, tracked apart from `reused` so the
    /// journal record survives to be redone by a later rollback forward
    /// past the reuse again. At most one entry per handle.
    undone: Vec<UndoneReuse<H>>,
    /// Positions currently read as part of the live trie by this state's
    /// own bookkeeping, together with the handle needed to name them again
    /// and each one's own `live_from` and [`DeadGaps`]: written either when
    /// a rollback declares a dead or reused position live again (carrying
    /// that same content's own `live_from` forward, folding the lifetime
    /// it just closed into its gaps, since a rollback never rewrites what
    /// sits at a position) or when a reuse settles (the position's new
    /// content is live from that exact moment, with no gaps of its own
    /// yet). Consulted and removed by the next `die()` of the same
    /// position, so that death's own `DeadBlock` records the right
    /// `live_from` instead of assuming the position has been live since
    /// before any checkpoint ever existed; also consulted and, for one a
    /// later rollback to a different target finds not live under that
    /// target after all, removed by
    /// [`demote_stale_revivals`](Self::demote_stale_revivals) — a position
    /// this map calls live is only ever live under the one target that
    /// declared it so until the next rollback checks it again, since a
    /// rollback changes which version is current without walking every
    /// position such a change might affect.
    ///
    /// Keyed by the stamped `Idx` the entry names rather than a bare slot
    /// number, so a slot a later truncation and regrowth reuses under a
    /// fresh stamp can never dequeue an entry left behind by an earlier,
    /// unrelated generation at the same position.
    revived: BTreeMap<Idx<H::Item>, (H, Seq, DeadGaps)>,
    /// Running total [`tracking_bytes`](Self::tracking_bytes) returns:
    /// updated by the same amount as `dead`, `deferred`, `free`, `reused`,
    /// `undone` or `revived` on every push, pop or removal, so reading it
    /// costs none of them a walk.
    tracked_bytes: usize,
    /// Dead entries [`discard_deaths_after`](Self::discard_deaths_after) has
    /// popped so far, summed over every call: the oracle a test checks
    /// against how many a rollback should need to visit, never read by
    /// production code.
    #[cfg(test)]
    discard_visited: u64,
}

/// Candidates [`try_reuse`](ReuseState::try_reuse) inspects at the head of
/// the dead deque before giving up and asking the caller to allocate fresh.
///
/// A checkpoint held only briefly, then released once a new one takes its
/// place, leaves recent deaths dominating the head of the deque, still
/// protected by whichever checkpoint is current; a budget of one or two
/// candidates keeps finding those and moving them to the deferred deque
/// without ever reaching an older, already free one behind them. Widening
/// the budget
/// costs a few more `held_in` probes per allocation that would otherwise
/// have gone unsatisfied anyway; past this width the improvement flattens,
/// so a further increase would only spend more work for less.
const DEAD_INSPECTION_BUDGET: usize = 8;

impl<H: Handle> ReuseState<H> {
    pub(super) const fn new() -> Self {
        Self {
            dead: VecDeque::new(),
            deferred: VecDeque::new(),
            free: BTreeMap::new(),
            empty_free_buckets: 0,
            reused: VecDeque::new(),
            undone: Vec::new(),
            revived: BTreeMap::new(),
            tracked_bytes: 0,
            #[cfg(test)]
            discard_visited: 0,
        }
    }

    /// Logical bookkeeping payload this state holds: the dead deque, the
    /// free lists and the reuse journal, each counted at one entry's stack
    /// size times how many are held. This is the entries themselves, not
    /// the `VecDeque`s' or `BTreeMap`s' own reserved capacity, which can
    /// exceed it, and not heap payloads inside `H` itself, if any, which
    /// belong to the arena rather than to this count. O(1): `tracked_bytes`
    /// is kept current by every push, pop and removal below rather than
    /// summed here.
    pub(super) const fn tracking_bytes(&self) -> usize {
        self.tracked_bytes
    }

    /// Records `handle` as dead, protected by the checkpoints in `window =
    /// (first, last, death_seq)` (see [`DeadBlock`]), or, when `window` is
    /// `None`, free at once: the handle's position was already at or beyond
    /// its arena's front, so no held checkpoint's saved length reaches it.
    ///
    /// Either addition is dropped instead — untracked, exactly as if reuse
    /// did not exist for it — when recording it would push this state's
    /// tracking bytes past `budget`: `dead_tracking_bytes` bounds the bytes
    /// of the entries this state itself holds, not the free list's or dead
    /// deque's own container capacity, so every addition to either is
    /// checked against it the same way.
    ///
    /// Consumes this position's own `revived` entry, if any, into the new
    /// `DeadBlock`'s `live_from` and [`DeadGaps`]: a position
    /// [`discard_deaths_after`](Self::discard_deaths_after) or an undone
    /// reuse found live again has been live, continuously, since the
    /// recorded `live_from`, modulo the gaps it carries. A position with no
    /// such entry has been live since before any checkpoint existed, with
    /// no gaps, recorded the same way as `(Seq(0), DeadGaps::none())`.
    pub(super) fn die(&mut self, handle: H, window: Option<DeathWindow>, budget: usize) {
        let (live_from, gaps) = self
            .revived
            .remove(&handle.probe())
            .map_or((Seq(0), DeadGaps::none()), |(_, live_from, gaps)| {
                (live_from, gaps)
            });
        match window {
            None => self.push_free(handle, budget),
            Some(window) => self.push_dead(handle, window, live_from, gaps, budget),
        }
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
        let undone: usize = self
            .undone
            .iter()
            .filter(|u| arena.is_valid(u.handle.probe()))
            .map(|u| u.handle.width())
            .sum();
        dead + free + undone
    }
}
