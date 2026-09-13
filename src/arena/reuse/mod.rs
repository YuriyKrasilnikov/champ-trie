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
//! replays that journal backward: a handle that was free before its reuse
//! goes back to the free list unconditionally, since nothing ever protected
//! it; one that came from the dead deque returns there with the window it
//! had at its original death, unless that death itself postdates the
//! rollback target — in which case the target's own version already held
//! the handle live, and the ordinary live-trie count already reports it.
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

use crate::registry::{Registry, Seq};

use super::EMPTY_BUCKET_RETENTION;
use journal::ReuseRecord;

mod journal;
#[cfg(test)]
mod tests;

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
}

/// A handle [`try_reuse`](ReuseState::try_reuse) removed from the free list
/// or the dead deque, on loan to the plan that claimed it until that plan
/// either commits, settling the claim into the persistent reuse journal with
/// [`ReuseState::settle_claim`], or discards, returning the handle to
/// exactly where it came from with [`ReuseState::restore_claim`]. Neither
/// the free list, the dead deque, nor the journal reflects a claim in
/// between: an operation that never reaches either call leaves this state
/// exactly as it read it.
#[derive(Clone, Copy)]
pub(super) struct Claim<H> {
    handle: H,
    /// `None` when claimed from the free list, having died with no held
    /// checkpoint reaching its position; `Some` with the window that
    /// protected it at its original death when claimed from the dead deque.
    window: Option<DeathWindow>,
}

impl<H: Handle> Claim<H> {
    /// The claimed handle, for the caller's own plan to write into.
    pub(super) const fn handle(&self) -> H {
        self.handle
    }
}

/// Per-arena bookkeeping of handles no longer reachable from the live trie.
pub(super) struct ReuseState<H> {
    /// Handles possibly still protected by a held checkpoint, oldest death
    /// first.
    dead: VecDeque<DeadBlock<H>>,
    /// Handles free for immediate reuse, grouped by width, most recently
    /// freed last. An emptied width key can stay mapped to an empty `Vec`
    /// until `empty_free_buckets` exceeds `EMPTY_BUCKET_RETENTION`.
    free: BTreeMap<usize, Vec<H>>,
    /// Count of keys in `free` currently mapped to an empty `Vec`: lets
    /// [`try_reuse`] decide when to sweep them out without scanning `free`
    /// itself. Updated wherever a pop empties a bucket or a push fills one
    /// back in.
    empty_free_buckets: usize,
    /// Handles this state has already handed back to an allocation, oldest
    /// first: [`try_reuse`] always appends, so a rollback undoes the newest
    /// ones first by popping from the back.
    reused: VecDeque<ReuseRecord<H>>,
}

/// Candidates [`try_reuse`](ReuseState::try_reuse) inspects at the head of
/// the dead deque before giving up and asking the caller to allocate fresh.
///
/// A checkpoint held only briefly, then released once a new one takes its
/// place, leaves recent deaths dominating the head of the deque, still
/// protected by whichever checkpoint is current; a budget of one or two
/// candidates keeps finding those and rotating them to the back without ever
/// reaching an older, already free one behind them. Widening the budget
/// costs a few more `held_in` probes per allocation that would otherwise
/// have gone unsatisfied anyway; past this width the improvement flattens,
/// so a further increase would only spend more work for less.
const DEAD_INSPECTION_BUDGET: usize = 8;

impl<H: Handle> ReuseState<H> {
    pub(super) const fn new() -> Self {
        Self {
            dead: VecDeque::new(),
            free: BTreeMap::new(),
            empty_free_buckets: 0,
            reused: VecDeque::new(),
        }
    }

    /// Logical bookkeeping payload this state holds: the dead deque, the
    /// free lists and the reuse journal, each counted at one entry's stack
    /// size times how many are held. This is the entries themselves, not
    /// the `VecDeque`s' or `BTreeMap`s' own reserved capacity, which can
    /// exceed it, and not heap payloads inside `H` itself, if any, which
    /// belong to the arena rather than to this count.
    pub(super) fn tracking_bytes(&self) -> usize {
        self.dead.len() * size_of::<DeadBlock<H>>()
            + self.free.values().map(Vec::len).sum::<usize>() * size_of::<H>()
            + self.reused.len() * size_of::<ReuseRecord<H>>()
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
    pub(super) fn die(&mut self, handle: H, window: Option<DeathWindow>, budget: usize) {
        match window {
            None => self.push_free(handle, budget),
            Some(window) => self.push_dead(handle, window, budget),
        }
    }

    /// Adds `handle` to the free list, grouped by width, unless doing so
    /// would push this state's tracking bytes past `budget`. Filling a width
    /// bucket [`try_reuse`] had emptied and kept warm counts against
    /// `empty_free_buckets`, the same as a fresh bucket for a new width
    /// never did.
    fn push_free(&mut self, handle: H, budget: usize) {
        if self.tracking_bytes() + size_of::<H>() > budget {
            return;
        }
        let fills_empty_bucket = self.free.get(&handle.width()).is_some_and(Vec::is_empty);
        self.free.entry(handle.width()).or_default().push(handle);
        if fills_empty_bucket {
            self.empty_free_buckets -= 1;
        }
    }

    /// Adds `handle` to the back of the dead deque with the given protection
    /// `window`, unless doing so would push this state's tracking bytes past
    /// `budget`. Used for a fresh death: [`try_reuse`] always inspects from
    /// the front, so a new death takes its place at the end of the queue.
    fn push_dead(&mut self, handle: H, window: DeathWindow, budget: usize) {
        if self.tracking_bytes() + size_of::<DeadBlock<H>>() > budget {
            return;
        }
        let (first, last, death_seq) = window;
        self.dead.push_back(DeadBlock {
            handle,
            first,
            last,
            death_seq,
        });
    }

    /// Adds `handle` to the front of the dead deque with the given
    /// protection `window`, unless doing so would push this state's tracking
    /// bytes past `budget`. Used only by [`restore_claim`](Self::restore_claim):
    /// a claim taken from the dead deque always came from the front, so
    /// restoring it there puts it back exactly where [`try_reuse`]'s bounded
    /// inspection window will reach it again.
    fn push_dead_front(&mut self, handle: H, window: DeathWindow, budget: usize) {
        if self.tracking_bytes() + size_of::<DeadBlock<H>>() > budget {
            return;
        }
        let (first, last, death_seq) = window;
        self.dead.push_front(DeadBlock {
            handle,
            first,
            last,
            death_seq,
        });
    }

    /// Looks for a handle of exactly `width` to reuse: the free list first,
    /// each candidate validated against `arena` since a rollback may have
    /// truncated it away since it was freed (a stale one is discarded and
    /// the next tried, and a width bucket this call empties is kept warm,
    /// mapped to an empty `Vec`, for a later handle of the same width,
    /// unless doing so would carry more than `EMPTY_BUCKET_RETENTION` empty
    /// buckets at once, in which case every empty bucket is swept out
    /// together); then up to [`DEAD_INSPECTION_BUDGET`]
    /// candidates at the head of the dead deque, each validated the same way
    /// and checked against `registry` — one no longer protected becomes
    /// free and, if its width matches, is returned directly instead of
    /// round-tripping through the free list; one still protected is rotated
    /// to the back for a later attempt. The returned [`Claim`] is on loan:
    /// neither the free list, the dead deque, nor the reuse journal changes
    /// again until the caller settles or restores it. Returns `None` when
    /// neither source has a usable candidate, leaving the caller to
    /// allocate fresh.
    pub(super) fn try_reuse(
        &mut self,
        width: usize,
        arena: &Arena<H::Item>,
        registry: Option<&Registry>,
        budget: usize,
    ) -> Option<Claim<H>> {
        let mut claim = None;
        if let Some(bucket) = self.free.get_mut(&width) {
            let bucket_was_nonempty = !bucket.is_empty();
            while let Some(handle) = bucket.pop() {
                if arena.is_valid(handle.probe()) {
                    claim = Some(Claim {
                        handle,
                        window: None,
                    });
                    break;
                }
            }
            if bucket_was_nonempty && bucket.is_empty() {
                self.empty_free_buckets += 1;
                if self.empty_free_buckets > EMPTY_BUCKET_RETENTION {
                    self.free.retain(|_, bucket| !bucket.is_empty());
                    self.empty_free_buckets = 0;
                }
            }
        }
        if claim.is_some() {
            return claim;
        }

        let mut found = None;
        for _ in 0..self.dead.len().min(DEAD_INSPECTION_BUDGET) {
            let Some(candidate) = self.dead.pop_front() else {
                break;
            };
            if !arena.is_valid(candidate.handle.probe()) {
                // A rollback truncated this slot away; it is gone for good.
                continue;
            }
            let held = registry.is_some_and(|r| r.held_in(candidate.first, candidate.last));
            if held {
                self.dead.push_back(candidate);
                continue;
            }
            if found.is_none() && candidate.handle.width() == width {
                let window = (candidate.first, candidate.last, candidate.death_seq);
                found = Some(Claim {
                    handle: candidate.handle,
                    window: Some(window),
                });
            } else {
                self.push_free(candidate.handle, budget);
            }
        }
        found
    }

    /// Settles a claim [`try_reuse`] handed out once the plan that claimed it
    /// has published: the reuse is journaled, within `budget`, exactly as
    /// [`record_reuse`](Self::record_reuse) always journaled it before a
    /// claim was on loan, so a later rollback to a checkpoint created before
    /// this moment can undo it.
    pub(super) fn settle_claim(
        &mut self,
        claim: Claim<H>,
        registry: Option<&Registry>,
        budget: usize,
    ) {
        self.record_reuse(claim.handle, registry, claim.window, budget);
    }

    /// Returns a claim [`try_reuse`] handed out to the structure and
    /// position it came from, unclaimed: the free list when it carried no
    /// window, or the front of the dead deque, under its original window,
    /// when it came from there — the same end [`try_reuse`]'s bounded
    /// inspection window reaches first. Used when the plan that claimed it
    /// discards instead of committing.
    pub(super) fn restore_claim(&mut self, claim: Claim<H>, budget: usize) {
        match claim.window {
            None => self.push_free(claim.handle, budget),
            Some(window) => self.push_dead_front(claim.handle, window, budget),
        }
    }

    /// Discards every dead entry whose death postdates `target_seq`: it
    /// belongs to a version a rollback to `target_seq` discards, so the
    /// handle it names is live again (if its slot survives the rollback's
    /// truncation) or gone with the suffix (if it does not) — either way,
    /// no longer a candidate for reuse.
    ///
    /// Deaths are pushed in nondecreasing `death_seq` order, but
    /// [`try_reuse`](Self::try_reuse) can rotate a still-protected entry
    /// from the front to the back out of that order, so a discarded entry
    /// is not necessarily a suffix of the deque: this scans all of it
    /// rather than assuming one is.
    pub(super) fn discard_deaths_after(&mut self, target_seq: Seq) {
        self.dead.retain(|dead| dead.death_seq <= target_seq);
    }

    /// Undoes every reuse this state journaled after `target_seq`: a
    /// rollback to that checkpoint discards every mutation made since, and a
    /// reuse is exactly that — a slot's new content, once part of the live
    /// trie, is no longer reachable from the restored root.
    ///
    /// Popped from the back, newest first, and [`try_reuse`] only ever
    /// appends with a nondecreasing `reuse_seq`, so the walk stops at the
    /// first entry this rollback does not need to undo: O(reuses since
    /// `target_seq`), not the journal's full length.
    ///
    /// A handle that was free before its reuse (no window) goes back to the
    /// free list unconditionally — nothing ever protected it, so nothing
    /// protects it now either. One that came from the dead deque returns
    /// there with its original window when its original death predates
    /// `target_seq` — the restored version never held it live, so the
    /// checkpoints that protected it then may still need it now. When that
    /// original death postdates `target_seq` instead, the restored version's
    /// own root already reaches the handle, the ordinary live-trie count
    /// already reports it, and the entry is simply dropped. Either addition
    /// is checked against `budget` the same as every other one: a rollback
    /// that would have restored an entry past the ceiling instead leaves it
    /// allocated and untracked, the same safe direction as a death or a
    /// reuse the ceiling turns away when it first happens.
    pub(super) fn undo_reuses_after(&mut self, target_seq: Seq, budget: usize) {
        while let Some(record) = self.reused.back() {
            if record.reuse_seq <= target_seq {
                break;
            }
            let record = self.reused.pop_back().expect("the peek above found one");
            match record.window {
                None => self.push_free(record.handle, budget),
                Some(window @ (_, _, death_seq)) if death_seq <= target_seq => {
                    self.push_dead(record.handle, window, budget);
                }
                Some(_) => {}
            }
        }
    }

    /// Trims this state's own bookkeeping down to at most `budget` bytes:
    /// called whenever the memory policy's `dead_tracking_bytes` ceiling
    /// changes, so the report it bounds never lags behind a lowered ceiling.
    /// A raised or unchanged ceiling leaves every loop below a no-op.
    ///
    /// Drops the journal first, then the dead deque, then the free list:
    /// a journal entry only serves a future rollback's undo, never a future
    /// allocation, so it costs the least reuse opportunity to drop; a dead
    /// entry still needs its protection checked before anything can claim
    /// it, while a free entry is reusable immediately, so the free list is
    /// trimmed last. Within each, the newest entry goes first — the journal
    /// and the dead deque are both approximated the same way
    /// [`undo_reuses_after`] already walks them, from the back — and, since
    /// a free handle carries no timestamp of its own, the free list's
    /// highest-width bucket stands in for "newest": trimming always removes
    /// its own most recently pushed handle first, and moves to the next
    /// bucket down once one empties.
    pub(super) fn trim_to_budget(&mut self, budget: usize) {
        while self.tracking_bytes() > budget && self.reused.pop_back().is_some() {}
        while self.tracking_bytes() > budget && self.dead.pop_back().is_some() {}
        while self.tracking_bytes() > budget {
            let Some((&width, bucket)) = self.free.iter_mut().next_back() else {
                break;
            };
            bucket.pop();
            if bucket.is_empty() {
                self.free.remove(&width);
            }
        }
    }

    /// Width buckets currently held in the free list, empty ones kept warm
    /// under `EMPTY_BUCKET_RETENTION` included: exercises that the total
    /// never exceeds live widths by more than that bound, however the set
    /// of live widths grows and shrinks.
    #[cfg(test)]
    pub(super) fn free_width_bucket_count(&self) -> usize {
        self.free.len()
    }

    /// Order the dead deque currently holds its entries in, identified by
    /// each handle's arena slot, oldest death first: the order
    /// [`try_reuse`](Self::try_reuse) inspects from the front, and the order
    /// a discarded plan's [`restore_claim`](Self::restore_claim) must
    /// reproduce for a claim it took from there.
    #[cfg(test)]
    pub(super) fn dead_order(&self) -> Vec<usize> {
        self.dead.iter().map(|d| d.handle.probe().slot()).collect()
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
