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
/// exactly where it came from with [`ReuseState::restore_claim`].
///
/// Discarding undoes the claim itself: the
/// [`reusable`](crate::MemoryReport::reusable) and
/// [`allocated`](crate::MemoryReport::allocated) slots a memory report
/// counts end exactly where they started. It does not undo [`try_reuse`]'s
/// own reclassification of the other candidates it inspected in the same
/// call — a still-dead one promoted to the free list, or a still-protected
/// one rotated to the back of the dead deque — since neither one is this
/// claim.
/// [`dead_tracking_bytes`](crate::MemoryReport::dead_tracking_bytes) can
/// therefore come out of a discarded plan lower than it went in, never
/// higher. Repeating the same failing operation reclassifies up to
/// [`DEAD_INSPECTION_BUDGET`] more candidates per arena each time, so the
/// count stops falling once every candidate that operation can reach has
/// been reclassified: at most `⌈dead entries / DEAD_INSPECTION_BUDGET⌉`
/// repetitions for a dead deque of that length.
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
    /// itself. Updated wherever a pop empties a bucket, a push fills one back
    /// in, or [`trim_to_budget`](Self::trim_to_budget) removes one that was
    /// already empty.
    empty_free_buckets: usize,
    /// Handles this state has already handed back to an allocation, oldest
    /// first: [`try_reuse`] always appends, so a rollback undoes the newest
    /// ones first by popping from the back.
    reused: VecDeque<ReuseRecord<H>>,
    /// Running total [`tracking_bytes`](Self::tracking_bytes) returns:
    /// updated by the same amount as `dead`, `free` or `reused` on every
    /// push, pop or removal, so reading it costs none of them a walk.
    tracked_bytes: usize,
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
            tracked_bytes: 0,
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

    /// Recomputes [`tracking_bytes`](Self::tracking_bytes) from scratch by
    /// summing the dead deque, the free lists and the reuse journal: the
    /// oracle a test checks `tracked_bytes` against, never called by
    /// production code.
    #[cfg(test)]
    pub(super) fn recomputed_tracking_bytes(&self) -> usize {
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
    /// bucket [`try_reuse`] had kept warm, mapped to an empty `Vec`,
    /// decrements `empty_free_buckets`; a bucket freshly created for a width
    /// with no existing entry does not touch that count.
    fn push_free(&mut self, handle: H, budget: usize) {
        if self.tracked_bytes + size_of::<H>() > budget {
            return;
        }
        let fills_empty_bucket = self.free.get(&handle.width()).is_some_and(Vec::is_empty);
        self.free.entry(handle.width()).or_default().push(handle);
        self.tracked_bytes += size_of::<H>();
        if fills_empty_bucket {
            self.empty_free_buckets -= 1;
        }
    }

    /// Adds `handle` to the back of the dead deque with the given protection
    /// `window`, unless doing so would push this state's tracking bytes past
    /// `budget`. Used for a fresh death: [`try_reuse`] always inspects from
    /// the front, so a new death takes its place at the end of the queue.
    fn push_dead(&mut self, handle: H, window: DeathWindow, budget: usize) {
        if self.tracked_bytes + size_of::<DeadBlock<H>>() > budget {
            return;
        }
        let (first, last, death_seq) = window;
        self.dead.push_back(DeadBlock {
            handle,
            first,
            last,
            death_seq,
        });
        self.tracked_bytes += size_of::<DeadBlock<H>>();
    }

    /// Adds `handle` to the front of the dead deque with the given
    /// protection `window`, unless doing so would push this state's tracking
    /// bytes past `budget`. Used only by [`restore_claim`](Self::restore_claim):
    /// a claim taken from the dead deque always came from the front, so
    /// restoring it there puts it back exactly where [`try_reuse`]'s bounded
    /// inspection window will reach it again.
    fn push_dead_front(&mut self, handle: H, window: DeathWindow, budget: usize) {
        if self.tracked_bytes + size_of::<DeadBlock<H>>() > budget {
            return;
        }
        let (first, last, death_seq) = window;
        self.dead.push_front(DeadBlock {
            handle,
            first,
            last,
            death_seq,
        });
        self.tracked_bytes += size_of::<DeadBlock<H>>();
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
    /// to the back for a later attempt. A candidate promoted or rotated this
    /// way, rather than matched, is not part of the returned [`Claim`]: see
    /// its documentation for what [`restore_claim`](Self::restore_claim)
    /// does and does not undo. Returns `None` when neither source has a
    /// usable candidate, leaving the caller to allocate fresh.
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
                self.tracked_bytes -= size_of::<H>();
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
            self.tracked_bytes -= size_of::<DeadBlock<H>>();
            if !arena.is_valid(candidate.handle.probe()) {
                // A rollback truncated this slot away; it is gone for good.
                continue;
            }
            let held = registry.is_some_and(|r| r.held_in(candidate.first, candidate.last));
            if held {
                self.dead.push_back(candidate);
                self.tracked_bytes += size_of::<DeadBlock<H>>();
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
    /// has published: the reuse is journaled through
    /// [`record_reuse`](Self::record_reuse), within `budget`, so a later
    /// rollback to a checkpoint created before this moment can undo it.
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
    /// discards instead of committing. Reverses exactly this one claim; see
    /// [`Claim`]'s documentation for what the same [`try_reuse`] call may
    /// also have done to other candidates, which this does not touch.
    pub(super) fn restore_claim(&mut self, claim: Claim<H>, budget: usize) {
        match claim.window {
            None => self.push_free(claim.handle, budget),
            Some(window) => self.push_dead_front(claim.handle, window, budget),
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

    /// Every arena slot position this state currently holds dead, and every
    /// one it currently holds free, each handle expanded across its own
    /// width, filtered against `arena` the same way
    /// [`reusable_slots`](Self::reusable_slots) is: a rollback can truncate
    /// away a slot, or overwrite its generation, before this state has
    /// visited it to notice, and such a stale entry names no current
    /// position at all. A dead position may still be exactly what an older
    /// held checkpoint's own root names — that is what protecting it means
    /// — but a free position must never be reachable from any root at all.
    #[cfg(test)]
    pub(super) fn dead_and_free_positions(
        &self,
        arena: &Arena<H::Item>,
    ) -> (Vec<usize>, Vec<usize>) {
        let dead = self
            .dead
            .iter()
            .filter(|d| arena.is_valid(d.handle.probe()))
            .flat_map(|d| {
                let start = d.handle.probe().slot();
                start..start + d.handle.width()
            })
            .collect();
        let free = self
            .free
            .values()
            .flatten()
            .filter(|h| arena.is_valid(h.probe()))
            .flat_map(|h| {
                let start = h.probe().slot();
                start..start + h.width()
            })
            .collect();
        (dead, free)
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
