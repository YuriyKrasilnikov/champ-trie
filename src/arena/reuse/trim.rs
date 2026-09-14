//! Shrinking a state's tracked bookkeeping after the fact: discarding dead
//! entries a rollback invalidates, undoing journaled reuses the same
//! rollback must undo, and trimming everything down to a newly lowered byte
//! ceiling.

use std::collections::VecDeque;
use std::mem::size_of;

use crate::CheckpointArena;
use crate::registry::{Registry, Seq};

use super::journal::ReuseRecord;
use super::{DeadBlock, Handle, ReuseState};

impl<H: Handle> ReuseState<H> {
    /// Discards every dead entry whose death postdates `target_seq`: it
    /// belongs to a version a rollback to `target_seq` discards, so the
    /// handle it names is live again (if its slot survives the rollback's
    /// truncation) or gone with the suffix (if it does not) — either way,
    /// no longer a candidate for reuse.
    ///
    /// Both the dead deque and the deferred deque hold their own entries in
    /// nondecreasing `death_seq` order (see their fields' documentation), so
    /// the discarded entries are exactly a suffix of each: this pops from
    /// the back of both while the back exceeds `target_seq`, an entry
    /// visited only when it is actually discarded — O(discarded), not the
    /// combined length of either deque.
    pub(in crate::arena) fn discard_deaths_after(&mut self, target_seq: Seq) {
        let discarded = Self::discard_suffix(&mut self.dead, target_seq)
            + Self::discard_suffix(&mut self.deferred, target_seq);
        self.tracked_bytes -= discarded * size_of::<DeadBlock<H>>();
        #[cfg(test)]
        {
            self.discard_visited += u64::try_from(discarded).expect("a step count fits u64");
        }
    }

    /// Pops every entry from the back of `queue` whose `death_seq` exceeds
    /// `target_seq`, relying on `queue` already being sorted in
    /// nondecreasing `death_seq` order, and returns how many it popped.
    fn discard_suffix(queue: &mut VecDeque<DeadBlock<H>>, target_seq: Seq) -> usize {
        let mut discarded = 0;
        while let Some(back) = queue.back() {
            if back.death_seq <= target_seq {
                break;
            }
            queue.pop_back();
            discarded += 1;
        }
        discarded
    }

    /// Undoes every reuse this state journaled after `target_seq`: a
    /// rollback to that checkpoint discards every mutation made since, and a
    /// reuse is exactly that — a slot's new content, once part of the live
    /// trie, is no longer reachable from the restored root. `arena` names
    /// which of the registry's three per-arena lengths this state's own
    /// handles are positions into, and `registry` must be the one the undone
    /// reuses were journaled against, already pruned of every checkpoint
    /// this rollback discards.
    ///
    /// Popped from the back, newest first, and [`try_reuse`] only ever
    /// appends with a nondecreasing `reuse_seq`, so the walk stops at the
    /// first entry this rollback does not need to undo: O(reuses since
    /// `target_seq`), not the journal's full length.
    ///
    /// A handle whose original death postdates `target_seq` is simply
    /// dropped from the journal: the restored version's own root already
    /// reaches it, and the ordinary live-trie count already reports it.
    /// Otherwise — a handle that was free before its reuse, or one whose
    /// original death predates `target_seq` — a checkpoint that survived the
    /// prune with a sequence number at or after this reuse's was created no
    /// earlier than the reuse itself and may still reference the content it
    /// wrote, so the handle returns to the dead deque under a window rebuilt
    /// from the surviving checkpoints: the oldest of them at or after the
    /// reuse, combined with `arena`'s protecting range at the handle's
    /// position. When no surviving checkpoint reaches that far, the handle
    /// returns to the free list regardless of where it came from — no
    /// checkpoint held at the moment of its original claim can reappear.
    /// Either addition is checked against `budget` the same as every other
    /// one: a rollback that would have restored an entry past the ceiling
    /// instead leaves it allocated and untracked, the same safe direction as
    /// a death or a reuse the ceiling turns away when it first happens.
    ///
    /// A window rebuilt this way carries the registry's current sequence
    /// number as its own death marker, standing in for a moment this handle
    /// never actually died at, so that a later rollback all the way forward
    /// to the checkpoint that motivated protecting it correctly finds the
    /// handle live rather than still dead. Rolling back past that same
    /// target a second time without ever reaching that checkpoint can then
    /// find the marker already stale and drop the entry rather than
    /// resurrecting or re-protecting it — the same safe undercount a reached
    /// `budget` already allows elsewhere, never a slot counted both live and
    /// reusable at once.
    pub(in crate::arena) fn undo_reuses_after(
        &mut self,
        target_seq: Seq,
        arena: CheckpointArena,
        registry: Option<&Registry>,
        budget: usize,
    ) {
        while let Some(record) = self.reused.back() {
            if record.reuse_seq <= target_seq {
                break;
            }
            let record = self.reused.pop_back().expect("the peek above found one");
            self.tracked_bytes -= size_of::<ReuseRecord<H>>();

            if let Some((_, _, death_seq)) = record.window
                && death_seq > target_seq
            {
                continue;
            }

            let idx = record.handle.probe().slot();
            let still_protecting = registry.and_then(|registry| {
                let protecting_seq = registry.oldest_held_at_or_after(record.reuse_seq)?;
                let (first, last, next_seq) = registry
                    .protection_at(arena, idx)
                    .expect("a checkpoint at or after the reuse still reaches this position");
                Some((first.max(protecting_seq), last, next_seq))
            });
            match still_protecting {
                Some(window) => self.push_dead(record.handle, window, budget),
                None => self.push_free(record.handle, budget),
            }
        }
    }

    /// Trims this state's own bookkeeping down to at most `budget` bytes:
    /// called whenever the memory policy's `dead_tracking_bytes` ceiling
    /// changes, so the report it bounds never lags behind a lowered ceiling.
    /// A raised or unchanged ceiling leaves every loop below a no-op.
    ///
    /// Drops the journal first, then the dead and deferred deques, then the
    /// free list: a journal entry only serves a future rollback's undo,
    /// never a future allocation, so it costs the least reuse opportunity
    /// to drop; a dead or deferred entry still needs its protection checked
    /// before anything can claim it, while a free entry is reusable
    /// immediately, so the free list is trimmed last. Within each, the
    /// newest entry goes first — the journal, the dead deque and the
    /// deferred deque are all approximated the same way
    /// [`discard_deaths_after`](Self::discard_deaths_after) already walks
    /// them, from the back — and, since a free handle carries no timestamp
    /// of its own, the free list's highest-width bucket stands in for
    /// "newest": trimming always removes its own most recently pushed
    /// handle first, and moves to the next bucket down once one empties.
    pub(in crate::arena) fn trim_to_budget(&mut self, budget: usize) {
        while self.tracking_bytes() > budget && self.reused.pop_back().is_some() {
            self.tracked_bytes -= size_of::<ReuseRecord<H>>();
        }
        while self.tracking_bytes() > budget && self.dead.pop_back().is_some() {
            self.tracked_bytes -= size_of::<DeadBlock<H>>();
        }
        while self.tracking_bytes() > budget && self.deferred.pop_back().is_some() {
            self.tracked_bytes -= size_of::<DeadBlock<H>>();
        }
        while self.tracking_bytes() > budget {
            let Some((&width, bucket)) = self.free.iter_mut().next_back() else {
                break;
            };
            let was_empty = bucket.is_empty();
            if bucket.pop().is_some() {
                self.tracked_bytes -= size_of::<H>();
            }
            if bucket.is_empty() {
                self.free.remove(&width);
                if was_empty {
                    self.empty_free_buckets -= 1;
                }
            }
        }
    }
}
