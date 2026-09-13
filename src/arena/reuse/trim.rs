//! Shrinking a state's tracked bookkeeping after the fact: discarding dead
//! entries a rollback invalidates, undoing journaled reuses the same
//! rollback must undo, and trimming everything down to a newly lowered byte
//! ceiling.

use std::mem::size_of;

use crate::registry::Seq;

use super::journal::ReuseRecord;
use super::{DeadBlock, Handle, ReuseState};

impl<H: Handle> ReuseState<H> {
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
    pub(in crate::arena) fn discard_deaths_after(&mut self, target_seq: Seq) {
        let before = self.dead.len();
        self.dead.retain(|dead| dead.death_seq <= target_seq);
        let discarded = before - self.dead.len();
        self.tracked_bytes -= discarded * size_of::<DeadBlock<H>>();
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
    pub(in crate::arena) fn undo_reuses_after(&mut self, target_seq: Seq, budget: usize) {
        while let Some(record) = self.reused.back() {
            if record.reuse_seq <= target_seq {
                break;
            }
            let record = self.reused.pop_back().expect("the peek above found one");
            self.tracked_bytes -= size_of::<ReuseRecord<H>>();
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
    /// [`undo_reuses_after`](Self::undo_reuses_after) already walks them,
    /// from the back — and, since a free handle carries no timestamp of its
    /// own, the free list's highest-width bucket stands in for "newest":
    /// trimming always removes its own most recently pushed handle first,
    /// and moves to the next bucket down once one empties.
    pub(in crate::arena) fn trim_to_budget(&mut self, budget: usize) {
        while self.tracking_bytes() > budget && self.reused.pop_back().is_some() {
            self.tracked_bytes -= size_of::<ReuseRecord<H>>();
        }
        while self.tracking_bytes() > budget && self.dead.pop_back().is_some() {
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
