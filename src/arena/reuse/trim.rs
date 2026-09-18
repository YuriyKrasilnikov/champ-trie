//! Shrinking a state's tracked bookkeeping after the fact: discarding dead
//! entries a rollback invalidates, undoing journaled reuses the same
//! rollback must undo, and trimming everything down to a newly lowered byte
//! ceiling.

use std::collections::VecDeque;
use std::mem::size_of;

use crate::CheckpointArena;
use crate::registry::{Registry, Seq};

use super::journal::{ReuseRecord, UndoneReuse};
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

    /// Reconciles every journaled reuse against `target_seq`: a rollback to
    /// that checkpoint must have undone every reuse with `reuse_seq >
    /// target_seq` and redone every undone one whose window names
    /// `target_seq` itself as one of its own protectors, whichever the
    /// map's history last asked for — a reuse is exactly a slot's new
    /// content, part of the live trie only once the checkpoint the rollback
    /// names is one that reaches it. `arena` names which of the registry's
    /// three per-arena lengths this state's own handles are positions into,
    /// and `registry` must be the one these reuses were journaled against,
    /// already pruned of every checkpoint this rollback discards but still
    /// holding the rollback's own target: every `protection_at_or_after`
    /// query this walk makes answers against that same, still-registered
    /// target, not one released out from under it.
    ///
    /// The journal record survives an undo instead of leaving with it, so a
    /// later rollback forward past `reuse_seq` again finds it and redoes it
    /// exactly, rather than reconstructing a stand-in death that could
    /// later be mistaken for one the live trie's own walk already reports.
    ///
    /// Undoing walks the journal from the back, newest `reuse_seq` first,
    /// stopping at the first record already at or before `target_seq` —
    /// nondecreasing order means nothing further toward the front needs it
    /// either. A record whose original death (from before this reuse, when
    /// it came from the dead deque) postdates `target_seq` is dropped from
    /// the journal outright: the restored version's own root already
    /// reaches it through that earlier lifetime, and the ordinary live-trie
    /// count already reports it. Otherwise, a checkpoint that survived the
    /// prune with a sequence number at or after this reuse's may still
    /// reference the content it wrote, so the handle moves to the undone
    /// list under a window rebuilt from the surviving checkpoints — the
    /// later of the reuse itself and the oldest surviving checkpoint at or
    /// after it, combined with `arena`'s protecting range at the handle's
    /// position — and the record stays, marked undone. Starting the window
    /// no earlier than the reuse itself, rather than at whatever
    /// `arena`'s own protecting range would otherwise allow, is exactly
    /// what keeps a rollback to a target older than the reuse from ever
    /// naming a sequence number the window covers: `held_in`, checked
    /// against that target's own sequence number and `[first, last]`,
    /// could otherwise mistake it for one of the checkpoints still
    /// protecting the handle. When no surviving checkpoint reaches that
    /// far, the handle returns to the free list and the record leaves the
    /// journal for good: no rollback can ever target a version at or after
    /// this reuse again, so nothing could redo it either.
    ///
    /// Redoing scans the (typically short) undone list for an entry whose
    /// window brackets `target_seq`: only a checkpoint in `[first, last]`
    /// was created on the reuse's own branch, continuously, with no
    /// intervening rollback of its own, so only such a checkpoint's root
    /// can actually reference the handle's position — a checkpoint outside
    /// that window may still cover the position by length alone (every
    /// checkpoint younger than one that does, by the arena's own
    /// nondecreasing-length invariant, does too), the same conservative
    /// protection an ordinary dead entry carries, without its root
    /// reaching the position at all. Rolling to such a checkpoint leaves
    /// the entry exactly where it was: still parked, still checked lazily
    /// against the registry's current state the next time a claim
    /// considers it. A match is removed there and its journal record, if
    /// not itself pruned meanwhile and still naming the same `reuse_seq`,
    /// marked applied again — the `reuse_seq` check tells apart two records
    /// that ever named the same handle, the older already superseded by a
    /// later reuse of the same position.
    ///
    /// Every addition is checked against `budget` the same as every other
    /// one: a rollback that would have restored an entry past the ceiling
    /// instead leaves it allocated and untracked, the same safe direction as
    /// a death or a reuse the ceiling turns away when it first happens.
    pub(in crate::arena) fn undo_reuses_after(
        &mut self,
        target_seq: Seq,
        arena: CheckpointArena,
        registry: Option<&Registry>,
        budget: usize,
    ) {
        let mut index = self.reused.len();
        while index > 0 {
            index -= 1;
            if self.reused[index].reuse_seq <= target_seq {
                break;
            }
            if self.reused[index].undone {
                continue;
            }
            self.undo_reuse_at(index, target_seq, arena, registry, budget);
        }

        let mut position = 0;
        while position < self.undone.len() {
            let entry = &self.undone[position];
            if target_seq < entry.first || entry.last < target_seq {
                position += 1;
                continue;
            }
            let entry = self.undone.remove(position);
            self.tracked_bytes -= size_of::<UndoneReuse<H>>();
            let slot = entry.handle.probe().slot();
            if let Some(record) = self.reused.iter_mut().find(|record| {
                record.handle.probe().slot() == slot && record.reuse_seq == entry.reuse_seq
            }) {
                record.undone = false;
            }
        }
    }

    /// Undoes the still-applied journal entry at `index`: see
    /// [`undo_reuses_after`](Self::undo_reuses_after) for the rule this
    /// implements.
    fn undo_reuse_at(
        &mut self,
        index: usize,
        target_seq: Seq,
        arena: CheckpointArena,
        registry: Option<&Registry>,
        budget: usize,
    ) {
        let handle = self.reused[index].handle;
        let reuse_seq = self.reused[index].reuse_seq;
        if let Some((_, _, death_seq)) = self.reused[index].window
            && death_seq > target_seq
        {
            self.reused.remove(index);
            self.tracked_bytes -= size_of::<ReuseRecord<H>>();
            return;
        }

        let slot = handle.probe().slot();
        let still_protecting = registry
            .and_then(|registry| registry.protection_at_or_after(arena, slot, reuse_seq))
            .map(|(first, last, _)| (first, last));
        if let Some((first, last)) = still_protecting {
            debug_assert!(
                reuse_seq <= first,
                "an undone entry's own window must start at or after its reuse"
            );
            self.push_undone(handle, reuse_seq, first, last, budget);
            self.reused[index].undone = true;
        } else {
            self.push_free(handle, budget);
            self.reused.remove(index);
            self.tracked_bytes -= size_of::<ReuseRecord<H>>();
        }
    }

    /// Trims this state's own bookkeeping down to at most `budget` bytes:
    /// called whenever the memory policy's `dead_tracking_bytes` ceiling
    /// changes, so the report it bounds never lags behind a lowered ceiling.
    /// A raised or unchanged ceiling leaves every loop below a no-op.
    ///
    /// Drops the journal first, then the dead and deferred deques and the
    /// undone list, then the free list: a journal entry only serves a
    /// future rollback's undo, never a future allocation, so it costs the
    /// least reuse opportunity to drop; a dead, deferred or undone entry
    /// still needs its protection checked before anything can claim it,
    /// while a free entry is reusable immediately, so the free list is
    /// trimmed last. Within each, the newest entry goes first — the
    /// journal, the dead deque, the deferred deque and the undone list are
    /// all approximated the same way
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
        while self.tracking_bytes() > budget && self.undone.pop().is_some() {
            self.tracked_bytes -= size_of::<UndoneReuse<H>>();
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
