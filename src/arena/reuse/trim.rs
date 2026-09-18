//! Shrinking a state's tracked bookkeeping after the fact: discarding dead
//! entries a rollback invalidates, undoing journaled reuses the same
//! rollback must undo, and trimming everything down to a newly lowered byte
//! ceiling.

use std::collections::VecDeque;
use std::mem::size_of;

use safe_bump::Arena;

use crate::CheckpointArena;
use crate::registry::{Registry, Seq};

use super::journal::{ReuseRecord, UndoneReuse};
use super::{DeadBlock, DeadGaps, Handle, ReuseState};

impl<H: Handle> ReuseState<H> {
    /// Discards every dead entry live under `target_seq`: one with
    /// `live_from <= target_seq < death_seq`, outside its own [`DeadGaps`],
    /// belongs to a version a rollback to `target_seq` restores, so the
    /// handle it names is live again (if its slot survives the rollback's
    /// truncation) or gone with the suffix (if it does not) — either way,
    /// no longer a candidate for reuse. An entry with `death_seq <=
    /// target_seq` was already dead under that version and stays; one with
    /// `target_seq < live_from` had not yet become live under this
    /// lifetime — either not yet allocated, in which case the arena's own
    /// truncation removes it, or still dead under an earlier lifetime this
    /// same slot lived through; one with `target_seq` inside a gap reaches
    /// a target registered while an *earlier* lifetime of this same
    /// position was already over but no rollback had yet found this later
    /// one live again, so `death_seq` alone cannot vouch for it (see
    /// [`DeadBlock`]'s own documentation) — either way it stays a reusable
    /// candidate rather than being resurrected. A discarded entry's
    /// position is recorded in `revived` under its own `live_from`, with
    /// the lifetime this discard just closed folded into its gaps, so the
    /// next death of that same position — [`die`](Self::die) — records the
    /// right values instead of assuming it has been live forever with no
    /// gap.
    ///
    /// Both the dead deque and the deferred deque hold their own entries in
    /// nondecreasing `death_seq` order (see their fields' documentation), so
    /// every entry needing a decision lies in a suffix of each — nothing
    /// before the first entry with `death_seq <= target_seq` can need one
    /// either — but a kept entry inside that suffix does not end the walk:
    /// an older `death_seq` does not bound `live_from` or the gap, so a
    /// later (further toward the front) entry can still need discarding.
    /// Each entry in the suffix is popped from the back and either dropped
    /// or held aside, then every held-aside entry is pushed back in the
    /// same nondecreasing order it was found in — O(entries in the
    /// suffix), not the combined length of either deque, and no entry
    /// outside it is ever touched.
    pub(in crate::arena) fn discard_deaths_after(
        &mut self,
        target_seq: Seq,
        registry: Option<&Registry>,
        budget: usize,
    ) {
        let dead_visited = self.discard_suffix(target_seq, registry, budget, |s| &mut s.dead);
        let deferred_visited =
            self.discard_suffix(target_seq, registry, budget, |s| &mut s.deferred);
        #[cfg(test)]
        {
            self.discard_visited +=
                u64::try_from(dead_visited + deferred_visited).expect("a step count fits u64");
        }
        #[cfg(not(test))]
        let _ = (dead_visited, deferred_visited);
    }

    /// Walks the suffix of `field(self)` whose `death_seq` exceeds
    /// `target_seq`, from the back, relying on the queue already being
    /// sorted in nondecreasing `death_seq` order: an entry with `live_from
    /// <= target_seq < death_seq`, and `target_seq` outside its own
    /// [`DeadGaps`], is live under `target_seq` and is popped for good, its
    /// own `live_from` carried forward into `revived` together with its
    /// gaps plus the lifetime this discard just closed — a rollback never
    /// rewrites the content sitting at a position, so the point from which
    /// that content has been live, and any stretch of history no root of
    /// its own ever crossed, are both fixed properties of the content,
    /// unchanged by however many times it is buried and dug up again; one
    /// failing to qualify is popped, held aside, and pushed back once the
    /// walk ends, restoring its exact original position. Returns how many
    /// entries the walk popped, discarded or not — the cost this walk
    /// actually pays, since a kept entry does not end it.
    fn discard_suffix(
        &mut self,
        target_seq: Seq,
        registry: Option<&Registry>,
        budget: usize,
        field: impl Fn(&mut Self) -> &mut VecDeque<DeadBlock<H>>,
    ) -> usize {
        let mut visited = 0;
        let mut kept: Vec<DeadBlock<H>> = Vec::new();
        loop {
            let past_target = field(self)
                .back()
                .is_some_and(|back| back.death_seq > target_seq);
            if !past_target {
                break;
            }
            let entry = field(self)
                .pop_back()
                .expect("just confirmed a back entry past target_seq");
            visited += 1;
            if entry.live_from <= target_seq && !entry.gaps.contains(target_seq) {
                self.tracked_bytes -= size_of::<DeadBlock<H>>();
                let next = registry.map_or(Seq(u64::MAX), Registry::next_seq);
                let gaps = entry.gaps.push((entry.death_seq, next));
                self.record_live_from(entry.handle, entry.live_from, gaps, budget);
            } else {
                kept.push(entry);
            }
        }
        let queue = field(self);
        for entry in kept.into_iter().rev() {
            queue.push_back(entry);
        }
        visited
    }

    /// Records `handle`'s position as live again, from `live_from` and
    /// outside `gaps`, for the next call to [`die`](Self::die) naming this
    /// exact position to pick up as its own values in turn, unless doing so
    /// would push this state's tracking bytes past `budget` — the same safe
    /// direction as every other addition: a position dropped here simply
    /// defaults to `(Seq(0), DeadGaps::none())` at its next death, the same
    /// assumption every position outside this history already relies on,
    /// exact for one that really has been live since before any checkpoint
    /// existed and merely conservative for one that has not. A fresh call
    /// replaces whatever this position's entry last held, never merges with
    /// it: each caller already folds the previous value's own gaps into the
    /// one it passes.
    pub(super) fn record_live_from(
        &mut self,
        handle: H,
        live_from: Seq,
        gaps: DeadGaps,
        budget: usize,
    ) {
        let cost = super::revived_entry_bytes::<H>();
        if self.tracked_bytes + cost > budget {
            return;
        }
        let probe = handle.probe();
        let value = (handle, live_from, gaps);
        let replaced = self.revived.insert(probe, value).is_some();
        if !replaced {
            self.tracked_bytes += cost;
        }
    }

    /// Re-examines every position `revived` currently reads as part of the
    /// live trie against `target_seq`, the same live-under-a-target rule
    /// [`discard_suffix`](Self::discard_suffix) applies to a dead entry: one
    /// still live under `target_seq` — `live_from <= target_seq` and
    /// `target_seq` outside its own gaps — is left alone, still read as
    /// live; one that is not is removed and rebuilt as a dead entry (or
    /// freed at once, when no held checkpoint's saved length reaches it any
    /// more), its own `live_from` and gaps carried over unchanged and its
    /// `death_seq` set to `registry`'s current `next_seq()` — the same
    /// value an ordinary death recorded right now would carry, since this
    /// position has been read as live, by this state's own bookkeeping,
    /// continuously up to this exact moment. A stale entry, naming a slot
    /// `arena` no longer considers valid, is simply dropped: gone with
    /// whatever truncation invalidated it.
    ///
    /// A position `discard_suffix` or [`undo_reuse_at`](Self::undo_reuse_at)
    /// declares live under one rollback's own target is not, in general,
    /// live under every later rollback's target too — a rollback changes
    /// which version is current without walking every position such a
    /// change might affect, so `revived` otherwise has no way to learn that
    /// a position it once called live has stopped being reachable under a
    /// later target, short of that position dying again through an
    /// ordinary write [`die`](Self::die) would catch on its own.
    pub(in crate::arena) fn demote_stale_revivals(
        &mut self,
        target_seq: Seq,
        arena: &Arena<H::Item>,
        checkpoint_arena: CheckpointArena,
        registry: Option<&Registry>,
        budget: usize,
    ) {
        let Some(registry) = registry else { return };
        let stale: Vec<_> = self
            .revived
            .iter()
            .filter_map(|(&probe, &(handle, live_from, gaps))| {
                let still_live =
                    arena.is_valid(probe) && live_from <= target_seq && !gaps.contains(target_seq);
                (!still_live).then_some((probe, handle, live_from, gaps))
            })
            .collect();
        for (probe, handle, live_from, gaps) in stale {
            self.revived.remove(&probe);
            self.tracked_bytes -= super::revived_entry_bytes::<H>();
            if !arena.is_valid(probe) {
                continue;
            }
            match registry.protection_at(checkpoint_arena, probe.slot()) {
                None => self.push_free(handle, budget),
                Some(window) => self.push_dead(handle, window, live_from, gaps, budget),
            }
        }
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

    /// Removes `handle`'s own entry from `revived`, the dead deque, the
    /// deferred deque, the free list or the undone list — whichever
    /// currently holds one, at most one of them at a time. A position
    /// named by a still-applied journal entry has no entry of its own in
    /// any of them while it remains part of the live trie; one can appear
    /// there two ways: an ordinary later death, oblivious to that open
    /// journal entry, adds a dead or deferred entry, or an *older*
    /// generation's own journal entry for the very same position, undone
    /// first because [`undo_reuses_after`](Self::undo_reuses_after) walks
    /// newest first, already placed one — or the settled reuse this very
    /// journal entry stands for read the position as live in `revived`,
    /// never itself replaced by an ordinary death.
    /// [`undo_reuse_at`](Self::undo_reuse_at) calls this before deciding
    /// this generation's own fate, so that decision replaces whichever
    /// entry it finds instead of standing alongside it.
    fn withdraw_tracked(&mut self, handle: H) {
        let probe = handle.probe();
        if self.revived.remove(&probe).is_some() {
            self.tracked_bytes -= super::revived_entry_bytes::<H>();
            return;
        }
        if let Some(position) = self.dead.iter().position(|d| d.handle.probe() == probe) {
            self.dead.remove(position);
            self.tracked_bytes -= size_of::<DeadBlock<H>>();
            return;
        }
        if let Some(position) = self.deferred.iter().position(|d| d.handle.probe() == probe) {
            self.deferred.remove(position);
            self.tracked_bytes -= size_of::<DeadBlock<H>>();
            return;
        }
        if let Some(bucket) = self.free.get_mut(&handle.width())
            && let Some(position) = bucket.iter().position(|h| h.probe() == probe)
        {
            bucket.remove(position);
            self.tracked_bytes -= size_of::<H>();
            if bucket.is_empty() {
                self.empty_free_buckets += 1;
                if self.empty_free_buckets > crate::arena::EMPTY_BUCKET_RETENTION {
                    self.free.retain(|_, b| !b.is_empty());
                    self.empty_free_buckets = 0;
                }
            }
            return;
        }
        if let Some(position) = self.undone.iter().position(|u| u.handle.probe() == probe) {
            let entry = self.undone.remove(position);
            self.tracked_bytes -= size_of::<UndoneReuse<H>>();
            // The journal record this undone entry stood in for is a
            // different, older generation than the one now being undone —
            // otherwise `undo_reuses_after`'s own walk would have reached
            // it, not this one, first — so it is reconciled the same way
            // undoing it normally would: marked applied again, left for
            // this same walk to reach and resolve in its own turn.
            if let Some(record) = self.reused.iter_mut().find(|record| {
                record.handle.probe() == probe && record.reuse_seq == entry.reuse_seq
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
        // A position this reuse's own content later died from again — an
        // ordinary death recorded, like any other, once no held checkpoint
        // reaches it, oblivious to this still-open journal entry for the
        // very same content — already sits in the dead or deferred deque
        // under that later death's own bookkeeping. Undoing the reuse
        // decides this position's fate from scratch below, so any such
        // entry is withdrawn first: applying that decision on top of it,
        // rather than in its place, would leave the position doubly
        // tracked.
        self.withdraw_tracked(handle);
        if let Some((window, live_from, gaps)) = self.reused[index].window {
            let (_, _, death_seq) = window;
            if target_seq < live_from {
                // Not yet live, under target_seq, in the lifetime this
                // reuse's own claim came from either: restore the entry to
                // the dead deque exactly as it stood before that claim,
                // rather than resurrecting or freeing content target_seq
                // never reached.
                self.reused.remove(index);
                self.tracked_bytes -= size_of::<ReuseRecord<H>>();
                self.push_dead_ordered(handle, window, live_from, gaps, budget);
                return;
            }
            if death_seq > target_seq && !gaps.contains(target_seq) {
                // Live under target_seq, in the lifetime that preceded this
                // reuse: the restored version's own root already reaches it
                // through that lifetime, and the ordinary live-trie count
                // already reports it. That lifetime's own `live_from` and
                // gaps carry forward the same way a plain revival's does,
                // with this lifetime folded in, for whichever later death
                // finds this position dead again.
                self.reused.remove(index);
                self.tracked_bytes -= size_of::<ReuseRecord<H>>();
                let next = registry.map_or(Seq(u64::MAX), Registry::next_seq);
                let gaps = gaps.push((death_seq, next));
                self.record_live_from(handle, live_from, gaps, budget);
                return;
            }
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
    /// Drops the revived map first, then the journal, then the dead and
    /// deferred deques and the undone list, then the free list: a revived
    /// entry only ever sharpens a future death's own `live_from` below the
    /// safe default of `Seq(0)`, on a position that is not tracked as dead,
    /// deferred, undone or free at all right now, so it costs nothing
    /// currently reusable to drop; a journal entry only serves a future
    /// rollback's undo, never a future allocation, so it costs the least
    /// reuse opportunity to drop next; a dead, deferred or undone entry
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
        while self.tracking_bytes() > budget
            && let Some((&position, _)) = self.revived.iter().next_back()
        {
            self.revived.remove(&position);
            self.tracked_bytes -= super::revived_entry_bytes::<H>();
        }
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
