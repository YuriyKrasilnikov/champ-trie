//! Reconciling a state's bookkeeping against a rollback target, and
//! trimming everything down to a newly lowered byte ceiling.

use std::collections::VecDeque;
use std::mem::size_of;
use std::ops::Bound;

use crate::CheckpointArena;
use crate::registry::{Registry, Seq};

use super::history::{LiveFromBoundMemo, live_from_bound, needed};
#[cfg(test)]
use super::regimes::Regime;
use super::{AmongEqualDeaths, DeadBlock, Handle, ReuseState};

/// What one rollback reconcile needs everywhere below, gathered once so no
/// pass here takes more than a handful of its own parameters: the target
/// sequence number, its own saved length in `arena` (the truncation this
/// same rollback is about to apply, read from the checkpoint being rolled
/// back to rather than the arena, which still holds its pre-truncation
/// length), the registry's next sequence number, `arena` itself, and the
/// newest held checkpoint strictly before that next sequence number,
/// together with its own saved length — the one query
/// [`promote_suffix`](ReuseState::promote_suffix) needs for every closing
/// stretch it might record, read once for the whole reconcile rather than
/// once per entry — and the release epoch all of it was read at.
struct ReconcileTarget {
    target_seq: Seq,
    truncated_len: usize,
    next_seq: Seq,
    epoch: u64,
    arena: CheckpointArena,
    stretch_bound: Option<(Seq, usize)>,
}

impl<H: Handle> ReuseState<H> {
    /// Reconciles this state against a rollback to `target_seq`, restoring
    /// `truncated_len` (the target's own saved length in this arena, from
    /// before the truncation this same rollback is about to apply — never
    /// read from the arena itself, which the truncation has not touched
    /// yet): a position at or beyond it is gone with the suffix regardless
    /// of anything else and is dropped outright, stretch table included,
    /// whether this state reads it as live
    /// ([`drop_live_above`](Self::drop_live_above), which runs first) or
    /// holds it dead or deferred.
    ///
    /// Below that length, two symmetric passes decide every remaining
    /// entry's fate. The dead and deferred deques hold their own entries in
    /// nondecreasing `death_seq` order, so every one needing a decision
    /// lies in a suffix of each: one with `live_from <= target_seq <
    /// death_seq`, and `target_seq` outside its own (pruned) stretches, is
    /// live under `target_seq` and moves to `live_history`, its own
    /// `live_from` carried forward and the lifetime this pass just closed —
    /// `[death_seq, next_seq)` — folded into its stretches when it is still
    /// needed; one failing to qualify stays, restoring its exact original
    /// position once the walk ends. `live_history` itself is walked the
    /// other way: an entry whose `live_from` is later than `target_seq`
    /// (found by one range query, [`live_from_index`](ReuseState::live_from_index)),
    /// or whose stretches (pruned first) cover it, is not live under
    /// `target_seq` after all, and returns to the dead deque with
    /// `death_seq` set to this rollback's own moment and a protection
    /// window rebuilt from the checkpoints registry still holds — or to the
    /// free list, when none of them reaches this far. Finally,
    /// [`sweep`](Self::sweep) runs once, the same bounded step
    /// [`settle_claim`](Self::settle_claim) and [`die`](Self::die) run, so a
    /// rollback also makes incremental progress retiring whatever
    /// `live_history` no longer needs, rather than leaving that entirely to
    /// later settles and deaths.
    ///
    /// `next_seq` and the newest held checkpoint's own saved length in
    /// `checkpoint_arena` (for the closing stretch every revival this call
    /// promotes might need — see [`promote_suffix`](Self::promote_suffix))
    /// are each read once here, not once per entry either pass touches.
    pub(in crate::arena) fn discard_deaths_after(
        &mut self,
        target_seq: Seq,
        truncated_len: usize,
        checkpoint_arena: CheckpointArena,
        registry: Option<&Registry>,
        budget: usize,
    ) {
        let (next_seq, epoch) = registry.map_or((Seq(u64::MAX), 0), Registry::next_seq_and_epoch);
        let target = ReconcileTarget {
            target_seq,
            truncated_len,
            next_seq,
            epoch,
            arena: checkpoint_arena,
            stretch_bound: registry.and_then(|r| r.newest_before(checkpoint_arena, next_seq)),
        };
        self.drop_live_above(truncated_len);
        let mut memo: LiveFromBoundMemo = None;
        let dead_visited =
            self.promote_suffix(&target, registry, budget, &mut memo, |s| &mut s.dead);
        let deferred_visited =
            self.promote_suffix(&target, registry, budget, &mut memo, |s| &mut s.deferred);
        self.demote_stale_live(&target, registry, budget);
        self.sweep(checkpoint_arena, registry, epoch);
        #[cfg(test)]
        {
            self.discard_visited +=
                u64::try_from(dead_visited + deferred_visited).expect("a step count fits u64");
        }
        #[cfg(not(test))]
        let _ = (dead_visited, deferred_visited);
    }

    /// Removes every `live_history` record naming a position at or beyond
    /// `truncated_len`, its index entry, its stretch table and its bytes
    /// with it: the truncation this same rollback is about to apply takes
    /// those positions away, and the version it restores reaches none of
    /// them, whatever any record says about them. So no record of a
    /// position can still be waiting when an allocation is handed that
    /// position again under a new generation.
    ///
    /// `live_history` is keyed by a stamped index ordered by slot first —
    /// held by `idx_orders_by_slot_before_generation` — so the records at
    /// or beyond a length are exactly a suffix of it: this costs one
    /// removal per record removed, never a pass over the table.
    fn drop_live_above(&mut self, truncated_len: usize) {
        while let Some(&probe) = self.live_history.keys().next_back()
            && probe.slot() >= truncated_len
        {
            self.live_history_remove(probe);
            #[cfg(test)]
            self.note(Regime::LiveEntryTruncatedAway);
        }
    }

    /// Walks the suffix of `field(self)` whose `death_seq` exceeds
    /// `target_seq`, from the back, promoting each entry live under
    /// `target_seq` into `live_history` and keeping the rest. Returns how
    /// many entries the walk popped, promoted or not — the cost this walk
    /// actually pays, since a kept entry does not end it.
    ///
    /// A promoted entry's closing stretch `[death_seq, next_seq)` is folded
    /// in only when `target.stretch_bound` — the newest held checkpoint's
    /// own (sequence number, saved length), found once by the caller for
    /// `target.next_seq` rather than once per entry here — puts a
    /// checkpoint old enough to still reach this position inside it:
    /// otherwise no checkpoint created hereafter, whose sequence number is
    /// always at or past `target.next_seq`, could ever land inside
    /// `[death_seq, next_seq)` either, so recording it would cost bytes no
    /// query could ever need answered.
    ///
    /// The revived record itself is inserted only when it is still
    /// needed: some checkpoint old enough — held strictly before its own
    /// `live_from`, via `live_from_bound` and `memo` — still reaches this
    /// position, or the closing stretch just decided above survives.
    /// Otherwise every audience member already reads this position exactly
    /// as the trivial default would, and inserting it would only file one
    /// table entry per revived position for the next sweep step to throw
    /// away.
    fn promote_suffix(
        &mut self,
        target: &ReconcileTarget,
        registry: Option<&Registry>,
        budget: usize,
        memo: &mut LiveFromBoundMemo,
        field: impl Fn(&mut Self) -> &mut VecDeque<DeadBlock<H>>,
    ) -> usize {
        let mut visited = 0;
        let mut kept: Vec<DeadBlock<H>> = Vec::new();
        loop {
            let past_target = field(self)
                .back()
                .is_some_and(|back| back.death_seq > target.target_seq);
            if !past_target {
                break;
            }
            let entry = field(self)
                .pop_back()
                .expect("just confirmed a back entry past target_seq");
            visited += 1;
            let probe = entry.handle.probe();
            if probe.slot() >= target.truncated_len {
                // Gone with the truncation this same rollback is about to
                // apply; nothing to re-file.
                self.tracked_bytes -= size_of::<DeadBlock<H>>();
                self.take_dead_gaps(probe);
                #[cfg(test)]
                self.note(Regime::SuffixEntryTruncatedAway);
                continue;
            }
            let mut gaps = self.take_dead_gaps(probe);
            gaps.prune(registry, target.arena, probe.slot());
            if entry.live_from <= target.target_seq && !gaps.contains(target.target_seq) {
                self.tracked_bytes -= size_of::<DeadBlock<H>>();
                let had_stretch_bound = needed(target.stretch_bound, entry.death_seq, probe.slot());
                if had_stretch_bound {
                    gaps.push((entry.death_seq, target.next_seq));
                }
                let has_stretch = !gaps.is_empty();
                let record_needed = registry.is_none_or(|r| {
                    let bound = live_from_bound(memo, r, target.arena, entry.live_from);
                    needed(bound, Seq(0), probe.slot()) || has_stretch
                });
                if record_needed {
                    self.live_history_insert(entry.handle, entry.live_from, gaps, budget);
                    #[cfg(test)]
                    self.note(if has_stretch {
                        Regime::RevivedWithRecordAndStretch
                    } else {
                        Regime::RevivedWithRecordNoStretch
                    });
                } else {
                    #[cfg(test)]
                    self.note(Regime::RevivedWithoutRecord);
                }
            } else {
                #[cfg(test)]
                self.note(if entry.live_from > target.target_seq {
                    Regime::KeptBornAfterTarget
                } else {
                    Regime::KeptTargetInsideStretch
                });
                if !gaps.is_empty() {
                    self.set_dead_gaps(probe, gaps, budget);
                }
                kept.push(entry);
            }
        }
        let queue = field(self);
        for entry in kept.into_iter().rev() {
            queue.push_back(entry);
        }
        visited
    }

    /// Finds every `live_history` entry not live under `target_seq` — one
    /// whose `live_from` is later, via `live_from_index`'s range query, or
    /// one whose (pruned) stretches cover it, checked only among the
    /// entries `gapped` names — and rebuilds each as a dead entry, or frees
    /// it when no held checkpoint's saved length reaches its position any
    /// more. Every entry it sees names a position below the restored
    /// length, [`drop_live_above`](Self::drop_live_above) having already
    /// retired the rest. The stretches `gapped` names are pruned first, but
    /// only once per release epoch: a stretch loses its audience only when a
    /// checkpoint leaves the held list, so repeating that walk at one epoch
    /// could only find again exactly what the walk before it already found.
    /// Whether a stretch covers `target_seq` is still asked of every one of
    /// them, which needs no registry at all. A rebuilt entry's own
    /// `death_seq` is this rollback's own
    /// moment, at or past every `death_seq` the dead deque already holds, so
    /// the place the deque's nondecreasing order leaves it is the back
    /// (see [`AmongEqualDeaths::Behind`]) and no entry has to move aside,
    /// however many one rollback rebuilds at once.
    /// A stretch's `start` is never below its own entry's
    /// `live_from` (every stretch closes a lifetime that began no earlier
    /// than it), so `target_seq < live_from` and `target_seq` inside a
    /// stretch never both hold for the same entry: the two passes below
    /// never touch the same position twice. `gapped` names the rare
    /// position carrying a stretch at all — a held checkpoint registered
    /// between a death and the revival that closed it — so this walk stays
    /// small however large `live_history` itself grows.
    #[cfg_attr(not(test), allow(unused_variables))]
    fn demote_stale_live(
        &mut self,
        target: &ReconcileTarget,
        registry: Option<&Registry>,
        budget: usize,
    ) {
        let Some(registry) = registry else { return };
        // `true` marks a probe staled because the rollback target falls
        // inside one of its own stretches, rather than because its
        // `live_from` is later than the target.
        let mut stale: Vec<(_, bool)> = Vec::new();
        for (_, group) in self
            .live_from_index
            .range((Bound::Excluded(target.target_seq), Bound::Unbounded))
        {
            stale.extend(group.iter().copied().map(|probe| (probe, false)));
        }
        let gapped: Vec<_> = self.gapped.iter().copied().collect();
        #[cfg(test)]
        {
            self.reconcile_visited +=
                u64::try_from(stale.len() + gapped.len()).expect("a step count fits u64");
        }
        let prune_stretches = self.gapped_pruned_epoch != Some(target.epoch);
        for probe in gapped {
            if prune_stretches
                && self
                    .prune_live_gaps(probe, registry, target.arena)
                    .is_none()
            {
                continue;
            }
            if let Some(entry) = self.live_history.get(&probe)
                && entry.live_from <= target.target_seq
                && entry.gaps.contains(target.target_seq)
            {
                stale.push((probe, true));
            }
        }
        if prune_stretches {
            self.gapped_pruned_epoch = Some(target.epoch);
        }
        for (probe, from_stretch) in stale {
            let Some((handle, live_from, gaps)) = self.live_history_remove(probe) else {
                continue;
            };
            match registry.protection_at_or_after(target.arena, probe.slot(), live_from) {
                None => {
                    self.push_free(handle, budget);
                    #[cfg(test)]
                    self.note(if from_stretch {
                        Regime::DemotedByStretch
                    } else {
                        Regime::DemotedToFreeByLiveFrom
                    });
                }
                Some((first, last, _)) => {
                    debug_assert!(
                        first >= live_from,
                        "a rebuilt protection window must start at or after live_from"
                    );
                    debug_assert!(
                        self.dead
                            .back()
                            .is_none_or(|back| back.death_seq <= target.next_seq),
                        "this rollback's own moment is at or past every recorded death"
                    );
                    self.push_dead_ordered(
                        handle,
                        (first, last, target.next_seq),
                        live_from,
                        gaps,
                        budget,
                        AmongEqualDeaths::Behind,
                    );
                    #[cfg(test)]
                    self.note(if from_stretch {
                        Regime::DemotedByStretch
                    } else {
                        Regime::DemotedToDeadByLiveFrom
                    });
                }
            }
        }
    }

    /// Trims this state's own bookkeeping down to at most `budget` bytes:
    /// called whenever the memory policy's `dead_tracking_bytes` ceiling
    /// changes, so the report it bounds never lags behind a lowered ceiling.
    /// A raised or unchanged ceiling leaves every loop below a no-op.
    ///
    /// Drops `live_history` first, then its own stretch tables, then the
    /// dead and deferred deques' own stretch tables and entries, then the
    /// free list: a `live_history` entry only ever sharpens a future
    /// death's own `live_from` below the safe default of `Seq(0)`, on a
    /// position that is not tracked as dead, deferred or free at all right
    /// now, so it costs nothing currently reusable to drop; a dead or
    /// deferred entry still needs its protection checked before anything
    /// can claim it, while a free entry is reusable immediately, so the
    /// free list is trimmed last.
    pub(in crate::arena) fn trim_to_budget(&mut self, budget: usize) {
        if self.tracking_bytes() > budget {
            #[cfg(test)]
            self.note(Regime::TrimmedOnLoweredCeiling);
        }
        while self.tracking_bytes() > budget
            && let Some(&probe) = self.live_history.keys().next_back()
        {
            self.live_history_remove(probe);
        }
        while self.tracking_bytes() > budget
            && let Some(&probe) = self.dead_gaps.keys().next_back()
        {
            self.take_dead_gaps(probe);
        }
        while self.tracking_bytes() > budget
            && let Some(popped) = self.dead.pop_back()
        {
            self.tracked_bytes -= size_of::<DeadBlock<H>>();
            self.take_dead_gaps(popped.handle.probe());
        }
        while self.tracking_bytes() > budget
            && let Some(popped) = self.deferred.pop_back()
        {
            self.tracked_bytes -= size_of::<DeadBlock<H>>();
            self.take_dead_gaps(popped.handle.probe());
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
