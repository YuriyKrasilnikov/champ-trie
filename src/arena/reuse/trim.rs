//! Reconciling a state's bookkeeping against a rollback target, and
//! trimming everything down to a newly lowered byte ceiling.

use std::collections::VecDeque;
use std::mem::size_of;
use std::ops::Bound;

use crate::CheckpointArena;
use crate::registry::{Registry, Seq};

use super::{DeadBlock, DeadGaps, Handle, ReuseState};

impl<H: Handle> ReuseState<H> {
    /// Reconciles this state against a rollback to `target_seq`, restoring
    /// `truncated_len` (the target's own saved length in this arena, from
    /// before the truncation this same rollback is about to apply — never
    /// read from the arena itself, which the truncation has not touched
    /// yet): a position at or beyond it is gone with the suffix regardless
    /// of anything else and is dropped outright, stretch table included.
    ///
    /// Below that length, two symmetric passes decide every remaining
    /// entry's fate. The dead and deferred deques hold their own entries in
    /// nondecreasing `death_seq` order, so every one needing a decision
    /// lies in a suffix of each: one with `live_from <= target_seq <
    /// death_seq`, and `target_seq` outside its own (pruned) stretches, is
    /// live under `target_seq` and moves to `live_history`, its own
    /// `live_from` carried forward and the lifetime this pass just closed —
    /// `[death_seq, next_seq)` — folded into its stretches; one failing to
    /// qualify stays, restoring its exact original position once the walk
    /// ends. `live_history` itself is walked the other way: an entry whose
    /// `live_from` is later than `target_seq` (found by one range query,
    /// [`live_from_index`](ReuseState::live_from_index)), or whose stretches
    /// (pruned first) cover it, is not live under `target_seq` after all,
    /// and returns to the dead deque with `death_seq` set to this
    /// rollback's own moment and a protection window rebuilt from the
    /// checkpoints registry still holds — or to the free list, when none of
    /// them reaches this far. Finally, a `live_history` entry whose
    /// `live_from` is at or before the oldest checkpoint registry still
    /// holds, with every one of its stretches ending at or before it too,
    /// is dropped outright: every target any future rollback could ever
    /// name is at or after that oldest sequence number, so no query could
    /// ever tell such an entry apart from the trivial default `die` already
    /// assumes for one it holds nothing about.
    ///
    /// `next_seq` and `registry`'s oldest held sequence number are each
    /// read once here, not once per entry either pass touches.
    pub(in crate::arena) fn discard_deaths_after(
        &mut self,
        target_seq: Seq,
        truncated_len: usize,
        checkpoint_arena: CheckpointArena,
        registry: Option<&Registry>,
        budget: usize,
    ) {
        let next_seq = registry.map_or(Seq(u64::MAX), Registry::next_seq);
        let dead_visited =
            self.promote_suffix(target_seq, truncated_len, next_seq, registry, budget, |s| {
                &mut s.dead
            });
        let deferred_visited =
            self.promote_suffix(target_seq, truncated_len, next_seq, registry, budget, |s| {
                &mut s.deferred
            });
        self.demote_stale_live(
            target_seq,
            truncated_len,
            next_seq,
            checkpoint_arena,
            registry,
            budget,
        );
        let oldest_held = registry.and_then(Registry::oldest_held_seq);
        self.prune_forever_live(oldest_held);
        #[cfg(test)]
        {
            self.discard_visited +=
                u64::try_from(dead_visited + deferred_visited).expect("a step count fits u64");
        }
        #[cfg(not(test))]
        let _ = (dead_visited, deferred_visited);
    }

    /// Walks the suffix of `field(self)` whose `death_seq` exceeds
    /// `target_seq`, from the back, promoting each entry live under
    /// `target_seq` into `live_history` and keeping the rest. Returns how
    /// many entries the walk popped, promoted or not — the cost this walk
    /// actually pays, since a kept entry does not end it.
    fn promote_suffix(
        &mut self,
        target_seq: Seq,
        truncated_len: usize,
        next_seq: Seq,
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
            let probe = entry.handle.probe();
            if probe.slot() >= truncated_len {
                // Gone with the truncation this same rollback is about to
                // apply; nothing to re-file.
                self.tracked_bytes -= size_of::<DeadBlock<H>>();
                self.take_dead_gaps(probe);
                continue;
            }
            let mut gaps = self.take_dead_gaps(probe);
            gaps.prune(registry);
            if entry.live_from <= target_seq && !gaps.contains(target_seq) {
                self.tracked_bytes -= size_of::<DeadBlock<H>>();
                gaps.push((entry.death_seq, next_seq));
                self.live_history_insert(entry.handle, entry.live_from, gaps, budget);
            } else {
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
    /// more. A stretch's `start` is never below its own entry's
    /// `live_from` (every stretch closes a lifetime that began no earlier
    /// than it), so `target_seq < live_from` and `target_seq` inside a
    /// stretch never both hold for the same entry: the two passes below
    /// never touch the same position twice.
    fn demote_stale_live(
        &mut self,
        target_seq: Seq,
        truncated_len: usize,
        next_seq: Seq,
        checkpoint_arena: CheckpointArena,
        registry: Option<&Registry>,
        budget: usize,
    ) {
        let Some(registry) = registry else { return };
        let mut stale = Vec::new();
        for group in self
            .live_from_index
            .range((Bound::Excluded(target_seq), Bound::Unbounded))
        {
            stale.extend(group.1.iter().copied());
        }
        for probe in self.gapped.clone() {
            let Some(entry) = self.live_history.get_mut(&probe) else {
                continue;
            };
            entry.gaps.prune(Some(registry));
            if entry.gaps.is_empty() {
                self.gapped.remove(&probe);
            } else if entry.live_from <= target_seq && entry.gaps.contains(target_seq) {
                stale.push(probe);
            }
        }
        for probe in stale {
            let Some((handle, live_from, gaps)) = self.live_history_remove(probe) else {
                continue;
            };
            if probe.slot() >= truncated_len {
                // Gone with the truncation this same rollback is about to
                // apply.
                continue;
            }
            match registry.protection_at_or_after(checkpoint_arena, probe.slot(), live_from) {
                None => self.push_free(handle, budget),
                Some((first, last, _)) => {
                    debug_assert!(
                        first >= live_from,
                        "a rebuilt protection window must start at or after live_from"
                    );
                    self.push_dead_ordered(
                        handle,
                        (first, last, next_seq),
                        live_from,
                        gaps,
                        budget,
                    );
                }
            }
        }
    }

    /// Drops every `live_history` entry no future rollback could ever tell
    /// apart from the trivial default `die` assumes for one it holds
    /// nothing about: `live_from` at or before `oldest_held`, and every
    /// stretch ending at or before it too. `None` means no checkpoint is
    /// held at all, so every entry qualifies — nothing could ever query
    /// this state's history again until a new checkpoint exists, and any
    /// such checkpoint's own sequence number is later than everything
    /// recorded here already.
    fn prune_forever_live(&mut self, oldest_held: Option<Seq>) {
        let forever_live = |live_from: Seq, gaps: &DeadGaps| {
            oldest_held.is_none_or(|oldest| {
                live_from <= oldest && gaps.0.iter().all(|&(_, end)| end <= oldest)
            })
        };
        let stale: Vec<_> = self
            .live_history
            .iter()
            .filter(|(_, entry)| forever_live(entry.live_from, &entry.gaps))
            .map(|(&probe, _)| probe)
            .collect();
        for probe in stale {
            self.live_history_remove(probe);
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
