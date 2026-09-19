//! Claiming a handle for reuse from the free list or the dead deque, and
//! reversing that claim if the plan that took it discards instead of
//! committing.

use std::collections::VecDeque;
use std::mem::size_of;

use safe_bump::Arena;

use crate::CheckpointArena;
use crate::arena::EMPTY_BUCKET_RETENTION;
use crate::registry::{Registry, Seq};

use super::history::needed;
#[cfg(test)]
use super::regimes::Regime;
use super::{
    AmongEqualDeaths, Claim, DEAD_INSPECTION_BUDGET, DeadBlock, DeadGaps, DeathWindow, Handle,
    ReuseState,
};

impl<H: Handle> ReuseState<H> {
    /// Adds `handle` to the free list, grouped by width, unless doing so
    /// would push this state's tracking bytes past `budget`. Filling a width
    /// bucket [`try_reuse`] had kept warm, mapped to an empty `Vec`,
    /// decrements `empty_free_buckets`; a bucket freshly created for a width
    /// with no existing entry does not touch that count.
    pub(super) fn push_free(&mut self, handle: H, budget: usize) {
        if self.tracked_bytes + size_of::<H>() > budget {
            #[cfg(test)]
            {
                self.budget_evictions += 1;
                self.note(Regime::RefusedPushFree);
            }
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
    /// `window` and `live_from` (see [`DeadBlock`]), unless doing so would
    /// push this state's tracking bytes past `budget`. Used for a fresh
    /// death: [`try_reuse`] always inspects from the front, so a new death
    /// takes its place at the end of the queue. `gaps`, when nonempty, joins
    /// [`ReuseState::dead_gaps`] under the same budget check, independent of
    /// whether the `DeadBlock` itself was recorded.
    pub(super) fn push_dead(
        &mut self,
        handle: H,
        window: DeathWindow,
        live_from: Seq,
        gaps: DeadGaps,
        budget: usize,
    ) {
        if self.tracked_bytes + size_of::<DeadBlock<H>>() > budget {
            #[cfg(test)]
            {
                self.budget_evictions += 1;
                self.note(Regime::RefusedPushDead);
            }
            return;
        }
        let (first, last, death_seq) = window;
        self.dead.push_back(DeadBlock {
            handle,
            first,
            last,
            death_seq,
            live_from,
        });
        self.tracked_bytes += size_of::<DeadBlock<H>>();
        if !gaps.is_empty() {
            self.set_dead_gaps(handle.probe(), gaps, budget);
        }
    }

    /// Reinserts `handle` into the dead deque at the position its own
    /// `death_seq` keeps the deque's nondecreasing order at, `among`
    /// choosing which end of the entries already holding that same
    /// `death_seq` it lands on, unless doing so would push this state's
    /// tracking bytes past `budget`.
    ///
    /// [`restore_claim`](Self::restore_claim) files a claim
    /// [`AmongEqualDeaths::Ahead`]: a claim taken from the dead deque
    /// always came from the front of that deque as it stood at the time,
    /// but [`try_reuse`] can have swapped the deferred deque in behind it
    /// since, so the front is not always where this handle's own
    /// `death_seq` belongs any more — the first entry whose own `death_seq`
    /// is at least this one's is, usually the very front, where every entry
    /// restored from a fresh, unswapped deque shares its death with the
    /// rest of the round [`try_reuse`] met it in.
    ///
    /// A rollback rebuilding a dead entry files it
    /// [`AmongEqualDeaths::Behind`] instead: its `death_seq` is that
    /// rollback's own moment, at or past every death already recorded, so
    /// the place it belongs is the back of the deque and no entry has to
    /// move aside for it, however many one rollback rebuilds at once.
    pub(super) fn push_dead_ordered(
        &mut self,
        handle: H,
        window: DeathWindow,
        live_from: Seq,
        gaps: DeadGaps,
        budget: usize,
        among: AmongEqualDeaths,
    ) {
        if self.tracked_bytes + size_of::<DeadBlock<H>>() > budget {
            #[cfg(test)]
            {
                self.budget_evictions += 1;
                self.note(Regime::RefusedPushDeadOrdered);
            }
            return;
        }
        let (first, last, death_seq) = window;
        let position = match among {
            AmongEqualDeaths::Ahead => self.dead.partition_point(|d| d.death_seq < death_seq),
            AmongEqualDeaths::Behind => self.dead.partition_point(|d| d.death_seq <= death_seq),
        };
        #[cfg(test)]
        {
            let moved = position.min(self.dead.len() - position);
            self.ordered_insert_moves += u64::try_from(moved).expect("a move count fits u64");
        }
        self.dead.insert(
            position,
            DeadBlock {
                handle,
                first,
                last,
                death_seq,
                live_from,
            },
        );
        self.tracked_bytes += size_of::<DeadBlock<H>>();
        if !gaps.is_empty() {
            self.set_dead_gaps(handle.probe(), gaps, budget);
        }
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
    /// free (its own stretch table, if any, dropped along with it, since a
    /// free position needs neither `live_from` nor stretches) and, if its
    /// width matches, is returned directly instead of round-tripping
    /// through the free list; one still protected moves to the back of the
    /// deferred deque for a later attempt, its own stretch table (if any)
    /// left in place under the same key, keeping the dead deque itself in
    /// nondecreasing `death_seq` order. Once the dead deque empties this
    /// way, it swaps with the deferred one, so the candidates deferred this
    /// round become the next round's own inspection order, and the
    /// now-empty deque left behind — carrying whatever capacity the side it
    /// swapped from had reserved — releases that reservation, so the pair
    /// together never holds more than one round's own capacity plus
    /// whatever the newly active side grows to next. A candidate promoted
    /// or deferred this way, rather than matched, is not part of the
    /// returned [`Claim`]: see its documentation for what
    /// [`restore_claim`](Self::restore_claim) does and does not undo.
    /// Returns `None` when neither source has a usable candidate, leaving
    /// the caller to allocate fresh.
    pub(in crate::arena) fn try_reuse(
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
                    // A method call here would need the whole of `self`
                    // while `bucket` still borrows `self.free`.
                    #[cfg(test)]
                    {
                        self.regime_counts[Regime::ClaimFromFreeList.index()] += 1;
                    }
                    break;
                }
                #[cfg(test)]
                {
                    self.regime_counts[Regime::StaleHandleDiscarded.index()] += 1;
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
                self.take_dead_gaps(candidate.handle.probe());
                #[cfg(test)]
                self.note(Regime::StaleHandleDiscarded);
                continue;
            }
            let held = registry.is_some_and(|r| r.held_in(candidate.first, candidate.last));
            if held {
                self.deferred.push_back(candidate);
                self.tracked_bytes += size_of::<DeadBlock<H>>();
                #[cfg(test)]
                self.note(Regime::CandidateDeferredStillProtected);
                continue;
            }
            if found.is_none() && candidate.handle.width() == width {
                let window = (candidate.first, candidate.last, candidate.death_seq);
                let gaps = self.take_dead_gaps(candidate.handle.probe());
                found = Some(Claim {
                    handle: candidate.handle,
                    window: Some((window, candidate.live_from, gaps)),
                });
                #[cfg(test)]
                self.note(Regime::ClaimFromDeadDeque);
            } else {
                self.take_dead_gaps(candidate.handle.probe());
                self.push_free(candidate.handle, budget);
            }
        }
        if self.dead.is_empty() {
            std::mem::swap(&mut self.dead, &mut self.deferred);
            self.deferred = VecDeque::new();
            #[cfg(test)]
            self.note(Regime::DequesSwapped);
        }
        found
    }

    /// Settles a claim [`try_reuse`] handed out once the plan that claimed it
    /// has published: the content this reuse just wrote is live from this
    /// exact moment on. Recorded in `live_history`, with no stretches of its
    /// own yet, only when the newest held checkpoint's own saved length in
    /// `arena` still reaches this position — one that cannot even name it
    /// would read it exactly as the trivial default already does, recorded
    /// or not.
    ///
    /// Either way, also runs one step of [`sweep`](Self::sweep) over
    /// `live_history`: the incremental step a workload that never rolls
    /// back still needs to keep it bounded by how much a held checkpoint
    /// could still ask about, not by every reuse ever settled. One registry
    /// lock serves the settling decision, and [`sweep`](Self::sweep) takes
    /// at most one more.
    pub(in crate::arena) fn settle_claim(
        &mut self,
        claim: &Claim<H>,
        arena: CheckpointArena,
        registry: Option<&Registry>,
        budget: usize,
    ) {
        let Some(registry) = registry else {
            #[cfg(test)]
            self.note(Regime::SettleNoCheckpointHeld);
            return;
        };
        let (next_seq, newest_held, epoch) = registry.next_seq_and_newest_held(arena);
        let position = claim.handle.probe().slot();
        if needed(newest_held, Seq(0), position) {
            self.live_history_insert(claim.handle, next_seq, DeadGaps::none(), budget);
            #[cfg(test)]
            self.note(Regime::SettleRecorded);
        } else {
            #[cfg(test)]
            self.note(Regime::SettleSkippedNoAudience);
        }
        self.sweep(arena, Some(registry), epoch);
    }

    /// Returns a claim [`try_reuse`] handed out to the structure it came
    /// from, unclaimed: the free list when it carried no window and came
    /// from there, or the dead deque under its original window,
    /// `death_seq`-ordered position and stretch table when it came from
    /// there. Used when the plan that claimed it discards instead of
    /// committing. Reverses exactly this one claim; see [`Claim`]'s
    /// documentation for what the same [`try_reuse`] call may also have
    /// done to other candidates, which this does not touch.
    pub(in crate::arena) fn restore_claim(&mut self, claim: Claim<H>, budget: usize) {
        match claim.window {
            None => {
                self.push_free(claim.handle, budget);
                #[cfg(test)]
                self.note(Regime::RestoreToFreeList);
            }
            Some((window, live_from, gaps)) => {
                self.push_dead_ordered(
                    claim.handle,
                    window,
                    live_from,
                    gaps,
                    budget,
                    AmongEqualDeaths::Ahead,
                );
                #[cfg(test)]
                self.note(Regime::RestoreToDeadDeque);
            }
        }
    }
}
