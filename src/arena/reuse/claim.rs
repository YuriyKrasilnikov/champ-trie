//! Claiming a handle for reuse from the free list, the dead deque or the
//! undone list, and reversing that claim if the plan that took it discards
//! instead of committing.

use std::collections::VecDeque;
use std::mem::size_of;

use safe_bump::Arena;

use crate::arena::EMPTY_BUCKET_RETENTION;
use crate::registry::{Registry, Seq};

use super::journal::UndoneReuse;
use super::{Claim, DEAD_INSPECTION_BUDGET, DeadBlock, DeadGaps, DeathWindow, Handle, ReuseState};

impl<H: Handle> ReuseState<H> {
    /// Adds `handle` to the free list, grouped by width, unless doing so
    /// would push this state's tracking bytes past `budget`. Filling a width
    /// bucket [`try_reuse`] had kept warm, mapped to an empty `Vec`,
    /// decrements `empty_free_buckets`; a bucket freshly created for a width
    /// with no existing entry does not touch that count.
    pub(super) fn push_free(&mut self, handle: H, budget: usize) {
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
    /// `window` and `live_from` (see [`DeadBlock`]), unless doing so would
    /// push this state's tracking bytes past `budget`. Used for a fresh
    /// death: [`try_reuse`] always inspects from the front, so a new death
    /// takes its place at the end of the queue.
    pub(super) fn push_dead(
        &mut self,
        handle: H,
        window: DeathWindow,
        live_from: Seq,
        gaps: DeadGaps,
        budget: usize,
    ) {
        if self.tracked_bytes + size_of::<DeadBlock<H>>() > budget {
            return;
        }
        let (first, last, death_seq) = window;
        self.dead.push_back(DeadBlock {
            handle,
            first,
            last,
            death_seq,
            live_from,
            gaps,
        });
        self.tracked_bytes += size_of::<DeadBlock<H>>();
    }

    /// Reinserts `handle` into the dead deque at the position its own
    /// `death_seq` keeps the deque's nondecreasing order at, ahead of
    /// every entry sharing that same `death_seq`, unless doing so would
    /// push this state's tracking bytes past `budget`. Used only by
    /// [`restore_claim`](Self::restore_claim): a claim taken from the dead
    /// deque always came from the front of that deque as it stood at the
    /// time, but [`try_reuse`] can have swapped the deferred deque in
    /// behind it since, so the front is not always where this handle's
    /// own `death_seq` belongs any more — the first entry whose own
    /// `death_seq` is at least this one's is, usually the very front,
    /// where every entry restored from a fresh, unswapped deque shares its
    /// death with the rest of the round [`try_reuse`] met it in.
    pub(super) fn push_dead_ordered(
        &mut self,
        handle: H,
        window: DeathWindow,
        live_from: Seq,
        gaps: DeadGaps,
        budget: usize,
    ) {
        if self.tracked_bytes + size_of::<DeadBlock<H>>() > budget {
            return;
        }
        let (first, last, death_seq) = window;
        let position = self
            .dead
            .iter()
            .position(|d| d.death_seq >= death_seq)
            .unwrap_or(self.dead.len());
        self.dead.insert(
            position,
            DeadBlock {
                handle,
                first,
                last,
                death_seq,
                live_from,
                gaps,
            },
        );
        self.tracked_bytes += size_of::<DeadBlock<H>>();
    }

    /// Adds `handle` to the undone list under `(reuse_seq, first, last)`,
    /// replacing any existing entry naming the same handle, unless doing so
    /// would push this state's tracking bytes past `budget`.
    pub(super) fn push_undone(
        &mut self,
        handle: H,
        reuse_seq: Seq,
        first: Seq,
        last: Seq,
        budget: usize,
    ) {
        if self.tracked_bytes + size_of::<UndoneReuse<H>>() > budget {
            return;
        }
        let slot = handle.probe().slot();
        if let Some(position) = self
            .undone
            .iter()
            .position(|existing| existing.handle.probe().slot() == slot)
        {
            self.undone.remove(position);
            self.tracked_bytes -= size_of::<UndoneReuse<H>>();
        }
        self.undone.push(UndoneReuse {
            handle,
            reuse_seq,
            first,
            last,
        });
        self.tracked_bytes += size_of::<UndoneReuse<H>>();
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
    /// round-tripping through the free list; one still protected moves to
    /// the back of the deferred deque for a later attempt, keeping the dead
    /// deque itself in nondecreasing `death_seq` order. Once the dead deque
    /// empties this way, it swaps with the deferred one, so the candidates
    /// deferred this round become the next round's own inspection order,
    /// and the now-empty deque left behind — carrying whatever capacity the
    /// side it swapped from had reserved — releases that reservation, so
    /// the pair together never holds more than one round's own capacity
    /// plus whatever the newly active side grows to next.
    /// A candidate promoted or deferred this way, rather than matched, is
    /// not part of the returned [`Claim`]: see its documentation for what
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
                        undone_origin: None,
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
                self.deferred.push_back(candidate);
                self.tracked_bytes += size_of::<DeadBlock<H>>();
                continue;
            }
            if found.is_none() && candidate.handle.width() == width {
                let window = (candidate.first, candidate.last, candidate.death_seq);
                found = Some(Claim {
                    handle: candidate.handle,
                    window: Some((window, candidate.live_from, candidate.gaps)),
                    undone_origin: None,
                });
            } else {
                self.push_free(candidate.handle, budget);
            }
        }
        if self.dead.is_empty() {
            std::mem::swap(&mut self.dead, &mut self.deferred);
            self.deferred = VecDeque::new();
        }
        if found.is_some() {
            return found;
        }

        // A handle a rollback undid because some surviving checkpoint still
        // needed its reused content: still not part of the live trie now,
        // so a width match here is as reusable as one from the dead deque,
        // once no held checkpoint reaches its protecting window any more.
        let position = self.undone.iter().position(|candidate| {
            candidate.handle.width() == width
                && arena.is_valid(candidate.handle.probe())
                && !registry.is_some_and(|r| r.held_in(candidate.first, candidate.last))
        });
        position.map(|position| {
            let candidate = self.undone.remove(position);
            self.tracked_bytes -= size_of::<UndoneReuse<H>>();
            Claim {
                handle: candidate.handle,
                window: None,
                undone_origin: Some((candidate.reuse_seq, candidate.first, candidate.last)),
            }
        })
    }

    /// Settles a claim [`try_reuse`] handed out once the plan that claimed it
    /// has published: the reuse is journaled through
    /// [`record_reuse`](Self::record_reuse), within `budget`, so a later
    /// rollback to a checkpoint created before this moment can undo it. The
    /// content this reuse just wrote is also live from this exact moment on,
    /// so that a later, ordinary death of this same position — one no
    /// rollback ever undoes this reuse before — records that as its own
    /// `live_from` rather than assuming it has been live since before any
    /// checkpoint existed.
    pub(in crate::arena) fn settle_claim(
        &mut self,
        claim: Claim<H>,
        registry: Option<&Registry>,
        budget: usize,
    ) {
        if let Some(registry) = registry {
            self.record_live_from(claim.handle, registry.next_seq(), DeadGaps::none(), budget);
        }
        self.record_reuse(claim.handle, registry, claim.window, budget);
    }

    /// Returns a claim [`try_reuse`] handed out to the structure it came
    /// from, unclaimed: the free list when it carried no window and came
    /// from there, the dead deque under its original window and
    /// `death_seq`-ordered position when it came from there, or the
    /// undone list under its own `(reuse_seq, first, last)` when it came
    /// from there. Used when the plan that claimed it discards instead of
    /// committing. Reverses exactly this one claim; see [`Claim`]'s
    /// documentation for what the same [`try_reuse`] call may also have
    /// done to other candidates, which this does not touch.
    pub(in crate::arena) fn restore_claim(&mut self, claim: Claim<H>, budget: usize) {
        if let Some((reuse_seq, first, last)) = claim.undone_origin {
            self.push_undone(claim.handle, reuse_seq, first, last, budget);
            return;
        }
        match claim.window {
            None => self.push_free(claim.handle, budget),
            Some((window, live_from, gaps)) => {
                self.push_dead_ordered(claim.handle, window, live_from, gaps, budget);
            }
        }
    }
}
