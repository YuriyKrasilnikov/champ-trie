//! Test-only introspection of a [`ReuseState`]'s internals: oracles a test
//! checks the running byte counter and the dead/deferred deques' contents
//! against, never called by production code.

use std::mem::size_of;

use safe_bump::Arena;

use crate::registry::Seq;

use super::{DeadBlock, Handle, ReuseState, dead_gaps_bytes, live_entry_bytes};

/// Every `live_history` record as `(slot, live_from, stretches)`.
pub(super) type LiveHistorySnapshot = Vec<(usize, Seq, Vec<(Seq, Seq)>)>;

impl<H: Handle> ReuseState<H> {
    /// Recomputes [`tracking_bytes`](Self::tracking_bytes) from scratch by
    /// summing the dead deque, the deferred deque, the free lists, the
    /// stretch tables and `live_history`: the oracle a test checks
    /// `tracked_bytes` against, never called by production code.
    pub(in crate::arena) fn recomputed_tracking_bytes(&self) -> usize {
        (self.dead.len() + self.deferred.len()) * size_of::<DeadBlock<H>>()
            + self.free.values().map(Vec::len).sum::<usize>() * size_of::<H>()
            + self
                .dead_gaps
                .values()
                .map(|gaps| dead_gaps_bytes::<H>(gaps.len()))
                .sum::<usize>()
            + self
                .live_history
                .values()
                .map(|entry| live_entry_bytes::<H>(entry.gaps.len()))
                .sum::<usize>()
    }

    /// Dead entries [`discard_deaths_after`](Self::discard_deaths_after) has
    /// popped so far, summed over every call since construction.
    pub(in crate::arena) const fn discard_visited(&self) -> u64 {
        self.discard_visited
    }

    /// `live_history` entries a rollback reconcile has examined as
    /// candidates for demotion so far, summed over every call since
    /// construction.
    pub(in crate::arena) const fn reconcile_visited(&self) -> u64 {
        self.reconcile_visited
    }

    /// Candidates [`sweep`](Self::sweep) has split off and examined so far,
    /// summed over every call since construction.
    pub(in crate::arena) const fn sweep_visits(&self) -> u64 {
        self.sweep_visits
    }

    /// Additions this state has turned away for exceeding a budget, summed
    /// over every call since construction.
    pub(in crate::arena) const fn budget_evictions(&self) -> u64 {
        self.budget_evictions
    }

    /// The dead deque's and the deferred deque's own reserved capacity, in
    /// entries: the oracle a test checks stays bounded by how many entries
    /// the two together actually hold, and that the deque
    /// [`try_reuse`](Self::try_reuse) just emptied by swapping reads back
    /// as zero.
    pub(in crate::arena) fn dead_and_deferred_capacity(&self) -> (usize, usize) {
        (self.dead.capacity(), self.deferred.capacity())
    }

    /// Positions currently recorded in `live_history`: the oracle a test
    /// checks stays bounded by the reuses since the currently held
    /// checkpoint, rather than growing with every reuse a workload that
    /// never rolls back has ever settled.
    pub(in crate::arena) fn live_history_len(&self) -> usize {
        self.live_history.len()
    }

    /// Every `live_history` record, in the order the table holds them: the
    /// oracle a test compares two runs of one schedule against.
    pub(super) fn live_history_snapshot(&self) -> LiveHistorySnapshot {
        self.live_history
            .iter()
            .map(|(probe, entry)| (probe.slot(), entry.live_from, entry.gaps.0.clone()))
            .collect()
    }

    /// Width buckets currently held in the free list, empty ones kept warm
    /// under `EMPTY_BUCKET_RETENTION` included: exercises that the total
    /// never exceeds live widths by more than that bound, however the set
    /// of live widths grows and shrinks.
    pub(super) fn free_width_bucket_count(&self) -> usize {
        self.free.len()
    }

    /// Order the dead deque currently holds its entries in, identified by
    /// each handle's arena slot, oldest death first: the order
    /// [`try_reuse`](Self::try_reuse) inspects from the front, and the order
    /// a discarded plan's [`restore_claim`](Self::restore_claim) must
    /// reproduce for a claim it took from there.
    pub(super) fn dead_order(&self) -> Vec<usize> {
        self.dead.iter().map(|d| d.handle.probe().slot()).collect()
    }

    /// Every arena slot position this state currently holds dead or free,
    /// each handle expanded across its own width, filtered against `arena`
    /// the same way [`reusable_slots`](Self::reusable_slots) is: a rollback
    /// can truncate away a slot, or overwrite its generation, before this
    /// state has visited it to notice, and such a stale entry names no
    /// current position at all. A dead position may still be exactly what
    /// an older held checkpoint's own root names — that is what protecting
    /// it means — but a free position must never be reachable from any root
    /// at all.
    pub(in crate::arena) fn dead_and_free_positions(
        &self,
        arena: &Arena<H::Item>,
    ) -> (Vec<usize>, Vec<usize>) {
        let dead = self
            .dead
            .iter()
            .map(|d| d.handle)
            .chain(self.deferred.iter().map(|d| d.handle))
            .filter(|h| arena.is_valid(h.probe()))
            .flat_map(|h| {
                let start = h.probe().slot();
                start..start + h.width()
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
}
