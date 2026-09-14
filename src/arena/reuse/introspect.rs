//! Test-only introspection of a [`ReuseState`]'s internals: oracles a test
//! checks the running byte counter and the dead/deferred deques' contents
//! against, never called by production code.

use std::mem::size_of;

use safe_bump::Arena;

use super::journal::ReuseRecord;
use super::{DeadBlock, Handle, ReuseState};

impl<H: Handle> ReuseState<H> {
    /// Recomputes [`tracking_bytes`](Self::tracking_bytes) from scratch by
    /// summing the dead deque, the deferred deque, the free lists and the
    /// reuse journal: the oracle a test checks `tracked_bytes` against,
    /// never called by production code.
    pub(super) fn recomputed_tracking_bytes(&self) -> usize {
        (self.dead.len() + self.deferred.len()) * size_of::<DeadBlock<H>>()
            + self.free.values().map(Vec::len).sum::<usize>() * size_of::<H>()
            + self.reused.len() * size_of::<ReuseRecord<H>>()
    }

    /// Dead entries [`discard_deaths_after`](Self::discard_deaths_after) has
    /// popped so far, summed over every call since construction.
    pub(in crate::arena) const fn discard_visited(&self) -> u64 {
        self.discard_visited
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

    /// Every arena slot position this state currently holds dead, and every
    /// one it currently holds free, each handle expanded across its own
    /// width, filtered against `arena` the same way
    /// [`reusable_slots`](Self::reusable_slots) is: a rollback can truncate
    /// away a slot, or overwrite its generation, before this state has
    /// visited it to notice, and such a stale entry names no current
    /// position at all. A dead position may still be exactly what an older
    /// held checkpoint's own root names — that is what protecting it means
    /// — but a free position must never be reachable from any root at all.
    pub(in crate::arena) fn dead_and_free_positions(
        &self,
        arena: &Arena<H::Item>,
    ) -> (Vec<usize>, Vec<usize>) {
        let dead = self
            .dead
            .iter()
            .chain(self.deferred.iter())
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
}
