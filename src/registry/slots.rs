//! Record storage backing a registry: the record list, its slots, and the
//! front of lengths the newest held, undiscarded record saved.

use std::collections::BTreeSet;
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::ArenaCounts;

use super::{NONE, Seq, Ticket};

/// Record slots kept allocated after the last handle is gone.
const RETAINED_RECORDS: usize = 64;

pub(super) struct Slots {
    pub(super) next_seq: Seq,
    /// Records with at least one handle, discarded or not.
    pub(super) held: usize,
    pub(super) records: Vec<Record>,
    /// Slots whose record has no handle left, reused before `records` grows.
    pub(super) free: Vec<usize>,
    /// Oldest and newest record of the list of held, undiscarded records.
    pub(super) head: usize,
    pub(super) tail: usize,
    /// Sequence numbers of the held, undiscarded records — the same
    /// membership as the `head`..`tail` list, ordered for a range query.
    pub(super) held_seqs: BTreeSet<Seq>,
    /// Records touched by releases, rollbacks, and `protection_at` walks.
    #[cfg(test)]
    pub(super) visited: u64,
}

/// One registered checkpoint.
pub(super) struct Record {
    pub(super) seq: Seq,
    pub(super) lens: ArenaCounts,
    pub(super) handles: u32,
    pub(super) pruned: bool,
    /// Neighbours in the list of held, undiscarded records.
    pub(super) prev: usize,
    pub(super) next: usize,
}

/// Lengths saved by the newest held, undiscarded checkpoint; zero when there
/// is none.
pub(super) struct Front {
    pub(super) nodes: AtomicUsize,
    pub(super) entries: AtomicUsize,
    pub(super) children: AtomicUsize,
}

impl Slots {
    pub(super) fn record(&self, ticket: Ticket) -> &Record {
        let record = &self.records[ticket.slot];
        assert_eq!(
            record.seq, ticket.seq,
            "checkpoint ticket names a record the registry has replaced"
        );
        record
    }

    pub(super) fn record_mut(&mut self, ticket: Ticket) -> &mut Record {
        let record = &mut self.records[ticket.slot];
        assert_eq!(
            record.seq, ticket.seq,
            "checkpoint ticket names a record the registry has replaced"
        );
        record
    }

    /// Appends `slot` as the newest member of the list.
    pub(super) fn link_tail(&mut self, slot: usize) {
        let tail = self.tail;
        self.records[slot].prev = tail;
        self.records[slot].next = NONE;
        if tail == NONE {
            self.head = slot;
        } else {
            self.records[tail].next = slot;
        }
        self.tail = slot;
    }

    /// Removes `slot` from the list, wherever it is.
    pub(super) fn unlink(&mut self, slot: usize) {
        let Record { prev, next, .. } = self.records[slot];
        if prev == NONE {
            self.head = next;
        } else {
            self.records[prev].next = next;
        }
        if next == NONE {
            self.tail = prev;
        } else {
            self.records[next].prev = prev;
        }
        self.records[slot].prev = NONE;
        self.records[slot].next = NONE;
    }

    /// Lengths saved by the newest member, or zero when the list is empty.
    pub(super) fn tail_lens(&self) -> ArenaCounts {
        if self.tail == NONE {
            ArenaCounts::default()
        } else {
            self.records[self.tail].lens
        }
    }

    /// Empties the record storage once no handle is left, keeping room for
    /// a few records so that a checkpoint taken and dropped in a loop does
    /// not allocate every time, and giving a larger peak back. Sequence
    /// numbers keep counting, so a ticket of a released record can never
    /// match a record created afterwards.
    pub(super) fn reclaim(&mut self) {
        self.records.clear();
        self.records.shrink_to(RETAINED_RECORDS);
        self.free.clear();
        self.free.shrink_to(RETAINED_RECORDS);
        self.head = NONE;
        self.tail = NONE;
        debug_assert!(
            self.held_seqs.is_empty(),
            "every held record released its sequence number before the count reached zero"
        );
    }
}

impl Front {
    pub(super) fn load(&self) -> ArenaCounts {
        ArenaCounts {
            nodes: self.nodes.load(Ordering::Relaxed),
            entries: self.entries.load(Ordering::Relaxed),
            children: self.children.load(Ordering::Relaxed),
        }
    }

    pub(super) fn store(&self, lens: ArenaCounts) {
        self.nodes.store(lens.nodes, Ordering::Relaxed);
        self.entries.store(lens.entries, Ordering::Relaxed);
        self.children.store(lens.children, Ordering::Relaxed);
    }
}
