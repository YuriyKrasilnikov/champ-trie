//! Record storage backing a registry: the record list, its slots, the
//! by-length index answering `protection_at`, and the front of lengths the
//! newest held, undiscarded record saved.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Bound;
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::ArenaCounts;
use crate::checkpoint_error::CheckpointArena;

use super::{NONE, Seq, Ticket};

/// Record slots kept allocated after the last handle is gone.
const RETAINED_RECORDS: usize = 64;

pub(super) struct Slots {
    pub(super) next_seq: Seq,
    /// Times a record has left the list of held, undiscarded records,
    /// counted: a release of its last handle, or a rollback discarding it.
    /// Every answer read from that list stays the answer for as long as
    /// this count is unchanged — a registration can only add a sequence
    /// number at or past `next_seq`, above every sequence number an already
    /// answered question named.
    pub(super) release_epoch: u64,
    /// Records with at least one handle, discarded or not.
    pub(super) held: usize,
    pub(super) records: Vec<Record>,
    /// Slots whose record has no handle left, reused before `records` grows.
    pub(super) free: Vec<usize>,
    /// Oldest and newest record of the list of held, undiscarded records.
    pub(super) head: usize,
    pub(super) tail: usize,
    /// Sequence numbers of the held, undiscarded records, mapped to each
    /// record's own slot — the same membership as the `head`..`tail` list,
    /// ordered for a range query.
    pub(super) held_seqs: BTreeMap<Seq, usize>,
    /// The same membership again, ordered by saved length per arena, so
    /// `protection_at` answers by range query.
    pub(super) by_len: LenIndices,
    /// Records touched by releases and rollbacks.
    #[cfg(test)]
    pub(super) visited: u64,
    /// Calls to `protection_at`, one per probe regardless of how many
    /// records it would have touched by a linear walk.
    #[cfg(test)]
    pub(super) probes: u64,
}

/// Held, undiscarded records ordered by their saved length in each arena,
/// then by sequence number — three parallel indices over the same
/// membership as `Slots::held_seqs`.
///
/// A held record's saved length is nondecreasing in sequence order (see the
/// module doc one level up), so for any one arena this order coincides with
/// sequence order: the entry with the smallest saved length exceeding a
/// position is the oldest held record reaching it, found by one range
/// probe.
pub(super) struct LenIndices {
    nodes: BTreeSet<(usize, Seq)>,
    entries: BTreeSet<(usize, Seq)>,
    children: BTreeSet<(usize, Seq)>,
}

impl LenIndices {
    pub(super) const fn new() -> Self {
        Self {
            nodes: BTreeSet::new(),
            entries: BTreeSet::new(),
            children: BTreeSet::new(),
        }
    }

    /// Adds one record's saved lengths, under sequence number `seq`.
    pub(super) fn insert(&mut self, lens: ArenaCounts, seq: Seq) {
        self.nodes.insert((lens.nodes, seq));
        self.entries.insert((lens.entries, seq));
        self.children.insert((lens.children, seq));
    }

    /// Removes one record's saved lengths, under sequence number `seq`.
    pub(super) fn remove(&mut self, lens: ArenaCounts, seq: Seq) {
        self.nodes.remove(&(lens.nodes, seq));
        self.entries.remove(&(lens.entries, seq));
        self.children.remove(&(lens.children, seq));
    }

    /// Discards every entry whose sequence number is past `boundary_seq`,
    /// `boundary_lens` naming the newest record kept, in each arena: exactly
    /// a suffix of this order too, by the same nondecreasing-length
    /// invariant that makes range lookups answer `protection_at`. A
    /// `boundary_seq` already at the `Seq` maximum has nothing newer to
    /// discard.
    pub(super) fn discard_after(&mut self, boundary_lens: ArenaCounts, boundary_seq: Seq) {
        let Some(after) = boundary_seq.checked_next() else {
            return;
        };
        drop(self.nodes.split_off(&(boundary_lens.nodes, after)));
        drop(self.entries.split_off(&(boundary_lens.entries, after)));
        drop(self.children.split_off(&(boundary_lens.children, after)));
    }

    /// Discards every entry: used once the last held record is released.
    pub(super) fn clear(&mut self) {
        self.nodes.clear();
        self.entries.clear();
        self.children.clear();
    }

    /// Whether every per-arena index is empty.
    pub(super) fn is_empty(&self) -> bool {
        self.nodes.is_empty() && self.entries.is_empty() && self.children.is_empty()
    }

    /// Sequence number of the oldest held record whose saved length in
    /// `arena` exceeds `idx`, or `None` when none does. O(log H).
    pub(super) fn oldest_above(&self, arena: CheckpointArena, idx: usize) -> Option<Seq> {
        let set = match arena {
            CheckpointArena::Nodes => &self.nodes,
            CheckpointArena::Entries => &self.entries,
            CheckpointArena::Children => &self.children,
        };
        set.range((Bound::Excluded((idx, Seq::MAX)), Bound::Unbounded))
            .next()
            .map(|&(_, seq)| seq)
    }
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
        debug_assert!(
            self.by_len.is_empty(),
            "every held record released its by-length entries before the count reached zero"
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
