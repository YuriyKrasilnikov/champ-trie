//! Registry of the checkpoints a map has issued.
//!
//! One registry serves one storage epoch of a map: from construction, or from
//! a whole-map rebuild, until the next rebuild. It records every checkpoint
//! handed out in that epoch — the arena lengths it saved, how many handles
//! refer to it, and whether a rollback has discarded it — and keeps the
//! front: the lengths saved by the newest checkpoint that is still held and
//! not discarded. No held checkpoint refers to a slot at or beyond the front,
//! so such slots can be rewritten in place without affecting any rollback
//! target.
//!
//! The held, undiscarded records form a list in registration order. Among
//! checkpoints that are all still valid, the saved lengths never decrease
//! with creation time — a later checkpoint saw every earlier one's prefix
//! intact — so the newest of them saves the largest lengths in every arena,
//! and the checkpoints a rollback discards are exactly a suffix of the list.
//! The front is therefore the tail of the list, a release unlinks one
//! record, and a rollback walks only the records it discards.

use std::collections::BTreeMap;
use std::sync::atomic::AtomicUsize;
#[cfg(test)]
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, PoisonError};

use crate::ArenaCounts;

mod handle;
mod query;
#[cfg(test)]
mod race_probe;
mod slots;

pub use handle::Registration;
pub use query::Protection;
use slots::{Front, LenIndices, Record, Slots};

/// Checkpoints issued in one storage epoch of a map.
///
/// Every method takes `&self`: checkpoints are registered through a shared
/// reference to the map, and handles are cloned and dropped on any thread.
/// The records change only under one lock; the front is readable without it.
pub struct Registry {
    front: Front,
    slots: Mutex<Slots>,
    /// Acquisitions of that lock, counted: the oracle a test checks a
    /// caller's claimed cost against, read without the lock so that
    /// reading it cannot change it.
    #[cfg(test)]
    locks: AtomicU64,
}

/// A checkpoint's position in its registry's issuance order.
///
/// Handed out already narrowed to the one width every consumer downstream
/// of a [`Ticket`] stores it at — the arena's dead-block and reuse
/// bookkeeping in particular: [`Registry::register`] is the only place a
/// storage epoch's count of issued checkpoints is bounded, so nothing built
/// from a value of this type ever narrows it again.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Seq(pub(crate) u64);

impl Seq {
    const ZERO: Self = Self(0);
    const MAX: Self = Self(u64::MAX);

    /// The next sequence number after this one, or `None` at `u64::MAX` — a
    /// bound no storage epoch reaches in practice: at a sustained 100 000
    /// checkpoints per second, exhausting it would take over five thousand
    /// millennia.
    const fn checked_next(self) -> Option<Self> {
        match self.0.checked_add(1) {
            Some(next) => Some(Self(next)),
            None => None,
        }
    }
}

/// Position of one checkpoint in its registry: the slot of its record and the
/// sequence number the record was created with, which no later record in the
/// same registry repeats.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Ticket {
    slot: usize,
    seq: Seq,
}

impl Ticket {
    /// The sequence number this ticket names.
    #[cfg(test)]
    pub const fn seq(self) -> Seq {
        self.seq
    }
}

/// Link value of a record that has no neighbour, and of an empty list end.
const NONE: usize = usize::MAX;

impl Registry {
    pub const fn new() -> Self {
        Self {
            front: Front {
                nodes: AtomicUsize::new(0),
                entries: AtomicUsize::new(0),
                children: AtomicUsize::new(0),
            },
            #[cfg(test)]
            locks: AtomicU64::new(0),
            slots: Mutex::new(Slots {
                next_seq: Seq::ZERO,
                release_epoch: 0,
                held: 0,
                records: Vec::new(),
                free: Vec::new(),
                head: NONE,
                tail: NONE,
                held_seqs: BTreeMap::new(),
                by_len: LenIndices::new(),
                #[cfg(test)]
                visited: 0,
                #[cfg(test)]
                probes: 0,
            }),
        }
    }

    /// Registers a checkpoint that saved `lens`, counting one handle. The
    /// record joins the list as its newest member and its sequence number
    /// joins the ordered set [`held_in`](Self::held_in) queries: O(log H) in
    /// the checkpoints currently held, dominating the amortized O(1) of the
    /// record list itself.
    ///
    /// Sequence numbers are [`Seq`] — a `u64` newtype — from the moment
    /// they are issued, here — the one place a storage epoch's count of
    /// issued checkpoints is bounded — so every consumer downstream of a
    /// `Ticket` (the arena's dead-block and reuse bookkeeping in
    /// particular) carries that width structurally, with no narrowing
    /// conversion of its own left to fail.
    pub fn register(&self, lens: ArenaCounts) -> Ticket {
        self.locked(|slots| {
            assert!(
                slots.tail_lens().at_most(lens),
                "a new checkpoint saves at least the lengths of the newest held one"
            );
            let seq = slots.next_seq;
            slots.next_seq = seq
                .checked_next()
                .expect("a storage epoch stays within u64::MAX checkpoints");
            let record = Record {
                seq,
                lens,
                handles: 1,
                pruned: false,
                prev: NONE,
                next: NONE,
            };
            let slot = if let Some(slot) = slots.free.pop() {
                slots.records[slot] = record;
                slot
            } else {
                slots.records.push(record);
                slots.records.len() - 1
            };
            slots.held += 1;
            slots.link_tail(slot);
            slots.held_seqs.insert(seq, slot);
            slots.by_len.insert(lens, seq);
            self.front.store(lens);
            Ticket { slot, seq }
        })
    }

    /// Counts one more handle for the checkpoint `ticket` names.
    pub fn retain(&self, ticket: Ticket) {
        self.locked(|slots| {
            let record = slots.record_mut(ticket);
            record.handles = record
                .handles
                .checked_add(1)
                .expect("too many handles of one checkpoint");
        });
    }

    /// Counts one handle less for the checkpoint `ticket` names. The record
    /// is freed with its last handle and leaves the list, and its sequence
    /// number leaves the ordered set (O(log H)); when it was the newest
    /// member, the front falls back to the member before it. Once no handle
    /// is left at all, the registry gives its storage back.
    pub fn release(&self, ticket: Ticket) {
        self.locked(|slots| {
            #[cfg(test)]
            {
                slots.visited += 1;
            }
            let record = slots.record_mut(ticket);
            record.handles = record
                .handles
                .checked_sub(1)
                .expect("released a checkpoint handle that was not counted");
            if record.handles > 0 {
                return;
            }
            let listed = !record.pruned;
            let lens = record.lens;
            slots.held -= 1;
            if listed {
                slots.unlink(ticket.slot);
                slots.held_seqs.remove(&ticket.seq);
                slots.by_len.remove(lens, ticket.seq);
                slots.release_epoch += 1;
                self.front.store(slots.tail_lens());
            }
            slots.free.push(ticket.slot);
            if slots.held == 0 {
                slots.reclaim();
            }
        });
    }

    /// Discards every held checkpoint that saved, in some arena, a longer
    /// prefix than the checkpoint `target` names: a rollback to `target`
    /// truncates those prefixes. They are the newest members of the list,
    /// so the walk stops at the first member whose lengths do not exceed
    /// the target's. The checkpoint itself, and every other one at or below
    /// its lengths, stays valid.
    ///
    /// The discarded records are exactly those with a sequence number past
    /// the walk's stopping point, so one ordered-set split there removes
    /// them all in O(log H) instead of one removal per discarded record.
    pub fn prune(&self, target: Ticket) {
        self.locked(|slots| {
            let lens = slots.record(target).lens;
            let mut cursor = slots.tail;
            let mut discarded = false;
            while cursor != NONE && slots.records[cursor].lens.exceeds(lens) {
                discarded = true;
                #[cfg(test)]
                {
                    slots.visited += 1;
                }
                let prev = slots.records[cursor].prev;
                slots.records[cursor].pruned = true;
                slots.unlink(cursor);
                cursor = prev;
            }
            #[cfg(test)]
            {
                slots.visited += 1;
            }
            assert!(
                cursor == NONE || slots.records[cursor].lens.at_most(lens),
                "the remaining newest record must not exceed the target"
            );
            if discarded {
                slots.release_epoch += 1;
            }
            if cursor == NONE {
                slots.held_seqs.clear();
                slots.by_len.clear();
            } else {
                let boundary_lens = slots.records[cursor].lens;
                let boundary_seq = slots.records[cursor].seq;
                if let Some(after) = boundary_seq.checked_next() {
                    drop(slots.held_seqs.split_off(&after));
                }
                slots.by_len.discard_after(boundary_lens, boundary_seq);
            }
            self.front.store(slots.tail_lens());
        });
    }

    /// Whether `ticket` names a checkpoint of this registry that is still
    /// held and has not been discarded.
    pub fn holds(&self, ticket: Ticket) -> bool {
        self.locked(|slots| {
            slots
                .records
                .get(ticket.slot)
                .is_some_and(|r| r.seq == ticket.seq && r.handles > 0 && !r.pruned)
        })
    }

    /// Whether any checkpoint of this registry still has a handle.
    pub fn has_live(&self) -> bool {
        self.locked(|slots| slots.held > 0)
    }

    /// Current front. The three components are read one by one without the
    /// lock: a release on another thread may lower them between two reads,
    /// and a mix of older and newer components then only overstates the
    /// front, never understates it.
    pub fn front(&self) -> ArenaCounts {
        self.front.load()
    }

    /// The registry's next sequence number — no checkpoint issued so far
    /// carries it, and it is the one the next registered checkpoint
    /// receives — together with the release epoch of the same locked
    /// snapshot. O(1).
    pub fn next_seq_and_epoch(&self) -> (Seq, u64) {
        self.locked(|slots| (slots.next_seq, slots.release_epoch))
    }

    /// The registry's next sequence number alone.
    ///
    /// Exercised directly by the schedule model in the test suite;
    /// production code reads it through
    /// [`next_seq_and_epoch`](Self::next_seq_and_epoch) or
    /// [`protection_at`](Self::protection_at), which answer it together
    /// with what the caller needs it for.
    #[cfg(test)]
    pub fn next_seq(&self) -> Seq {
        self.locked(|slots| slots.next_seq)
    }

    /// Times a record has left the list of held, undiscarded records.
    ///
    /// Exercised directly by the test suite; production code reads it from
    /// whichever query it is already making.
    #[cfg(test)]
    pub fn release_epoch(&self) -> u64 {
        self.locked(|slots| slots.release_epoch)
    }

    /// Times this registry's lock has been acquired. Read without it, so a
    /// test can bracket a call with two reads and see only that call's own
    /// acquisitions.
    #[cfg(test)]
    pub fn locks(&self) -> u64 {
        self.locks.load(Ordering::Relaxed)
    }

    /// Test-only: sets the next sequence number directly, to exercise
    /// [`register`](Self::register)'s `u64` boundary without registering and
    /// releasing quintillions of real checkpoints first.
    #[cfg(test)]
    pub fn force_next_seq_for_test(&self, seq: Seq) {
        self.locked(|slots| slots.next_seq = seq);
    }

    /// Test-only: empties the by-length index, to exercise
    /// [`protection_at`](Self::protection_at)'s otherwise unreachable
    /// nondecreasing-length guard.
    #[cfg(test)]
    pub fn clear_by_len_for_test(&self) {
        self.locked(|slots| slots.by_len.clear());
    }

    /// Number of record slots, free ones included.
    #[cfg(test)]
    pub fn slot_count(&self) -> usize {
        self.locked(|slots| slots.records.len())
    }

    /// Record slots the storage can hold without growing.
    #[cfg(test)]
    pub fn slot_capacity(&self) -> usize {
        self.locked(|slots| slots.records.capacity())
    }

    /// Records with a handle, and record slots held in storage, free ones
    /// included.
    pub fn counts(&self) -> (usize, usize) {
        self.locked(|slots| (slots.held, slots.records.len()))
    }

    /// Bytes one record occupies.
    pub const fn record_bytes() -> usize {
        std::mem::size_of::<Record>()
    }

    /// Records touched so far by releases and rollbacks.
    #[cfg(test)]
    pub fn visited(&self) -> u64 {
        self.locked(|slots| slots.visited)
    }

    /// Calls to [`protection_at`](Self::protection_at) so far, one per
    /// call regardless of how many held records it answers for.
    #[cfg(test)]
    pub fn probes(&self) -> u64 {
        self.locked(|slots| slots.probes)
    }

    /// Runs `f` on the records under the lock.
    fn locked<R>(&self, f: impl FnOnce(&mut Slots) -> R) -> R {
        // Every mutation under the lock is a sequence of plain stores that
        // follows its checks, so a panic while the lock is held leaves the
        // records either untouched or completely updated; the state behind a
        // poisoned lock is therefore sound to keep using.
        #[cfg(test)]
        {
            self.locks.fetch_add(1, Ordering::Relaxed);
        }
        let mut slots = self.slots.lock().unwrap_or_else(PoisonError::into_inner);
        f(&mut slots)
    }
}

impl ArenaCounts {
    /// Whether `self` is larger than `target` in at least one arena.
    const fn exceeds(self, target: Self) -> bool {
        self.nodes > target.nodes
            || self.entries > target.entries
            || self.children > target.children
    }

    /// Whether `self` is at most `target` in every arena.
    const fn at_most(self, target: Self) -> bool {
        !self.exceeds(target)
    }
}
