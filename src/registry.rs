//! Registry of the checkpoints a map has issued.
//!
//! One registry serves one storage epoch of a map: from construction, or from
//! a whole-map rebuild, until the next rebuild. It records every checkpoint
//! handed out in that epoch — the arena lengths it saved, how many handles
//! refer to it, and whether a rollback has discarded it — and keeps a
//! per-arena front: the largest saved length among the checkpoints that are
//! still held and not discarded. No held checkpoint refers to a slot at or
//! beyond the front, so such slots can be rewritten in place without
//! affecting any rollback target.

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, PoisonError};

use crate::ArenaCounts;

/// Checkpoints issued in one storage epoch of a map.
///
/// Every method takes `&self`: checkpoints are registered through a shared
/// reference to the map, and handles are cloned and dropped on any thread.
/// The records change only under one lock; the front is readable without it.
pub struct Registry {
    front: Front,
    slots: Mutex<Slots>,
}

/// Position of one checkpoint in its registry: the slot of its record and the
/// sequence number the record was created with, which no later record in the
/// same registry repeats.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Ticket {
    slot: usize,
    seq: u64,
}

/// One counted handle on a registered checkpoint. Cloning counts one more
/// handle, dropping releases one; the record is freed with the last handle.
///
/// The type has no type parameters, so a checkpoint that embeds it acquires
/// no drop-check obligation on its key and value types: the checkpoint may
/// outlive the borrowed keys or values of its map.
pub struct Registration {
    registry: Arc<Registry>,
    ticket: Ticket,
}

impl Registration {
    /// Registers a checkpoint that saved `lens` in `registry`.
    pub fn new(registry: &Arc<Registry>, lens: ArenaCounts) -> Self {
        Self {
            registry: Arc::clone(registry),
            ticket: registry.register(lens),
        }
    }

    /// The registration's position in its registry.
    #[cfg(test)]
    pub const fn ticket(&self) -> Ticket {
        self.ticket
    }

    /// Whether this registration belongs to `registry` and is still held
    /// there and not discarded.
    pub fn is_held_by(&self, registry: &Arc<Registry>) -> bool {
        Arc::ptr_eq(registry, &self.registry) && self.registry.holds(self.ticket)
    }

    /// Discards every checkpoint of the registry that saved a longer prefix
    /// than this one in some arena.
    pub fn prune_beyond(&self) {
        self.registry.prune(self.ticket);
    }
}

impl Clone for Registration {
    fn clone(&self) -> Self {
        self.registry.retain(self.ticket);
        Self {
            registry: Arc::clone(&self.registry),
            ticket: self.ticket,
        }
    }
}

impl Drop for Registration {
    fn drop(&mut self) {
        self.registry.release(self.ticket);
    }
}

struct Slots {
    next_seq: u64,
    /// Records with at least one handle.
    held: usize,
    records: Vec<Record>,
    /// Slots whose record has no handle left, reused before `records` grows.
    free: Vec<usize>,
}

/// One registered checkpoint.
struct Record {
    seq: u64,
    lens: ArenaCounts,
    handles: u32,
    pruned: bool,
}

/// Per-arena maximum of the lengths saved by the held, undiscarded
/// checkpoints; zero when there is none.
struct Front {
    nodes: AtomicUsize,
    entries: AtomicUsize,
    children: AtomicUsize,
}

impl Registry {
    pub const fn new() -> Self {
        Self {
            front: Front {
                nodes: AtomicUsize::new(0),
                entries: AtomicUsize::new(0),
                children: AtomicUsize::new(0),
            },
            slots: Mutex::new(Slots {
                next_seq: 0,
                held: 0,
                records: Vec::new(),
                free: Vec::new(),
            }),
        }
    }

    /// Registers a checkpoint that saved `lens`, counting one handle.
    pub fn register(&self, lens: ArenaCounts) -> Ticket {
        self.locked(|slots| {
            let seq = slots.next_seq;
            slots.next_seq = seq
                .checked_add(1)
                .expect("checkpoint sequence numbers exhausted");
            let record = Record {
                seq,
                lens,
                handles: 1,
                pruned: false,
            };
            let slot = if let Some(slot) = slots.free.pop() {
                slots.records[slot] = record;
                slot
            } else {
                slots.records.push(record);
                slots.records.len() - 1
            };
            slots.held += 1;
            // A rollback discards every checkpoint longer than its target,
            // so no held, undiscarded checkpoint saved more than the arenas
            // hold now: the lengths registered here bound every other
            // record.
            self.front.raise(lens);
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
    /// is freed with its last handle; if it still bounded the front, the
    /// front is recomputed from the remaining records.
    pub fn release(&self, ticket: Ticket) {
        self.locked(|slots| {
            let record = slots.record_mut(ticket);
            record.handles = record
                .handles
                .checked_sub(1)
                .expect("released a checkpoint handle that was not counted");
            if record.handles > 0 {
                return;
            }
            let bounded_front = !record.pruned && self.front.load().touches(record.lens);
            slots.held -= 1;
            slots.free.push(ticket.slot);
            if bounded_front {
                self.front.publish(slots);
            }
        });
    }

    /// Discards every held checkpoint that saved, in some arena, a longer
    /// prefix than the checkpoint `target` names: a rollback to `target`
    /// truncates those prefixes. The checkpoint itself, and every other one
    /// at or below its lengths, stays valid.
    pub fn prune(&self, target: Ticket) {
        self.locked(|slots| {
            let lens = slots.record(target).lens;
            for record in slots.records.iter_mut().filter(|r| r.handles > 0) {
                record.pruned |= record.lens.exceeds(lens);
            }
            self.front.publish(slots);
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
    /// lock: a release on another thread may lower one between two reads,
    /// and a mix of older and newer components then only overstates the
    /// front, never understates it.
    pub fn front(&self) -> ArenaCounts {
        self.front.load()
    }

    /// Number of record slots, free ones included.
    #[cfg(test)]
    pub fn slot_count(&self) -> usize {
        self.locked(|slots| slots.records.len())
    }

    /// Runs `f` on the records under the lock.
    fn locked<R>(&self, f: impl FnOnce(&mut Slots) -> R) -> R {
        // Every mutation under the lock is a sequence of plain stores that
        // follows its checks, so a panic while the lock is held leaves the
        // records either untouched or completely updated; the state behind a
        // poisoned lock is therefore sound to keep using.
        let mut slots = self.slots.lock().unwrap_or_else(PoisonError::into_inner);
        f(&mut slots)
    }
}

impl Slots {
    fn record(&self, ticket: Ticket) -> &Record {
        let record = &self.records[ticket.slot];
        assert_eq!(
            record.seq, ticket.seq,
            "checkpoint ticket names a record the registry has replaced"
        );
        record
    }

    fn record_mut(&mut self, ticket: Ticket) -> &mut Record {
        let record = &mut self.records[ticket.slot];
        assert_eq!(
            record.seq, ticket.seq,
            "checkpoint ticket names a record the registry has replaced"
        );
        record
    }
}

impl Front {
    fn load(&self) -> ArenaCounts {
        ArenaCounts {
            nodes: self.nodes.load(Ordering::Relaxed),
            entries: self.entries.load(Ordering::Relaxed),
            children: self.children.load(Ordering::Relaxed),
        }
    }

    fn raise(&self, lens: ArenaCounts) {
        self.nodes.fetch_max(lens.nodes, Ordering::Relaxed);
        self.entries.fetch_max(lens.entries, Ordering::Relaxed);
        self.children.fetch_max(lens.children, Ordering::Relaxed);
    }

    fn publish(&self, slots: &Slots) {
        let front = slots
            .records
            .iter()
            .filter(|r| r.handles > 0 && !r.pruned)
            .fold(ArenaCounts::default(), |acc, r| acc.max(r.lens));
        self.nodes.store(front.nodes, Ordering::Relaxed);
        self.entries.store(front.entries, Ordering::Relaxed);
        self.children.store(front.children, Ordering::Relaxed);
    }
}

impl ArenaCounts {
    /// Whether `self` is larger than `target` in at least one arena.
    const fn exceeds(self, target: Self) -> bool {
        self.nodes > target.nodes
            || self.entries > target.entries
            || self.children > target.children
    }

    /// Whether `self` equals `lens` in at least one arena.
    const fn touches(self, lens: Self) -> bool {
        self.nodes == lens.nodes || self.entries == lens.entries || self.children == lens.children
    }

    fn max(self, other: Self) -> Self {
        Self {
            nodes: self.nodes.max(other.nodes),
            entries: self.entries.max(other.entries),
            children: self.children.max(other.children),
        }
    }
}
