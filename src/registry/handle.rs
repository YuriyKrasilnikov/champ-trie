//! One counted handle on a registered checkpoint.

use std::sync::Arc;

use crate::ArenaCounts;

use super::{Registry, Seq, Ticket};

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

    /// Sequence number this checkpoint was registered with.
    pub const fn seq(&self) -> Seq {
        self.ticket.seq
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
