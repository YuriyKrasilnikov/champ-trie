//! Storage abstraction for CHAMP trie operations.

use safe_bump::{Block, Checkpoint, CheckpointError, Idx};
use std::fmt;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};

use crate::node::{Entry, Node};
use crate::ops::trace::TraceCounters;

/// Saved state of the three storage arenas.
pub struct StoreCheckpoint<K, V> {
    /// Nodes arena checkpoint.
    pub nodes: Checkpoint<Node<K, V>>,
    /// Entries arena checkpoint.
    pub entries: Checkpoint<Entry<K, V>>,
    /// Children arena checkpoint.
    pub children: Checkpoint<Idx<Node<K, V>>>,
}

// StoreCheckpoint contains only Checkpoint<T> values (Copy) — no K/V data.

impl<K, V> Clone for StoreCheckpoint<K, V> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<K, V> Copy for StoreCheckpoint<K, V> {}

/// Reason a [`StoreCheckpoint`] does not validate against the current state
/// of the arena it names.
///
/// Names which of the three arenas rejected the checkpoint first (checked in
/// nodes, entries, children order) together with the underlying `safe-bump`
/// [`CheckpointError`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StoreCheckpointError {
    /// The nodes arena checkpoint is foreign, beyond the current length, or
    /// names a discarded and replaced prefix.
    Nodes(CheckpointError),
    /// The entries arena checkpoint is foreign, beyond the current length, or
    /// names a discarded and replaced prefix.
    Entries(CheckpointError),
    /// The children arena checkpoint is foreign, beyond the current length,
    /// or names a discarded and replaced prefix.
    Children(CheckpointError),
}

impl fmt::Display for StoreCheckpointError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Nodes(error) => write!(f, "nodes arena: {error}"),
            Self::Entries(error) => write!(f, "entries arena: {error}"),
            Self::Children(error) => write!(f, "children arena: {error}"),
        }
    }
}

impl std::error::Error for StoreCheckpointError {}

/// Storage backend for CHAMP operations.
///
/// The storage contract exposes bounded allocation blocks instead of raw base
/// indices. Every offset used by CHAMP operations must lie inside the
/// allocation that produced it.
pub trait ChampStore<K, V> {
    /// Allocates a single node, returning its index.
    fn alloc_node(&mut self, node: Node<K, V>) -> Idx<Node<K, V>>;

    /// Returns a reference to the node at `idx`.
    fn get_node(&self, idx: Idx<Node<K, V>>) -> &Node<K, V>;

    /// Allocates a contiguous block of entries.
    fn alloc_entries(&mut self, iter: impl IntoIterator<Item = Entry<K, V>>) -> Block<Entry<K, V>>;

    /// Returns a reference to the entry at `idx`.
    fn get_entry(&self, idx: Idx<Entry<K, V>>) -> &Entry<K, V>;

    /// Allocates a contiguous block of child node indices.
    fn alloc_children(
        &mut self,
        iter: impl IntoIterator<Item = Idx<Node<K, V>>>,
    ) -> Block<Idx<Node<K, V>>>;

    /// Returns a reference to the child index at `idx`.
    fn get_child(&self, idx: Idx<Idx<Node<K, V>>>) -> &Idx<Node<K, V>>;

    /// Saves the current state of all three arenas.
    fn checkpoint(&self) -> StoreCheckpoint<K, V>;

    /// Validates `cp` against the current state of all three arenas without
    /// mutating anything.
    ///
    /// `Ok(())` means every arena's saved prefix is still the one that
    /// produced it, so a following [`rollback`](Self::rollback) with this
    /// exact checkpoint cannot fail *validation* — turning an otherwise
    /// independent three-arena rollback into an all-or-nothing operation by
    /// validating before mutating any of them. It does not guarantee that
    /// call returns normally: a destructor of a value in the discarded
    /// suffix can still panic partway through, leaving that arena's own
    /// truncation only partially applied (see [`crate::ChampMap::rollback`]'s
    /// `# Panics` section for the boundary this crate documents publicly).
    ///
    /// # Errors
    ///
    /// Returns [`StoreCheckpointError`] naming the first arena (nodes,
    /// entries, then children) whose saved prefix is foreign, beyond the
    /// current length, or was discarded and replaced.
    fn validate_checkpoint(&self, cp: StoreCheckpoint<K, V>) -> Result<(), StoreCheckpointError>;

    /// Rolls back all three arenas to a previous checkpoint.
    fn rollback(&mut self, cp: StoreCheckpoint<K, V>);

    /// Returns the total number of allocated items in each arena:
    /// `(nodes, entries, children)`.
    ///
    /// Includes dead COW copies — reflects true memory footprint.
    fn arena_len(&self) -> (usize, usize, usize);

    /// Returns a shared reference to the operation counters.
    fn tracer(&self) -> &TraceCounters;

    /// Returns an exclusive reference to the operation counters.
    fn tracer_mut(&mut self) -> &mut TraceCounters;
}

/// Runs one unpublished COW mutation and rewinds every arena allocation if
/// user code or an internal invariant panics before the caller publishes the
/// returned root.
///
/// Trace counters intentionally remain an audit of attempted work. If a user
/// destructor itself panics during rollback, the logical map still points
/// only into the pre-operation prefix, but cleanup may retain an unreachable
/// suffix; that is the same explicitly documented boundary as public
/// checkpoint rollback.
pub fn rollback_allocations_on_unwind<K, V, S, R>(
    store: &mut S,
    operation: impl FnOnce(&mut S) -> R,
) -> R
where
    S: ChampStore<K, V>,
{
    let checkpoint = store.checkpoint();
    match catch_unwind(AssertUnwindSafe(|| operation(store))) {
        Ok(result) => result,
        Err(payload) => {
            store.rollback(checkpoint);
            resume_unwind(payload);
        }
    }
}
