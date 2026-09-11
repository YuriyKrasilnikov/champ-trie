//! Contiguous arena-backed storage.
//!
//! The adapter owns the three arenas, the registry of checkpoints issued on
//! them, and the state of one mutating operation: the front snapshot the
//! operation plans against, the writes it has planned, the entries those
//! writes will place, and the entries they displaced, which are dropped only
//! after the operation has published.

use std::collections::VecDeque;
use std::mem;
use std::sync::{Arc, OnceLock};

use safe_bump::{Arena, Block, Idx};

use crate::node::{Entry, Node};
use crate::ops::trace::TraceCounters;
use crate::registry::Registry;
use crate::store::{ChampStore, StoreCheckpoint};
use crate::{ArenaCounts, ChampCheckpointError, CheckpointArena};

/// Storage backend using three [`Arena`]s.
pub struct ChampArena<K, V> {
    nodes: Arena<Node<K, V>>,
    entries: Arena<Entry<K, V>>,
    children: Arena<Idx<Node<K, V>>>,
    tracer: TraceCounters,
    // Lazily materialized: a map that never calls `checkpoint` never pays
    // for the registry's heap allocation. `OnceLock` keeps the shared,
    // `&self`-taking `checkpoint` safe under concurrent callers: the first
    // caller performs the one allocation and every racing caller observes
    // the same `Arc`.
    registry: OnceLock<Arc<Registry>>,
    /// Front the running operation plans against: slots at or beyond it in
    /// each arena belong to no live checkpoint and may be written in place.
    front: ArenaCounts,
    /// Writes planned by the running operation, applied by
    /// [`commit`](Self::commit) in this order. A command carries indices
    /// and a node record only, so its size does not depend on `K` or `V`.
    plan: Vec<Command<K, V>>,
    /// Entries the planned writes place, in the order of their commands.
    prepared: VecDeque<Entry<K, V>>,
    /// Entries replaced in place, awaiting their drop after publication.
    displaced: Vec<Entry<K, V>>,
    /// Set while a commit is writing; a commit that does not finish leaves
    /// the storage half written, and every later operation is refused.
    mid_write: bool,
}

/// One planned write. Carries indices and at most one node record, so it is
/// `Copy` and its size does not depend on `K` or `V`.
enum Command<K, V> {
    Node {
        idx: Idx<Node<K, V>>,
        node: Node<K, V>,
    },
    Child {
        idx: Idx<Idx<Node<K, V>>>,
        child: Idx<Node<K, V>>,
    },
    /// Replaces the entry at `idx` with the next prepared entry.
    Entry { idx: Idx<Entry<K, V>> },
}

impl<K, V> Clone for Command<K, V> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<K, V> Copy for Command<K, V> {}

const NO_FRONT: ArenaCounts = ArenaCounts {
    nodes: 0,
    entries: 0,
    children: 0,
};

impl<K, V> ChampArena<K, V> {
    /// Creates an empty store.
    pub const fn new() -> Self {
        Self {
            nodes: Arena::new(),
            entries: Arena::new(),
            children: Arena::new(),
            tracer: TraceCounters::new(),
            registry: OnceLock::new(),
            front: NO_FRONT,
            plan: Vec::new(),
            prepared: VecDeque::new(),
            displaced: Vec::new(),
            mid_write: false,
        }
    }

    /// Registry of the checkpoints issued on this storage, created on first
    /// use.
    pub fn registry(&self) -> &Arc<Registry> {
        self.registry.get_or_init(|| Arc::new(Registry::new()))
    }

    /// The registry, if a checkpoint has ever been issued on this storage.
    pub fn live_registry(&self) -> Option<&Arc<Registry>> {
        self.registry.get()
    }

    /// Starts a mutating operation: takes the front snapshot the operation
    /// plans against. The front can only fall while the operation runs, and
    /// a fallen front only permits more in-place writes than the snapshot
    /// plans, so the snapshot is safe.
    ///
    /// # Panics
    ///
    /// Panics if an earlier commit of this storage did not finish.
    pub fn begin_operation(&mut self) {
        assert!(
            !self.mid_write,
            "a write of this map was interrupted and its storage is unusable"
        );
        assert!(
            self.plan.is_empty() && self.prepared.is_empty(),
            "an operation left planned writes behind"
        );
        self.front = self
            .registry
            .get()
            .map_or(NO_FRONT, |registry| registry.front());
    }

    /// Applies every planned write. Runs no user code: the only values it
    /// moves are the ones the plan already owns. Room for the entries the
    /// plan displaces is reserved before the first write, so no allocation
    /// happens between the writes.
    pub fn commit(&mut self) {
        self.displaced.reserve(self.prepared.len());
        self.mid_write = true;
        let plan = mem::take(&mut self.plan);
        for command in &plan {
            match *command {
                Command::Node { idx, node } => {
                    assert!(
                        node.layout_is_valid(),
                        "CHAMP node bitmaps and allocation blocks disagree"
                    );
                    self.tracer.write_node();
                    *self.nodes.get_mut(idx) = node;
                }
                Command::Child { idx, child } => {
                    self.tracer.write_child();
                    *self.children.get_mut(idx) = child;
                }
                Command::Entry { idx } => {
                    let entry = self
                        .prepared
                        .pop_front()
                        .expect("every entry command has its prepared entry");
                    self.tracer.write_entry();
                    let displaced = mem::replace(self.entries.get_mut(idx), entry);
                    self.displaced.push(displaced);
                }
            }
        }
        // The plan keeps its capacity for the next operation.
        self.plan = plan;
        self.plan.clear();
        self.mid_write = false;
    }

    /// Drops the entries displaced by committed writes, one at a time. A
    /// destructor that panics leaves the rest in place for the next call.
    pub fn drop_displaced(&mut self) {
        while let Some(entry) = self.displaced.pop() {
            drop(entry);
        }
    }

    /// Number of displaced entries not yet dropped.
    #[cfg(test)]
    pub const fn displaced_len(&self) -> usize {
        self.displaced.len()
    }

    /// Front snapshot of the running or last operation.
    #[cfg(test)]
    pub const fn front(&self) -> ArenaCounts {
        self.front
    }
}

impl<K, V> Default for ChampArena<K, V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K, V> ChampStore<K, V> for ChampArena<K, V> {
    fn alloc_node(&mut self, node: Node<K, V>) -> Idx<Node<K, V>> {
        assert!(
            node.layout_is_valid(),
            "CHAMP node bitmaps and allocation blocks disagree"
        );
        self.tracer.alloc_node();
        self.nodes.alloc(node)
    }

    fn get_node(&self, idx: Idx<Node<K, V>>) -> &Node<K, V> {
        self.nodes.get(idx)
    }

    fn alloc_entries(&mut self, iter: impl IntoIterator<Item = Entry<K, V>>) -> Block<Entry<K, V>> {
        let result = self.entries.alloc_block(iter);
        if !result.is_empty() {
            self.tracer.alloc_entry_block();
        }
        result
    }

    fn get_entry(&self, idx: Idx<Entry<K, V>>) -> &Entry<K, V> {
        self.entries.get(idx)
    }

    fn alloc_children(
        &mut self,
        iter: impl IntoIterator<Item = Idx<Node<K, V>>>,
    ) -> Block<Idx<Node<K, V>>> {
        let result = self.children.alloc_block(iter);
        if !result.is_empty() {
            self.tracer.alloc_child_block();
        }
        result
    }

    fn get_child(&self, idx: Idx<Idx<Node<K, V>>>) -> &Idx<Node<K, V>> {
        self.children.get(idx)
    }

    fn patch_node(&mut self, idx: Idx<Node<K, V>>, node: Node<K, V>) -> Idx<Node<K, V>> {
        if idx.slot() >= self.front.nodes {
            self.plan.push(Command::Node { idx, node });
            idx
        } else {
            self.tracer.copy_node();
            self.alloc_node(node)
        }
    }

    fn patch_child(
        &mut self,
        idx: Idx<Idx<Node<K, V>>>,
        child: Idx<Node<K, V>>,
    ) -> Result<(), Idx<Node<K, V>>> {
        if idx.slot() >= self.front.children {
            self.plan.push(Command::Child { idx, child });
            Ok(())
        } else {
            Err(child)
        }
    }

    fn patch_entry(
        &mut self,
        idx: Idx<Entry<K, V>>,
        entry: Entry<K, V>,
    ) -> Result<(), Entry<K, V>> {
        if idx.slot() >= self.front.entries {
            self.plan.push(Command::Entry { idx });
            self.prepared.push_back(entry);
            Ok(())
        } else {
            Err(entry)
        }
    }

    fn discard_plan(&mut self) {
        self.plan.clear();
        self.prepared.clear();
    }

    fn checkpoint(&self) -> StoreCheckpoint<K, V> {
        StoreCheckpoint {
            nodes: self.nodes.checkpoint(),
            entries: self.entries.checkpoint(),
            children: self.children.checkpoint(),
        }
    }

    fn validate_checkpoint(&self, cp: StoreCheckpoint<K, V>) -> Result<(), ChampCheckpointError> {
        self.nodes
            .validate_checkpoint(cp.nodes)
            .map_err(|error| ChampCheckpointError::from_arena(CheckpointArena::Nodes, error))?;
        self.entries
            .validate_checkpoint(cp.entries)
            .map_err(|error| ChampCheckpointError::from_arena(CheckpointArena::Entries, error))?;
        self.children
            .validate_checkpoint(cp.children)
            .map_err(|error| ChampCheckpointError::from_arena(CheckpointArena::Children, error))?;
        Ok(())
    }

    fn rollback(&mut self, cp: StoreCheckpoint<K, V>) {
        self.nodes.rollback(cp.nodes);
        self.children.rollback(cp.children);
        self.entries.rollback(cp.entries);
    }

    fn arena_len(&self) -> (usize, usize, usize) {
        (self.nodes.len(), self.entries.len(), self.children.len())
    }

    fn arena_capacity(&self) -> (usize, usize, usize) {
        (
            self.nodes.capacity(),
            self.entries.capacity(),
            self.children.capacity(),
        )
    }

    fn tracer(&self) -> &TraceCounters {
        &self.tracer
    }

    fn tracer_mut(&mut self) -> &mut TraceCounters {
        &mut self.tracer
    }
}
