//! Contiguous arena-backed storage.

use safe_bump::{Arena, Block, Idx};

use crate::node::{Entry, Node};
use crate::ops::trace::TraceCounters;
use crate::store::{ChampStore, StoreCheckpoint};
use crate::{ChampCheckpointError, CheckpointArena};

/// Storage backend using three [`Arena`]s.
pub struct ChampArena<K, V> {
    nodes: Arena<Node<K, V>>,
    entries: Arena<Entry<K, V>>,
    children: Arena<Idx<Node<K, V>>>,
    tracer: TraceCounters,
}

impl<K, V> ChampArena<K, V> {
    /// Creates an empty store.
    pub const fn new() -> Self {
        Self {
            nodes: Arena::new(),
            entries: Arena::new(),
            children: Arena::new(),
            tracer: TraceCounters::new(),
        }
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
