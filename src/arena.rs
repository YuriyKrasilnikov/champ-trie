//! Contiguous arena-backed storage.
//!
//! The adapter owns the three arenas, the registry of checkpoints issued on
//! them, and the state of one mutating operation: the front snapshot the
//! operation plans against, the writes it has planned, the entries those
//! writes will place, the entries they displaced, which are dropped only
//! after the operation has published, and the write window.
//!
//! The write window is open from the first structural write of an operation
//! until the map has published its new root, length and fingerprint. No user
//! code runs inside it. A panic inside it is an internal failure that leaves
//! the storage half written, so the window stays open and every later
//! operation on this storage is refused.

use std::collections::{HashSet, VecDeque};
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
    /// A value prepared for the caller, kept here across the write window so
    /// that an internal failure inside it cannot drop the value while
    /// unwinding.
    parked: Option<V>,
    /// Whether the write window is open.
    window: WriteWindow,
    /// Kinds of the commands applied so far in the write window currently
    /// open, in application order; cleared when the window opens.
    #[cfg(test)]
    applied: Vec<CommandKind>,
}

#[cfg(test)]
mod applied;
#[cfg(test)]
pub use applied::CommandKind;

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

/// State of the write window.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum WriteWindow {
    /// No write is in progress; the storage is consistent.
    Closed,
    /// A write started and has not published; found at the start of an
    /// operation, it means an earlier write was interrupted.
    Open,
}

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
            parked: None,
            window: WriteWindow::Closed,
            #[cfg(test)]
            applied: Vec::new(),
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

    /// Refuses to go on when an earlier write of this storage never
    /// published: the storage is half written and nothing may read or
    /// change it.
    ///
    /// # Panics
    ///
    /// Panics when the write window is open.
    pub fn assert_usable(&self) {
        assert!(
            self.window == WriteWindow::Closed,
            "a write of this map was interrupted and its storage is unusable"
        );
    }

    /// Starts a mutating operation: takes the front snapshot the operation
    /// plans against. The front can only fall while the operation runs, and
    /// a fallen front only permits more in-place writes than the snapshot
    /// plans, so the snapshot is safe.
    ///
    /// # Panics
    ///
    /// Panics if an earlier write of this storage did not publish.
    pub fn begin_operation(&mut self) {
        self.assert_usable();
        assert!(
            self.plan.is_empty() && self.prepared.is_empty(),
            "an operation left planned writes behind"
        );
        self.front = self
            .registry
            .get()
            .map_or(NO_FRONT, |registry| registry.front());
    }

    /// Opens the write window. Room for the entries the plan will displace
    /// is reserved here, before the first write, so that no allocation
    /// happens inside the window.
    pub fn begin_write(&mut self) {
        self.assert_usable();
        self.displaced.reserve(self.prepared.len());
        #[cfg(test)]
        self.applied.clear();
        self.window = WriteWindow::Open;
        self.tracer.enter_write();
    }

    /// Closes the write window once the map has published.
    pub const fn end_write(&mut self) {
        self.window = WriteWindow::Closed;
        self.tracer.leave_write();
    }

    /// Checks everything about the plan that can be checked before a write:
    /// every index is live, every node record is well formed, and every
    /// entry command has its prepared entry. A failure here is an internal
    /// error found before the window opens, so it leaves the storage intact.
    fn check_plan(&self) {
        let mut entries = 0;
        let mut node_slots = HashSet::new();
        let mut child_slots = HashSet::new();
        let mut entry_slots = HashSet::new();
        for command in &self.plan {
            match *command {
                Command::Node { idx, node } => {
                    assert!(
                        self.nodes.is_valid(idx),
                        "a planned node write names a stale slot"
                    );
                    assert!(
                        node.layout_is_valid(),
                        "CHAMP node bitmaps and allocation blocks disagree"
                    );
                    assert!(
                        node_slots.insert(idx.slot()),
                        "planned node writes must name distinct slots"
                    );
                }
                Command::Child { idx, .. } => {
                    assert!(
                        self.children.is_valid(idx),
                        "a planned child write names a stale slot"
                    );
                    assert!(
                        child_slots.insert(idx.slot()),
                        "planned child writes must name distinct slots"
                    );
                }
                Command::Entry { idx } => {
                    assert!(
                        self.entries.is_valid(idx),
                        "a planned entry write names a stale slot"
                    );
                    assert!(
                        entry_slots.insert(idx.slot()),
                        "planned entry writes must name distinct slots"
                    );
                    entries += 1;
                }
            }
        }
        assert_eq!(
            entries,
            self.prepared.len(),
            "every entry command has exactly one prepared entry"
        );
    }

    /// Opens the write window and applies every planned write. Runs no user
    /// code: the only values it moves are the ones the plan already owns.
    /// Everything that can be checked about the plan is checked before the
    /// window opens.
    pub fn commit(&mut self) {
        self.check_plan();
        self.begin_write();
        let plan = mem::take(&mut self.plan);
        for command in &plan {
            match *command {
                Command::Node { idx, node } => {
                    #[cfg(test)]
                    self.applied.push(CommandKind::Node);
                    self.tracer.write_node();
                    *self.nodes.get_mut(idx) = node;
                }
                Command::Child { idx, child } => {
                    #[cfg(test)]
                    self.applied.push(CommandKind::Child);
                    self.tracer.write_child();
                    *self.children.get_mut(idx) = child;
                }
                Command::Entry { idx } => {
                    // No operation between the entry leaving its queue and
                    // the displaced entry entering the buffer can fail:
                    // begin_write reserved room for it before the window
                    // opened, so the push below cannot allocate, and no
                    // user code runs in between.
                    #[cfg(test)]
                    self.applied.push(CommandKind::Entry);
                    let slot = self.entries.get_mut(idx);
                    self.tracer.write_entry();
                    assert!(
                        self.displaced.len() < self.displaced.capacity(),
                        "room for the displaced entry was reserved before the window opened"
                    );
                    let entry = self
                        .prepared
                        .pop_front()
                        .expect("every entry command has its prepared entry");
                    let displaced = mem::replace(slot, entry);
                    self.displaced.push(displaced);
                }
            }
        }
        // The plan keeps its capacity for the next operation.
        self.plan = plan;
        self.plan.clear();
    }

    /// Truncates the nodes and children arenas to `cp`. Neither holds a key
    /// or value, so no user code runs.
    pub fn rollback_structure(&mut self, cp: StoreCheckpoint<K, V>) {
        self.nodes.rollback(cp.nodes);
        self.children.rollback(cp.children);
    }

    /// Truncates the entries arena to `cp`: commits the arena's boundary
    /// while the write window is still open, closes the window, and only
    /// then runs the destructors of the discarded keys and values. A panic
    /// before the boundary is committed is the arena's own and leaves the
    /// window open; a panic after it is a destructor's and leaves the map
    /// usable.
    ///
    /// # Panics
    ///
    /// Panics if `cp` does not validate, which the caller has ruled out
    /// before opening the window, or if a discarded destructor panics.
    pub fn rollback_entries(&mut self, cp: StoreCheckpoint<K, V>) {
        let pending = self
            .entries
            .begin_rollback(cp.entries)
            .expect("the checkpoint validated before the window opened");
        self.window = WriteWindow::Closed;
        self.tracer.leave_write();
        pending.finish();
    }

    /// Keeps a value prepared for the caller until the write window has
    /// closed.
    pub fn park(&mut self, value: Option<V>) {
        debug_assert!(self.parked.is_none(), "one parked value per operation");
        self.parked = value;
    }

    /// Hands back the value parked for the caller.
    pub const fn unpark(&mut self) -> Option<V> {
        self.parked.take()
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
        self.rollback_structure(cp);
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
