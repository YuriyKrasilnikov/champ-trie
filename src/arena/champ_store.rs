//! The `ChampStore` contract fulfilled by the arena-backed adapter.

use std::collections::VecDeque;

use safe_bump::{Block, Idx};

use crate::node::{Entry, Node};
use crate::ops::batch::MergeScratch;
use crate::ops::trace::TraceCounters;
use crate::ops::tree_builder::BuildScratch;
use crate::store::{ChampStore, StoreCheckpoint};
use crate::{ChampCheckpointError, CheckpointArena};

use super::ChampArena;

/// Whether writing `new` over `old` would change only the `AdHash` field:
/// same bitmaps, same entry block, same child block.
fn same_shape<K, V>(old: &Node<K, V>, new: &Node<K, V>) -> bool {
    match (old, new) {
        (
            Node::Inner {
                data_map: old_data_map,
                node_map: old_node_map,
                data: old_data,
                children: old_children,
                ..
            },
            Node::Inner {
                data_map: new_data_map,
                node_map: new_node_map,
                data: new_data,
                children: new_children,
                ..
            },
        ) => {
            old_data_map == new_data_map
                && old_node_map == new_node_map
                && old_data == new_data
                && old_children == new_children
        }
        (
            Node::Collision {
                route_hash: old_route_hash,
                entries: old_entries,
                ..
            },
            Node::Collision {
                route_hash: new_route_hash,
                entries: new_entries,
                ..
            },
        ) => old_route_hash == new_route_hash && old_entries == new_entries,
        _ => false,
    }
}

impl<K, V> ChampStore<K, V> for ChampArena<K, V> {
    fn alloc_node(&mut self, node: Node<K, V>) -> Idx<Node<K, V>> {
        assert!(
            node.layout_is_valid(),
            "CHAMP node bitmaps and allocation blocks disagree"
        );
        self.tracer.alloc_node();
        if let Some(idx) = self.take_plan_dying_node() {
            self.node_patches.push((idx, node));
            return idx;
        }
        let registry = self.registry.get().map(|registry| &**registry);
        let budget = self.policy.dead_tracking_bytes;
        if let Some(claim) = self.reuse_nodes.try_reuse(1, &self.nodes, registry, budget) {
            let idx = claim.handle();
            self.claimed_nodes.push(claim);
            self.node_patches.push((idx, node));
            return idx;
        }
        self.nodes.alloc(node)
    }

    fn get_node(&self, idx: Idx<Node<K, V>>) -> &Node<K, V> {
        #[cfg(test)]
        self.assert_node_not_dying(idx);
        self.nodes.get(idx)
    }

    fn alloc_entries(&mut self, iter: impl IntoIterator<Item = Entry<K, V>>) -> Block<Entry<K, V>> {
        debug_assert!(
            self.entry_alloc_scratch.is_empty(),
            "the entry allocation scratch starts every call empty"
        );
        self.entry_alloc_scratch.extend(iter);
        self.alloc_entries_staged()
    }

    fn stage_entry(&mut self, entry: Entry<K, V>) {
        self.entry_alloc_scratch.push(entry);
    }

    fn alloc_entries_staged(&mut self) -> Block<Entry<K, V>> {
        let len = self.entry_alloc_scratch.len();
        if len == 0 {
            return self.entries.alloc_block(self.entry_alloc_scratch.drain(..));
        }
        self.tracer.alloc_entry_block();
        let claimed = self.take_plan_dying_entries(len).or_else(|| {
            let registry = self.registry.get().map(|registry| &**registry);
            let budget = self.policy.dead_tracking_bytes;
            let claim = self
                .reuse_entries
                .try_reuse(len, &self.entries, registry, budget)?;
            let block = claim.handle();
            self.claimed_entries.push(claim);
            Some(block)
        });
        if let Some(block) = claimed {
            for (offset, entry) in self.entry_alloc_scratch.drain(..).enumerate() {
                let target = block
                    .get(offset)
                    .expect("a reused block covers exactly `len` slots");
                self.entry_targets.push(target);
                self.entry_buffer.push_back(entry);
            }
            return block;
        }
        self.entries.alloc_block(self.entry_alloc_scratch.drain(..))
    }

    fn get_entry(&self, idx: Idx<Entry<K, V>>) -> &Entry<K, V> {
        #[cfg(test)]
        self.assert_entry_not_dying(idx);
        self.entries.get(idx)
    }

    fn alloc_children(
        &mut self,
        iter: impl IntoIterator<Item = Idx<Node<K, V>>>,
    ) -> Block<Idx<Node<K, V>>> {
        debug_assert!(
            self.child_alloc_scratch.is_empty(),
            "the child allocation scratch starts every call empty"
        );
        self.child_alloc_scratch.extend(iter);
        self.alloc_children_staged()
    }

    fn stage_child(&mut self, child: Idx<Node<K, V>>) {
        self.child_alloc_scratch.push(child);
    }

    fn alloc_children_staged(&mut self) -> Block<Idx<Node<K, V>>> {
        let len = self.child_alloc_scratch.len();
        if len == 0 {
            return self
                .children
                .alloc_block(self.child_alloc_scratch.drain(..));
        }
        self.tracer.alloc_child_block();
        let claimed = self.take_plan_dying_children(len).or_else(|| {
            let registry = self.registry.get().map(|registry| &**registry);
            let budget = self.policy.dead_tracking_bytes;
            let claim = self
                .reuse_children
                .try_reuse(len, &self.children, registry, budget)?;
            let block = claim.handle();
            self.claimed_children.push(claim);
            Some(block)
        });
        if let Some(block) = claimed {
            for (offset, child) in self.child_alloc_scratch.drain(..).enumerate() {
                let target = block
                    .get(offset)
                    .expect("a reused block covers exactly `len` slots");
                self.child_patches.push((target, child));
            }
            return block;
        }
        self.children
            .alloc_block(self.child_alloc_scratch.drain(..))
    }

    fn get_child(&self, idx: Idx<Idx<Node<K, V>>>) -> &Idx<Node<K, V>> {
        #[cfg(test)]
        self.assert_child_not_dying(idx);
        self.children.get(idx)
    }

    fn patch_node(&mut self, idx: Idx<Node<K, V>>, node: Node<K, V>) -> Idx<Node<K, V>> {
        let old = *self.nodes.get(idx);
        self.record_block_deaths(&old, &node);
        if idx.slot() >= self.front.nodes {
            if same_shape(&old, &node) {
                self.fingerprint_patches.push((idx, node.adhash()));
            } else {
                self.node_patches.push((idx, node));
            }
            idx
        } else {
            self.dying_nodes.push(idx);
            self.tracer.retain_dead_node();
            self.tracer.copy_node();
            self.alloc_node(node)
        }
    }

    fn mark_dead_subtree(&mut self, root: Idx<Node<K, V>>) {
        self.mark_subtree_dead(root);
    }

    fn patch_child(
        &mut self,
        idx: Idx<Idx<Node<K, V>>>,
        child: Idx<Node<K, V>>,
    ) -> Result<(), Idx<Node<K, V>>> {
        if idx.slot() >= self.front.children {
            self.child_patches.push((idx, child));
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
            self.entry_targets.push(idx);
            self.entry_buffer.push_back(entry);
            Ok(())
        } else {
            Err(entry)
        }
    }

    fn adopt_entries(&mut self, entries: Vec<Entry<K, V>>) -> usize {
        // The caller drains any leftover from an earlier commit's
        // interrupted cleanup before calling this, and before it builds
        // `entries`: draining here instead, while this call owns a freshly
        // prepared batch, would run a leftover destructor with that batch
        // on the unwind path, and a second panicking destructor during that
        // unwind would abort the process instead of leaving one panic to
        // propagate.
        debug_assert!(
            self.entry_buffer.is_empty(),
            "a leftover from an earlier commit's interrupted cleanup must be \
             drained before adopting a new batch"
        );
        #[cfg(test)]
        {
            self.entry_buffer_len_at_adopt = Some(self.entry_buffer.len());
        }
        self.entry_buffer_floor = 0;
        self.entry_buffer = VecDeque::from(entries);
        0
    }

    fn prepared_entry(&self, index: usize) -> &Entry<K, V> {
        &self.entry_buffer[index]
    }

    fn take_prepared_entry(&mut self, index: usize) -> Entry<K, V> {
        #[cfg(test)]
        {
            let len = self.entry_buffer.len();
            if len > 0 {
                let shift = index.min(len - 1 - index);
                self.entry_take_shift_total += u64::try_from(shift).unwrap_or(u64::MAX);
            }
        }
        self.entry_buffer
            .remove(index)
            .expect("a prepared entry exists at this index")
    }

    fn reserve_plan(&mut self, entries: usize) {
        self.entry_targets.reserve(entries);
    }

    fn discard_plan(&mut self) {
        self.entry_targets.clear();
        self.fingerprint_patches.clear();
        self.node_patches.clear();
        self.child_patches.clear();
        self.dying_nodes.clear();
        self.dying_entries.clear();
        self.dying_children.clear();
        // Every claim this plan took from a persistent free list or dead
        // deque goes back to exactly where it came from: the map never saw
        // it settled as live, so undoing it here, rather than through
        // `rollback`'s arena truncation, is the only way it is undone at
        // all. Restored newest first: within one plan, later
        // claims from the dead deque never precede earlier ones in
        // `death_seq`, so undoing them back to front, each to the dead
        // deque's own front in turn, reproduces the nondecreasing order the
        // deque had before any of them was ever claimed. None of this runs
        // user code, so it always completes before the buffered entries
        // below are touched: a panicking destructor there can never skip
        // this restoration.
        let budget = self.policy.dead_tracking_bytes;
        for claim in self.claimed_nodes.drain(..).rev() {
            self.reuse_nodes.restore_claim(claim, budget);
        }
        for claim in self.claimed_entries.drain(..).rev() {
            self.reuse_entries.restore_claim(claim, budget);
        }
        for claim in self.claimed_children.drain(..).rev() {
            self.reuse_children.restore_claim(claim, budget);
        }
        // A panicking iterator, or a panicking clone of an entry a copied
        // block carries over unchanged, can leave
        // `alloc_entries`/`alloc_children`'s own scratch buffers holding
        // whatever they collected before the panic, even though neither
        // arena was ever touched. Both are emptied here, rather than on the
        // next call's own overwrite, so every allocation still finds them
        // empty. The staged entries own keys and values, so they join the
        // entry buffer as cleanup debt instead of being destroyed together:
        // this move runs no user code, and the drain below takes them one
        // at a time like everything else there. Child pointers own nothing
        // and have nothing to run.
        self.entry_buffer.extend(self.entry_alloc_scratch.drain(..));
        self.child_alloc_scratch.clear();
        #[cfg(test)]
        {
            self.reused_in_plan_nodes.clear();
            self.reused_in_plan_entries.clear();
            self.reused_in_plan_children.clear();
        }
        // Only now, with every structural claim and scratch buffer already
        // restored above by code that runs nothing of the user's, does this
        // destroy the plan's own buffered entries: its own planned writes
        // and, for a batch merge interrupted before it consumed every
        // adopted entry, the ones still waiting there. One at a time, back
        // to front, the same rule `drop_displaced` applies everywhere else:
        // a destructor that panics leaves the rest — down to and including
        // any entry an earlier commit displaced, still waiting on
        // `drop_displaced` — right where it was, as cleanup debt for a
        // later call, rather than skip the restoration above by running
        // first.
        while self.entry_buffer.len() > self.entry_buffer_floor {
            if let Some(entry) = self.entry_buffer.pop_back() {
                drop(entry);
            }
        }
    }

    fn take_cleanup_debt(&mut self) -> VecDeque<Entry<K, V>> {
        self.entry_buffer_floor = 0;
        std::mem::take(&mut self.entry_buffer)
    }

    fn adopt_cleanup_debt(&mut self, debt: VecDeque<Entry<K, V>>) {
        self.entry_buffer.extend(debt);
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

    fn take_merge_scratch(&mut self) -> MergeScratch<K, V> {
        self.merge_scratch.take().unwrap_or_default()
    }

    fn return_merge_scratch(&mut self, scratch: MergeScratch<K, V>) {
        self.merge_scratch = Some(scratch);
    }

    fn take_build_scratch(&mut self) -> BuildScratch<K, V> {
        self.build_scratch.take().unwrap_or_default()
    }

    fn return_build_scratch(&mut self, scratch: BuildScratch<K, V>) {
        self.build_scratch = Some(scratch);
    }
}
