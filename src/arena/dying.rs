//! Which node, entry-block and child-block handles an operation's plan has
//! found unreachable from the live trie, pending the arenas' dead lists at
//! commit.

use safe_bump::{Block, Idx};

use crate::CheckpointArena;
use crate::node::{self, Entry, Node};
use crate::registry::Registry;
use crate::store::ChampStore;

use super::ChampArena;
use super::reuse::{Handle, ReuseState};

/// A node's own entry block and, for an inner node, its child block.
type NodeBlocks<K, V> = (Block<Entry<K, V>>, Option<Block<Idx<Node<K, V>>>>);

/// A node's entry block and, for an inner node, its child block. A
/// collision node's own entries stand in for the inner "data" field: both
/// are the node's one block of entries.
const fn node_blocks<K, V>(node: &Node<K, V>) -> NodeBlocks<K, V> {
    match *node {
        Node::Inner { data, children, .. } => (data, Some(children)),
        Node::Collision { entries, .. } => (entries, None),
    }
}

/// Projects `lens` onto the one field naming `arena`.
const fn arena_lens(lens: crate::ArenaCounts, arena: CheckpointArena) -> usize {
    match arena {
        CheckpointArena::Nodes => lens.nodes,
        CheckpointArena::Entries => lens.entries,
        CheckpointArena::Children => lens.children,
    }
}

/// Window of protection a position in `arena` currently has: `None` when no
/// held checkpoint's saved length reaches it, in which case it is free the
/// moment it dies; otherwise the oldest and newest held checkpoint whose
/// saved length reaches it, and the registry's next sequence number.
fn protecting_window(
    registry: Option<&Registry>,
    arena: CheckpointArena,
    idx: usize,
) -> Option<(u64, u64, u64)> {
    let registry = registry?;
    if idx >= arena_lens(registry.front(), arena) {
        return None;
    }
    let first = registry
        .oldest_held_with_lens_above(arena, idx)
        .expect("a position below the live front is protected by some held checkpoint");
    let last = registry
        .newest_held_seq()
        .expect("a position below the live front implies at least one held checkpoint");
    Some((first, last, registry.next_seq()))
}

/// Moves every handle in `dying` into `reuse`'s dead deque or free list:
/// free at once when no *currently* held checkpoint protects its position,
/// otherwise dead at the registry's current next sequence number.
///
/// The registry's live front, not the running operation's own front
/// snapshot, decides this: a checkpoint held when the operation began may
/// have been released by the time its plan commits, and a position only
/// that checkpoint protected is free the moment the death is recorded, not
/// merely eligible once the release is next observed.
fn settle_dying<H: Handle>(
    dying: &mut Vec<H>,
    reuse: &mut ReuseState<H>,
    arena: CheckpointArena,
    registry: Option<&Registry>,
) {
    for handle in dying.drain(..) {
        let idx = handle.probe().slot();
        reuse.die(handle, protecting_window(registry, arena, idx));
    }
}

impl<K, V> ChampArena<K, V> {
    /// Marks every node and block of the subtree rooted at `root` dead: used
    /// by a removal that drops a child from a shrinking children block, and
    /// by the map facade when a removal collapses or empties the tree
    /// without ever patching the old root. `root` must still hold the
    /// content this operation has not yet touched — reading a block a
    /// reused allocation has only *planned* to overwrite would see its
    /// stale, dead content, not the pending write.
    pub(super) fn mark_subtree_dead(&mut self, root: Idx<Node<K, V>>) {
        self.dying_nodes.push(root);
        self.tracer.retain_dead_node();
        let (data, children) = node_blocks(self.get_node(root));
        if !data.is_empty() {
            self.dying_entries.push(data);
            self.tracer.retain_dead_entry();
        }
        let Some(children) = children else { return };
        if children.is_empty() {
            return;
        }
        self.dying_children.push(children);
        self.tracer.retain_dead_child();
        for offset in 0..children.len() {
            let child = *self.get_child(node::block_index(children, offset));
            self.mark_subtree_dead(child);
        }
    }

    /// Compares the node record about to be overwritten at `idx` with its
    /// replacement `new` and records the entries or children block `old`
    /// references, when `new` references a different one, as dying. Called
    /// before either branch of [`patch_node`](crate::store::ChampStore::patch_node)
    /// commits to a plan, while `idx`'s current content is still `old`.
    ///
    /// This compares block *identity* (stamp, start, length), never a
    /// block's content: a reused block's write is only planned here, not
    /// yet applied, so reading it back would see stale, dead content. A
    /// child dropped by a shrinking children block is not visible this way
    /// either, and is instead marked by the caller that already knows,
    /// without reading any block, which child it is dropping — see
    /// [`mark_subtree_dead`](Self::mark_subtree_dead).
    pub(super) fn record_block_deaths(&mut self, old: &Node<K, V>, new: &Node<K, V>) {
        let (old_data, old_children) = node_blocks(old);
        let (new_data, new_children) = node_blocks(new);

        if old_data != new_data && !old_data.is_empty() {
            self.dying_entries.push(old_data);
            self.tracer.retain_dead_entry();
        }

        let (Some(old_children), Some(new_children)) = (old_children, new_children) else {
            return;
        };
        if old_children != new_children && !old_children.is_empty() {
            self.dying_children.push(old_children);
            self.tracer.retain_dead_child();
        }
    }

    /// Discards, in every arena, the dead entries whose death postdates
    /// `target_seq`: a rollback to that checkpoint's sequence number
    /// resurrects the blocks that died after it and were never reused. Also
    /// undoes every reuse journaled after `target_seq`: the restored version
    /// never asked for what a later reuse wrote.
    pub fn discard_dead_after_rollback(&mut self, target_seq: u64) {
        self.reuse_nodes.discard_deaths_after(target_seq);
        self.reuse_entries.discard_deaths_after(target_seq);
        self.reuse_children.discard_deaths_after(target_seq);
        self.reuse_nodes.undo_reuses_after(target_seq);
        self.reuse_entries.undo_reuses_after(target_seq);
        self.reuse_children.undo_reuses_after(target_seq);
    }

    /// Moves every handle the running operation's plan found unreachable
    /// into its arena's dead deque or free list. Called once per operation,
    /// at commit, after every write the plan carries has been applied.
    pub(super) fn commit_dying(&mut self) {
        let registry = self.registry.get().map(|registry| &**registry);
        settle_dying(
            &mut self.dying_nodes,
            &mut self.reuse_nodes,
            CheckpointArena::Nodes,
            registry,
        );
        settle_dying(
            &mut self.dying_entries,
            &mut self.reuse_entries,
            CheckpointArena::Entries,
            registry,
        );
        settle_dying(
            &mut self.dying_children,
            &mut self.reuse_children,
            CheckpointArena::Children,
            registry,
        );
    }
}
