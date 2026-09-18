//! Which node, entry-block and child-block handles an operation's plan has
//! found unreachable from the live trie, from the moment each is marked
//! until it is either reused within the same plan or settled into the
//! per-arena reuse bookkeeping at commit.

use safe_bump::{Block, Idx};

use crate::CheckpointArena;
use crate::node::{self, Entry, Node};
use crate::registry::{Registry, Seq};

use super::reuse::{Handle, ReuseState};
use super::{ChampArena, DyingBlocks, EMPTY_BUCKET_RETENTION};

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

/// Window of protection a position in `arena` currently has: `None` when no
/// held checkpoint's saved length reaches it, in which case it is free the
/// moment it dies; otherwise the oldest and newest held checkpoint whose
/// saved length reaches it, and the registry's next sequence number.
///
/// Delegates entirely to [`Registry::protection_at`], which answers from one
/// lock acquisition: a decision assembled from several separate registry
/// reads (the front's lock-free atomics compared against a lengths query
/// taken under a later, independent lock) could observe a checkpoint held at
/// the first read and released by the second, disagreeing about whether this
/// position is protected at all.
fn protecting_window(
    registry: Option<&Registry>,
    arena: CheckpointArena,
    idx: usize,
) -> Option<(Seq, Seq, Seq)> {
    registry?.protection_at(arena, idx)
}

/// Whether a block the running plan just marked dying at `idx` may be
/// reused immediately, before this operation commits: true when no held
/// checkpoint's saved length reaches it, or when every one that did has
/// since released it.
fn dying_reusable_now(registry: Option<&Registry>, arena: CheckpointArena, idx: usize) -> bool {
    match protecting_window(registry, arena, idx) {
        None => true,
        Some((first, last, _)) => !registry
            .expect("a window implies a registry")
            .held_in(first, last),
    }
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
fn settle_dying<H, I>(
    dying: I,
    reuse: &mut ReuseState<H>,
    arena: CheckpointArena,
    registry: Option<&Registry>,
    budget: usize,
) where
    H: Handle,
    I: IntoIterator<Item = H>,
{
    for handle in dying {
        let idx = handle.probe().slot();
        reuse.die(handle, protecting_window(registry, arena, idx), budget);
    }
}

/// Takes the most recently marked dying block of exactly `len` slots from
/// `dying`, if reusing it now would not disturb a checkpoint still holding
/// its position; otherwise leaves `dying` untouched.
///
/// Leaves a width bucket this call empties in place, mapped to an empty
/// `Vec`: [`ChampArena::commit_dying`]'s drain is the one place that bounds
/// how many of those a plan's dying maps carry.
fn take_plan_dying_block<T>(
    dying: &mut DyingBlocks<T>,
    len: usize,
    arena: CheckpointArena,
    registry: Option<&Registry>,
) -> Option<Block<T>> {
    let bucket = dying.get_mut(&len)?;
    let &candidate = bucket.last()?;
    let idx = candidate
        .first()
        .expect("a tracked dying block is never empty")
        .slot();
    if !dying_reusable_now(registry, arena, idx) {
        return None;
    }
    bucket.pop()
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
        // Reads `root`'s own record directly from the arena rather than
        // through the audited `get_node`: this call is walking the very
        // subtree it is marking dead, so it legitimately reads a node right
        // after marking it, unlike the ops layer the audit in
        // `champ_store` watches for a read of a block a within-plan reuse
        // has already claimed.
        let (data, children) = node_blocks(self.nodes.get(root));
        if !data.is_empty() {
            self.dying_entries.entry(data.len()).or_default().push(data);
            self.tracer.retain_dead_entry();
        }
        let Some(children) = children else { return };
        if children.is_empty() {
            return;
        }
        self.dying_children
            .entry(children.len())
            .or_default()
            .push(children);
        self.tracer.retain_dead_child();
        for offset in 0..children.len() {
            // Same reasoning as the `root` read above: this block was just
            // marked dying by this same call, walking further into it.
            let child = *self.children.get(node::block_index(children, offset));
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
            self.dying_entries
                .entry(old_data.len())
                .or_default()
                .push(old_data);
            self.tracer.retain_dead_entry();
        }

        let (Some(old_children), Some(new_children)) = (old_children, new_children) else {
            return;
        };
        if old_children != new_children && !old_children.is_empty() {
            self.dying_children
                .entry(old_children.len())
                .or_default()
                .push(old_children);
            self.tracer.retain_dead_child();
        }
    }

    /// Discards, in every arena, the dead entries live under `target_seq`:
    /// a rollback to that checkpoint's sequence number resurrects exactly
    /// the blocks its own restored version reaches. Also undoes every reuse
    /// journaled after `target_seq`: the restored version never asked for
    /// what a later reuse wrote. Finally, re-examines every position an
    /// earlier rollback's own target found live against this one: one this
    /// target does not reach the same way returns to being tracked dead,
    /// rather than staying invisible to reuse under a version that never
    /// asked for it either.
    pub fn discard_dead_after_rollback(&mut self, target_seq: Seq) {
        let budget = self.policy.dead_tracking_bytes;
        let registry = self.registry.get().map(|registry| &**registry);
        self.reuse_nodes
            .discard_deaths_after(target_seq, registry, budget);
        self.reuse_entries
            .discard_deaths_after(target_seq, registry, budget);
        self.reuse_children
            .discard_deaths_after(target_seq, registry, budget);
        self.reuse_nodes
            .undo_reuses_after(target_seq, CheckpointArena::Nodes, registry, budget);
        self.reuse_entries.undo_reuses_after(
            target_seq,
            CheckpointArena::Entries,
            registry,
            budget,
        );
        self.reuse_children.undo_reuses_after(
            target_seq,
            CheckpointArena::Children,
            registry,
            budget,
        );
        self.reuse_nodes.demote_stale_revivals(
            target_seq,
            &self.nodes,
            CheckpointArena::Nodes,
            registry,
            budget,
        );
        self.reuse_entries.demote_stale_revivals(
            target_seq,
            &self.entries,
            CheckpointArena::Entries,
            registry,
            budget,
        );
        self.reuse_children.demote_stale_revivals(
            target_seq,
            &self.children,
            CheckpointArena::Children,
            registry,
            budget,
        );
    }

    /// Moves every handle the running operation's plan found unreachable
    /// into its arena's dead deque or free list. Called once per operation,
    /// at commit, after every write the plan carries has been applied.
    pub(super) fn commit_dying(&mut self) {
        let registry = self.registry.get().map(|registry| &**registry);
        let budget = self.policy.dead_tracking_bytes;
        // Draining each container in place, rather than replacing it with a
        // fresh one, keeps `dying_nodes`'s own capacity warm for the next
        // operation. `dying_entries` and `dying_children` group by width,
        // which a collision entry or child block draws from an unbounded
        // range rather than a small fixed set; this drain leaves every
        // bucket it touches mapped to an empty `Vec`, so the ordinary
        // working set of widths stays warm, and only once more than
        // `EMPTY_BUCKET_RETENTION` empty buckets have built up does a single
        // sweep drop them all at once.
        settle_dying(
            self.dying_nodes.drain(..),
            &mut self.reuse_nodes,
            CheckpointArena::Nodes,
            registry,
            budget,
        );
        settle_dying(
            self.dying_entries
                .values_mut()
                .flat_map(|bucket| bucket.drain(..)),
            &mut self.reuse_entries,
            CheckpointArena::Entries,
            registry,
            budget,
        );
        if self.dying_entries.len() > EMPTY_BUCKET_RETENTION {
            self.dying_entries.retain(|_, bucket| !bucket.is_empty());
        }
        settle_dying(
            self.dying_children
                .values_mut()
                .flat_map(|bucket| bucket.drain(..)),
            &mut self.reuse_children,
            CheckpointArena::Children,
            registry,
            budget,
        );
        if self.dying_children.len() > EMPTY_BUCKET_RETENTION {
            self.dying_children.retain(|_, bucket| !bucket.is_empty());
        }
        // Every claim this operation's plan took from a persistent free list
        // or dead deque is now published: settle it into the reuse journal
        // so a rollback to a checkpoint created before this moment can undo
        // it, the same as an ordinary death recorded by `settle_dying`.
        for claim in self.claimed_nodes.drain(..) {
            self.reuse_nodes.settle_claim(claim, registry, budget);
        }
        for claim in self.claimed_entries.drain(..) {
            self.reuse_entries.settle_claim(claim, registry, budget);
        }
        for claim in self.claimed_children.drain(..) {
            self.reuse_children.settle_claim(claim, registry, budget);
        }
        // Every within-plan reuse this operation made is now published:
        // reading it is ordinary, no longer a within-plan hazard.
        #[cfg(test)]
        {
            self.reused_in_plan_nodes.clear();
            self.reused_in_plan_entries.clear();
            self.reused_in_plan_children.clear();
        }
    }

    /// Takes the most recently marked dying node of the running plan, if
    /// reusing it now would not disturb a checkpoint still holding its
    /// position. See the allocation methods in
    /// [`champ_store`](super::champ_store) for how this feeds a plan's own
    /// later allocations, and for the safety condition it relies on:
    /// nothing later in the same plan reads a node once this call has
    /// claimed it — enforced under `cfg(test)` by
    /// [`assert_node_not_dying`](ChampArena::assert_node_not_dying).
    pub(super) fn take_plan_dying_node(&mut self) -> Option<Idx<Node<K, V>>> {
        let &candidate = self.dying_nodes.last()?;
        let registry = self.registry.get().map(|registry| &**registry);
        if !dying_reusable_now(registry, CheckpointArena::Nodes, candidate.slot()) {
            return None;
        }
        let node = self.dying_nodes.pop();
        if node.is_some() {
            self.tracer.reuse_plan_node();
        }
        #[cfg(test)]
        if let Some(node) = node {
            self.reused_in_plan_nodes.push(node);
        }
        node
    }

    /// Takes the most recently marked dying entry block of exactly `len`
    /// slots from the running plan, under the same condition as
    /// [`take_plan_dying_node`](Self::take_plan_dying_node).
    pub(super) fn take_plan_dying_entries(&mut self, len: usize) -> Option<Block<Entry<K, V>>> {
        let registry = self.registry.get().map(|registry| &**registry);
        let block = take_plan_dying_block(
            &mut self.dying_entries,
            len,
            CheckpointArena::Entries,
            registry,
        );
        if block.is_some() {
            self.tracer.reuse_plan_entry_block();
        }
        #[cfg(test)]
        if let Some(block) = block {
            self.reused_in_plan_entries.push(block);
        }
        block
    }

    /// Takes the most recently marked dying child block of exactly `len`
    /// slots from the running plan, under the same condition as
    /// [`take_plan_dying_node`](Self::take_plan_dying_node).
    pub(super) fn take_plan_dying_children(
        &mut self,
        len: usize,
    ) -> Option<Block<Idx<Node<K, V>>>> {
        let registry = self.registry.get().map(|registry| &**registry);
        let block = take_plan_dying_block(
            &mut self.dying_children,
            len,
            CheckpointArena::Children,
            registry,
        );
        if block.is_some() {
            self.tracer.reuse_plan_child_block();
        }
        #[cfg(test)]
        if let Some(block) = block {
            self.reused_in_plan_children.push(block);
        }
        block
    }
}
