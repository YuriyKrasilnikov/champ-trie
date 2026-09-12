//! Free lists and the dead-block deque: which arena slots a mutation left
//! unreferenced, and when one becomes safe to write again.
//!
//! A block below its arena's checkpoint front cannot be reclaimed by
//! truncation the way a rollback reclaims the suffix above the front: some
//! held checkpoint's saved length may still include the block's position.
//! Whether it actually does depends on when that checkpoint was created
//! relative to the block's own lifetime, not on the checkpoint's saved
//! length alone — a checkpoint created before the block existed restores a
//! prefix a rollback truncates the block away from; one created after the
//! block died can never reach it, however long a prefix it saved. [`die`]
//! and [`try_reuse`](ReuseState::try_reuse) implement exactly that rule.
//!
//! A handle at or above its arena's front when it dies needs none of this:
//! no held checkpoint's saved length reaches that far, so it is free the
//! moment it dies.

use std::collections::{BTreeMap, VecDeque};

use safe_bump::{Arena, Block, Idx};

use crate::CheckpointArena;
use crate::node::{self, Entry, Node};
use crate::registry::Registry;
use crate::store::ChampStore;

use super::ChampArena;

/// A capability naming one already-allocated slot ([`Idx`]) or a contiguous
/// run of them (a [`Block`]).
pub(super) trait Handle: Copy {
    /// The arena element type the handle names.
    type Item;

    /// Number of slots the handle covers.
    fn width(self) -> usize;

    /// One slot of the handle, valid exactly when the whole handle is:
    /// every slot of a block was allocated together under one stamp, so
    /// checking the first stands for checking them all.
    fn probe(self) -> Idx<Self::Item>;
}

impl<T> Handle for Idx<T> {
    type Item = T;

    fn width(self) -> usize {
        1
    }

    fn probe(self) -> Self {
        self
    }
}

impl<T> Handle for Block<T> {
    type Item = T;

    fn width(self) -> usize {
        self.len()
    }

    fn probe(self) -> Idx<T> {
        self.first()
            .expect("a dead or free block handle is never empty")
    }
}

/// A dead handle still possibly reachable from a held checkpoint's version.
struct DeadBlock<H> {
    // Read once the allocation path validates and reclaims a candidate.
    #[allow(dead_code)]
    handle: H,
    /// The registry's next sequence number at the moment this block died:
    /// every checkpoint created afterward has a sequence number at or
    /// beyond this value, and every one held at the time of death has a
    /// smaller one.
    death_seq: u64,
}

/// Per-arena bookkeeping of handles no longer reachable from the live trie.
pub(super) struct ReuseState<H> {
    /// Handles possibly still protected by a held checkpoint, oldest death
    /// first.
    dead: VecDeque<DeadBlock<H>>,
    /// Handles free for immediate reuse, grouped by width, most recently
    /// freed last.
    free: BTreeMap<usize, Vec<H>>,
}

impl<H: Handle> ReuseState<H> {
    pub(super) const fn new() -> Self {
        Self {
            dead: VecDeque::new(),
            free: BTreeMap::new(),
        }
    }

    /// Records `handle` as dead at `death_seq` (see [`DeadBlock`]), or, when
    /// `death_seq` is `None`, free at once: the handle's position was
    /// already at or beyond its arena's front, so no held checkpoint's
    /// saved length reaches it.
    pub(super) fn die(&mut self, handle: H, death_seq: Option<u64>) {
        match death_seq {
            None => self.push_free(handle),
            Some(death_seq) => self.dead.push_back(DeadBlock { handle, death_seq }),
        }
    }

    fn push_free(&mut self, handle: H) {
        self.free.entry(handle.width()).or_default().push(handle);
    }

    /// Discards every dead entry whose death postdates `target_seq`: it
    /// belongs to a version a rollback to `target_seq` discards, so the
    /// handle it names is live again (if its slot survives the rollback's
    /// truncation) or gone with the suffix (if it does not) — either way,
    /// no longer a candidate for reuse. Deaths are recorded in nondecreasing
    /// `death_seq` order, so the ones to discard are exactly a suffix of
    /// the deque, found by popping from the back.
    pub(super) fn discard_deaths_after(&mut self, target_seq: u64) {
        while matches!(self.dead.back(), Some(dead) if dead.death_seq > target_seq) {
            self.dead.pop_back();
        }
    }

    /// Total slots held dead or free that are still part of `arena`: a
    /// rollback can truncate away a slot this state has not yet visited to
    /// notice, and such a stale entry is no longer allocated at all, so it
    /// does not belong in the count. What remains is exactly the slack
    /// [`MemoryReport::reusable`](crate::MemoryReport::reusable) reports for
    /// this arena.
    // Read once the memory report surfaces it in production; today, only
    // the reachability witness reads it.
    #[allow(dead_code)]
    pub(super) fn reusable_slots(&self, arena: &Arena<H::Item>) -> usize {
        let dead: usize = self
            .dead
            .iter()
            .filter(|d| arena.is_valid(d.handle.probe()))
            .map(|d| d.handle.width())
            .sum();
        let free: usize = self
            .free
            .values()
            .flatten()
            .filter(|h| arena.is_valid(h.probe()))
            .map(|h| h.width())
            .sum();
        dead + free
    }
}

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
        let death_seq = registry.and_then(|registry| {
            (idx < arena_lens(registry.front(), arena)).then(|| registry.next_seq())
        });
        reuse.die(handle, death_seq);
    }
}

impl<K, V> ChampArena<K, V> {
    /// Marks every node and block of the subtree rooted at `root` dead:
    /// used when a shrinking children block drops a child (below), and by
    /// the map facade when a removal collapses or empties the tree without
    /// ever patching the old root.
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
    /// replacement `new` and records every entries or children block `old`
    /// references that `new` does not as dying — including, when the
    /// children block shrinks, the whole subtree of any child present in
    /// `old` and absent from `new`. Called before either branch of
    /// [`patch_node`](crate::store::ChampStore::patch_node) commits to a
    /// plan, while `idx`'s current content is still `old`.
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
        if new_children.len() >= old_children.len() {
            return;
        }
        for offset in 0..old_children.len() {
            let candidate = *self.get_child(node::block_index(old_children, offset));
            let kept = (0..new_children.len())
                .any(|later| *self.get_child(node::block_index(new_children, later)) == candidate);
            if !kept {
                self.mark_subtree_dead(candidate);
            }
        }
    }

    /// Discards, in every arena, the dead entries whose death postdates
    /// `target_seq`: a rollback to that checkpoint's sequence number
    /// resurrects the blocks that died after it and were never reused.
    pub fn discard_dead_after_rollback(&mut self, target_seq: u64) {
        self.reuse_nodes.discard_deaths_after(target_seq);
        self.reuse_entries.discard_deaths_after(target_seq);
        self.reuse_children.discard_deaths_after(target_seq);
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
