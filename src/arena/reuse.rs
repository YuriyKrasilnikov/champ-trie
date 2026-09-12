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
    handle: H,
    /// Sequence number of the oldest held checkpoint, at the moment this
    /// block died, whose saved length exceeded the block's position.
    first: u64,
    /// Sequence number of the newest held checkpoint at the same moment.
    last: u64,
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

/// Candidates [`try_reuse`](ReuseState::try_reuse) inspects at the head of
/// the dead deque before giving up and asking the caller to allocate fresh.
///
/// A checkpoint held only briefly, then released once a new one takes its
/// place, leaves recent deaths dominating the head of the deque, still
/// protected by whichever checkpoint is current; a budget of one or two
/// candidates keeps finding those and rotating them to the back without ever
/// reaching an older, already free one behind them. Widening the budget
/// costs a few more `held_in` probes per allocation that would otherwise
/// have gone unsatisfied anyway; past this width the improvement flattens,
/// so a further increase would only spend more work for less.
const DEAD_INSPECTION_BUDGET: usize = 8;

impl<H: Handle> ReuseState<H> {
    pub(super) const fn new() -> Self {
        Self {
            dead: VecDeque::new(),
            free: BTreeMap::new(),
        }
    }

    /// Records `handle` as dead, protected by the checkpoints in `window =
    /// (first, last, death_seq)` (see [`DeadBlock`]), or, when `window` is
    /// `None`, free at once: the handle's position was already at or beyond
    /// its arena's front, so no held checkpoint's saved length reaches it.
    pub(super) fn die(&mut self, handle: H, window: Option<(u64, u64, u64)>) {
        match window {
            None => self.push_free(handle),
            Some((first, last, death_seq)) => self.dead.push_back(DeadBlock {
                handle,
                first,
                last,
                death_seq,
            }),
        }
    }

    fn push_free(&mut self, handle: H) {
        self.free.entry(handle.width()).or_default().push(handle);
    }

    /// Looks for a handle of exactly `width` to reuse: the free list first,
    /// each candidate validated against `arena` since a rollback may have
    /// truncated it away since it was freed (a stale one is discarded and
    /// the next tried); then up to [`DEAD_INSPECTION_BUDGET`] candidates at
    /// the head of the dead deque, each validated the same way and checked
    /// against `held_in` — one no longer protected becomes free and, if its
    /// width matches, is returned directly instead of round-tripping through
    /// the free list; one still protected is rotated to the back for a later
    /// attempt. Returns `None` when neither source has a usable candidate,
    /// leaving the caller to allocate fresh.
    pub(super) fn try_reuse(
        &mut self,
        width: usize,
        arena: &Arena<H::Item>,
        held_in: impl Fn(u64, u64) -> bool,
    ) -> Option<H> {
        if let Some(bucket) = self.free.get_mut(&width) {
            while let Some(handle) = bucket.pop() {
                if arena.is_valid(handle.probe()) {
                    return Some(handle);
                }
            }
        }

        let mut found = None;
        for _ in 0..self.dead.len().min(DEAD_INSPECTION_BUDGET) {
            let Some(candidate) = self.dead.pop_front() else {
                break;
            };
            if !arena.is_valid(candidate.handle.probe()) {
                // A rollback truncated this slot away; it is gone for good.
                continue;
            }
            if held_in(candidate.first, candidate.last) {
                self.dead.push_back(candidate);
                continue;
            }
            if found.is_none() && candidate.handle.width() == width {
                found = Some(candidate.handle);
            } else {
                self.push_free(candidate.handle);
            }
        }
        found
    }

    /// Discards every dead entry whose death postdates `target_seq`: it
    /// belongs to a version a rollback to `target_seq` discards, so the
    /// handle it names is live again (if its slot survives the rollback's
    /// truncation) or gone with the suffix (if it does not) — either way,
    /// no longer a candidate for reuse.
    ///
    /// Deaths are pushed in nondecreasing `death_seq` order, but
    /// [`try_reuse`](Self::try_reuse) can rotate a still-protected entry
    /// from the front to the back out of that order, so a discarded entry
    /// is not necessarily a suffix of the deque: this scans all of it
    /// rather than assuming one is.
    pub(super) fn discard_deaths_after(&mut self, target_seq: u64) {
        self.dead.retain(|dead| dead.death_seq <= target_seq);
    }

    /// Total slots held dead or free that are still part of `arena`: a
    /// rollback can truncate away a slot this state has not yet visited to
    /// notice, and such a stale entry is no longer allocated at all, so it
    /// does not belong in the count. What remains is exactly the slack
    /// [`MemoryReport::reusable`](crate::MemoryReport::reusable) reports for
    /// this arena.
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
        let window = registry.and_then(|registry| {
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
        });
        reuse.die(handle, window);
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
