//! Reusable per-depth scratch for one batch merge.

use std::mem;

use safe_bump::Idx;

use crate::node::{self, Entry, Node};
use crate::store::ChampStore;

use super::PendingInlineEntry;

/// A collision-node merge's two scratch buffers, borrowed independently so
/// one can be drained while the other is pushed into.
type CollisionScratch<'a, K, V> = (&'a mut Vec<(usize, Entry<K, V>)>, &'a mut Vec<Entry<K, V>>);

/// Fragment scratch for one trie depth, reused by every node visited at that
/// depth: a depth-first merge rebuilds at most one node per depth at a time,
/// so the whole operation needs one buffer pair per trie level rather than a
/// fresh pair for every node it visits. Capacity is fixed at 32, the most an
/// inner node's bitmap can ever hold, so neither buffer ever regrows.
pub(super) struct LevelScratch<K, V> {
    pub(super) inline_entries: Vec<PendingInlineEntry<K, V>>,
    pub(super) children: Vec<Idx<Node<K, V>>>,
}

/// Per-depth [`LevelScratch`] pool for one batch merge, sourced from the
/// store's own policy-governed scratch (see
/// [`ChampStore::take_merge_scratch`](crate::store::ChampStore::take_merge_scratch))
/// so its buffers stay warm across calls instead of being rebuilt every
/// time.
pub struct MergeScratch<K, V> {
    levels: Vec<LevelScratch<K, V>>,
    /// Old positions a collision-node merge has matched to an incoming
    /// entry, in ascending position order: at most one collision merge ever
    /// runs at a time, since it visits no child of its own, so one pool
    /// serves every collision node the whole operation touches. Empty
    /// between merges; absent until the first collision merge ever needs
    /// one.
    collision_changes: Vec<(usize, Entry<K, V>)>,
    /// A collision-node merge's full replacement block, built survivor by
    /// survivor and then handed to
    /// [`ChampStore::alloc_entries`](crate::store::ChampStore::alloc_entries)
    /// by the drain, the same lifetime and pooling rule as
    /// `collision_changes`.
    collision_rebuilt: Vec<Entry<K, V>>,
}

impl<K, V> MergeScratch<K, V> {
    /// Returns a scratch pool sized for every live trie depth, each level's
    /// buffers pre-sized to 32, the most an inner node's bitmap can ever
    /// hold, so neither buffer ever regrows. The collision-merge buffers
    /// start empty: most operations touch no collision node at all.
    #[must_use]
    pub fn new() -> Self {
        let levels = node::MAX_SHIFT / node::BITS_PER_LEVEL + 1;
        let levels = usize::try_from(levels).expect("trie depth count fits usize");
        Self {
            levels: (0..levels)
                .map(|_| LevelScratch {
                    inline_entries: Vec::with_capacity(32),
                    children: Vec::with_capacity(32),
                })
                .collect(),
            collision_changes: Vec::new(),
            collision_rebuilt: Vec::new(),
        }
    }

    fn level_mut(&mut self, shift: u32) -> &mut LevelScratch<K, V> {
        let index = usize::try_from(shift / node::BITS_PER_LEVEL).expect("trie depth fits usize");
        &mut self.levels[index]
    }

    /// Returns the collision-merge matched-position buffer, on its own so a
    /// caller that only needs it does not also borrow `collision_rebuilt`.
    const fn collision_changes_mut(&mut self) -> &mut Vec<(usize, Entry<K, V>)> {
        &mut self.collision_changes
    }

    /// Returns both collision-merge buffers as independent borrows, so a
    /// caller can drain one while pushing into the other.
    const fn collision_scratch_mut(&mut self) -> CollisionScratch<'_, K, V> {
        (&mut self.collision_changes, &mut self.collision_rebuilt)
    }

    /// Bytes reserved by every level's inline-entry and child buffers, and
    /// by the collision-merge buffers.
    #[must_use]
    pub fn capacity_bytes(&self) -> usize {
        self.levels
            .iter()
            .map(|level| {
                level.inline_entries.capacity() * mem::size_of::<PendingInlineEntry<K, V>>()
                    + level.children.capacity() * mem::size_of::<Idx<Node<K, V>>>()
            })
            .sum::<usize>()
            + self.collision_changes.capacity() * mem::size_of::<(usize, Entry<K, V>)>()
            + self.collision_rebuilt.capacity() * mem::size_of::<Entry<K, V>>()
    }
}

impl<K, V> Default for MergeScratch<K, V> {
    fn default() -> Self {
        Self::new()
    }
}

/// Cursor over one batch's already sorted-and-deduplicated entries, held in
/// the store's own entry buffer rather than a private copy: an absolute
/// range into that buffer, consumed strictly from its front, one index at a
/// time.
pub(super) struct Prepared {
    base: usize,
    remaining: usize,
}

impl Prepared {
    const fn new(base: usize, count: usize) -> Self {
        Self {
            base,
            remaining: count,
        }
    }

    /// Reads the entry `offset` positions ahead of the current front,
    /// without consuming it.
    pub(super) fn peek<'s, K, V, S: ChampStore<K, V>>(
        &self,
        store: &'s S,
        offset: usize,
    ) -> &'s Entry<K, V> {
        debug_assert!(offset < self.remaining, "peek beyond the prepared range");
        store.prepared_entry(self.base + offset)
    }

    /// Takes ownership of the entry at the current front.
    pub(super) fn next<K, V, S: ChampStore<K, V>>(&mut self, store: &mut S) -> Entry<K, V> {
        debug_assert!(self.remaining > 0, "take beyond the prepared range");
        self.remaining -= 1;
        store.take_prepared_entry(self.base)
    }

    /// Takes ownership of the next `count` entries, in order.
    pub(super) fn take<K, V, S: ChampStore<K, V>>(
        &mut self,
        store: &mut S,
        count: usize,
    ) -> Vec<Entry<K, V>> {
        (0..count).map(|_| self.next(store)).collect()
    }
}

/// One batch merge's shared, mutable state: the cursor over the entries not
/// yet placed, and the per-depth fragment scratch every visited node reuses,
/// on loan from the store for the merge's duration (see
/// [`finish`](Self::finish)). A freshly built subtree's own construction
/// borrows its scratch directly from the store at the point it is needed
/// (see [`ChampStore::take_build_scratch`](crate::store::ChampStore::take_build_scratch)),
/// so a merge that builds no fresh subtree never allocates one.
pub struct MergeCtx<K, V> {
    pub(super) prepared: Prepared,
    scratch: MergeScratch<K, V>,
}

impl<K, V> MergeCtx<K, V> {
    /// Starts a merge over `count` entries already adopted into the store's
    /// entry buffer at `base`, sorted by [`node::trie_order_key`] and
    /// deduplicated by key: takes the store's own per-depth merge scratch on
    /// loan, allocating it only on the first call that ever needs one.
    #[must_use]
    pub fn new<S: ChampStore<K, V>>(store: &mut S, base: usize, count: usize) -> Self {
        Self {
            prepared: Prepared::new(base, count),
            scratch: store.take_merge_scratch(),
        }
    }

    /// Returns this depth's reusable [`LevelScratch`].
    pub(super) fn level_mut(&mut self, shift: u32) -> &mut LevelScratch<K, V> {
        self.scratch.level_mut(shift)
    }

    /// Returns the collision-merge matched-position buffer.
    pub(super) const fn collision_changes_mut(&mut self) -> &mut Vec<(usize, Entry<K, V>)> {
        self.scratch.collision_changes_mut()
    }

    /// Returns both collision-merge buffers as independent borrows.
    pub(super) const fn collision_scratch_mut(&mut self) -> CollisionScratch<'_, K, V> {
        self.scratch.collision_scratch_mut()
    }

    /// Returns this merge's per-depth scratch to `store` for a later merge
    /// to reuse, consuming the context.
    pub fn finish<S: ChampStore<K, V>>(self, store: &mut S) {
        store.return_merge_scratch(self.scratch);
    }
}
