//! Reusable per-depth scratch for one batch merge.

use std::mem;

use safe_bump::Idx;

use crate::node::{self, Entry, Node};
use crate::ops::tree_builder::PreparedEntry;
use crate::store::ChampStore;

use super::PendingInlineEntry;

/// A collision-node merge's two scratch buffers, borrowed independently so
/// one can be drained while the other is pushed into.
type CollisionScratch<'a, K, V> = (&'a mut Vec<u32>, &'a mut Vec<Entry<K, V>>);

/// Fragment scratch for one trie depth, reused by every node visited at that
/// depth: a depth-first merge rebuilds at most one node per depth at a time,
/// so the whole operation needs one buffer pair per trie level rather than a
/// fresh pair for every node it visits. Each buffer holds what the widest
/// node rebuilt at that depth so far asked for through
/// [`reserve_level`](MergeScratch::reserve_level).
pub(super) struct LevelScratch<K, V> {
    pub(super) inline_entries: Vec<PendingInlineEntry<K, V>>,
    pub(super) children: Vec<Idx<Node<K, V>>>,
    /// Child-pointer positions this depth's rebuild found actually changed,
    /// drained straight into [`replace_children`](super::replace_children)
    /// rather than a fresh `Vec` per node, and bounded by the same fragment
    /// count as `children`.
    pub(super) child_changes: Vec<(usize, Idx<Node<K, V>>)>,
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
    collision_matched: Vec<u32>,
    /// A collision-node merge's full replacement block, built survivor by
    /// survivor and then handed to
    /// [`ChampStore::alloc_entries`](crate::store::ChampStore::alloc_entries)
    /// by the drain, the same lifetime and pooling rule as
    /// `collision_matched`.
    collision_rebuilt: Vec<Entry<K, V>>,
    /// A collision-node merge's own share of the batch, taken from the
    /// store's entry buffer once and partitioned in place as each old
    /// position is matched: the same one-collision-merge-at-a-time
    /// reasoning as `collision_matched` covers it. Empty between merges.
    collision_incoming: Vec<Entry<K, V>>,
    /// An inner node's rebuilt inline-entry block when its data map grows
    /// (a batch key lands on a previously unoccupied fragment or splits an
    /// inline entry into a child): built survivor by survivor, then handed
    /// to [`ChampStore::alloc_entries`](crate::store::ChampStore::alloc_entries)
    /// by the drain. A depth-first merge finishes rebuilding at most one
    /// node's inline entries at a time, so one pool serves every node the
    /// whole operation touches. Empty between rebuilds.
    growth_rebuild: Vec<Entry<K, V>>,
    /// Entries a batch bucket contributes to a freshly built subtree, when a
    /// batch key lands on a previously unoccupied fragment or splits a
    /// single inline entry into a subtree: converted to [`PreparedEntry`]
    /// here and handed to
    /// [`tree_builder::build_prepared_node`](crate::ops::tree_builder::build_prepared_node)
    /// by the drain, which empties it. Such a build never nests inside
    /// another one — it recurses through
    /// [`BuildScratch`](crate::ops::tree_builder::BuildScratch) instead of
    /// this pool — so one buffer serves every subtree the whole operation
    /// builds this way. Empty between builds.
    subtree_entries: Vec<PreparedEntry<K, V>>,
}

impl<K, V> MergeScratch<K, V> {
    /// Returns a scratch pool with one empty buffer set per live trie depth:
    /// a depth no merge ever visits holds no storage at all, and a depth one
    /// does visit takes what [`reserve_level`](Self::reserve_level) asks for
    /// there. The collision-merge buffers start empty too: most operations
    /// touch no collision node at all.
    #[must_use]
    pub fn new() -> Self {
        let levels = node::MAX_SHIFT / node::BITS_PER_LEVEL + 1;
        let levels = usize::try_from(levels).expect("trie depth count fits usize");
        Self {
            levels: (0..levels)
                .map(|_| LevelScratch {
                    inline_entries: Vec::new(),
                    children: Vec::new(),
                    child_changes: Vec::new(),
                })
                .collect(),
            collision_matched: Vec::new(),
            collision_rebuilt: Vec::new(),
            collision_incoming: Vec::new(),
            growth_rebuild: Vec::new(),
            subtree_entries: Vec::new(),
        }
    }

    /// Reserves this depth's buffers for a node rebuilt over `positions`
    /// fragment positions — the fragments its own bitmaps name together with
    /// the ones its share of the batch lands on, which is every position the
    /// rebuilt node can hold an inline entry or a child at.
    ///
    /// Rounded up to a power of two, that bound takes one of the six sizes
    /// up to the node width, so a buffer reaches the width of the widest
    /// node its depth ever holds in at most six steps rather than one per
    /// node that is wider than every node before it — and a merge that
    /// touches two positions per node still never reserves for thirty-two.
    fn reserve_level(&mut self, shift: u32, positions: usize) {
        let level = self.level_mut(shift);
        debug_assert!(
            level.inline_entries.is_empty()
                && level.children.is_empty()
                && level.child_changes.is_empty(),
            "a depth's buffers are empty when the node rebuilt there starts"
        );
        debug_assert!(positions <= node::NODE_WIDTH);
        let positions = positions.next_power_of_two();
        if level.inline_entries.capacity() < positions {
            level.inline_entries.reserve_exact(positions);
        }
        if level.children.capacity() < positions {
            level.children.reserve_exact(positions);
        }
        if level.child_changes.capacity() < positions {
            level.child_changes.reserve_exact(positions);
        }
    }

    fn level_mut(&mut self, shift: u32) -> &mut LevelScratch<K, V> {
        let index = usize::try_from(shift / node::BITS_PER_LEVEL).expect("trie depth fits usize");
        &mut self.levels[index]
    }

    /// Returns the collision-merge matched-position buffer, on its own so a
    /// caller that only needs it does not also borrow `collision_rebuilt`.
    const fn collision_matched_mut(&mut self) -> &mut Vec<u32> {
        &mut self.collision_matched
    }

    /// Returns both collision-merge buffers as independent borrows, so a
    /// caller can drain one while pushing into the other.
    const fn collision_scratch_mut(&mut self) -> CollisionScratch<'_, K, V> {
        (&mut self.collision_matched, &mut self.collision_rebuilt)
    }

    /// Returns the collision-merge incoming-batch buffer.
    const fn collision_incoming_mut(&mut self) -> &mut Vec<Entry<K, V>> {
        &mut self.collision_incoming
    }

    /// Returns the inline-entry growth-rebuild buffer.
    const fn growth_rebuild_mut(&mut self) -> &mut Vec<Entry<K, V>> {
        &mut self.growth_rebuild
    }

    /// Returns the freshly-built-subtree input buffer.
    const fn subtree_entries_mut(&mut self) -> &mut Vec<PreparedEntry<K, V>> {
        &mut self.subtree_entries
    }

    /// Bytes reserved by every level's inline-entry and child buffers, the
    /// array of per-depth descriptors that holds them, and the
    /// collision-merge, growth-rebuild and subtree-entries buffers.
    #[must_use]
    pub fn capacity_bytes(&self) -> usize {
        self.levels
            .iter()
            .map(|level| {
                level.inline_entries.capacity() * mem::size_of::<PendingInlineEntry<K, V>>()
                    + level.children.capacity() * mem::size_of::<Idx<Node<K, V>>>()
                    + level.child_changes.capacity() * mem::size_of::<(usize, Idx<Node<K, V>>)>()
            })
            .sum::<usize>()
            + self.levels.capacity() * mem::size_of::<LevelScratch<K, V>>()
            + self.collision_matched.capacity() * mem::size_of::<u32>()
            + self.collision_rebuilt.capacity() * mem::size_of::<Entry<K, V>>()
            + self.collision_incoming.capacity() * mem::size_of::<Entry<K, V>>()
            + self.growth_rebuild.capacity() * mem::size_of::<Entry<K, V>>()
            + self.subtree_entries.capacity() * mem::size_of::<PreparedEntry<K, V>>()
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

    /// Takes ownership of the next `count` entries, in order, appending them
    /// to `out`, which must start empty.
    pub(super) fn take_into<K, V, S: ChampStore<K, V>>(
        &mut self,
        store: &mut S,
        count: usize,
        out: &mut Vec<Entry<K, V>>,
    ) {
        debug_assert!(out.is_empty(), "the output buffer starts each take empty");
        out.reserve(count);
        for _ in 0..count {
            out.push(self.next(store));
        }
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

    /// Reserves this depth's buffers for a node rebuilt over `positions`
    /// fragment positions.
    pub(super) fn reserve_level(&mut self, shift: u32, positions: usize) {
        self.scratch.reserve_level(shift, positions);
    }

    /// Returns the collision-merge matched-position buffer.
    pub(super) const fn collision_matched_mut(&mut self) -> &mut Vec<u32> {
        self.scratch.collision_matched_mut()
    }

    /// Returns both collision-merge buffers as independent borrows.
    pub(super) const fn collision_scratch_mut(&mut self) -> CollisionScratch<'_, K, V> {
        self.scratch.collision_scratch_mut()
    }

    /// Returns the collision-merge incoming-batch buffer.
    pub(super) const fn collision_incoming_mut(&mut self) -> &mut Vec<Entry<K, V>> {
        self.scratch.collision_incoming_mut()
    }

    /// Returns the inline-entry growth-rebuild buffer.
    pub(super) const fn growth_rebuild_mut(&mut self) -> &mut Vec<Entry<K, V>> {
        self.scratch.growth_rebuild_mut()
    }

    /// Returns the freshly-built-subtree input buffer.
    pub(super) const fn subtree_entries_mut(&mut self) -> &mut Vec<PreparedEntry<K, V>> {
        self.scratch.subtree_entries_mut()
    }

    /// Returns this merge's per-depth scratch to `store` for a later merge
    /// to reuse, consuming the context.
    pub fn finish<S: ChampStore<K, V>>(self, store: &mut S) {
        store.return_merge_scratch(self.scratch);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `capacity_bytes` must count the `levels` array's own backing storage,
    /// not only the buffers each level owns: an independent sum built here
    /// straight from `capacity()` and `size_of`, never by calling
    /// `capacity_bytes` on part of the pool, must equal it, and must exceed
    /// the per-level buffers' own sum by at least one `LevelScratch<K, V>`
    /// per live trie depth.
    #[test]
    fn capacity_bytes_counts_the_level_array_itself() {
        let scratch: MergeScratch<u32, u32> = MergeScratch::new();

        let inner_sum: usize = scratch
            .levels
            .iter()
            .map(|level| {
                level.inline_entries.capacity() * mem::size_of::<PendingInlineEntry<u32, u32>>()
                    + level.children.capacity() * mem::size_of::<Idx<Node<u32, u32>>>()
                    + level.child_changes.capacity()
                        * mem::size_of::<(usize, Idx<Node<u32, u32>>)>()
            })
            .sum::<usize>()
            + scratch.collision_matched.capacity() * mem::size_of::<u32>()
            + scratch.collision_rebuilt.capacity() * mem::size_of::<Entry<u32, u32>>()
            + scratch.collision_incoming.capacity() * mem::size_of::<Entry<u32, u32>>()
            + scratch.growth_rebuild.capacity() * mem::size_of::<Entry<u32, u32>>()
            + scratch.subtree_entries.capacity() * mem::size_of::<PreparedEntry<u32, u32>>();
        let levels_array_bytes =
            scratch.levels.capacity() * mem::size_of::<LevelScratch<u32, u32>>();

        assert_eq!(scratch.capacity_bytes(), inner_sum + levels_array_bytes);
        assert!(
            scratch.capacity_bytes()
                >= inner_sum + scratch.levels.len() * mem::size_of::<LevelScratch<u32, u32>>()
        );
    }
}
