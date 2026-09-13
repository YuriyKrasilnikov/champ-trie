//! Reusable per-depth scratch for one batch merge.

use safe_bump::Idx;

use crate::node::{self, Entry, Node};
use crate::ops::tree_builder::BuildScratch;
use crate::store::ChampStore;

use super::PendingInlineEntry;

/// Fragment scratch for one trie depth, reused by every node visited at that
/// depth: a depth-first merge rebuilds at most one node per depth at a time,
/// so the whole operation needs one buffer pair per trie level rather than a
/// fresh pair for every node it visits. Capacity is fixed at 32, the most an
/// inner node's bitmap can ever hold, so neither buffer ever regrows.
pub(super) struct LevelScratch<K, V> {
    pub(super) inline_entries: Vec<PendingInlineEntry<K, V>>,
    pub(super) children: Vec<Idx<Node<K, V>>>,
}

/// Per-depth [`LevelScratch`] pool for one batch merge.
struct MergeScratch<K, V> {
    levels: Vec<LevelScratch<K, V>>,
}

impl<K, V> MergeScratch<K, V> {
    fn new() -> Self {
        let levels = node::MAX_SHIFT / node::BITS_PER_LEVEL + 1;
        let levels = usize::try_from(levels).expect("trie depth count fits usize");
        Self {
            levels: (0..levels)
                .map(|_| LevelScratch {
                    inline_entries: Vec::with_capacity(32),
                    children: Vec::with_capacity(32),
                })
                .collect(),
        }
    }

    fn level_mut(&mut self, shift: u32) -> &mut LevelScratch<K, V> {
        let index = usize::try_from(shift / node::BITS_PER_LEVEL).expect("trie depth fits usize");
        &mut self.levels[index]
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
/// yet placed, the per-depth fragment scratch every visited node reuses, and
/// the scratch a freshly built subtree's own construction reuses.
pub struct MergeCtx<K, V> {
    pub(super) prepared: Prepared,
    scratch: MergeScratch<K, V>,
    build_scratch: BuildScratch<K, V>,
}

impl<K, V> MergeCtx<K, V> {
    /// Starts a merge over `count` entries already adopted into the store's
    /// entry buffer at `base`, sorted by [`node::trie_order_key`] and
    /// deduplicated by key.
    #[must_use]
    pub fn new(base: usize, count: usize) -> Self {
        Self {
            prepared: Prepared::new(base, count),
            scratch: MergeScratch::new(),
            build_scratch: BuildScratch::new(),
        }
    }

    /// Returns this depth's reusable [`LevelScratch`].
    pub(super) fn level_mut(&mut self, shift: u32) -> &mut LevelScratch<K, V> {
        self.scratch.level_mut(shift)
    }

    /// Returns the scratch a freshly built subtree's own construction
    /// reuses, shared across every subtree this merge builds.
    pub(super) const fn build_scratch_mut(&mut self) -> &mut BuildScratch<K, V> {
        &mut self.build_scratch
    }
}
