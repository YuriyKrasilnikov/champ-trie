//! Shared preparation primitives and recursive CHAMP subtree construction.

use safe_bump::Idx;

use crate::node::{self, Entry, Node};
use crate::ops::trie_order;
use crate::store::ChampStore;

/// Entry with a precomputed route hash and `AdHash` contribution.
pub struct PreparedEntry<K, V> {
    /// Precomputed 64-bit route hash.
    pub route_hash: u64,
    /// Precomputed [`node::trie_order_key`] of `route_hash`, which every
    /// comparison of this entry against another reads.
    pub order_key: u64,
    /// Entry key.
    pub key: K,
    /// Entry value.
    pub value: V,
    /// Precomputed `AdHash` contribution for this key-value pair.
    pub contribution: u64,
    /// Position this entry holds among the entries prepared with it, which
    /// decides its place against every entry that shares its route hash.
    pub arrival: usize,
}

impl<K, V> PreparedEntry<K, V> {
    /// Converts the prepared entry into the stored CHAMP entry form.
    #[must_use]
    pub fn into_entry(self) -> Entry<K, V> {
        Entry {
            route_hash: self.route_hash,
            key: self.key,
            value: self.value,
            contribution: self.contribution,
        }
    }

    /// Builds a prepared entry from an already-stored entry, taking the
    /// place `arrival` gives it among the entries prepared with it.
    #[must_use]
    pub fn from_entry(entry: Entry<K, V>, arrival: usize) -> Self {
        Self {
            order_key: node::trie_order_key(entry.route_hash),
            route_hash: entry.route_hash,
            key: entry.key,
            value: entry.value,
            contribution: entry.contribution,
            arrival,
        }
    }
}

/// Result of building a CHAMP subtree from prepared entries.
pub struct NodeBuildOutcome<K, V> {
    /// Root node index for the built subtree.
    pub node: Idx<Node<K, V>>,
    /// Aggregate `AdHash` for the built subtree.
    pub adhash: u64,
}

/// One trie depth's reusable inline-entry and child buffers, shared by every
/// node [`build_prepared_node`] builds at that depth.
struct LevelBuildScratch<K, V> {
    inline_entries: Vec<Entry<K, V>>,
    children: Vec<Idx<Node<K, V>>>,
}

/// Per-depth [`LevelBuildScratch`] pool for one or more calls to
/// [`build_prepared_node`].
///
/// A depth-first build finishes at most one node per depth at a time, so the
/// whole construction needs one buffer pair per trie level rather than a
/// fresh pair for every node it visits — the same reasoning as batch
/// merging's own per-depth scratch. Reuse it across every subtree a single
/// caller builds, rather than constructing a fresh one per call, when that
/// caller itself runs many times over one operation.
pub struct BuildScratch<K, V> {
    levels: Vec<LevelBuildScratch<K, V>>,
}

impl<K, V> BuildScratch<K, V> {
    /// Returns a scratch pool with one empty buffer pair per live trie
    /// depth: a depth no build ever reaches holds no storage at all, and a
    /// depth one does reach takes what [`reserve_level`](Self::reserve_level)
    /// asks for there.
    #[must_use]
    pub fn new() -> Self {
        let levels = node::MAX_SHIFT / node::BITS_PER_LEVEL + 1;
        let levels = usize::try_from(levels).expect("trie depth count fits usize");
        Self {
            levels: (0..levels)
                .map(|_| LevelBuildScratch {
                    inline_entries: Vec::new(),
                    children: Vec::new(),
                })
                .collect(),
        }
    }

    /// Returns this depth's buffers with room for a node built from
    /// `entries` entries.
    ///
    /// Such a node names at most one fragment position per entry and at most
    /// one per bitmap position, so `min(entries, NODE_WIDTH)` bounds its
    /// inline entries and its children alike. Rounded up to a power of two,
    /// that bound takes one of the six sizes up to the node width, so a
    /// buffer reaches the width of the widest node its depth ever holds in
    /// at most six steps rather than one per node that is wider than every
    /// node before it — and a build that stops at two entries per node
    /// still never reserves for thirty-two.
    fn reserve_level(&mut self, shift: u32, entries: usize) -> &mut LevelBuildScratch<K, V> {
        let level = self.level_mut(shift);
        debug_assert!(
            level.inline_entries.is_empty() && level.children.is_empty(),
            "a depth's buffers are empty when the node built there starts"
        );
        let bound = entries.min(node::NODE_WIDTH).next_power_of_two();
        if level.inline_entries.capacity() < bound {
            level.inline_entries.reserve_exact(bound);
        }
        if level.children.capacity() < bound {
            level.children.reserve_exact(bound);
        }
        level
    }

    fn level_mut(&mut self, shift: u32) -> &mut LevelBuildScratch<K, V> {
        let index = usize::try_from(shift / node::BITS_PER_LEVEL).expect("trie depth fits usize");
        &mut self.levels[index]
    }

    /// Bytes reserved by every level's inline-entry and child buffers, and by
    /// the array of per-depth descriptors that holds them.
    #[must_use]
    pub fn capacity_bytes(&self) -> usize {
        self.levels
            .iter()
            .map(|level| {
                level.inline_entries.capacity() * std::mem::size_of::<Entry<K, V>>()
                    + level.children.capacity() * std::mem::size_of::<Idx<Node<K, V>>>()
            })
            .sum::<usize>()
            + self.levels.capacity() * std::mem::size_of::<LevelBuildScratch<K, V>>()
    }
}

impl<K, V> Default for BuildScratch<K, V> {
    fn default() -> Self {
        Self::new()
    }
}

/// Builds a CHAMP subtree directly from non-empty prepared entries, draining
/// `entries` rather than taking ownership of it, so a caller whose own
/// `entries` is itself on loan from a scratch pool gets it back, empty, once
/// this returns.
///
/// `entries` arrive in [`node::trie_order_key`] order — entries that share a
/// route hash in the order they arrived in, which is the order their
/// full-hash collision bucket ends up holding them in. The build partitions
/// that ordered sequence into ranges by CHAMP hash fragment as it recurses,
/// the same technique batch merging uses on its own already-ordered input, so
/// it touches `scratch`'s per-depth buffers instead of allocating a fresh set
/// of 32 fragment buckets at every node.
pub fn build_prepared_node<K, V, S>(
    store: &mut S,
    entries: &mut Vec<PreparedEntry<K, V>>,
    shift: u32,
    scratch: &mut BuildScratch<K, V>,
) -> NodeBuildOutcome<K, V>
where
    S: ChampStore<K, V>,
{
    debug_assert!(!entries.is_empty());
    debug_assert!(
        trie_order::is_in_trie_order(entries),
        "prepared entries reach the builder in trie order"
    );
    let count = entries.len();
    let mut iter = entries.drain(..);
    build_range(store, &mut iter, count, shift, scratch)
}

/// Builds one subtree from `count` entries at the front of `iter`, already
/// sorted by [`node::trie_order_key`], consuming exactly that many before
/// returning.
fn build_range<K, V, S>(
    store: &mut S,
    iter: &mut std::vec::Drain<'_, PreparedEntry<K, V>>,
    count: usize,
    shift: u32,
    scratch: &mut BuildScratch<K, V>,
) -> NodeBuildOutcome<K, V>
where
    S: ChampStore<K, V>,
{
    debug_assert!(count > 0);
    if shift > node::MAX_SHIFT {
        let entries: Vec<PreparedEntry<K, V>> = iter.by_ref().take(count).collect();
        return build_prepared_collision_node(store, entries);
    }
    scratch.reserve_level(shift, count);

    let mut data_map = 0_u32;
    let mut node_map = 0_u32;
    let mut adhash = 0_u64;
    let mut remaining = count;

    // The front `remaining` entries of `iter` are sorted by fragment at this
    // shift (a prefix of `trie_order_key`), so one linear scan, bounded to
    // this call's own share, finds each fragment's bucket length without a
    // per-fragment collection.
    while remaining > 0 {
        let frag = node::fragment(iter.as_slice()[0].route_hash, shift);
        let bucket_count = iter.as_slice()[..remaining]
            .iter()
            .take_while(|entry| node::fragment(entry.route_hash, shift) == frag)
            .count();
        remaining -= bucket_count;
        let bit = node::mask(frag);

        if bucket_count == 1 {
            let entry = iter
                .next()
                .expect("bucket count matches remaining entries")
                .into_entry();
            data_map = node::with_disjoint_bit(data_map, bit);
            adhash = adhash.wrapping_add(entry.contribution);
            scratch.level_mut(shift).inline_entries.push(entry);
        } else {
            let child = build_range(store, iter, bucket_count, node::next_shift(shift), scratch);
            node_map = node::with_disjoint_bit(node_map, bit);
            adhash = adhash.wrapping_add(child.adhash);
            scratch.level_mut(shift).children.push(child.node);
        }
    }

    let level = scratch.level_mut(shift);
    let data = store.alloc_entries(level.inline_entries.drain(..));
    let children = store.alloc_children(level.children.drain(..));
    store.tracer_mut().create_inner_node();
    debug_assert!(
        data_map & node_map == 0,
        "inner node bitmaps must be disjoint (data_map & node_map == 0)"
    );
    let node = store.alloc_node(Node::Inner {
        data_map,
        node_map,
        data,
        children,
        adhash,
    });
    NodeBuildOutcome { node, adhash }
}

fn build_prepared_collision_node<K, V, S>(
    store: &mut S,
    entries: Vec<PreparedEntry<K, V>>,
) -> NodeBuildOutcome<K, V>
where
    S: ChampStore<K, V>,
{
    debug_assert!(entries.len() >= 2);
    let route_hash = entries[0].route_hash;
    debug_assert!(entries.iter().all(|entry| entry.route_hash == route_hash));
    let _serialized_len =
        u32::try_from(entries.len()).expect("collision node length exceeds u32 capacity");
    let mut adhash = 0_u64;
    let entries = entries.into_iter().map(|entry| {
        adhash = adhash.wrapping_add(entry.contribution);
        entry.into_entry()
    });
    let entries = store.alloc_entries(entries);
    store.tracer_mut().create_collision_node();
    let node = store.alloc_node(Node::Collision {
        route_hash,
        entries,
        adhash,
    });
    NodeBuildOutcome { node, adhash }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `capacity_bytes` must count the `levels` array's own backing storage,
    /// not only the buffers each level owns: an independent sum built here
    /// straight from `capacity()` and `size_of`, never by calling
    /// `capacity_bytes` on part of the pool, must equal it, and must exceed
    /// the per-level buffers' own sum by at least one
    /// `LevelBuildScratch<K, V>` per live trie depth.
    #[test]
    fn capacity_bytes_counts_the_level_array_itself() {
        let scratch: BuildScratch<u32, u32> = BuildScratch::new();

        let inner_sum: usize = scratch
            .levels
            .iter()
            .map(|level| {
                level.inline_entries.capacity() * std::mem::size_of::<Entry<u32, u32>>()
                    + level.children.capacity() * std::mem::size_of::<Idx<Node<u32, u32>>>()
            })
            .sum();
        let levels_array_bytes =
            scratch.levels.capacity() * std::mem::size_of::<LevelBuildScratch<u32, u32>>();

        assert_eq!(scratch.capacity_bytes(), inner_sum + levels_array_bytes);
        assert!(
            scratch.capacity_bytes()
                >= inner_sum
                    + scratch.levels.len() * std::mem::size_of::<LevelBuildScratch<u32, u32>>()
        );
    }
}
