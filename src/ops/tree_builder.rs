//! Shared preparation primitives and recursive CHAMP subtree construction.

use std::collections::HashMap;
use std::collections::hash_map::Entry as HashMapEntry;

use safe_bump::Idx;

use crate::node::{self, Entry, Node};
use crate::ops::trace::TraceCounters;
use crate::store::ChampStore;

/// Entry with a precomputed route hash and `AdHash` contribution.
pub struct PreparedEntry<K, V> {
    /// Precomputed 64-bit route hash.
    pub route_hash: u64,
    /// Entry key.
    pub key: K,
    /// Entry value.
    pub value: V,
    /// Precomputed `AdHash` contribution for this key-value pair.
    pub contribution: u64,
}

/// Deduplication index over already-observed route hashes.
///
/// Key `Hash` implementations are user code and may be stateful, expensive or
/// panic. Preparation observes each input key exactly once through
/// `adhash::observe_key`; indexing `K` in a second `HashMap<K, _>` would invoke
/// that code again. Route buckets avoid the second observation while `Eq`
/// within a bucket preserves exact key identity and last-write-wins semantics.
pub struct PreparedEntryIndex {
    by_route: HashMap<u64, RouteIndices>,
}

/// One inline index in the common case; a heap vector only for a real route
/// collision. Storing `Vec<usize>` unconditionally would allocate once per
/// unique input key and erase much of direct-build's allocation advantage.
enum RouteIndices {
    One(usize),
    Many(Vec<usize>),
}

impl PreparedEntryIndex {
    /// Returns an empty prepared-entry index.
    #[must_use]
    pub fn new() -> Self {
        Self {
            by_route: HashMap::new(),
        }
    }

    /// Finds an equal prepared key within its already-observed route bucket.
    #[must_use]
    pub fn find<K: Eq, V>(
        &self,
        entries: &[PreparedEntry<K, V>],
        route_hash: u64,
        key: &K,
        tracer: &mut TraceCounters,
    ) -> Option<usize> {
        let mut matches = |index: usize| {
            tracer.compare_key();
            entries[index].key.eq(key)
        };
        match self.by_route.get(&route_hash)? {
            RouteIndices::One(index) => matches(*index).then_some(*index),
            RouteIndices::Many(indices) => indices.iter().copied().find(|&index| matches(index)),
        }
    }

    /// Records a newly appended entry in its route bucket.
    pub fn record(&mut self, route_hash: u64, index: usize) {
        match self.by_route.entry(route_hash) {
            HashMapEntry::Vacant(slot) => {
                slot.insert(RouteIndices::One(index));
            }
            HashMapEntry::Occupied(mut slot) => match slot.get_mut() {
                RouteIndices::One(first) => {
                    let first = *first;
                    slot.insert(RouteIndices::Many(vec![first, index]));
                }
                RouteIndices::Many(indices) => indices.push(index),
            },
        }
    }

    /// Validates that no route bucket gathered more entries than a
    /// collision node's `u32` length field can hold.
    ///
    /// Reuses the route buckets `record` already grouped during input
    /// preparation instead of re-scanning the deduplicated entries into a
    /// second, freshly built `route_hash -> count` map: every bucket's size
    /// is already exactly `RouteIndices::One`'s implicit `1` or
    /// `RouteIndices::Many`'s vector length.
    ///
    /// # Panics
    ///
    /// Panics if any route hash gathered more than `u32::MAX` colliding
    /// entries — the same boundary [`build_prepared_node`] enforces at
    /// actual collision-node construction, checked here first so bulk
    /// preparation can fail before any arena mutation begins.
    pub fn validate_collision_capacity(&self) {
        for indices in self.by_route.values() {
            if let RouteIndices::Many(indices) = indices {
                assert!(
                    u32::try_from(indices.len()).is_ok(),
                    "collision node length exceeds u32 capacity"
                );
            }
        }
    }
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

    /// Builds a prepared entry from an already-stored entry.
    #[must_use]
    pub fn from_entry(entry: Entry<K, V>) -> Self {
        Self {
            route_hash: entry.route_hash,
            key: entry.key,
            value: entry.value,
            contribution: entry.contribution,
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

/// Builds a CHAMP subtree directly from non-empty prepared entries.
///
/// The construction uses recursive stable 32-way partitioning by CHAMP hash
/// fragments, matching bitmap compact order.
pub fn build_prepared_node<K, V, S>(
    store: &mut S,
    entries: Vec<PreparedEntry<K, V>>,
    shift: u32,
) -> NodeBuildOutcome<K, V>
where
    S: ChampStore<K, V>,
{
    debug_assert!(!entries.is_empty());
    if shift > node::MAX_SHIFT {
        return build_prepared_collision_node(store, entries);
    }

    let mut buckets: [Vec<PreparedEntry<K, V>>; 32] = std::array::from_fn(|_| Vec::new());
    for entry in entries {
        let frag = usize::try_from(node::fragment(entry.route_hash, shift))
            .expect("a 5-bit trie fragment is at most 31 and fits usize");
        buckets[frag].push(entry);
    }

    let mut data_map = 0_u32;
    let mut node_map = 0_u32;
    let mut inline_entries = Vec::new();
    let mut children = Vec::new();
    let mut adhash = 0_u64;

    for (frag, mut bucket) in buckets.into_iter().enumerate() {
        if bucket.is_empty() {
            continue;
        }

        let frag = u32::try_from(frag).expect("fragment bucket index <= 31");
        let bit = node::mask(frag);
        if bucket.len() == 1 {
            let entry = bucket.pop().expect("single bucket entry");
            data_map = node::with_disjoint_bit(data_map, bit);
            adhash = adhash.wrapping_add(entry.contribution);
            inline_entries.push(entry.into_entry());
        } else {
            let child = build_prepared_node(store, bucket, node::next_shift(shift));
            node_map = node::with_disjoint_bit(node_map, bit);
            adhash = adhash.wrapping_add(child.adhash);
            children.push(child.node);
        }
    }

    let data = store.alloc_entries(inline_entries);
    let children = store.alloc_children(children);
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
