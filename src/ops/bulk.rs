//! Direct build-from-empty operation for CHAMP maps.

use std::hash::Hash;

use safe_bump::Idx;

use crate::adhash;
use crate::node::Node;
use crate::ops::tree_builder::{PreparedEntry, build_prepared_node};
use crate::ops::trie_order;
use crate::store::ChampStore;

/// Deduplicated and validated input ready for CHAMP subtree construction.
pub struct PreparedBuildInput<K, V> {
    /// Final unique entries after duplicate-key overwrite handling.
    pub entries: Vec<PreparedEntry<K, V>>,
    /// Number of unique keys after deduplication.
    pub size: usize,
    /// Aggregate `AdHash` of the final map contents.
    pub adhash: u64,
}

/// Result of building a CHAMP root in an arbitrary store backend.
pub struct BulkBuildOutcome<K, V> {
    /// Root node of the built trie, or `None` for an empty input.
    pub root: Option<Idx<Node<K, V>>>,
    /// Number of unique keys after deduplication.
    pub size: usize,
    /// Aggregate `AdHash` of the final map contents.
    pub adhash: u64,
}

/// Builds a CHAMP root directly from an iterator.
///
/// Duplicate keys keep their first structural position while the last key-value
/// representation wins, matching repeated `insert` overwrite semantics.
pub fn build_root<K, V, S, I>(store: &mut S, iter: I) -> BulkBuildOutcome<K, V>
where
    K: Hash + Eq + Clone,
    V: Hash + Clone,
    S: ChampStore<K, V>,
    I: IntoIterator<Item = (K, V)>,
{
    let prepared = prepare_entries(store, iter);
    build_prepared_root(store, prepared)
}

/// Prepares a bulk-build input without allocating CHAMP trie nodes.
///
/// All hashing, duplicate-key overwrite handling and collision-node capacity
/// validation happen here, before callers such as whole-map rebuild reset
/// existing storage. The prepared entries come out in
/// [`trie_order_key`](crate::node::trie_order_key) order, ready for
/// [`build_prepared_root`] to partition without ordering them again.
///
/// # Panics
///
/// Panics if a single route hash gathers more than `u32::MAX` entries — the
/// same boundary collision-node construction enforces, checked here so
/// preparation fails before any arena mutation begins.
pub fn prepare_entries<K, V, S, I>(store: &mut S, iter: I) -> PreparedBuildInput<K, V>
where
    K: Hash + Eq + Clone,
    V: Hash + Clone,
    S: ChampStore<K, V>,
    I: IntoIterator<Item = (K, V)>,
{
    let iter = iter.into_iter();
    let mut entries: Vec<PreparedEntry<K, V>> = Vec::with_capacity(iter.size_hint().0);

    for (key, value) in iter {
        store.tracer_mut().hash_key();
        let key_hashes = adhash::observe_key(&key);
        store.tracer_mut().hash_value();
        let value_fingerprint = adhash::value_fingerprint(&value);
        let contribution = adhash::entry_adhash(key_hashes.fingerprint, value_fingerprint);
        store.tracer_mut().create_entry();
        entries.push(PreparedEntry {
            route_hash: key_hashes.route_hash,
            key,
            value,
            contribution,
        });
    }

    if !entries.is_empty() {
        trie_order::sort_by_trie_order(&mut entries);
        let largest_bucket = trie_order::collapse_duplicate_keys(&mut entries, store.tracer_mut());
        assert!(
            u32::try_from(largest_bucket).is_ok(),
            "collision node length exceeds u32 capacity"
        );
        store.tracer_mut().batch_dedup();
    }

    let adhash = entries
        .iter()
        .fold(0_u64, |sum, entry| sum.wrapping_add(entry.contribution));

    PreparedBuildInput {
        size: entries.len(),
        entries,
        adhash,
    }
}

/// Builds a CHAMP root from already prepared entries.
pub fn build_prepared_root<K, V, S>(
    store: &mut S,
    mut prepared: PreparedBuildInput<K, V>,
) -> BulkBuildOutcome<K, V>
where
    S: ChampStore<K, V>,
{
    if prepared.entries.is_empty() {
        return BulkBuildOutcome {
            root: None,
            size: 0,
            adhash: 0,
        };
    }

    let mut scratch = store.take_build_scratch();
    let root = build_prepared_node(store, &mut prepared.entries, 0, &mut scratch);
    store.return_build_scratch(scratch);
    debug_assert_eq!(root.adhash, prepared.adhash);
    BulkBuildOutcome {
        root: Some(root.node),
        size: prepared.size,
        adhash: prepared.adhash,
    }
}
