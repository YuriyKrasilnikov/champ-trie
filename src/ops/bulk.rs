//! Direct build-from-empty operation for CHAMP maps.

use std::collections::HashMap;
use std::hash::Hash;

use safe_bump::Idx;

use crate::adhash;
use crate::node::Node;
use crate::ops::tree_builder::{PreparedEntry, PreparedEntryIndex, build_prepared_node};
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
/// existing storage.
pub fn prepare_entries<K, V, S, I>(store: &mut S, iter: I) -> PreparedBuildInput<K, V>
where
    K: Hash + Eq + Clone,
    V: Hash + Clone,
    S: ChampStore<K, V>,
    I: IntoIterator<Item = (K, V)>,
{
    let mut entries: Vec<PreparedEntry<K, V>> = Vec::new();
    let mut index_by_key = PreparedEntryIndex::new();
    let mut input_len = 0_usize;
    let mut adhash = 0_u64;

    for (key, value) in iter {
        input_len += 1;
        let key_hashes = adhash::observe_key(&key);
        let value_fingerprint = adhash::value_fingerprint(&value);
        let contribution = adhash::entry_adhash(key_hashes.fingerprint, value_fingerprint);
        {
            let t = store.tracer_mut();
            t.hash_key();
            t.hash_value();
            t.create_entry();
        }

        if let Some(idx) = index_by_key.find(&entries, key_hashes.route_hash, &key) {
            let old = &mut entries[idx];
            adhash = adhash.wrapping_sub(old.contribution);
            old.key = key;
            old.value = value;
            old.contribution = contribution;
        } else {
            let index = entries.len();
            entries.push(PreparedEntry {
                route_hash: key_hashes.route_hash,
                key,
                value,
                contribution,
            });
            index_by_key.record(key_hashes.route_hash, index);
        }
        adhash = adhash.wrapping_add(contribution);
    }

    if input_len > 0 {
        store.tracer_mut().batch_dedup();
    }

    validate_collision_capacity(&entries);

    PreparedBuildInput {
        size: entries.len(),
        entries,
        adhash,
    }
}

/// Builds a CHAMP root from already prepared entries.
pub fn build_prepared_root<K, V, S>(
    store: &mut S,
    prepared: PreparedBuildInput<K, V>,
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

    let root = build_prepared_node(store, prepared.entries, 0);
    debug_assert_eq!(root.adhash, prepared.adhash);
    BulkBuildOutcome {
        root: Some(root.node),
        size: prepared.size,
        adhash: prepared.adhash,
    }
}

fn validate_collision_capacity<K, V>(entries: &[PreparedEntry<K, V>]) {
    let mut counts: HashMap<u64, usize> = HashMap::new();
    for entry in entries {
        let count = counts.entry(entry.route_hash).or_insert(0);
        *count += 1;
        assert!(
            u32::try_from(*count).is_ok(),
            "collision node length exceeds u32 capacity"
        );
    }
}
