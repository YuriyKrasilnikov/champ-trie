//! Merging one fragment position: a previously unoccupied slot, an existing
//! inline entry, or an existing child.

use std::hash::Hash;

use safe_bump::Idx;

use crate::node::{self, Entry};
use crate::ops::tree_builder::{self, PreparedEntry};
use crate::store::ChampStore;

use super::{InnerParts, MergeAccumulator, PendingInlineEntry, merge_node};

/// Adds a non-empty batch bucket at a previously unoccupied fragment.
pub fn merge_empty_position<K, V, S>(
    store: &mut S,
    merged: &mut MergeAccumulator<K, V>,
    mut bucket: Vec<PreparedEntry<K, V>>,
    bit: u32,
    shift: u32,
) where
    S: ChampStore<K, V>,
{
    if bucket.len() == 1 {
        let entry = bucket.pop().expect("single bucket entry");
        merged.adhash_delta = merged.adhash_delta.wrapping_add(entry.contribution);
        merged.added += 1;
        merged.data_map = node::with_disjoint_bit(merged.data_map, bit);
        merged
            .inline_entries
            .push(PendingInlineEntry::Owned(entry.into_entry()));
    } else {
        let new_entry_count = bucket.len();
        store.tracer_mut().rebuild_subtree();
        let child = tree_builder::build_prepared_node(store, bucket, node::next_shift(shift));
        merged.adhash_delta = merged.adhash_delta.wrapping_add(child.adhash);
        merged.added += new_entry_count;
        merged.node_map = node::with_disjoint_bit(merged.node_map, bit);
        merged.children.push(child.node);
    }
}

/// Merges a non-empty batch bucket with one existing inline entry.
pub fn merge_inline_position<K, V, S>(
    store: &mut S,
    parts: InnerParts<K, V>,
    merged: &mut MergeAccumulator<K, V>,
    bucket: Vec<PreparedEntry<K, V>>,
    bit: u32,
    shift: u32,
) where
    K: Hash + Eq + Clone,
    V: Hash + Clone,
    S: ChampStore<K, V>,
{
    let pos = node::index(parts.data_map, bit);
    let old_entry_idx = node::block_index(parts.data, pos);
    store.tracer_mut().read_entry();
    let old_contribution = store.get_entry(old_entry_idx).contribution;
    let inline = merge_inline_bucket(store, old_entry_idx, bucket);
    merged.adhash_delta = merged.adhash_delta.wrapping_add(inline.adhash_delta);
    merged.added += inline.added;

    if let Some(entry) = inline.inline_entry {
        merged.data_map = node::with_disjoint_bit(merged.data_map, bit);
        merged.inline_entries.push(PendingInlineEntry::Owned(entry));
    } else {
        let entries = inline.child_entries.expect("child entries");
        store.tracer_mut().rebuild_subtree();
        let child = tree_builder::build_prepared_node(store, entries, node::next_shift(shift));
        debug_assert_eq!(
            child.adhash.wrapping_sub(old_contribution),
            inline.adhash_delta
        );
        merged.node_map = node::with_disjoint_bit(merged.node_map, bit);
        merged.children.push(child.node);
    }
}

/// Recursively merges a non-empty batch bucket into one existing child.
pub fn merge_child_position<K, V, S>(
    store: &mut S,
    parts: InnerParts<K, V>,
    merged: &mut MergeAccumulator<K, V>,
    bucket: Vec<PreparedEntry<K, V>>,
    bit: u32,
    shift: u32,
) where
    K: Hash + Eq + Clone,
    V: Hash + Clone,
    S: ChampStore<K, V>,
{
    let pos = node::index(parts.node_map, bit);
    let old_child = *store.get_child(node::block_index(parts.children, pos));
    store.tracer_mut().read_child();
    let outcome = merge_node(store, old_child, bucket, node::next_shift(shift));
    merged.adhash_delta = merged.adhash_delta.wrapping_add(outcome.adhash_delta);
    merged.added += outcome.added;
    merged.node_map = node::with_disjoint_bit(merged.node_map, bit);
    merged.children.push(outcome.node);
}

/// Outcome of merging a batch bucket against one existing inline entry.
struct InlineMerge<K, V> {
    inline_entry: Option<Entry<K, V>>,
    child_entries: Option<Vec<PreparedEntry<K, V>>>,
    added: usize,
    adhash_delta: u64,
}

/// Merges `bucket` against the single inline entry at `old_entry_idx`: a
/// bucket that only overwrites it keeps it inline, otherwise it becomes the
/// first entry of a fresh subtree alongside the incoming keys.
fn merge_inline_bucket<K, V, S>(
    store: &mut S,
    old_entry_idx: Idx<Entry<K, V>>,
    bucket: Vec<PreparedEntry<K, V>>,
) -> InlineMerge<K, V>
where
    K: Eq + Clone,
    V: Clone,
    S: ChampStore<K, V>,
{
    let old_contribution = store.get_entry(old_entry_idx).contribution;
    let mut overwrite = None;
    let mut new_entries = Vec::new();

    for entry in bucket {
        let route_hash_matches = store.get_entry(old_entry_idx).route_hash == entry.route_hash;
        let matches_old = route_hash_matches && {
            store.tracer_mut().compare_key();
            store.get_entry(old_entry_idx).key == entry.key
        };
        if matches_old {
            overwrite = Some(entry);
        } else {
            new_entries.push(entry);
        }
    }

    if new_entries.is_empty() {
        let entry = overwrite.expect("non-empty bucket");
        return InlineMerge {
            adhash_delta: entry.contribution.wrapping_sub(old_contribution),
            inline_entry: Some(entry.into_entry()),
            child_entries: None,
            added: 0,
        };
    }

    let added = new_entries.len();
    let old_prepared = overwrite.unwrap_or_else(|| {
        store.tracer_mut().clone_value();
        store.tracer_mut().create_entry();
        let old_entry = store.get_entry(old_entry_idx);
        PreparedEntry {
            route_hash: old_entry.route_hash,
            key: old_entry.key.clone(),
            value: old_entry.value.clone(),
            contribution: old_contribution,
        }
    });
    let mut child_entries = Vec::with_capacity(added + 1);
    child_entries.push(old_prepared);
    child_entries.extend(new_entries);
    let child_adhash = child_entries
        .iter()
        .fold(0_u64, |sum, entry| sum.wrapping_add(entry.contribution));

    InlineMerge {
        inline_entry: None,
        child_entries: Some(child_entries),
        added,
        adhash_delta: child_adhash.wrapping_sub(old_contribution),
    }
}
