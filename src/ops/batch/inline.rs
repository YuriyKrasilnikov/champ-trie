//! Merging one fragment position: a previously unoccupied slot, an existing
//! inline entry, or an existing child.

use std::hash::Hash;

use safe_bump::Idx;

use crate::node::{self, Entry};
use crate::ops::tree_builder::{self, PreparedEntry};
use crate::store::ChampStore;

use super::scratch::Prepared;
use super::{InnerParts, MergeAccumulator, MergeCtx, PendingInlineEntry, merge_node};

/// Adds a non-empty batch bucket at a previously unoccupied fragment.
pub fn merge_empty_position<K, V, S>(
    store: &mut S,
    merged: &mut MergeAccumulator,
    ctx: &mut MergeCtx<K, V>,
    count: usize,
    bit: u32,
    shift: u32,
) where
    S: ChampStore<K, V>,
{
    debug_assert!(count > 0);
    if count == 1 {
        let entry = ctx.prepared.next(store);
        merged.adhash_delta = merged.adhash_delta.wrapping_add(entry.contribution);
        merged.added += 1;
        merged.data_map = node::with_disjoint_bit(merged.data_map, bit);
        ctx.level_mut(shift)
            .inline_entries
            .push(PendingInlineEntry::Owned(entry));
    } else {
        store.tracer_mut().rebuild_subtree();
        let bucket: Vec<PreparedEntry<K, V>> = ctx
            .prepared
            .take(store, count)
            .into_iter()
            .map(PreparedEntry::from_entry)
            .collect();
        let mut build_scratch = store.take_build_scratch();
        let child = tree_builder::build_prepared_node(
            store,
            bucket,
            node::next_shift(shift),
            &mut build_scratch,
        );
        store.return_build_scratch(build_scratch);
        merged.adhash_delta = merged.adhash_delta.wrapping_add(child.adhash);
        merged.added += count;
        merged.node_map = node::with_disjoint_bit(merged.node_map, bit);
        ctx.level_mut(shift).children.push(child.node);
    }
}

/// Merges a non-empty batch bucket with one existing inline entry.
pub fn merge_inline_position<K, V, S>(
    store: &mut S,
    parts: InnerParts<K, V>,
    merged: &mut MergeAccumulator,
    ctx: &mut MergeCtx<K, V>,
    count: usize,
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
    let inline = merge_inline_bucket(store, old_entry_idx, &mut ctx.prepared, count);
    merged.adhash_delta = merged.adhash_delta.wrapping_add(inline.adhash_delta);
    merged.added += inline.added;

    if let Some(entry) = inline.inline_entry {
        merged.data_map = node::with_disjoint_bit(merged.data_map, bit);
        ctx.level_mut(shift)
            .inline_entries
            .push(PendingInlineEntry::Owned(entry));
    } else {
        let entries: Vec<PreparedEntry<K, V>> = inline
            .child_entries
            .expect("child entries")
            .into_iter()
            .map(PreparedEntry::from_entry)
            .collect();
        store.tracer_mut().rebuild_subtree();
        let mut build_scratch = store.take_build_scratch();
        let child = tree_builder::build_prepared_node(
            store,
            entries,
            node::next_shift(shift),
            &mut build_scratch,
        );
        store.return_build_scratch(build_scratch);
        debug_assert_eq!(
            child.adhash.wrapping_sub(old_contribution),
            inline.adhash_delta
        );
        merged.node_map = node::with_disjoint_bit(merged.node_map, bit);
        ctx.level_mut(shift).children.push(child.node);
    }
}

/// Recursively merges a non-empty batch bucket into one existing child.
pub fn merge_child_position<K, V, S>(
    store: &mut S,
    parts: InnerParts<K, V>,
    merged: &mut MergeAccumulator,
    ctx: &mut MergeCtx<K, V>,
    count: usize,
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
    let outcome = merge_node(store, old_child, ctx, node::next_shift(shift), count);
    merged.adhash_delta = merged.adhash_delta.wrapping_add(outcome.adhash_delta);
    merged.added += outcome.added;
    merged.node_map = node::with_disjoint_bit(merged.node_map, bit);
    ctx.level_mut(shift).children.push(outcome.node);
}

/// Outcome of merging a batch bucket against one existing inline entry.
struct InlineMerge<K, V> {
    inline_entry: Option<Entry<K, V>>,
    child_entries: Option<Vec<Entry<K, V>>>,
    added: usize,
    adhash_delta: u64,
}

/// Merges `count` entries taken from the front of `iter` against the single
/// inline entry at `old_entry_idx`: a bucket that only overwrites it keeps it
/// inline, otherwise it becomes the first entry of a fresh subtree alongside
/// the incoming keys.
fn merge_inline_bucket<K, V, S>(
    store: &mut S,
    old_entry_idx: Idx<Entry<K, V>>,
    prepared: &mut Prepared,
    count: usize,
) -> InlineMerge<K, V>
where
    K: Eq + Clone,
    V: Clone,
    S: ChampStore<K, V>,
{
    let old_contribution = store.get_entry(old_entry_idx).contribution;
    let mut overwrite = None;
    let mut new_entries = Vec::new();

    for _ in 0..count {
        let entry = prepared.next(store);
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
            inline_entry: Some(entry),
            child_entries: None,
            added: 0,
        };
    }

    let added = new_entries.len();
    let old_prepared = overwrite.unwrap_or_else(|| {
        store.tracer_mut().clone_value();
        store.tracer_mut().create_entry();
        let old_entry = store.get_entry(old_entry_idx);
        Entry {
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
