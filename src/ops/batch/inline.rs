//! Merging one fragment position: a previously unoccupied slot, an existing
//! inline entry, or an existing child.

use std::hash::Hash;
use std::mem;

use safe_bump::Idx;

use crate::node::{self, Entry};
use crate::ops::tree_builder::{self, NodeBuildOutcome, PreparedEntry};
use crate::store::ChampStore;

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
        let mut bucket = mem::take(ctx.subtree_entries_mut());
        debug_assert!(bucket.is_empty(), "subtree scratch starts each build empty");
        for position in 0..count {
            bucket.push(PreparedEntry::from_entry(
                ctx.prepared.next(store),
                position,
            ));
        }
        let (child, bucket) = build_subtree(store, bucket, shift);
        *ctx.subtree_entries_mut() = bucket;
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
    let inline = merge_inline_bucket(store, old_entry_idx, ctx, count);
    merged.adhash_delta = merged.adhash_delta.wrapping_add(inline.adhash_delta);
    merged.added += inline.added;

    if let Some(entry) = inline.inline_entry {
        merged.data_map = node::with_disjoint_bit(merged.data_map, bit);
        ctx.level_mut(shift)
            .inline_entries
            .push(PendingInlineEntry::Owned(entry));
    } else {
        store.tracer_mut().rebuild_subtree();
        let bucket = mem::take(ctx.subtree_entries_mut());
        let (child, bucket) = build_subtree(store, bucket, shift);
        *ctx.subtree_entries_mut() = bucket;
        debug_assert_eq!(
            child.adhash.wrapping_sub(old_contribution),
            inline.adhash_delta
        );
        merged.node_map = node::with_disjoint_bit(merged.node_map, bit);
        ctx.level_mut(shift).children.push(child.node);
    }
}

/// Builds a fresh subtree from `bucket`, one level below `shift`, and hands
/// it back (now empty, its capacity retained) for the caller to return to
/// `ctx`'s pooled subtree-entries buffer.
fn build_subtree<K, V, S>(
    store: &mut S,
    mut bucket: Vec<PreparedEntry<K, V>>,
    shift: u32,
) -> (NodeBuildOutcome<K, V>, Vec<PreparedEntry<K, V>>)
where
    S: ChampStore<K, V>,
{
    let mut build_scratch = store.take_build_scratch();
    let child = tree_builder::build_prepared_node(
        store,
        &mut bucket,
        node::next_shift(shift),
        &mut build_scratch,
    );
    store.return_build_scratch(build_scratch);
    (child, bucket)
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
    /// The inline entry to keep in place, when the whole bucket only
    /// overwrote the entry already there; `None` when the bucket split it
    /// into a subtree, whose entries wait in `ctx`'s pooled subtree-entries
    /// buffer for the caller to build from.
    inline_entry: Option<Entry<K, V>>,
    added: usize,
    adhash_delta: u64,
}

/// Merges `count` entries taken from the front of `ctx`'s prepared cursor
/// against the single inline entry at `old_entry_idx`: a bucket that only
/// overwrites it keeps it inline, otherwise it joins the incoming keys in a
/// fresh subtree, left in `ctx`'s pooled subtree-entries buffer for the
/// caller to build from.
///
/// The incoming entries arrive in [`node::trie_order_key`] order, and the
/// entry already there takes the place that order gives it — ahead of every
/// incoming key it collides with, so a full-hash collision bucket the split
/// creates holds the entry that was already in the map first, as a sequence
/// of inserts would leave it.
///
/// They also hold each key at most once — preparation collapses a repeated
/// key onto its first position before any of this runs — so at most one of
/// them can be the one that overwrites the entry already there.
fn merge_inline_bucket<K, V, S>(
    store: &mut S,
    old_entry_idx: Idx<Entry<K, V>>,
    ctx: &mut MergeCtx<K, V>,
    count: usize,
) -> InlineMerge<K, V>
where
    K: Eq + Clone,
    V: Clone,
    S: ChampStore<K, V>,
{
    let old_contribution = store.get_entry(old_entry_idx).contribution;
    let mut overwrite = None;
    let mut bucket = mem::take(ctx.subtree_entries_mut());
    debug_assert!(bucket.is_empty(), "subtree scratch starts each build empty");

    for position in 0..count {
        let entry = ctx.prepared.next(store);
        let route_hash_matches = store.get_entry(old_entry_idx).route_hash == entry.route_hash;
        let matches_old = route_hash_matches && {
            store.tracer_mut().compare_key();
            store.get_entry(old_entry_idx).key == entry.key
        };
        if matches_old {
            debug_assert!(
                overwrite.is_none(),
                "one prepared key matches the entry already here at most once"
            );
            overwrite = Some(entry);
        } else {
            // The entry already in the map takes arrival zero below, so the
            // incoming keys follow it.
            bucket.push(PreparedEntry::from_entry(entry, position + 1));
        }
    }

    if bucket.is_empty() {
        *ctx.subtree_entries_mut() = bucket;
        let entry = overwrite.expect("non-empty bucket");
        return InlineMerge {
            adhash_delta: entry.contribution.wrapping_sub(old_contribution),
            inline_entry: Some(entry),
            added: 0,
        };
    }

    let added = bucket.len();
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
    let child_adhash = bucket.iter().fold(old_prepared.contribution, |sum, entry| {
        sum.wrapping_add(entry.contribution)
    });
    let order_key = node::trie_order_key(old_prepared.route_hash);
    let at = bucket.partition_point(|entry| node::trie_order_key(entry.route_hash) < order_key);
    bucket.insert(at, PreparedEntry::from_entry(old_prepared, 0));
    *ctx.subtree_entries_mut() = bucket;

    InlineMerge {
        inline_entry: None,
        added,
        adhash_delta: child_adhash.wrapping_sub(old_contribution),
    }
}
