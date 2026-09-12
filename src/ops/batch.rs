//! Batch extension: merges a prepared batch into an existing subtree in one
//! traversal, patching each touched node, entry and child pointer in place
//! where no live checkpoint protects its slot, and copying only where one
//! does.

use std::hash::Hash;

use safe_bump::{Block, Idx};

use crate::adhash;
use crate::node::{self, Entry, Node};
use crate::ops::blocks::{clone_entry, replace_child, replace_entry};
use crate::ops::tree_builder::{PreparedEntry, PreparedEntryIndex};
use crate::store::ChampStore;

mod collision;
mod inline;

use collision::merge_collision;
use inline::{merge_child_position, merge_empty_position, merge_inline_position};

/// Outcome of merging a non-empty batch into an existing subtree.
pub struct BatchMergeOutcome<K, V> {
    /// New root of the modified subtree.
    pub node: Idx<Node<K, V>>,
    /// Number of keys added inside this subtree.
    pub added: usize,
    /// Wrapping `AdHash` delta for this subtree.
    pub adhash_delta: u64,
}

/// One inline slot of the node being rebuilt.
///
/// Unaffected entries remain arena indices until the operation knows that
/// some inline slot actually changed.  This matters beyond allocation cost:
/// cloning an unrelated user value may panic or run observable `Clone`/`Drop`
/// code even when the old entry block can be reused unchanged.
enum PendingInlineEntry<K, V> {
    Reuse(Idx<Entry<K, V>>),
    Owned(Entry<K, V>),
}

/// Field copy of an inner node taken before one-pass batch rebuilding.
struct InnerParts<K, V> {
    data_map: u32,
    node_map: u32,
    data: Block<Entry<K, V>>,
    children: Block<Idx<Node<K, V>>>,
    adhash: u64,
}

impl<K, V> Clone for InnerParts<K, V> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<K, V> Copy for InnerParts<K, V> {}

/// Output accumulated while the 32 fragment buckets are visited once.
struct MergeAccumulator<K, V> {
    data_map: u32,
    node_map: u32,
    inline_entries: Vec<PendingInlineEntry<K, V>>,
    children: Vec<Idx<Node<K, V>>>,
    added: usize,
    adhash_delta: u64,
}

impl<K, V> MergeAccumulator<K, V> {
    const fn new() -> Self {
        Self {
            data_map: 0,
            node_map: 0,
            inline_entries: Vec::new(),
            children: Vec::new(),
            added: 0,
            adhash_delta: 0,
        }
    }
}

/// Hashes and duplicate-collapses a raw input batch against an existing
/// subtree without touching the arena.
///
/// This is the fallible-user-`Hash`-only prefix of a non-empty-root batch
/// merge: every key/value observation and the `PreparedEntryIndex` dedup
/// pass here read and write only the input iterator, a plain `Vec`, and a
/// plain `HashMap` — never the arena — so a panic from user `Hash` here has
/// no arena allocation to unwind. Only [`merge_node`], which follows and
/// does allocate, needs rollback-on-panic protection.
pub fn collect_batch<K, V, S, I>(store: &mut S, iter: I) -> Vec<PreparedEntry<K, V>>
where
    K: Hash + Eq + Clone,
    V: Hash + Clone,
    S: ChampStore<K, V>,
    I: IntoIterator<Item = (K, V)>,
{
    let mut entries: Vec<PreparedEntry<K, V>> = Vec::new();
    let mut index_by_key = PreparedEntryIndex::new();
    let mut input_len = 0_usize;

    for (key, value) in iter {
        input_len += 1;
        store.tracer_mut().hash_key();
        let key_hashes = adhash::observe_key(&key);
        store.tracer_mut().hash_value();
        let value_fingerprint = adhash::value_fingerprint(&value);
        let contribution = adhash::entry_adhash(key_hashes.fingerprint, value_fingerprint);
        store.tracer_mut().create_entry();

        if let Some(idx) =
            index_by_key.find(&entries, key_hashes.route_hash, &key, store.tracer_mut())
        {
            let old = &mut entries[idx];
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
    }

    if input_len > 0 {
        store.tracer_mut().batch_dedup();
    }

    entries
}

/// Merges already-prepared entries into an existing subtree, visiting each
/// touched node exactly once in post order so that every read sees applied
/// storage rather than a pending plan.
///
/// Allocation and fallible user `Clone` (copying survivor entries into a
/// freshly allocated block) are interleaved throughout this recursive
/// rebuild, so every call is expected to run inside
/// [`rollback_allocations_on_unwind`].
///
/// [`rollback_allocations_on_unwind`]: crate::store::rollback_allocations_on_unwind
pub fn merge_node<K, V, S>(
    store: &mut S,
    node_idx: Idx<Node<K, V>>,
    entries: Vec<PreparedEntry<K, V>>,
    shift: u32,
) -> BatchMergeOutcome<K, V>
where
    K: Hash + Eq + Clone,
    V: Hash + Clone,
    S: ChampStore<K, V>,
{
    debug_assert!(!entries.is_empty());
    store.tracer_mut().visit_node();
    let node = *store.get_node(node_idx);
    match node {
        Node::Inner {
            data_map,
            node_map,
            data,
            children,
            adhash,
        } => merge_inner(
            store,
            node_idx,
            InnerParts {
                data_map,
                node_map,
                data,
                children,
                adhash,
            },
            entries,
            shift,
        ),
        Node::Collision {
            route_hash,
            entries: old_entries,
            adhash,
        } => merge_collision(store, node_idx, route_hash, old_entries, adhash, entries),
    }
}

fn merge_inner<K, V, S>(
    store: &mut S,
    idx: Idx<Node<K, V>>,
    parts: InnerParts<K, V>,
    entries: Vec<PreparedEntry<K, V>>,
    shift: u32,
) -> BatchMergeOutcome<K, V>
where
    K: Hash + Eq + Clone,
    V: Hash + Clone,
    S: ChampStore<K, V>,
{
    debug_assert_eq!(
        parts.data.len(),
        usize::try_from(parts.data_map.count_ones()).expect("bitmap popcount fits usize"),
        "data bitmap/block mismatch"
    );
    debug_assert_eq!(
        parts.children.len(),
        usize::try_from(parts.node_map.count_ones()).expect("bitmap popcount fits usize"),
        "node bitmap/block mismatch"
    );
    store.tracer_mut().group_by_path();
    let mut buckets: [Vec<PreparedEntry<K, V>>; 32] = std::array::from_fn(|_| Vec::new());
    // Every fragment already occupied by the old node must still be visited
    // — even with an empty bucket — so its inline entry or child is carried
    // over into the rebuilt bitmap order; every fragment a batch entry
    // lands on must be visited too. Fragments touched by neither can only
    // produce another no-op, so tracking the union up front lets the loop
    // below skip straight past them instead of probing all 32 positions.
    let mut touched = parts.data_map | parts.node_map;
    for entry in entries {
        let frag = node::fragment(entry.route_hash, shift);
        touched |= node::mask(frag);
        let frag_index =
            usize::try_from(frag).expect("a 5-bit trie fragment is at most 31 and fits usize");
        buckets[frag_index].push(entry);
    }

    let mut merged = MergeAccumulator::new();
    let mut remaining = touched;
    while remaining != 0 {
        let frag = remaining.trailing_zeros();
        let bit = node::mask(frag);
        remaining &= !bit;
        let frag_index =
            usize::try_from(frag).expect("a 5-bit trie fragment is at most 31 and fits usize");
        let bucket = std::mem::take(&mut buckets[frag_index]);
        merge_fragment(store, parts, &mut merged, bucket, bit, shift);
    }

    let MergeAccumulator {
        data_map,
        node_map,
        inline_entries,
        children,
        added,
        adhash_delta,
    } = merged;

    let (new_data, data_changed) = place_inline_entries(store, parts, data_map, inline_entries);
    let (new_children, children_changed) = place_children(store, parts, node_map, children);

    debug_assert!(
        data_map & node_map == 0,
        "inner node bitmaps must be disjoint (data_map & node_map == 0)"
    );

    if !data_changed && !children_changed && adhash_delta == 0 {
        // Nothing about this node's record differs from what is already
        // published: no inline entry or child pointer changed and the
        // subtree's `AdHash` contribution is unchanged, so the existing slot
        // is reused untouched.
        return BatchMergeOutcome {
            node: idx,
            added,
            adhash_delta,
        };
    }

    let node = store.patch_node(
        idx,
        Node::Inner {
            data_map,
            node_map,
            data: new_data,
            children: new_children,
            adhash: parts.adhash.wrapping_add(adhash_delta),
        },
    );

    BatchMergeOutcome {
        node,
        added,
        adhash_delta,
    }
}

/// Places the merged inline entries.
///
/// The set of inline positions only grows when a batch entry lands on a
/// previously unoccupied fragment or splits an inline entry into a child;
/// whenever it stays the same, every slot in `inline_entries` names either
/// the untouched entry at its position or the entry that overwrites it, so
/// each replaced slot can be patched in place instead of rebuilding the
/// whole block. Returns the block that holds the entries after commit and
/// whether any slot in it actually changed.
fn place_inline_entries<K, V, S>(
    store: &mut S,
    parts: InnerParts<K, V>,
    data_map: u32,
    inline_entries: Vec<PendingInlineEntry<K, V>>,
) -> (Block<Entry<K, V>>, bool)
where
    K: Clone,
    V: Clone,
    S: ChampStore<K, V>,
{
    if data_map == parts.data_map {
        let mut block = parts.data;
        let mut changed = false;
        for (pos, entry) in inline_entries.into_iter().enumerate() {
            if let PendingInlineEntry::Owned(entry) = entry {
                block = replace_entry(store, block, pos, entry);
                changed = true;
            }
        }
        (block, changed)
    } else {
        store.tracer_mut().copy_entry_block();
        let materialized: Vec<_> = inline_entries
            .into_iter()
            .map(|entry| match entry {
                PendingInlineEntry::Reuse(idx) => clone_entry(store, idx),
                PendingInlineEntry::Owned(entry) => entry,
            })
            .collect();
        (store.alloc_entries(materialized), true)
    }
}

/// Places the merged children.
///
/// The set of child positions only grows when a batch entry lands on a
/// previously unoccupied or purely inline fragment; whenever it stays the
/// same, every entry in `children` names either the untouched pointer at its
/// position or the outcome of recursing into the existing child there, so
/// each can be placed by patching that one pointer instead of rebuilding the
/// whole block. Returns the block that holds the pointers after commit and
/// whether any pointer in it actually changed.
fn place_children<K, V, S>(
    store: &mut S,
    parts: InnerParts<K, V>,
    node_map: u32,
    children: Vec<Idx<Node<K, V>>>,
) -> (Block<Idx<Node<K, V>>>, bool)
where
    S: ChampStore<K, V>,
{
    if node_map == parts.node_map {
        let mut block = parts.children;
        let mut changed = false;
        for (pos, &new_child) in children.iter().enumerate() {
            let old_child = *store.get_child(node::block_index(parts.children, pos));
            if new_child != old_child {
                block = replace_child(store, block, pos, new_child);
                changed = true;
            }
        }
        (block, changed)
    } else {
        store.tracer_mut().copy_child_block();
        (store.alloc_children(children), true)
    }
}

/// Folds one fragment bucket into the pending inner-node rebuild.
fn merge_fragment<K, V, S>(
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
    let has_inline = parts.data_map & bit != 0;
    let has_child = parts.node_map & bit != 0;
    match (has_inline, has_child, bucket.is_empty()) {
        (false, false, true) => {}
        (true, false, true) => {
            let pos = node::index(parts.data_map, bit);
            merged.data_map = node::with_disjoint_bit(merged.data_map, bit);
            merged
                .inline_entries
                .push(PendingInlineEntry::Reuse(node::block_index(
                    parts.data, pos,
                )));
        }
        (false, true, true) => {
            let pos = node::index(parts.node_map, bit);
            let child = *store.get_child(node::block_index(parts.children, pos));
            {
                let t = store.tracer_mut();
                t.read_child();
                t.reuse_unaffected_child();
            }
            merged.node_map = node::with_disjoint_bit(merged.node_map, bit);
            merged.children.push(child);
        }
        (false, false, false) => merge_empty_position(store, merged, bucket, bit, shift),
        (true, false, false) => merge_inline_position(store, parts, merged, bucket, bit, shift),
        (false, true, false) => merge_child_position(store, parts, merged, bucket, bit, shift),
        _ => unreachable!("data_map and node_map are disjoint"),
    }
}
