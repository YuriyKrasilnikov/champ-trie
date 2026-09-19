//! Batch extension: merges a prepared batch into an existing subtree in one
//! traversal, patching each touched node, entry and child pointer in place
//! where no live checkpoint protects its slot, and copying only where one
//! does.

use std::hash::Hash;
use std::mem;

use safe_bump::{Block, Idx};

use crate::node::{self, Entry, Node};
use crate::ops::blocks::{clone_entry, replace_children, replace_entries};
use crate::store::ChampStore;

mod collision;
mod inline;
mod prepare;
mod scratch;

use collision::merge_collision;
use inline::{merge_child_position, merge_empty_position, merge_inline_position};
pub use prepare::collect_batch;
pub use scratch::{MergeCtx, MergeScratch};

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

/// Bitmap and bookkeeping accumulated while one inner node's fragments are
/// visited. The inline entries and children this node ends up owning live in
/// that depth's [`LevelScratch`] instead, so this accumulator carries only
/// plain, `Copy` state.
#[derive(Clone, Copy)]
struct MergeAccumulator {
    data_map: u32,
    node_map: u32,
    added: usize,
    adhash_delta: u64,
}

impl MergeAccumulator {
    const fn new() -> Self {
        Self {
            data_map: 0,
            node_map: 0,
            added: 0,
            adhash_delta: 0,
        }
    }
}

/// Merges already-prepared entries into an existing subtree, visiting each
/// touched node exactly once in post order so that every read sees applied
/// storage rather than a pending plan.
///
/// `count` entries, starting at the front of `ctx`'s remaining entries, are
/// this call's share of the batch; it consumes exactly that many before
/// returning, in [`node::trie_order_key`] order, so a caller mid-way through
/// a sibling fragment's own range resumes exactly where this call left off.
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
    ctx: &mut MergeCtx<K, V>,
    shift: u32,
    count: usize,
) -> BatchMergeOutcome<K, V>
where
    K: Hash + Eq + Clone,
    V: Hash + Clone,
    S: ChampStore<K, V>,
{
    debug_assert!(count > 0);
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
            ctx,
            shift,
            count,
        ),
        Node::Collision {
            route_hash,
            entries: old_entries,
            adhash,
        } => {
            let mut incoming = mem::take(ctx.collision_incoming_mut());
            ctx.prepared.take_into(store, count, &mut incoming);
            let outcome = merge_collision(
                store,
                node_idx,
                route_hash,
                old_entries,
                adhash,
                &mut incoming,
                ctx,
            );
            *ctx.collision_incoming_mut() = incoming;
            outcome
        }
    }
}

fn merge_inner<K, V, S>(
    store: &mut S,
    idx: Idx<Node<K, V>>,
    parts: InnerParts<K, V>,
    ctx: &mut MergeCtx<K, V>,
    shift: u32,
    count: usize,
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

    // Every fragment already occupied by the old node must still be visited
    // — even with an empty bucket — so its inline entry or child is carried
    // over into the rebuilt bitmap order; every fragment a batch entry lands
    // on must be visited too. The entries in this call's range are already
    // sorted by fragment at this shift (a prefix of `trie_order_key`), so one
    // read-only scan finds every fragment the batch itself touches here.
    let mut touched = parts.data_map | parts.node_map;
    for offset in 0..count {
        let entry = ctx.prepared.peek(store, offset);
        touched |= node::mask(node::fragment(entry.route_hash, shift));
    }
    ctx.reserve_level(
        shift,
        usize::try_from(touched.count_ones()).expect("bitmap popcount fits usize"),
    );

    let mut merged = MergeAccumulator::new();
    let mut remaining = touched;
    let mut remaining_count = count;
    while remaining != 0 {
        let frag = remaining.trailing_zeros();
        let bit = node::mask(frag);
        remaining &= !bit;
        // The same ordering makes this fragment's share of the range exactly
        // its leading run: a linear scan, bounded to what this node has not
        // yet accounted for, finds its length without touching a sibling
        // fragment's entries.
        let mut bucket_count = 0;
        while bucket_count < remaining_count
            && node::fragment(ctx.prepared.peek(store, bucket_count).route_hash, shift) == frag
        {
            bucket_count += 1;
        }
        remaining_count -= bucket_count;
        merge_fragment(store, parts, &mut merged, ctx, bucket_count, bit, shift);
    }
    debug_assert_eq!(
        remaining_count, 0,
        "every entry in this node's range is assigned to a touched fragment"
    );

    let MergeAccumulator {
        data_map,
        node_map,
        added,
        adhash_delta,
    } = merged;

    let mut growth_rebuild = mem::take(ctx.growth_rebuild_mut());
    let level = ctx.level_mut(shift);
    let (new_data, data_changed) = place_inline_entries(
        store,
        parts,
        data_map,
        &mut level.inline_entries,
        &mut growth_rebuild,
    );
    let (new_children, children_changed) = place_children(
        store,
        parts,
        node_map,
        &mut level.children,
        &mut level.child_changes,
    );
    *ctx.growth_rebuild_mut() = growth_rebuild;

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
/// whenever it stays the same, every slot named by `inline_entries` (drained
/// in bitmap position order) is either the untouched entry at its position or
/// the entry that overwrites it, so every replaced slot is placed by one
/// [`replace_entries`] call instead of rebuilding the whole block one slot at
/// a time. Returns the block that holds the entries after commit and whether
/// any slot in it actually changed.
///
/// `growth_rebuild` is this rebuild's scratch, on loan from `ctx` for the
/// call: used only in the growth branch, where it holds the full replacement
/// block, survivor by survivor, until the drain hands it to
/// [`ChampStore::alloc_entries`], and must start empty.
fn place_inline_entries<K, V, S>(
    store: &mut S,
    parts: InnerParts<K, V>,
    data_map: u32,
    inline_entries: &mut Vec<PendingInlineEntry<K, V>>,
    growth_rebuild: &mut Vec<Entry<K, V>>,
) -> (Block<Entry<K, V>>, bool)
where
    K: Clone,
    V: Clone,
    S: ChampStore<K, V>,
{
    if data_map == parts.data_map {
        let changes = inline_entries
            .drain(..)
            .enumerate()
            .filter_map(|(pos, entry)| match entry {
                PendingInlineEntry::Owned(entry) => Some((pos, entry)),
                PendingInlineEntry::Reuse(_) => None,
            });
        replace_entries(store, parts.data, changes)
    } else {
        store.tracer_mut().copy_entry_block();
        debug_assert!(
            growth_rebuild.is_empty(),
            "growth-rebuild scratch starts each rebuild empty"
        );
        for entry in inline_entries.drain(..) {
            let entry = match entry {
                PendingInlineEntry::Reuse(idx) => clone_entry(store, idx),
                PendingInlineEntry::Owned(entry) => entry,
            };
            growth_rebuild.push(entry);
        }
        (store.alloc_entries(growth_rebuild.drain(..)), true)
    }
}

/// Places the merged children.
///
/// The set of child positions only grows when a batch entry lands on a
/// previously unoccupied or purely inline fragment; whenever it stays the
/// same, every pointer named by `children` (drained in bitmap position
/// order) is either the untouched pointer at its position or the outcome of
/// recursing into the existing child there, so every changed pointer is
/// placed by one [`replace_children`] call instead of rebuilding the whole
/// block one pointer at a time. Returns the block that holds the pointers
/// after commit and whether any pointer in it actually changed.
///
/// `child_changes` is this rebuild's scratch, on loan from `ctx` for the
/// call: holds the positions actually found to differ, drained straight
/// into [`replace_children`] instead of a fresh `Vec` per node, and must
/// start empty.
fn place_children<K, V, S>(
    store: &mut S,
    parts: InnerParts<K, V>,
    node_map: u32,
    children: &mut Vec<Idx<Node<K, V>>>,
    child_changes: &mut Vec<(usize, Idx<Node<K, V>>)>,
) -> (Block<Idx<Node<K, V>>>, bool)
where
    S: ChampStore<K, V>,
{
    if node_map == parts.node_map {
        debug_assert!(
            child_changes.is_empty(),
            "child-changes scratch starts each rebuild empty"
        );
        for (pos, new_child) in children.drain(..).enumerate() {
            let old_child = *store.get_child(node::block_index(parts.children, pos));
            if new_child != old_child {
                child_changes.push((pos, new_child));
            }
        }
        replace_children(store, parts.children, child_changes.drain(..))
    } else {
        store.tracer_mut().copy_child_block();
        (store.alloc_children(children.drain(..)), true)
    }
}

/// Folds one fragment's share of the range into the pending inner-node
/// rebuild.
fn merge_fragment<K, V, S>(
    store: &mut S,
    parts: InnerParts<K, V>,
    merged: &mut MergeAccumulator,
    ctx: &mut MergeCtx<K, V>,
    bucket_count: usize,
    bit: u32,
    shift: u32,
) where
    K: Hash + Eq + Clone,
    V: Hash + Clone,
    S: ChampStore<K, V>,
{
    let has_inline = parts.data_map & bit != 0;
    let has_child = parts.node_map & bit != 0;
    match (has_inline, has_child, bucket_count == 0) {
        (false, false, true) => {}
        (true, false, true) => {
            let pos = node::index(parts.data_map, bit);
            merged.data_map = node::with_disjoint_bit(merged.data_map, bit);
            ctx.level_mut(shift)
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
            ctx.level_mut(shift).children.push(child);
        }
        (false, false, false) => merge_empty_position(store, merged, ctx, bucket_count, bit, shift),
        (true, false, false) => {
            merge_inline_position(store, parts, merged, ctx, bucket_count, bit, shift);
        }
        (false, true, false) => {
            merge_child_position(store, parts, merged, ctx, bucket_count, bit, shift);
        }
        _ => unreachable!("data_map and node_map are disjoint"),
    }
}
