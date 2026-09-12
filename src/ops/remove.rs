//! Removal with canonical inlining.
//!
//! A successful removal follows a trichotomy: the subtree becomes empty
//! (`Removed`), collapses to a single surviving entry that the caller inlines
//! directly (`Promoted`), or keeps a node with the key gone (`Replaced`).
//! Promotion never allocates a single-entry node: canonical CHAMP keeps a
//! singleton bucket inline in its parent, so the survivor travels up the call
//! stack as an arena index until a parent with other content absorbs it — or
//! until the map root, which has no parent, materializes it.
//!
//! A node that keeps existing is rewritten with its new contents: in place
//! when no live checkpoint names its slot, as a fresh copy otherwise. The
//! store makes that choice through its patch methods; the removal only
//! describes the new contents and continues with the index it gets back.

use std::hash::Hash;

use safe_bump::{Block, Idx};

use crate::node::{self, Entry, Node};
use crate::ops::blocks::{bitmap_len, clone_entry, entries_removing};
use crate::store::ChampStore;

mod child;
mod collision;

use child::remove_from_child;
use collision::remove_from_collision;

/// Outcome of removing a key from a subtree.
pub enum RemoveOutcome<K, V> {
    /// Key was not found — tree unchanged.
    NotFound,
    /// Key was removed and the subtree is now empty.
    Removed {
        /// Wrapping `AdHash` delta to subtract from the parent's adhash.
        adhash_delta: u64,
        /// The value that was removed.
        removed_value: V,
    },
    /// Key was removed and the subtree collapsed to one surviving entry.
    ///
    /// The caller inlines the survivor into its own entry block; no node is
    /// allocated for it. Arena blocks are append-only while an operation
    /// runs, so the index stays valid as the outcome travels upward.
    Promoted {
        /// Arena index of the surviving entry.
        entry_idx: Idx<Entry<K, V>>,
        /// `AdHash` contribution of the surviving entry.
        contribution: u64,
        /// Wrapping `AdHash` delta to subtract from the parent's adhash.
        adhash_delta: u64,
        /// The value that was removed.
        removed_value: V,
    },
    /// Key was removed and the subtree keeps a node.
    Replaced {
        /// Index that holds the root of the modified subtree once the
        /// operation commits: the visited node when it was patched in
        /// place, a fresh node otherwise.
        node: Idx<Node<K, V>>,
        /// Wrapping `AdHash` delta to subtract from the parent's adhash.
        adhash_delta: u64,
        /// The value that was removed.
        removed_value: V,
    },
}

/// Removal target shared by every recursion level: the store plus the
/// searched hash/key pair.
struct RemoveCtx<'op, K, S> {
    store: &'op mut S,
    route_hash: u64,
    key: &'op K,
}

/// Field copy of an inner node taken before rewriting it.
struct InnerParts<K, V> {
    data_map: u32,
    node_map: u32,
    data: Block<Entry<K, V>>,
    children: Block<Idx<Node<K, V>>>,
    adhash: u64,
}

// InnerParts contains only indices (Copy) and primitives — no K/V data, so
// the impls carry no `K: Clone, V: Clone` bounds.

impl<K, V> Clone for InnerParts<K, V> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<K, V> Copy for InnerParts<K, V> {}

/// Bookkeeping of the removed entry, threaded through every successful
/// outcome unchanged.
struct Removal<V> {
    adhash_delta: u64,
    value: V,
}

/// Surviving entry handed upward for inlining by the caller.
struct Promotion<K, V> {
    entry_idx: Idx<Entry<K, V>>,
    contribution: u64,
}

// Promotion contains only an index (Copy) and a primitive — no K/V data, so
// the impls carry no `K: Clone, V: Clone` bounds.

impl<K, V> Clone for Promotion<K, V> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<K, V> Copy for Promotion<K, V> {}

/// Removes `key` from the subtree rooted at `node_idx`.
pub fn remove_recursive<K, V, S>(
    store: &mut S,
    node_idx: Idx<Node<K, V>>,
    route_hash: u64,
    key: &K,
    shift: u32,
) -> RemoveOutcome<K, V>
where
    K: Hash + Eq + Clone,
    V: Hash + Clone,
    S: ChampStore<K, V>,
{
    let mut ctx = RemoveCtx {
        store,
        route_hash,
        key,
    };
    remove_node(&mut ctx, node_idx, shift)
}

/// Materializes a promoted survivor as the new map root.
///
/// The root is the only place a single-entry node may exist — there is no
/// parent to inline into — and the root fragment position is depth zero.
pub fn promote_root<K, V, S>(
    store: &mut S,
    entry_idx: Idx<Entry<K, V>>,
    contribution: u64,
) -> Idx<Node<K, V>>
where
    K: Clone,
    V: Clone,
    S: ChampStore<K, V>,
{
    let entry = clone_entry(store, entry_idx);
    let bit = node::mask(node::fragment(entry.route_hash, 0));
    let data = store.alloc_entries([entry]);
    let children = store.alloc_children([]);
    store.tracer_mut().create_inner_node();
    store.alloc_node(Node::Inner {
        data_map: bit,
        node_map: 0,
        data,
        children,
        adhash: contribution,
    })
}

fn remove_node<K, V, S>(
    ctx: &mut RemoveCtx<'_, K, S>,
    node_idx: Idx<Node<K, V>>,
    shift: u32,
) -> RemoveOutcome<K, V>
where
    K: Hash + Eq + Clone,
    V: Hash + Clone,
    S: ChampStore<K, V>,
{
    ctx.store.tracer_mut().visit_node();
    let node = *ctx.store.get_node(node_idx);
    match node {
        Node::Inner {
            data_map,
            node_map,
            data,
            children,
            adhash,
        } => remove_from_inner(
            ctx,
            node_idx,
            InnerParts {
                data_map,
                node_map,
                data,
                children,
                adhash,
            },
            shift,
        ),
        Node::Collision {
            route_hash: node_hash,
            entries,
            adhash,
        } => remove_from_collision(ctx, node_idx, node_hash, entries, adhash, shift),
    }
}

// ---------------------------------------------------------------------------
// Inner node remove
// ---------------------------------------------------------------------------

fn remove_from_inner<K, V, S>(
    ctx: &mut RemoveCtx<'_, K, S>,
    idx: Idx<Node<K, V>>,
    parts: InnerParts<K, V>,
    shift: u32,
) -> RemoveOutcome<K, V>
where
    K: Hash + Eq + Clone,
    V: Hash + Clone,
    S: ChampStore<K, V>,
{
    debug_assert_eq!(
        parts.data.len(),
        bitmap_len(parts.data_map),
        "data bitmap/block mismatch"
    );
    debug_assert_eq!(
        parts.children.len(),
        bitmap_len(parts.node_map),
        "node bitmap/block mismatch"
    );
    let frag = node::fragment(ctx.route_hash, shift);
    let bit = node::mask(frag);

    if parts.data_map & bit != 0 {
        remove_own_entry(ctx, idx, parts, bit)
    } else if parts.node_map & bit != 0 {
        remove_from_child(ctx, idx, parts, shift, bit)
    } else {
        RemoveOutcome::NotFound
    }
}

/// Removes an inline entry of the node itself.
fn remove_own_entry<K, V, S>(
    ctx: &mut RemoveCtx<'_, K, S>,
    idx: Idx<Node<K, V>>,
    parts: InnerParts<K, V>,
    bit: u32,
) -> RemoveOutcome<K, V>
where
    K: Eq + Clone,
    V: Hash + Clone,
    S: ChampStore<K, V>,
{
    let pos = node::index(parts.data_map, bit);
    let existing_idx = node::block_index(parts.data, pos);
    let route_hash_matches = ctx.store.get_entry(existing_idx).route_hash == ctx.route_hash;
    ctx.store.tracer_mut().read_entry();
    let found = route_hash_matches && {
        ctx.store.tracer_mut().compare_key();
        ctx.store.get_entry(existing_idx).key == *ctx.key
    };

    if !found {
        return RemoveOutcome::NotFound;
    }

    ctx.store.tracer_mut().clone_value();
    let (removed_contrib, removed_val) = {
        let e = ctx.store.get_entry(node::block_index(parts.data, pos));
        (e.contribution, e.value.clone())
    };
    let removal = Removal {
        adhash_delta: removed_contrib,
        value: removed_val,
    };
    let new_data_map = parts.data_map & !bit;

    // Last entry, no children → the whole subtree vanishes.
    if new_data_map == 0 && parts.node_map == 0 {
        return removed_outcome(removal);
    }

    // Exactly one entry survives and there are no children: hand it upward
    // instead of allocating a single-entry node. The node held exactly two
    // contributions, so the survivor's one is recovered by subtraction.
    if parts.node_map == 0 && new_data_map.is_power_of_two() {
        let survivor_pos = node::index(parts.data_map, new_data_map);
        return promoted_outcome(
            Promotion {
                entry_idx: node::block_index(parts.data, survivor_pos),
                contribution: parts.adhash.wrapping_sub(removed_contrib),
            },
            removal,
        );
    }

    let entries = entries_removing(ctx.store, parts.data, pos);
    let new_data = ctx.store.alloc_entries(entries);
    ctx.store.tracer_mut().copy_entry_block();
    debug_assert!(
        new_data_map & parts.node_map == 0,
        "inner node bitmaps must be disjoint (data_map & node_map == 0)"
    );
    let node = ctx.store.patch_node(
        idx,
        Node::Inner {
            data_map: new_data_map,
            node_map: parts.node_map,
            data: new_data,
            children: parts.children,
            adhash: parts.adhash.wrapping_sub(removed_contrib),
        },
    );
    replaced_outcome(node, removal)
}

// ---------------------------------------------------------------------------
// Outcome constructors — flatten internal bundles into the public enum
// ---------------------------------------------------------------------------

fn removed_outcome<K, V>(removal: Removal<V>) -> RemoveOutcome<K, V> {
    RemoveOutcome::Removed {
        adhash_delta: removal.adhash_delta,
        removed_value: removal.value,
    }
}

fn promoted_outcome<K, V>(promotion: Promotion<K, V>, removal: Removal<V>) -> RemoveOutcome<K, V> {
    RemoveOutcome::Promoted {
        entry_idx: promotion.entry_idx,
        contribution: promotion.contribution,
        adhash_delta: removal.adhash_delta,
        removed_value: removal.value,
    }
}

fn replaced_outcome<K, V>(node: Idx<Node<K, V>>, removal: Removal<V>) -> RemoveOutcome<K, V> {
    RemoveOutcome::Replaced {
        node,
        adhash_delta: removal.adhash_delta,
        removed_value: removal.value,
    }
}
