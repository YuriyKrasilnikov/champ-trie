//! Removal operation — COW path-copy delete with canonical inlining.
//!
//! A successful removal follows a trichotomy: the subtree becomes empty
//! (`Removed`), collapses to a single surviving entry that the caller inlines
//! directly (`Promoted`), or is replaced by a COW-copied node (`Replaced`).
//! Promotion never allocates a single-entry node: canonical CHAMP keeps a
//! singleton bucket inline in its parent, so the survivor travels up the call
//! stack as an arena index until a parent with other content absorbs it — or
//! until the map root, which has no parent, materializes it.

use std::hash::Hash;

use safe_bump::{Block, Idx};

use crate::node::{self, Entry, Node};
use crate::store::ChampStore;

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
    /// Key was removed and the subtree was replaced by a COW-copied node.
    Replaced {
        /// New root of the modified subtree.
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

/// Field copy of an inner node taken before COW rebuilding.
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

/// Removes `key` from the subtree rooted at `node_idx` via COW path-copy.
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
    store.tracer_mut().create_entry();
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
        } => remove_from_collision(ctx, node_hash, entries, adhash, shift),
    }
}

// ---------------------------------------------------------------------------
// Inner node remove
// ---------------------------------------------------------------------------

fn remove_from_inner<K, V, S>(
    ctx: &mut RemoveCtx<'_, K, S>,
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
        remove_own_entry(ctx, parts, bit)
    } else if parts.node_map & bit != 0 {
        remove_from_child(ctx, parts, shift, bit)
    } else {
        RemoveOutcome::NotFound
    }
}

/// Removes an inline entry of the node itself.
fn remove_own_entry<K, V, S>(
    ctx: &mut RemoveCtx<'_, K, S>,
    parts: InnerParts<K, V>,
    bit: u32,
) -> RemoveOutcome<K, V>
where
    K: Eq + Clone,
    V: Hash + Clone,
    S: ChampStore<K, V>,
{
    let pos = node::index(parts.data_map, bit);
    let found = {
        let e = ctx.store.get_entry(node::block_index(parts.data, pos));
        e.route_hash == ctx.route_hash && e.key == *ctx.key
    };
    {
        let t = ctx.store.tracer_mut();
        t.read_entry();
        t.compare_key();
    }

    if !found {
        return RemoveOutcome::NotFound;
    }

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

    let entries = build_entries_removing(ctx.store, parts.data, pos);
    let new_data = ctx.store.alloc_entries(entries);
    {
        let t = ctx.store.tracer_mut();
        t.copy_entry_block();
        t.copy_node();
        t.create_inner_node();
    }
    debug_assert!(
        new_data_map & parts.node_map == 0,
        "inner node bitmaps must be disjoint (data_map & node_map == 0)"
    );
    let new_node = ctx.store.alloc_node(Node::Inner {
        data_map: new_data_map,
        node_map: parts.node_map,
        data: new_data,
        children: parts.children,
        adhash: parts.adhash.wrapping_sub(removed_contrib),
    });
    replaced_outcome(new_node, removal)
}

/// Recurses into the child at `bit` and folds its outcome into this node.
fn remove_from_child<K, V, S>(
    ctx: &mut RemoveCtx<'_, K, S>,
    parts: InnerParts<K, V>,
    shift: u32,
    bit: u32,
) -> RemoveOutcome<K, V>
where
    K: Hash + Eq + Clone,
    V: Hash + Clone,
    S: ChampStore<K, V>,
{
    let child_pos = node::index(parts.node_map, bit);
    let old_child = *ctx
        .store
        .get_child(node::block_index(parts.children, child_pos));
    ctx.store.tracer_mut().read_child();

    match remove_node(ctx, old_child, node::next_shift(shift)) {
        RemoveOutcome::NotFound => RemoveOutcome::NotFound,
        // Canonical CHAMP never stores a one-entry subtree behind a child
        // pointer: singleton buckets are inline in their parent.  Therefore
        // removing one entry from a child can promote a survivor or replace
        // the child, but cannot empty it.  Treat a violation as corrupted
        // internal shape instead of carrying an unreachable repair path in
        // the normal state machine.
        RemoveOutcome::Removed { .. } => {
            unreachable!("canonical CHAMP child cannot become empty")
        }
        RemoveOutcome::Promoted {
            entry_idx,
            contribution,
            adhash_delta,
            removed_value,
        } => inline_promoted(
            ctx,
            parts,
            bit,
            child_pos,
            Promotion {
                entry_idx,
                contribution,
            },
            Removal {
                adhash_delta,
                value: removed_value,
            },
        ),
        RemoveOutcome::Replaced {
            node: new_child,
            adhash_delta,
            removed_value,
        } => replace_child(
            ctx,
            parts,
            child_pos,
            new_child,
            Removal {
                adhash_delta,
                value: removed_value,
            },
        ),
    }
}

/// Swaps the pointer of a child that was COW-replaced.
fn replace_child<K, V, S>(
    ctx: &mut RemoveCtx<'_, K, S>,
    parts: InnerParts<K, V>,
    child_pos: usize,
    new_child: Idx<Node<K, V>>,
    removal: Removal<V>,
) -> RemoveOutcome<K, V>
where
    S: ChampStore<K, V>,
{
    let children = build_children_replacing(ctx.store, parts.children, child_pos, new_child);
    let new_children = ctx.store.alloc_children(children);
    {
        let t = ctx.store.tracer_mut();
        t.copy_child_block();
        t.copy_node();
        t.create_inner_node();
    }
    debug_assert!(
        parts.data_map & parts.node_map == 0,
        "inner node bitmaps must be disjoint (data_map & node_map == 0)"
    );
    let new_node = ctx.store.alloc_node(Node::Inner {
        data_map: parts.data_map,
        node_map: parts.node_map,
        data: parts.data,
        children: new_children,
        adhash: parts.adhash.wrapping_sub(removal.adhash_delta),
    });
    replaced_outcome(new_node, removal)
}

/// Absorbs a survivor promoted by the child at `bit`.
///
/// The survivor's routing fragment equals the removed key's fragment at this
/// depth — both lived in the same child — so it lands exactly on `bit`.
fn inline_promoted<K, V, S>(
    ctx: &mut RemoveCtx<'_, K, S>,
    parts: InnerParts<K, V>,
    bit: u32,
    child_pos: usize,
    promotion: Promotion<K, V>,
    removal: Removal<V>,
) -> RemoveOutcome<K, V>
where
    K: Clone,
    V: Clone,
    S: ChampStore<K, V>,
{
    let new_data_map = node::with_disjoint_bit(parts.data_map, bit);
    let new_node_map = parts.node_map & !bit;

    // The survivor is this node's only remaining content: keep promoting
    // instead of materializing a chain of singleton nodes.
    if new_node_map == 0 && new_data_map.is_power_of_two() {
        return promoted_outcome(promotion, removal);
    }

    let survivor = clone_entry(ctx.store, promotion.entry_idx);
    ctx.store.tracer_mut().create_entry();

    let data_insert_at = node::index(new_data_map, bit);
    let entries = build_entries_inserting(ctx.store, parts.data, data_insert_at, survivor);
    let children = build_children_removing(ctx.store, parts.children, child_pos);

    let new_data = ctx.store.alloc_entries(entries);
    let new_children = ctx.store.alloc_children(children);
    {
        let t = ctx.store.tracer_mut();
        t.copy_entry_block();
        t.copy_child_block();
        t.copy_node();
        t.create_inner_node();
    }
    debug_assert!(
        new_data_map & new_node_map == 0,
        "inner node bitmaps must be disjoint (data_map & node_map == 0)"
    );
    let new_node = ctx.store.alloc_node(Node::Inner {
        data_map: new_data_map,
        node_map: new_node_map,
        data: new_data,
        children: new_children,
        adhash: parts.adhash.wrapping_sub(removal.adhash_delta),
    });
    replaced_outcome(new_node, removal)
}

// ---------------------------------------------------------------------------
// Collision node remove
// ---------------------------------------------------------------------------

fn remove_from_collision<K, V, S>(
    ctx: &mut RemoveCtx<'_, K, S>,
    node_hash: u64,
    entries: Block<Entry<K, V>>,
    adhash: u64,
    shift: u32,
) -> RemoveOutcome<K, V>
where
    K: Eq + Clone,
    V: Hash + Clone,
    S: ChampStore<K, V>,
{
    // Collision nodes hang strictly below the deepest fragment level; a
    // shallower visit means the trie shape is corrupt.
    debug_assert!(
        shift > node::MAX_SHIFT,
        "collision node visited at shift {shift} (expected > MAX_SHIFT)"
    );
    if ctx.route_hash != node_hash {
        return RemoveOutcome::NotFound;
    }

    let len = entries.len();
    for i in 0..len {
        let found = {
            let e = ctx.store.get_entry(node::block_index(entries, i));
            e.key == *ctx.key
        };
        {
            let t = ctx.store.tracer_mut();
            t.read_entry();
            t.compare_key();
        }

        if !found {
            continue;
        }

        let (removed_contrib, removed_val) = {
            let e = ctx.store.get_entry(node::block_index(entries, i));
            (e.contribution, e.value.clone())
        };
        let removal = Removal {
            adhash_delta: removed_contrib,
            value: removed_val,
        };

        if len == 2 {
            // Two colliding entries collapse to one: hand the survivor
            // upward for inlining. The node held exactly two contributions,
            // so the survivor's one is recovered by subtraction.
            let other = 1 - i;
            return promoted_outcome(
                Promotion {
                    entry_idx: node::block_index(entries, other),
                    contribution: adhash.wrapping_sub(removed_contrib),
                },
                removal,
            );
        }

        let replacement = build_entries_removing(ctx.store, entries, i);
        let new_entries = ctx.store.alloc_entries(replacement);
        {
            let t = ctx.store.tracer_mut();
            t.copy_entry_block();
            t.copy_node();
            t.create_collision_node();
        }
        let new_node = ctx.store.alloc_node(Node::Collision {
            route_hash: node_hash,
            entries: new_entries,
            adhash: adhash.wrapping_sub(removed_contrib),
        });
        return replaced_outcome(new_node, removal);
    }

    RemoveOutcome::NotFound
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

// ---------------------------------------------------------------------------
// Helpers (shared with insert.rs via copy — small, private)
// ---------------------------------------------------------------------------

fn bitmap_len(bitmap: u32) -> usize {
    usize::try_from(bitmap.count_ones()).expect("popcount of u32 fits usize")
}

fn clone_entry<K: Clone, V: Clone, S: ChampStore<K, V>>(
    store: &S,
    idx: Idx<Entry<K, V>>,
) -> Entry<K, V> {
    let e = store.get_entry(idx);
    Entry {
        route_hash: e.route_hash,
        key: e.key.clone(),
        value: e.value.clone(),
        contribution: e.contribution,
    }
}

fn build_entries_inserting<K: Clone, V: Clone, S: ChampStore<K, V>>(
    store: &S,
    block: Block<Entry<K, V>>,
    at: usize,
    entry: Entry<K, V>,
) -> Vec<Entry<K, V>> {
    let len = block.len();
    assert!(
        at <= len,
        "insertion position must be inside entry block boundary"
    );
    let mut out = Vec::with_capacity(len + 1);
    for i in 0..at {
        out.push(clone_entry(store, node::block_index(block, i)));
    }
    out.push(entry);
    for i in at..len {
        out.push(clone_entry(store, node::block_index(block, i)));
    }
    out
}

fn build_entries_removing<K: Clone, V: Clone, S: ChampStore<K, V>>(
    store: &S,
    block: Block<Entry<K, V>>,
    at: usize,
) -> Vec<Entry<K, V>> {
    let len = block.len();
    assert!(at < len, "removal position must be inside entry block");
    let mut out = Vec::with_capacity(len - 1);
    for i in 0..len {
        if i != at {
            out.push(clone_entry(store, node::block_index(block, i)));
        }
    }
    out
}

fn build_children_replacing<K, V, S: ChampStore<K, V>>(
    store: &S,
    block: Block<Idx<Node<K, V>>>,
    at: usize,
    child: Idx<Node<K, V>>,
) -> Vec<Idx<Node<K, V>>> {
    let len = block.len();
    assert!(at < len, "replacement position must be inside child block");
    let mut out = Vec::with_capacity(len);
    for i in 0..at {
        out.push(*store.get_child(node::block_index(block, i)));
    }
    out.push(child);
    let after = at.checked_add(1).expect("valid child position plus one");
    for i in after..len {
        out.push(*store.get_child(node::block_index(block, i)));
    }
    out
}

fn build_children_removing<K, V, S: ChampStore<K, V>>(
    store: &S,
    block: Block<Idx<Node<K, V>>>,
    at: usize,
) -> Vec<Idx<Node<K, V>>> {
    let len = block.len();
    assert!(at < len, "removal position must be inside child block");
    let mut out = Vec::with_capacity(len - 1);
    for i in 0..len {
        if i != at {
            out.push(*store.get_child(node::block_index(block, i)));
        }
    }
    out
}
