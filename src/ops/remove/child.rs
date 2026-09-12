//! Folding a child's removal outcome into its parent node.

use std::hash::Hash;

use safe_bump::Idx;

use crate::node::{self, Node};
use crate::ops::blocks::{children_removing, clone_entry, entries_inserting, replace_child};
use crate::store::ChampStore;

use super::{
    InnerParts, Promotion, Removal, RemoveCtx, RemoveOutcome, promoted_outcome, remove_node,
    replaced_outcome,
};

/// Recurses into the child at `bit` and folds its outcome into this node.
pub fn remove_from_child<K, V, S>(
    ctx: &mut RemoveCtx<'_, K, S>,
    idx: Idx<Node<K, V>>,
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
            idx,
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
        } => repoint_child(
            ctx,
            idx,
            parts,
            child_pos,
            old_child,
            new_child,
            Removal {
                adhash_delta,
                value: removed_value,
            },
        ),
    }
}

/// Re-points the child at `child_pos` when the recursion moved it, and
/// rewrites this node with the child's `AdHash` change either way.
fn repoint_child<K, V, S>(
    ctx: &mut RemoveCtx<'_, K, S>,
    idx: Idx<Node<K, V>>,
    parts: InnerParts<K, V>,
    child_pos: usize,
    old_child: Idx<Node<K, V>>,
    new_child: Idx<Node<K, V>>,
    removal: Removal<V>,
) -> RemoveOutcome<K, V>
where
    S: ChampStore<K, V>,
{
    let children = if new_child == old_child {
        parts.children
    } else {
        replace_child(ctx.store, parts.children, child_pos, new_child)
    };
    debug_assert!(
        parts.data_map & parts.node_map == 0,
        "inner node bitmaps must be disjoint (data_map & node_map == 0)"
    );
    let node = ctx.store.patch_node(
        idx,
        Node::Inner {
            data_map: parts.data_map,
            node_map: parts.node_map,
            data: parts.data,
            children,
            adhash: parts.adhash.wrapping_sub(removal.adhash_delta),
        },
    );
    replaced_outcome(node, removal)
}

/// Absorbs a survivor promoted by the child at `bit`.
///
/// The survivor's routing fragment equals the removed key's fragment at this
/// depth — both lived in the same child — so it lands exactly on `bit`.
fn inline_promoted<K, V, S>(
    ctx: &mut RemoveCtx<'_, K, S>,
    idx: Idx<Node<K, V>>,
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

    // The dropped child's whole subtree — the survivor already cloned out
    // of it included — is unreachable once `child_pos` leaves the children
    // block below. Read while `parts.children` is still this operation's
    // untouched content; the shrunk replacement does not reveal this by
    // comparison, since a reused block's write is only planned, not yet
    // applied.
    let dropped_child = *ctx
        .store
        .get_child(node::block_index(parts.children, child_pos));
    ctx.store.mark_dead_subtree(dropped_child);

    let data_insert_at = node::index(new_data_map, bit);
    let entries = entries_inserting(ctx.store, parts.data, data_insert_at, survivor);
    let children = children_removing(ctx.store, parts.children, child_pos);

    let new_data = ctx.store.alloc_entries(entries);
    let new_children = ctx.store.alloc_children(children);
    {
        let t = ctx.store.tracer_mut();
        t.copy_entry_block();
        t.copy_child_block();
    }
    debug_assert!(
        new_data_map & new_node_map == 0,
        "inner node bitmaps must be disjoint (data_map & node_map == 0)"
    );
    let node = ctx.store.patch_node(
        idx,
        Node::Inner {
            data_map: new_data_map,
            node_map: new_node_map,
            data: new_data,
            children: new_children,
            adhash: parts.adhash.wrapping_sub(removal.adhash_delta),
        },
    );
    replaced_outcome(node, removal)
}
