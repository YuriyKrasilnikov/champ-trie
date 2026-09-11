//! Removal from a full-hash collision node.

use std::hash::Hash;

use safe_bump::{Block, Idx};

use crate::node::{self, Entry, Node};
use crate::ops::blocks::entries_removing;
use crate::store::ChampStore;

use super::{Promotion, Removal, RemoveCtx, RemoveOutcome, promoted_outcome, replaced_outcome};

pub fn remove_from_collision<K, V, S>(
    ctx: &mut RemoveCtx<'_, K, S>,
    idx: Idx<Node<K, V>>,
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

        ctx.store.tracer_mut().clone_value();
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

        let replacement = entries_removing(ctx.store, entries, i);
        let new_entries = ctx.store.alloc_entries(replacement);
        ctx.store.tracer_mut().copy_entry_block();
        let node = ctx.store.patch_node(
            idx,
            Node::Collision {
                route_hash: node_hash,
                entries: new_entries,
                adhash: adhash.wrapping_sub(removed_contrib),
            },
        );
        return replaced_outcome(node, removal);
    }

    RemoveOutcome::NotFound
}
