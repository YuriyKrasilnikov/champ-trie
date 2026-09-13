//! Merging a batch into a full-hash collision node.

use std::hash::Hash;

use safe_bump::{Block, Idx};

use crate::node::{self, Entry, Node};
use crate::ops::blocks::{clone_entry, replace_entries};
use crate::store::ChampStore;

use super::{BatchMergeOutcome, MergeCtx};

/// Merges a non-empty batch bucket into a full-hash collision node.
///
/// `incoming` carries this bucket's own entries, on loan from `ctx` for this
/// call; each old position is checked against whatever remains of it, and a
/// match is [`Vec::swap_remove`]d in place — order among the still-unmatched
/// candidates does not matter, since every one of them carries a distinct
/// key. Whatever is left once every old position has been checked is exactly
/// the bucket's own additions to this node. Every scratch buffer this merge
/// uses comes from `ctx`, on loan for the whole operation, so a full-hash
/// collision never allocates its own working storage.
pub fn merge_collision<K, V, S>(
    store: &mut S,
    idx: Idx<Node<K, V>>,
    node_hash: u64,
    old_entries: Block<Entry<K, V>>,
    adhash: u64,
    incoming: &mut Vec<Entry<K, V>>,
    ctx: &mut MergeCtx<K, V>,
) -> BatchMergeOutcome<K, V>
where
    K: Eq + Clone,
    V: Hash + Clone,
    S: ChampStore<K, V>,
{
    debug_assert!(incoming.iter().all(|entry| entry.route_hash == node_hash));
    let len = old_entries.len();
    let mut adhash_delta = 0_u64;

    let matched = ctx.collision_changes_mut();
    debug_assert!(
        matched.is_empty(),
        "collision scratch starts each merge empty"
    );
    for old_position in 0..len {
        let old_entry_idx = node::block_index(old_entries, old_position);
        let old_contribution = store.get_entry(old_entry_idx).contribution;
        store.tracer_mut().read_entry();
        let mut matched_at = None;
        for (candidate_index, candidate) in incoming.iter().enumerate() {
            store.tracer_mut().compare_key();
            let old_entry = store.get_entry(old_entry_idx);
            if candidate.route_hash == old_entry.route_hash && candidate.key == old_entry.key {
                matched_at = Some(candidate_index);
                break;
            }
        }
        let Some(candidate_index) = matched_at else {
            continue;
        };
        let entry = incoming.swap_remove(candidate_index);
        adhash_delta = adhash_delta.wrapping_add(entry.contribution.wrapping_sub(old_contribution));
        matched.push((old_position, entry));
    }

    let added = incoming.len();
    for entry in incoming.iter() {
        adhash_delta = adhash_delta.wrapping_add(entry.contribution);
    }

    // A collision node only grows when the batch carries a key absent from
    // it; whenever it stays the same length, one `replace_entries` call
    // places every replaced position instead of rebuilding the whole block.
    let (entries, changed) = if incoming.is_empty() {
        let matched = ctx.collision_changes_mut();
        replace_entries(store, old_entries, matched.drain(..))
    } else {
        let _serialized_len =
            u32::try_from(len + added).expect("collision node length exceeds u32 capacity");
        store.tracer_mut().copy_entry_block();
        let (matched, rebuilt) = ctx.collision_scratch_mut();
        debug_assert!(
            rebuilt.is_empty(),
            "collision scratch starts each merge empty"
        );
        let mut matched = matched.drain(..).peekable();
        for old_position in 0..len {
            let entry = match matched.next_if(|&(pos, _)| pos == old_position) {
                Some((_, entry)) => entry,
                None => clone_entry(store, node::block_index(old_entries, old_position)),
            };
            rebuilt.push(entry);
        }
        rebuilt.append(incoming);
        (store.alloc_entries(rebuilt.drain(..)), true)
    };

    if !changed && adhash_delta == 0 {
        return BatchMergeOutcome {
            node: idx,
            added,
            adhash_delta,
        };
    }

    let node = store.patch_node(
        idx,
        Node::Collision {
            route_hash: node_hash,
            entries,
            adhash: adhash.wrapping_add(adhash_delta),
        },
    );

    BatchMergeOutcome {
        node,
        added,
        adhash_delta,
    }
}
