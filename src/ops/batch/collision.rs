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
/// call, in the order they arrived in. Each old position is checked against
/// the candidates that have not matched an earlier one, and a match moves to
/// the front of `incoming`, behind the matches of the older positions and
/// ahead of every candidate still unmatched, which keep their arrival order
/// among themselves. Once every old position has been checked, `incoming`
/// therefore holds the entries that overwrite an old position, in that
/// position's order, followed by exactly the bucket's own additions to this
/// node, in arrival order — which is where the node appends them, so the
/// bucket reads back as a sequence of inserts would leave it.
///
/// Every scratch buffer this merge uses comes from `ctx`, on loan for the
/// whole operation, so a full-hash collision never allocates its own working
/// storage.
///
/// The node's old entries hold each key at most once too — every path that
/// builds or extends a bucket leaves them that way — so a given key matches
/// at most one old position.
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

    let matched = ctx.collision_matched_mut();
    debug_assert!(
        matched.is_empty(),
        "collision scratch starts each merge empty"
    );
    let mut overwrites = 0_usize;
    for old_position in 0..len {
        let old_entry_idx = node::block_index(old_entries, old_position);
        let old_contribution = store.get_entry(old_entry_idx).contribution;
        store.tracer_mut().read_entry();
        let mut matched_at = None;
        for (offset, candidate) in incoming[overwrites..].iter().enumerate() {
            store.tracer_mut().compare_key();
            let old_entry = store.get_entry(old_entry_idx);
            if candidate.route_hash == old_entry.route_hash && candidate.key == old_entry.key {
                matched_at = Some(overwrites + offset);
                break;
            }
        }
        let Some(candidate_index) = matched_at else {
            continue;
        };
        incoming[overwrites..=candidate_index].rotate_right(1);
        let contribution = incoming[overwrites].contribution;
        adhash_delta = adhash_delta.wrapping_add(contribution.wrapping_sub(old_contribution));
        matched.push(u32::try_from(old_position).expect("collision node length fits u32"));
        overwrites += 1;
    }

    let added = incoming.len() - overwrites;
    for entry in &incoming[overwrites..] {
        adhash_delta = adhash_delta.wrapping_add(entry.contribution);
    }

    // A collision node only grows when the batch carries a key absent from
    // it; whenever it stays the same length, one `replace_entries` call
    // places every replaced position instead of rebuilding the whole block.
    let (entries, changed) = if added == 0 {
        let matched = ctx.collision_matched_mut();
        let places = matched.drain(..).map(old_position).zip(incoming.drain(..));
        replace_entries(store, old_entries, places)
    } else {
        let _serialized_len =
            u32::try_from(len + added).expect("collision node length exceeds u32 capacity");
        store.tracer_mut().copy_entry_block();
        let (matched, rebuilt) = ctx.collision_scratch_mut();
        debug_assert!(
            rebuilt.is_empty(),
            "collision scratch starts each merge empty"
        );
        {
            let mut places = matched
                .drain(..)
                .map(old_position)
                .zip(incoming.drain(..overwrites))
                .peekable();
            for position in 0..len {
                let entry = match places.next_if(|&(matched, _)| matched == position) {
                    Some((_, entry)) => entry,
                    None => clone_entry(store, node::block_index(old_entries, position)),
                };
                rebuilt.push(entry);
            }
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

/// Widens a recorded old position back to an offset in the node's block.
fn old_position(position: u32) -> usize {
    usize::try_from(position).expect("a u32 collision position fits usize")
}
