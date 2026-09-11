//! Merging a batch into a full-hash collision node.

use std::hash::Hash;

use safe_bump::{Block, Idx};

use crate::node::{self, Entry, Node};
use crate::ops::blocks::{clone_entry, replace_entry};
use crate::ops::tree_builder::PreparedEntry;
use crate::store::ChampStore;

use super::BatchMergeOutcome;

/// Merges a non-empty batch bucket into a full-hash collision node.
pub fn merge_collision<K, V, S>(
    store: &mut S,
    idx: Idx<Node<K, V>>,
    node_hash: u64,
    old_entries: Block<Entry<K, V>>,
    adhash: u64,
    incoming: Vec<PreparedEntry<K, V>>,
) -> BatchMergeOutcome<K, V>
where
    K: Eq + Clone,
    V: Hash + Clone,
    S: ChampStore<K, V>,
{
    debug_assert!(incoming.iter().all(|entry| entry.route_hash == node_hash));
    let len = old_entries.len();
    let mut pending: Vec<Option<PreparedEntry<K, V>>> = incoming.into_iter().map(Some).collect();
    let mut replacements: Vec<Option<PreparedEntry<K, V>>> = (0..len).map(|_| None).collect();
    let mut adhash_delta = 0_u64;

    for (i, replacement_slot) in replacements.iter_mut().enumerate() {
        let old_entry_idx = node::block_index(old_entries, i);
        let old_contribution = store.get_entry(old_entry_idx).contribution;
        store.tracer_mut().read_entry();
        let mut replacement = None;
        for (pending_idx, entry) in pending.iter_mut().enumerate() {
            let Some(candidate) = entry.as_ref() else {
                continue;
            };
            let matches_old = {
                let old_entry = store.get_entry(old_entry_idx);
                candidate.route_hash == old_entry.route_hash && candidate.key == old_entry.key
            };
            store.tracer_mut().compare_key();
            if matches_old {
                replacement = Some(pending_idx);
                break;
            }
        }

        if let Some(pending_idx) = replacement {
            let entry = pending[pending_idx].take().expect("replacement entry");
            adhash_delta =
                adhash_delta.wrapping_add(entry.contribution.wrapping_sub(old_contribution));
            *replacement_slot = Some(entry);
        }
    }

    let new_entries: Vec<PreparedEntry<K, V>> = pending.into_iter().flatten().collect();
    let added = new_entries.len();
    for entry in &new_entries {
        adhash_delta = adhash_delta.wrapping_add(entry.contribution);
    }

    // A collision node only grows when the batch carries a key absent from
    // it; whenever it stays the same length, every replaced position is
    // patched in place instead of rebuilding the whole block.
    let (entries, changed) = if new_entries.is_empty() {
        let mut block = old_entries;
        let mut changed = false;
        for (i, replacement) in replacements.into_iter().enumerate() {
            if let Some(entry) = replacement {
                block = replace_entry(store, block, i, entry.into_entry());
                changed = true;
            }
        }
        (block, changed)
    } else {
        let mut merged = Vec::with_capacity(len + added);
        for (i, replacement) in replacements.into_iter().enumerate() {
            match replacement {
                Some(entry) => merged.push(entry.into_entry()),
                None => merged.push(clone_entry(store, node::block_index(old_entries, i))),
            }
        }
        merged.extend(new_entries.into_iter().map(PreparedEntry::into_entry));
        let _serialized_len =
            u32::try_from(merged.len()).expect("collision node length exceeds u32 capacity");
        store.tracer_mut().copy_entry_block();
        (store.alloc_entries(merged), true)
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
