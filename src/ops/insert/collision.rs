//! Insertion into a full-hash collision node.

use std::hash::Hash;

use safe_bump::{Block, Idx};

use crate::node::{self, Entry, Node};
use crate::ops::blocks::{clone_entry, replace_entry};
use crate::store::ChampStore;

use super::InsertOutcome;

pub fn insert_into_collision<K, V, S>(
    store: &mut S,
    idx: Idx<Node<K, V>>,
    node_hash: u64,
    entries_block: Block<Entry<K, V>>,
    adhash: u64,
    entry: Entry<K, V>,
) -> InsertOutcome<K, V>
where
    K: Hash + Eq + Clone,
    V: Hash + Clone,
    S: ChampStore<K, V>,
{
    let len = entries_block.len();

    // Search for existing key.
    for i in 0..len {
        let key_eq = {
            let e = store.get_entry(node::block_index(entries_block, i));
            e.key == entry.key
        };
        {
            let t = store.tracer_mut();
            t.read_entry();
            t.compare_key();
        }
        if key_eq {
            let (old_contrib, old_val) = {
                let e = store.get_entry(node::block_index(entries_block, i));
                (e.contribution, e.value.clone())
            };
            store.tracer_mut().clone_value();
            let delta = entry.contribution.wrapping_sub(old_contrib);
            let entries = replace_entry(store, entries_block, i, entry);
            let node = store.patch_node(
                idx,
                Node::Collision {
                    route_hash: node_hash,
                    entries,
                    adhash: adhash.wrapping_add(delta),
                },
            );
            return InsertOutcome {
                node,
                adhash_delta: delta,
                old_value: Some(old_val),
            };
        }
    }

    // Key not found → append.
    let new_contrib = entry.contribution;
    let _new_len = len
        .checked_add(1)
        .and_then(|value| u32::try_from(value).ok())
        .expect("collision node length exceeds u32 capacity");
    let mut entries = Vec::with_capacity(len + 1);
    for i in 0..len {
        entries.push(clone_entry(store, node::block_index(entries_block, i)));
    }
    entries.push(entry);
    let new_entries = store.alloc_entries(entries);
    store.tracer_mut().copy_entry_block();
    let node = store.patch_node(
        idx,
        Node::Collision {
            route_hash: node_hash,
            entries: new_entries,
            adhash: adhash.wrapping_add(new_contrib),
        },
    );
    InsertOutcome {
        node,
        adhash_delta: new_contrib,
        old_value: None,
    }
}
