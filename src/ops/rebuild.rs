//! Whole-map rebuild operation for explicit compaction.

use std::hash::Hash;

use safe_bump::Idx;

use crate::node::{self, Entry, Node};
use crate::ops::bulk::{self, PreparedBuildInput};
use crate::ops::tree_builder::PreparedEntry;
use crate::store::ChampStore;

/// Prepares merged contents for a whole-map rebuild before storage is reset.
///
/// Returns `None` only for a pristine empty map with an empty input iterator.
/// Any retained arena allocation or any live/incoming entry returns `Some`, so
/// the caller can perform compaction by resetting storage and rebuilding from
/// the prepared contents. Every live entry seeds the preparation with the
/// route hash and the `AdHash` contribution it already holds, so the rebuild
/// asks user `Hash` for nothing it stores. The live-tree DFS records one
/// `visit_node` per node, one `read_entry` per entry, and one `read_child`
/// per traversed child edge; unlike the public reference iterator,
/// preparation is part of the measured mutation and must expose all of its
/// existing-structure reads.
pub fn prepare_rebuild_input<K, V, S, I>(
    store: &mut S,
    root: Option<Idx<Node<K, V>>>,
    iter: I,
) -> Option<PreparedBuildInput<K, V>>
where
    K: Hash + Eq + Clone,
    V: Hash + Clone,
    S: ChampStore<K, V>,
    I: IntoIterator<Item = (K, V)>,
{
    let incoming: Vec<(K, V)> = iter.into_iter().collect();
    if root.is_none() && incoming.is_empty() && arena_total(store.arena_len()) == 0 {
        return None;
    }

    let mut live = Vec::new();
    if let Some(root) = root {
        collect_live_entries(store, root, &mut live);
    }

    Some(bulk::prepare_entries(store, live, incoming))
}

/// Walks the live tree, taking each entry's key and value by clone and its
/// route hash and `AdHash` contribution as the entry already holds them, in
/// the order the walk reaches them.
fn collect_live_entries<K, V, S>(
    store: &mut S,
    node_idx: Idx<Node<K, V>>,
    out: &mut Vec<PreparedEntry<K, V>>,
) where
    K: Clone,
    V: Clone,
    S: ChampStore<K, V>,
{
    store.tracer_mut().visit_node();
    match *store.get_node(node_idx) {
        Node::Inner {
            data_map,
            node_map,
            data,
            children,
            ..
        } => {
            let data_len = usize::try_from(data_map.count_ones())
                .expect("a 32-bit population count fits usize");
            let children_len = usize::try_from(node_map.count_ones())
                .expect("a 32-bit population count fits usize");

            for position in 0..data_len {
                store.tracer_mut().read_entry();
                store.tracer_mut().create_entry();
                let entry: &Entry<K, V> = store.get_entry(node::block_index(data, position));
                out.push(prepared_from_live(entry, out.len()));
            }
            for position in 0..children_len {
                store.tracer_mut().read_child();
                let child = *store.get_child(node::block_index(children, position));
                collect_live_entries(store, child, out);
            }
        }
        Node::Collision { entries, .. } => {
            for position in 0..entries.len() {
                store.tracer_mut().read_entry();
                store.tracer_mut().create_entry();
                let entry: &Entry<K, V> = store.get_entry(node::block_index(entries, position));
                out.push(prepared_from_live(entry, out.len()));
            }
        }
    }
}

/// Clones one live entry's key and value into the prepared form, keeping the
/// route hash and contribution the stored entry carries and taking the place
/// `arrival` gives it.
fn prepared_from_live<K: Clone, V: Clone>(
    entry: &Entry<K, V>,
    arrival: usize,
) -> PreparedEntry<K, V> {
    PreparedEntry {
        route_hash: entry.route_hash,
        key: entry.key.clone(),
        value: entry.value.clone(),
        contribution: entry.contribution,
        arrival: u32::try_from(arrival).expect("a live entry count fits u32"),
    }
}

fn arena_total(len: (usize, usize, usize)) -> usize {
    len.0
        .checked_add(len.1)
        .and_then(|partial| partial.checked_add(len.2))
        .expect("combined arena lengths must fit usize")
}
