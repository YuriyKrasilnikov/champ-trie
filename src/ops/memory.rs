//! Slot counts of the live trie.

use safe_bump::Idx;

use crate::memory::ArenaCounts;
use crate::node::{self, Node};
use crate::store::ChampStore;

/// Counts the nodes, entry slots and child slots reachable from `root`.
#[must_use]
pub fn live_counts<K, V, S>(store: &S, root: Option<Idx<Node<K, V>>>) -> ArenaCounts
where
    S: ChampStore<K, V>,
{
    let mut counts = ArenaCounts::default();
    if let Some(root) = root {
        count_node(store, root, &mut counts);
    }
    counts
}

fn count_node<K, V, S>(store: &S, idx: Idx<Node<K, V>>, counts: &mut ArenaCounts)
where
    S: ChampStore<K, V>,
{
    counts.nodes += 1;
    match *store.get_node(idx) {
        Node::Inner { data, children, .. } => {
            counts.entries += data.len();
            counts.children += children.len();
            for offset in 0..children.len() {
                let child = *store.get_child(node::block_index(children, offset));
                count_node(store, child, counts);
            }
        }
        Node::Collision { entries, .. } => {
            counts.entries += entries.len();
        }
    }
}

/// Node, entry and child slot positions reachable from `root`: the same
/// walk as [`live_counts`], collecting the positions themselves instead of
/// only their count, for checking that no position tracked elsewhere as
/// dead or free is also live.
#[cfg(test)]
#[must_use]
pub fn live_positions<K, V, S>(
    store: &S,
    root: Option<Idx<Node<K, V>>>,
) -> (
    std::collections::HashSet<usize>,
    std::collections::HashSet<usize>,
    std::collections::HashSet<usize>,
)
where
    S: ChampStore<K, V>,
{
    let mut nodes = std::collections::HashSet::new();
    let mut entries = std::collections::HashSet::new();
    let mut children = std::collections::HashSet::new();
    if let Some(root) = root {
        collect_node(store, root, &mut nodes, &mut entries, &mut children);
    }
    (nodes, entries, children)
}

#[cfg(test)]
fn collect_node<K, V, S>(
    store: &S,
    idx: Idx<Node<K, V>>,
    nodes: &mut std::collections::HashSet<usize>,
    entries: &mut std::collections::HashSet<usize>,
    children: &mut std::collections::HashSet<usize>,
) where
    S: ChampStore<K, V>,
{
    nodes.insert(idx.slot());
    match *store.get_node(idx) {
        Node::Inner {
            data,
            children: child_block,
            ..
        } => {
            if let Some(first) = data.first() {
                entries.extend(first.slot()..first.slot() + data.len());
            }
            if let Some(first) = child_block.first() {
                children.extend(first.slot()..first.slot() + child_block.len());
            }
            for offset in 0..child_block.len() {
                let child = *store.get_child(node::block_index(child_block, offset));
                collect_node(store, child, nodes, entries, children);
            }
        }
        Node::Collision { entries: block, .. } => {
            if let Some(first) = block.first() {
                entries.extend(first.slot()..first.slot() + block.len());
            }
        }
    }
}
