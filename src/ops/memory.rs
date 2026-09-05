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
