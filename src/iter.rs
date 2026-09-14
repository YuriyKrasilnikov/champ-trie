//! Iterator types for CHAMP maps.

use std::fmt;

use safe_bump::Idx;

use crate::node::{self, Entry, Node};
use crate::store::ChampStore;

/// Iterator over references to key-value pairs in a [`ChampMap`](crate::ChampMap).
pub struct Iter<'a, K, V> {
    entries: Vec<(&'a K, &'a V)>,
    pos: usize,
}

impl<'a, K, V> Iter<'a, K, V> {
    /// Creates an iterator by collecting all live entries via DFS.
    pub(crate) fn new<S: ChampStore<K, V>>(store: &'a S, root: Option<Idx<Node<K, V>>>) -> Self {
        let mut entries = Vec::new();
        if let Some(idx) = root {
            collect(store, idx, &mut entries);
        }
        Self { entries, pos: 0 }
    }
}

impl<'a, K, V> Iterator for Iter<'a, K, V> {
    type Item = (&'a K, &'a V);

    fn next(&mut self) -> Option<Self::Item> {
        if self.pos < self.entries.len() {
            let item = self.entries[self.pos];
            self.pos += 1;
            Some(item)
        } else {
            None
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let remaining = self.entries.len() - self.pos;
        (remaining, Some(remaining))
    }
}

impl<K, V> ExactSizeIterator for Iter<'_, K, V> {}
impl<K, V> std::iter::FusedIterator for Iter<'_, K, V> {}

/// Prints the iterator's name and how many pairs remain.
///
/// This never inspects the remaining pairs themselves, so it works for `K`
/// or `V` types that do not implement [`Debug`](fmt::Debug).
impl<K, V> fmt::Debug for Iter<'_, K, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Iter")
            .field("remaining", &(self.entries.len() - self.pos))
            .finish()
    }
}

/// DFS collect all `(&K, &V)` from the subtree rooted at `node_idx`.
fn collect<'a, K, V, S: ChampStore<K, V>>(
    store: &'a S,
    node_idx: Idx<Node<K, V>>,
    out: &mut Vec<(&'a K, &'a V)>,
) {
    match *store.get_node(node_idx) {
        Node::Inner {
            data_map,
            node_map,
            data,
            children,
            ..
        } => {
            let data_len = usize::try_from(data_map.count_ones())
                .expect("a 32-bit population count is at most 32 and fits usize");
            let children_len = usize::try_from(node_map.count_ones())
                .expect("a 32-bit population count is at most 32 and fits usize");

            for i in 0..data_len {
                let e: &'a Entry<K, V> = store.get_entry(node::block_index(data, i));
                out.push((&e.key, &e.value));
            }

            for i in 0..children_len {
                let child = *store.get_child(node::block_index(children, i));
                collect(store, child, out);
            }
        }
        Node::Collision { entries, .. } => {
            for i in 0..entries.len() {
                let e: &'a Entry<K, V> = store.get_entry(node::block_index(entries, i));
                out.push((&e.key, &e.value));
            }
        }
    }
}
