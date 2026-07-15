//! Lookup operation — traverses the trie to find a key.

use safe_bump::Idx;

use crate::node::{self, Node};
use crate::store::ChampStore;

/// Observer shared by the production lookup and regression tests.
///
/// `NoLookupObserver` is zero-sized, and the private generic traversal is
/// monomorphized so production lookup does not carry a dynamic callback.
trait LookupObserver {
    fn visit_node(&mut self) {}
    fn read_entry(&mut self) {}
    fn read_child(&mut self) {}
    fn compare_key(&mut self) {}
}

struct NoLookupObserver;

impl LookupObserver for NoLookupObserver {}

/// Exact structural work performed by one lookup.
#[cfg(test)]
#[derive(Debug, Default, Clone, Copy, Eq, PartialEq)]
pub struct LookupWork {
    pub visit_node: u64,
    pub read_entry: u64,
    pub read_child: u64,
    pub compare_key: u64,
}

#[cfg(test)]
impl LookupObserver for LookupWork {
    fn visit_node(&mut self) {
        self.visit_node = self
            .visit_node
            .checked_add(1)
            .expect("lookup node counter overflow");
    }

    fn read_entry(&mut self) {
        self.read_entry = self
            .read_entry
            .checked_add(1)
            .expect("lookup entry counter overflow");
    }

    fn read_child(&mut self) {
        self.read_child = self
            .read_child
            .checked_add(1)
            .expect("lookup child counter overflow");
    }

    fn compare_key(&mut self) {
        self.compare_key = self
            .compare_key
            .checked_add(1)
            .expect("lookup comparison counter overflow");
    }
}

/// Searches for `key` in the subtree rooted at `node_idx`.
///
/// Returns a reference to the value if found.
pub fn get_recursive<'a, K, V, S>(
    store: &'a S,
    node_idx: Idx<Node<K, V>>,
    route_hash: u64,
    key: &K,
    shift: u32,
) -> Option<&'a V>
where
    K: Eq + 'a,
    V: 'a,
    S: ChampStore<K, V>,
{
    let mut observer = NoLookupObserver;
    get_recursive_observed(store, node_idx, route_hash, key, shift, &mut observer)
}

/// Runs the production lookup while returning its exact traversal counters.
/// Keeping the observer inside the shared traversal prevents regression tests
/// from drifting into a second lookup implementation.
#[cfg(test)]
pub fn get_recursive_with_work<'a, K, V, S>(
    store: &'a S,
    node_idx: Idx<Node<K, V>>,
    route_hash: u64,
    key: &K,
    shift: u32,
) -> (Option<&'a V>, LookupWork)
where
    K: Eq + 'a,
    V: 'a,
    S: ChampStore<K, V>,
{
    let mut work = LookupWork::default();
    let value = get_recursive_observed(store, node_idx, route_hash, key, shift, &mut work);
    (value, work)
}

fn get_recursive_observed<'a, K, V, S, O>(
    store: &'a S,
    node_idx: Idx<Node<K, V>>,
    route_hash: u64,
    key: &K,
    shift: u32,
    observer: &mut O,
) -> Option<&'a V>
where
    K: Eq + 'a,
    V: 'a,
    S: ChampStore<K, V>,
    O: LookupObserver,
{
    observer.visit_node();
    match *store.get_node(node_idx) {
        Node::Inner {
            data_map,
            node_map,
            data,
            children,
            ..
        } => {
            let frag = node::fragment(route_hash, shift);
            let bit = node::mask(frag);

            if data_map & bit != 0 {
                // Position has an inline entry.
                let idx = node::index(data_map, bit);
                let entry = store.get_entry(node::block_index(data, idx));
                observer.read_entry();
                let route_matches = entry.route_hash == route_hash;
                if route_matches {
                    observer.compare_key();
                }
                if route_matches && entry.key == *key {
                    Some(&entry.value)
                } else {
                    None
                }
            } else if node_map & bit != 0 {
                // Position has a child subtree — recurse.
                let idx = node::index(node_map, bit);
                let child_idx = *store.get_child(node::block_index(children, idx));
                observer.read_child();
                get_recursive_observed(
                    store,
                    child_idx,
                    route_hash,
                    key,
                    node::next_shift(shift),
                    observer,
                )
            } else {
                // Position is empty.
                None
            }
        }
        Node::Collision {
            route_hash: node_hash,
            entries,
            ..
        } => {
            if route_hash != node_hash {
                return None;
            }
            // Linear search through collision entries.
            for i in 0..entries.len() {
                let entry = store.get_entry(node::block_index(entries, i));
                observer.read_entry();
                observer.compare_key();
                if entry.key == *key {
                    return Some(&entry.value);
                }
            }
            None
        }
    }
}

/// Returns whether the live subtree contains a full-hash collision node.
#[cfg(test)]
#[must_use]
pub fn contains_collision_node<K, V, S>(store: &S, node_idx: Idx<Node<K, V>>) -> bool
where
    S: ChampStore<K, V>,
{
    match *store.get_node(node_idx) {
        Node::Collision { .. } => true,
        Node::Inner {
            node_map, children, ..
        } => {
            let child_count =
                usize::try_from(node_map.count_ones()).expect("bitmap population count fits usize");
            (0..child_count).any(|offset| {
                let child = *store.get_child(node::block_index(children, offset));
                contains_collision_node(store, child)
            })
        }
    }
}
