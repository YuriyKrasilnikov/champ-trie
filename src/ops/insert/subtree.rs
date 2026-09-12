//! Creation of the subtree that separates two entries colliding at a depth.

use std::cmp::Ordering;
use std::hash::Hash;

use safe_bump::Idx;

use crate::node::{self, Entry, Node};
use crate::store::ChampStore;

/// Creates a subtree from two entries that collide at the current depth.
///
/// Recursively descends until hash fragments differ, or creates a collision
/// node at `MAX_SHIFT`.
pub fn create_subtree<K, V, S>(
    store: &mut S,
    e1: Entry<K, V>,
    e2: Entry<K, V>,
    shift: u32,
) -> Idx<Node<K, V>>
where
    K: Hash + Clone,
    V: Hash + Clone,
    S: ChampStore<K, V>,
{
    store.tracer_mut().visit_node();
    if shift > node::MAX_SHIFT {
        assert_eq!(
            e1.route_hash, e2.route_hash,
            "terminal collision nodes require one shared full hash"
        );
        let route_hash = e1.route_hash;
        let c1 = e1.contribution;
        let c2 = e2.contribution;
        let entries = store.alloc_entries([e1, e2]);
        store.tracer_mut().create_collision_node();
        return store.alloc_node(Node::Collision {
            route_hash,
            entries,
            adhash: c1.wrapping_add(c2),
        });
    }

    let f1 = node::fragment(e1.route_hash, shift);
    let f2 = node::fragment(e2.route_hash, shift);

    let c1 = e1.contribution;
    let c2 = e2.contribution;
    let entries = match f1.cmp(&f2) {
        Ordering::Equal => {
            let child = create_subtree(store, e1, e2, node::next_shift(shift));
            // The child holds exactly these two entries however deep the
            // split went, so its `AdHash` is their sum regardless — reading
            // it back would also see a reused slot's dead content before
            // its planned write lands.
            let child_adhash = c1.wrapping_add(c2);
            store.tracer_mut().read_entry();
            let data = store.alloc_entries([]);
            let children = store.alloc_children([child]);
            store.tracer_mut().create_inner_node();
            return store.alloc_node(Node::Inner {
                data_map: 0,
                node_map: node::mask(f1),
                data,
                children,
                adhash: child_adhash,
            });
        }
        Ordering::Less => [e1, e2],
        Ordering::Greater => [e2, e1],
    };
    let data = store.alloc_entries(entries);
    let children = store.alloc_children([]);
    store.tracer_mut().create_inner_node();
    store.alloc_node(Node::Inner {
        data_map: node::with_disjoint_bit(node::mask(f1), node::mask(f2)),
        node_map: 0,
        data,
        children,
        adhash: c1.wrapping_add(c2),
    })
}
