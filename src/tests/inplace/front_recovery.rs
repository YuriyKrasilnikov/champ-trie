//! Whether a rejected write plan leaves any reused scratch marked in a way
//! that spuriously rejects a later, legitimate plan over the same slot.

use std::panic::{AssertUnwindSafe, catch_unwind};

use crate::arena::ChampArena;
use crate::node::{self, Entry, Node};
use crate::ops::insert::{insert_root, prepare_entry};
use crate::store::ChampStore;

use super::keys;

#[test]
fn a_rejected_non_adjacent_entry_plan_leaves_slot_a_usable_afterward() {
    let mut store: ChampArena<u64, u64> = ChampArena::new();
    let mut root = None;
    for key in keys(64) {
        let entry = prepare_entry(&mut store, key, key);
        store.begin_operation();
        root = Some(insert_root(&mut store, root, entry).node);
        store.commit();
        store.end_write();
    }
    let root = root.expect("64 keys build a root");
    let (entry_a, entry_b) = match *store.get_node(root) {
        Node::Inner { data, .. } => {
            assert!(
                data.len() >= 2,
                "64 inserts leave at least two inline entries at the root"
            );
            (node::block_index(data, 0), node::block_index(data, 1))
        }
        Node::Collision { .. } => panic!("root unexpectedly a collision node"),
    };
    let stored_a = store.get_entry(entry_a);
    let (a_route_hash, a_key, a_value, a_contribution) = (
        stored_a.route_hash,
        stored_a.key,
        stored_a.value,
        stored_a.contribution,
    );
    let stored_b = store.get_entry(entry_b);
    let (b_route_hash, b_key, b_value, b_contribution) = (
        stored_b.route_hash,
        stored_b.key,
        stored_b.value,
        stored_b.contribution,
    );
    let write_a = || Entry {
        route_hash: a_route_hash,
        key: a_key,
        value: a_value,
        contribution: a_contribution,
    };
    let write_b = || Entry {
        route_hash: b_route_hash,
        key: b_key,
        value: b_value,
        contribution: b_contribution,
    };

    // (a, b, a): the middle write to an unrelated slot must not hide the
    // repeat of `a` from a scan that only compares adjacent targets.
    store.begin_operation();
    let _ = store.patch_entry(entry_a, write_a());
    let _ = store.patch_entry(entry_b, write_b());
    let _ = store.patch_entry(entry_a, write_a());
    let rejected = catch_unwind(AssertUnwindSafe(|| store.commit()));
    assert!(
        rejected.is_err(),
        "the plan repeating slot `a` around `b` is rejected"
    );
    store.discard_plan();

    // A later, unrelated legitimate plan writing only slot `a` must not be
    // spuriously rejected by whatever the rejected plan above left marked.
    store.begin_operation();
    let _ = store.patch_entry(entry_a, write_a());
    store.commit();
    store.end_write();
    assert_eq!(
        store.get_entry(entry_a).value,
        a_value,
        "the legitimate rewrite of slot `a` applied"
    );
    store.drop_displaced();
}

#[test]
fn a_rejected_node_plan_leaves_the_same_node_slot_usable_afterward() {
    let mut store: ChampArena<u64, u64> = ChampArena::new();
    let entry = prepare_entry(&mut store, 1_u64, 1_u64);
    store.begin_operation();
    let outcome = insert_root(&mut store, None, entry);
    store.commit();
    store.end_write();
    let idx = outcome.node;

    store.begin_operation();
    let first = Node::Inner {
        data_map: 0,
        node_map: 0,
        data: store.alloc_entries([]),
        children: store.alloc_children([]),
        adhash: 0,
    };
    let second = Node::Inner {
        data_map: 0,
        node_map: 0,
        data: store.alloc_entries([]),
        children: store.alloc_children([]),
        adhash: 1,
    };
    let _ = store.patch_node(idx, first);
    let _ = store.patch_node(idx, second);
    let rejected = catch_unwind(AssertUnwindSafe(|| store.commit()));
    assert!(rejected.is_err(), "the repeated node write is rejected");
    store.discard_plan();

    // A later, unrelated legitimate single node write must not be
    // spuriously rejected by a mark the rejected plan left behind.
    store.begin_operation();
    let replacement = Node::Inner {
        data_map: 0,
        node_map: 0,
        data: store.alloc_entries([]),
        children: store.alloc_children([]),
        adhash: 2,
    };
    let _ = store.patch_node(idx, replacement);
    store.commit();
    store.end_write();
    match *store.get_node(idx) {
        Node::Inner { adhash, .. } => {
            assert_eq!(adhash, 2, "the legitimate node rewrite applied");
        }
        Node::Collision { .. } => panic!("root unexpectedly a collision node"),
    }
    store.drop_displaced();
}

#[test]
fn a_rejected_child_plan_leaves_the_same_child_slot_usable_afterward() {
    let mut store: ChampArena<u64, u64> = ChampArena::new();
    let mut root = None;
    for key in keys(64) {
        let entry = prepare_entry(&mut store, key, key);
        store.begin_operation();
        root = Some(insert_root(&mut store, root, entry).node);
        store.commit();
        store.end_write();
    }
    let root = root.expect("64 keys build a root");
    let child_idx = match *store.get_node(root) {
        Node::Inner {
            node_map, children, ..
        } => {
            assert_ne!(node_map, 0, "64 inserts spread across at least one child");
            node::block_index(children, 0)
        }
        Node::Collision { .. } => panic!("root unexpectedly a collision node"),
    };
    let child = *store.get_child(child_idx);

    store.begin_operation();
    let _ = store.patch_child(child_idx, child);
    let _ = store.patch_child(child_idx, child);
    let rejected = catch_unwind(AssertUnwindSafe(|| store.commit()));
    assert!(rejected.is_err(), "the repeated child write is rejected");
    store.discard_plan();

    // A later, unrelated legitimate single child write must not be
    // spuriously rejected by a mark the rejected plan left behind.
    store.begin_operation();
    let _ = store.patch_child(child_idx, child);
    store.commit();
    store.end_write();
    assert_eq!(*store.get_child(child_idx), child);
    store.drop_displaced();
}
