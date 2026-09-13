//! The front snapshot an operation plans against, and what a front that
//! falls while the operation runs does to it.

use std::sync::Arc;

use crate::ArenaCounts;
use crate::arena::ChampArena;
use crate::node::{self, Entry, Node};
use crate::ops::insert::{insert_root, prepare_entry};
use crate::ops::trace::TraceCounters;
use crate::store::ChampStore;

use super::keys;

#[test]
fn a_front_that_falls_during_an_operation_only_saves_copies() {
    fn run(release_before_begin: bool) -> TraceCounters {
        let mut store: ChampArena<u64, u64> = ChampArena::new();
        let mut root = None;
        for key in keys(64) {
            let entry = prepare_entry(&mut store, key, key);
            store.begin_operation();
            root = Some(insert_root(&mut store, root, entry).node);
            store.commit();
            store.end_write();
            store.drop_displaced();
        }
        let ticket = store.registry().register(store.checkpoint().lengths());
        let registry = Arc::clone(store.registry());
        let key = keys(64).nth(10).expect("key exists");
        let entry = prepare_entry(&mut store, key, 1);

        let saved = store.checkpoint().lengths();
        if release_before_begin {
            registry.release(ticket);
        }
        store.begin_operation();
        let expected_front = if release_before_begin {
            ArenaCounts::default()
        } else {
            saved
        };
        assert_eq!(
            store.front(),
            expected_front,
            "the snapshot is taken at begin"
        );
        if !release_before_begin {
            registry.release(ticket);
        }
        let before = *store.tracer();
        let outcome = insert_root(&mut store, root, entry);
        store.commit();
        store.end_write();
        assert_eq!(outcome.old_value, Some(key));
        let trace = store.tracer().subtract(&before);
        assert_eq!(
            store.displaced_len(),
            usize::try_from(trace.write_entry).expect("count fits usize"),
            "an entry rewritten in place waits in the buffer until the facade drops it"
        );
        store.drop_displaced();
        assert_eq!(store.displaced_len(), 0);
        trace
    }

    let early = run(true);
    let late = run(false);
    assert_eq!(
        early.copy_node, 0,
        "a front released before the snapshot permits in-place writes"
    );
    assert!(
        late.copy_node > 0,
        "a front released after the snapshot is honoured: the route is copied"
    );
    assert_eq!(early.write_entry + early.copy_entry_block, 1);
    assert_eq!(late.write_entry + late.copy_entry_block, 1);
}

#[test]
fn a_front_that_falls_between_the_snapshot_and_the_writes_is_honoured() {
    // Two checkpoints: `older` covers the first half of the keys, `newer`
    // everything. A release between the snapshot and the preparation lowers
    // the live front; the operation still plans against its snapshot, so it
    // copies what the snapshot protects and never writes below it.
    fn run(release: Release) -> (TraceCounters, Vec<(u64, u64)>) {
        let mut store: ChampArena<u64, u64> = ChampArena::new();
        let mut root = None;
        let mut older = None;
        for (i, key) in keys(64).enumerate() {
            if i == 32 {
                older = Some(store.registry().register(store.checkpoint().lengths()));
            }
            let entry = prepare_entry(&mut store, key, key);
            store.begin_operation();
            root = Some(insert_root(&mut store, root, entry).node);
            store.commit();
            store.end_write();
            store.drop_displaced();
        }
        let older = older.expect("registered");
        let newer = store.registry().register(store.checkpoint().lengths());
        let registry = Arc::clone(store.registry());
        let foreign: ChampArena<u64, u64> = ChampArena::new();
        let foreign_ticket = foreign.registry().register(ArenaCounts::default());

        let key = keys(64).nth(5).expect("key exists");
        let entry = prepare_entry(&mut store, key, 1);
        store.begin_operation();
        match release {
            Release::Nothing => {}
            Release::Newer => registry.release(newer),
            Release::Older => registry.release(older),
            Release::Foreign => foreign.registry().release(foreign_ticket),
        }
        let before = *store.tracer();
        let outcome = insert_root(&mut store, root, entry);
        store.commit();
        store.end_write();
        root = Some(outcome.node);
        store.drop_displaced();
        let trace = store.tracer().subtract(&before);
        let mut pairs: Vec<(u64, u64)> = keys(64)
            .map(|k| {
                let root = root.expect("root");
                let route = crate::adhash::route_hash(&k);
                let value = crate::ops::get::get_recursive(&store, root, route, &k, 0).copied();
                (k, value.expect("every key is present"))
            })
            .collect();
        pairs.sort_unstable();
        (trace, pairs)
    }
    #[derive(Clone, Copy)]
    enum Release {
        Nothing,
        Newer,
        Older,
        Foreign,
    }

    let (reference, contents) = run(Release::Nothing);
    assert!(reference.copy_node > 0, "the route below `newer` is copied");
    for release in [Release::Newer, Release::Older, Release::Foreign] {
        let (trace, pairs) = run(release);
        assert_eq!(pairs, contents, "the result does not depend on the release");
        assert_eq!(
            (trace.copy_node, trace.copy_entry_block),
            (reference.copy_node, reference.copy_entry_block),
            "the operation copies against its snapshot, whatever fell meanwhile"
        );
    }
    // Releasing a ticket of a foreign registry cannot change what this
    // store's own registry currently holds, so it cannot change which dead
    // slots this operation may reuse either.
    let (foreign, _) = run(Release::Foreign);
    assert_eq!(
        foreign.write_node, reference.write_node,
        "an unrelated registry's release does not change this store's live held set"
    );
}

#[test]
#[should_panic(expected = "distinct")]
fn a_planned_write_that_repeats_an_arena_slot_is_rejected() {
    let mut store: ChampArena<u64, u64> = ChampArena::new();
    let entry = prepare_entry(&mut store, 1_u64, 1_u64);
    store.begin_operation();
    let outcome = insert_root(&mut store, None, entry);
    store.commit();
    store.end_write();
    let idx = outcome.node;

    store.begin_operation();
    let node = *store.get_node(idx);
    let _ = store.patch_node(idx, node);
    let _ = store.patch_node(idx, node);
    store.commit();
}

#[test]
#[should_panic(expected = "distinct")]
fn a_planned_write_that_repeats_a_full_node_record_slot_is_rejected() {
    let mut store: ChampArena<u64, u64> = ChampArena::new();
    let entry = prepare_entry(&mut store, 1_u64, 1_u64);
    store.begin_operation();
    let outcome = insert_root(&mut store, None, entry);
    store.commit();
    store.end_write();
    let idx = outcome.node;

    // Two records both shaped differently from what is stored at `idx`
    // (empty bitmaps against the root's one inline entry) land in
    // `node_patches`, not the `AdHash`-only `fingerprint_patches`, so this
    // exercises that buffer's own distinctness scan.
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
    store.commit();
}

#[test]
#[should_panic(expected = "distinct")]
fn a_planned_write_that_repeats_a_child_slot_is_rejected() {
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
    store.commit();
}

#[test]
#[should_panic(expected = "distinct")]
fn a_planned_write_that_repeats_an_entry_slot_is_rejected() {
    let mut store: ChampArena<u64, u64> = ChampArena::new();
    let entry = prepare_entry(&mut store, 1_u64, 1_u64);
    store.begin_operation();
    let outcome = insert_root(&mut store, None, entry);
    store.commit();
    store.end_write();

    let entry_idx = match *store.get_node(outcome.node) {
        Node::Inner { data, .. } => node::block_index(data, 0),
        Node::Collision { .. } => panic!("root unexpectedly a collision node"),
    };
    let stored = store.get_entry(entry_idx);
    let (route_hash, key, value, contribution) = (
        stored.route_hash,
        stored.key,
        stored.value,
        stored.contribution,
    );

    store.begin_operation();
    let _ = store.patch_entry(
        entry_idx,
        Entry {
            route_hash,
            key,
            value,
            contribution,
        },
    );
    let _ = store.patch_entry(
        entry_idx,
        Entry {
            route_hash,
            key,
            value,
            contribution,
        },
    );
    store.commit();
}

#[test]
#[should_panic(expected = "distinct")]
fn a_planned_write_that_repeats_a_non_adjacent_entry_slot_is_rejected() {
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

    // Slot `a` repeats, but only after an unrelated write to slot `b` lands
    // between the two: a scan that only compares adjacent targets misses
    // this, and would silently drop one of the two writes to `a`.
    store.begin_operation();
    let _ = store.patch_entry(
        entry_a,
        Entry {
            route_hash: a_route_hash,
            key: a_key,
            value: a_value,
            contribution: a_contribution,
        },
    );
    let _ = store.patch_entry(
        entry_b,
        Entry {
            route_hash: b_route_hash,
            key: b_key,
            value: b_value,
            contribution: b_contribution,
        },
    );
    let _ = store.patch_entry(
        entry_a,
        Entry {
            route_hash: a_route_hash,
            key: a_key,
            value: a_value,
            contribution: a_contribution,
        },
    );
    store.commit();
}
