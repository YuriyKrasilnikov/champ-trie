//! Allocated, live and dead slot counts reported by `memory_report`.

use std::mem::size_of;

use safe_bump::Idx;

use crate::node::{Entry, Node};
use crate::{ArenaCounts, ChampMap, ChampMapSync, CheckpointCounts, MemoryReport};

fn triple(counts: ArenaCounts) -> (usize, usize, usize) {
    (counts.nodes, counts.entries, counts.children)
}

fn assert_consistent(map: &ChampMap<u64, u64>, report: &MemoryReport) {
    assert_eq!(triple(report.allocated), map.arena_len());
    assert_eq!(
        report.live.entries,
        map.len(),
        "every live entry slot holds one entry"
    );
    if map.is_empty() {
        assert_eq!(report.live, ArenaCounts::default());
    } else {
        assert_eq!(
            report.live.children,
            report.live.nodes - 1,
            "every node but the root is referenced by exactly one child slot"
        );
    }
    assert!(report.live.nodes <= report.allocated.nodes);
    assert!(report.live.entries <= report.allocated.entries);
    assert!(report.live.children <= report.allocated.children);
    assert!(report.allocated.nodes <= report.capacity.nodes);
    assert!(report.allocated.entries <= report.capacity.entries);
    assert!(report.allocated.children <= report.capacity.children);
    assert_eq!(report.reusable.nodes, report.dead().nodes);
    assert_eq!(report.reusable.entries, report.dead().entries);
    assert_eq!(report.reusable.children, report.dead().children);
    assert_eq!(
        triple(report.dead()),
        (
            report.allocated.nodes - report.live.nodes,
            report.allocated.entries - report.live.entries,
            report.allocated.children - report.live.children,
        )
    );
    assert_eq!(
        report.slot_bytes,
        ArenaCounts {
            nodes: size_of::<Node<u64, u64>>(),
            entries: size_of::<Entry<u64, u64>>(),
            children: size_of::<Idx<Node<u64, u64>>>(),
        }
    );
    assert_eq!(
        report.allocated_bytes(),
        report.allocated.nodes * report.slot_bytes.nodes
            + report.allocated.entries * report.slot_bytes.entries
            + report.allocated.children * report.slot_bytes.children
    );
    assert_eq!(report.live_bytes(), report.live.bytes(report.slot_bytes));
    assert_eq!(
        report.capacity_bytes(),
        report.capacity.bytes(report.slot_bytes)
            + report.scratch.scratch_bytes()
            + report.dead_tracking_bytes.nodes
            + report.dead_tracking_bytes.entries
            + report.dead_tracking_bytes.children
    );
}

#[test]
fn scratch_item_bytes_match_the_real_element_types() {
    let mut map = ChampMap::new();
    for k in 0..64u64 {
        map.insert(k, k);
    }
    map.insert(0, 1);
    let scratch = map.memory_report().scratch;
    assert_eq!(
        scratch.entry_buffer.item_bytes,
        size_of::<Entry<u64, u64>>()
    );
    assert_eq!(
        scratch.entry_targets.item_bytes,
        size_of::<Idx<Entry<u64, u64>>>()
    );
    assert_eq!(
        scratch.fingerprint_patches.item_bytes,
        size_of::<(Idx<Node<u64, u64>>, u64)>()
    );
    assert_eq!(
        scratch.node_patches.item_bytes,
        size_of::<(Idx<Node<u64, u64>>, Node<u64, u64>)>()
    );
    assert_eq!(
        scratch.child_patches.item_bytes,
        size_of::<(Idx<Idx<Node<u64, u64>>>, Idx<Node<u64, u64>>)>()
    );
    assert_eq!(scratch.entry_target_marks.item_bytes, size_of::<u64>());
    assert_eq!(scratch.node_patch_marks.item_bytes, size_of::<u64>());
    assert_eq!(scratch.child_patch_marks.item_bytes, size_of::<u64>());
}

#[test]
fn an_empty_map_reports_nothing_allocated() {
    let map: ChampMap<u64, u64> = ChampMap::new();
    let report = map.memory_report();
    assert_eq!(report.allocated, ArenaCounts::default());
    assert_eq!(report.live, ArenaCounts::default());
    assert_eq!(report.dead(), ArenaCounts::default());
    assert_eq!(report.allocated_bytes(), 0);
    assert_consistent(&map, &report);
}

#[test]
fn an_insert_loop_allocates_more_than_it_keeps_live() {
    let mut map = ChampMap::new();
    for k in 0..2_000u64 {
        map.insert(k.wrapping_mul(0x9E37_79B9_7F4A_7C15), k);
    }
    let report = map.memory_report();
    assert_consistent(&map, &report);
    assert!(
        report.dead().children > report.live.children,
        "repeated single inserts leave more dead child slots than live ones: {report:?}"
    );
    assert!(report.allocated_bytes() > report.live_bytes());
    assert_eq!(
        report.reusable,
        report.dead(),
        "no checkpoint was ever held, so every dead slot is free at once"
    );
}

#[test]
fn bulk_construction_leaves_no_dead_slots() {
    let map: ChampMap<u64, u64> = ChampMap::build_from_iter(
        (0..2_000u64).map(|k| (k.wrapping_mul(0x9E37_79B9_7F4A_7C15), k)),
    );
    let report = map.memory_report();
    assert_consistent(&map, &report);
    assert_eq!(report.dead(), ArenaCounts::default());
    assert_eq!(report.reusable, ArenaCounts::default());
    assert_eq!(report.allocated_bytes(), report.live_bytes());
}

#[test]
fn a_whole_map_rebuild_reclaims_dead_slots() {
    let mut map = ChampMap::new();
    for k in 0..500u64 {
        map.insert(k, k);
    }
    assert!(
        map.memory_report().dead().entries > 0,
        "every insert into a node leaves its previous entry block behind"
    );
    map.extend_rebuild_whole_map(std::iter::empty());
    let report = map.memory_report();
    assert_consistent(&map, &report);
    assert_eq!(report.dead(), ArenaCounts::default());
    assert_eq!(report.reusable, ArenaCounts::default());
    assert_eq!(map.len(), 500);
}

#[test]
fn rollback_returns_the_allocated_counts_to_the_checkpoint() {
    let mut map = ChampMap::new();
    for k in 0..100u64 {
        map.insert(k, k);
    }
    let at_checkpoint = map.memory_report();
    let cp = map.checkpoint();
    for k in 100..300u64 {
        map.insert(k, k);
    }
    assert!(map.memory_report().allocated.nodes > at_checkpoint.allocated.nodes);
    map.rollback(cp);
    let report = map.memory_report();
    assert_consistent(&map, &report);
    assert_eq!(report.allocated, at_checkpoint.allocated);
    assert_eq!(report.live, at_checkpoint.live);
}

#[test]
fn removals_and_collisions_keep_the_live_counts_consistent() {
    let mut map = ChampMap::new();
    for k in 0..300u64 {
        map.insert(k, k);
    }
    for k in (0..300u64).step_by(3) {
        map.remove(&k);
    }
    let report = map.memory_report();
    assert_consistent(&map, &report);
    assert_eq!(report.live.entries, 200);
}

#[test]
fn the_compatibility_facade_reports_the_same_footprint() {
    let mut sync = ChampMapSync::new();
    let mut plain = ChampMap::new();
    for k in 0..50u64 {
        sync.insert(k, k);
        plain.insert(k, k);
    }
    assert_eq!(sync.memory_report(), plain.memory_report());
    assert_eq!(sync.arena_len(), plain.arena_len());
}

#[test]
fn the_report_counts_checkpoint_records_until_the_last_handle_is_gone() {
    let mut map = ChampMap::new();
    map.insert(1_u64, 10_u64);
    assert_eq!(map.memory_report().checkpoints, CheckpointCounts::default());

    let a = map.checkpoint();
    let b = map.checkpoint();
    let clone = a.clone();
    let counts = map.memory_report().checkpoints;
    assert_eq!(
        (counts.held, counts.records),
        (2, 2),
        "clones share a record"
    );
    assert!(counts.record_bytes > 0);

    drop(a);
    drop(b);
    let counts = map.memory_report().checkpoints;
    assert_eq!(
        (counts.held, counts.records),
        (1, 2),
        "a freed record keeps its slot while others are held"
    );
    drop(clone);
    let counts = map.memory_report().checkpoints;
    assert_eq!(
        (counts.held, counts.records),
        (0, 0),
        "the last handle gives the storage back"
    );
}
