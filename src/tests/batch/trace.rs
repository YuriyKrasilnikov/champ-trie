//! Trace-counter witnesses of the batch merge: what it copies, reuses and
//! visits compared with an insert loop.

use super::*;
use crate::adhash;

#[test]
fn empty_batch_is_an_exact_trace_noop_on_both_backends() {
    let mut map = ChampMap::build_from_iter([(1_u32, 10_u32), (2, 20)]);
    let before = *map.tracer();
    map.batch_extend([]);
    assert_eq!(*map.tracer(), before);

    let mut sync = ChampMapSync::build_from_iter([(1_u32, 10_u32), (2, 20)]);
    let before = *sync.tracer();
    sync.batch_extend([]);
    assert_eq!(*sync.tracer(), before);
}

#[test]
fn empty_root_batch_uses_bulk_trace_shape() {
    let mut map = ChampMap::new();
    map.batch_extend([(1_u32, 10_u32), (2, 20), (1, 11)]);
    let trace = map.tracer();
    assert_eq!(trace.batch_dedup, 1);
    assert_eq!(trace.copy_node, 0);
    assert_eq!(trace.copy_entry_block, 0);
    assert_eq!(trace.copy_child_block, 0);
    assert_eq!(trace.update_root, 1);
    assert_eq!(trace.update_adhash, 1);
}

#[test]
fn non_empty_batch_trace_has_cow_bounds() {
    let base = [(1_u32, 10_u32), (2, 20), (3, 30)];
    let batch = [(2_u32, 21_u32), (4, 40), (5, 50)];
    let mut map = naive_map(&base);
    let before = *map.tracer();
    map.batch_extend(batch);
    let delta = map.tracer().subtract(&before);

    assert_eq!(delta.batch_dedup, 1);
    assert!(delta.group_by_path > 0);
    assert_eq!(
        delta.copy_node, 0,
        "without a live checkpoint no node is copied"
    );
    assert_eq!(delta.update_root, 1);
    assert_eq!(delta.update_adhash, 1);
    assert_eq!(delta.retain_dead_node, 0);
    assert_eq!(
        delta.retain_dead_entry, 1,
        "the root's inline entries grow, replacing its one data block"
    );
    assert_eq!(delta.retain_dead_child, 0);
}

#[test]
fn shared_prefix_batch_visits_less_than_insert_loop() {
    let keys = keys_for_root_fragment(6);
    let base = vec![(keys[0].clone(), 1_u32), (keys[1].clone(), 2)];
    let batch = vec![
        (keys[2].clone(), 3_u32),
        (keys[3].clone(), 4),
        (keys[4].clone(), 5),
    ];

    let mut batched = naive_map(&base);
    let batched_before = *batched.tracer();
    batched.batch_extend(batch.clone());
    let batched_delta = batched.tracer().subtract(&batched_before);

    let mut insert_loop = naive_map(&base);
    let insert_before = *insert_loop.tracer();
    for (key, value) in batch {
        insert_loop.insert(key, value);
    }
    let insert_delta = insert_loop.tracer().subtract(&insert_before);

    assert!(
        batched_delta.visit_node < insert_delta.visit_node,
        "one batch pass visits the shared prefix once, the insert loop once per key"
    );
    assert!(batched_delta.alloc_entry_block < insert_delta.alloc_entry_block);
}

#[test]
fn batch_overwrite_without_a_live_checkpoint_patches_every_entry_in_place() {
    let base: Vec<(u32, u32)> = (0..64_u32).map(|key| (key, key)).collect();
    let batch: Vec<(u32, u32)> = (0..64_u32).map(|key| (key, key + 1)).collect();
    let mut map = naive_map(&base);
    let before = *map.tracer();
    map.batch_extend(batch);
    let delta = map.tracer().subtract(&before);
    assert_eq!(
        delta.write_entry, 64,
        "every overwritten entry is patched in place"
    );
    assert_eq!(
        delta.copy_entry_block, 0,
        "no live checkpoint forces a block copy"
    );
    assert_eq!(
        delta.alloc_entry_block, 0,
        "no new entry block is allocated"
    );
}

#[test]
fn typed_plan_retains_few_bytes_per_overwritten_entry() {
    // Building 64 keys by single inserts and then overwriting all of them
    // exercises every one of the plan's four typed buffers — entry_targets,
    // fingerprint_patches, node_patches and child_patches — each sized only
    // for what it actually carries, never for the largest possible command.
    let base: Vec<(u32, u32)> = (0..64_u32).map(|key| (key, key)).collect();
    let batch: Vec<(u32, u32)> = (0..64_u32).map(|key| (key, key + 1)).collect();
    let mut map = naive_map(&base);
    let batch_len = batch.len();
    map.batch_extend(batch);
    let scratch = map.memory_report().scratch;
    let plan_bytes = scratch.entry_targets.bytes()
        + scratch.fingerprint_patches.bytes()
        + scratch.node_patches.bytes()
        + scratch.child_patches.bytes();
    let per_entry = plan_bytes / batch_len;
    assert!(
        per_entry <= 40,
        "the typed plan retains at most 40 B per overwritten entry, got {per_entry} B/entry"
    );

    let with_entry_buffer = plan_bytes + scratch.entry_buffer.bytes();
    let per_entry_with_buffer = with_entry_buffer / batch_len;
    assert!(
        per_entry_with_buffer <= 60,
        "the typed plan plus the entry buffer retain at most 60 B per overwritten \
         entry, got {per_entry_with_buffer} B/entry"
    );
}

#[test]
fn collision_overwrite_without_a_live_checkpoint_patches_the_entry_in_place() {
    let forced = 0xA11C_E000;
    let replaced_key = ControlledHashKey::new(1, forced);
    let survivor_key = ControlledHashKey::new(2, forced);
    let mut map =
        ChampMap::build_from_iter([(replaced_key.clone(), 10_u32), (survivor_key, 20_u32)]);
    let before = *map.tracer();
    map.batch_extend([(replaced_key.clone(), 11_u32)]);
    let delta = map.tracer().subtract(&before);

    assert_eq!(
        delta.write_entry, 1,
        "the overwritten collision entry is patched in place"
    );
    assert_eq!(
        delta.copy_entry_block, 0,
        "no live checkpoint forces a block copy"
    );
    assert_eq!(delta.alloc_node, 0, "no new node is allocated");
    assert_eq!(
        delta.copy_node, 0,
        "no live checkpoint permits in-place rewrites"
    );
    assert_eq!(map.get(&replaced_key), Some(&11));
}

#[test]
fn untouched_child_sibling_records_reuse() {
    let (base, batch) = two_child_groups();
    let mut map = naive_map(&base);
    let before = *map.tracer();
    map.batch_extend(batch);
    let delta = map.tracer().subtract(&before);
    assert!(delta.reuse_unaffected_child > 0);
}

#[test]
fn batch_overwrite_without_a_live_checkpoint_writes_every_node_in_place() {
    let base: Vec<(u32, u32)> = (0..64_u32).map(|key| (key, key)).collect();
    let batch: Vec<(u32, u32)> = (0..64_u32).map(|key| (key, key + 1)).collect();
    let mut map = naive_map(&base);
    let before = *map.tracer();
    map.batch_extend(batch);
    let delta = map.tracer().subtract(&before);
    assert_eq!(delta.alloc_node, 0, "no route node is allocated afresh");
    assert_eq!(
        delta.copy_node, 0,
        "no live checkpoint permits in-place rewrites"
    );
    assert_eq!(
        delta.write_node, delta.visit_node,
        "every visited node is rewritten in place for its new fingerprint"
    );
}

/// How many more entry slots a batch may cost above the insert loop over
/// the same items: reused blocks are matched by exact width, and an insert
/// loop's many small, incremental entry blocks happen to leave behind a
/// free pool shaped for exactly the widths a later small insert asks for,
/// while one batch pass asks for a handful of larger entry blocks up front
/// for a freshly built subtree, which that pool does not supply. Node and
/// child slots carry no such margin: a batch never costs more of either
/// than the insert loop, on any of the 200 seeds below. Pre-registered from
/// the largest margin observed across those seeds (16), plus one.
const ENTRY_SLACK: usize = 17;

/// Checks the batch-versus-insert bound of [`ENTRY_SLACK`]'s own doc
/// comment against one seed's measured deltas, `(nodes, entries,
/// children)` in both.
fn assert_batch_within_insert_loop(
    seed: u64,
    batched: (usize, usize, usize),
    inserted: (usize, usize, usize),
) {
    let (batched_nodes, batched_entries, batched_children) = batched;
    let (inserted_nodes, inserted_entries, inserted_children) = inserted;
    assert!(
        batched_nodes <= inserted_nodes,
        "seed {seed}: batch_extend allocated more node slots than the insert \
         loop ({batched_nodes} against {inserted_nodes})"
    );
    assert!(
        batched_children <= inserted_children,
        "seed {seed}: batch_extend allocated more child slots than the \
         insert loop ({batched_children} against {inserted_children})"
    );
    assert!(
        batched_entries <= inserted_entries + ENTRY_SLACK,
        "seed {seed}: batch_extend allocated more entry slots than the \
         insert loop plus a margin of {ENTRY_SLACK} ({batched_entries} \
         against {inserted_entries})"
    );
}

/// Element-wise `after - before`, one arena's slot count per element.
fn arena_delta(
    before: (usize, usize, usize),
    after: (usize, usize, usize),
) -> (usize, usize, usize) {
    (
        before.0.abs_diff(after.0),
        before.1.abs_diff(after.1),
        before.2.abs_diff(after.2),
    )
}

#[test]
fn batch_without_a_live_checkpoint_allocates_no_more_than_an_insert_loop() {
    let mut collision_nodes = 0_u64;
    let mut entry_patches = 0_u64;
    for seed in 0_u64..200 {
        let base = workload_with_forced_collisions(seed, (usize_from_u64(seed) % 40) + 1, 127);
        let batch = workload_with_forced_collisions(
            seed.wrapping_add(50_000),
            (usize_from_u64(seed) % 31) + 1,
            127,
        );

        let batched_before = naive_map(&base).arena_len();
        let mut batched = naive_map(&base);
        let trace_before = *batched.tracer();
        batched.batch_extend(batch.clone());
        let trace_delta = batched.tracer().subtract(&trace_before);
        collision_nodes += trace_delta.create_collision_node;
        entry_patches += trace_delta.write_entry;
        let batched_delta = arena_delta(batched_before, batched.arena_len());

        let mut inserted = naive_map(&base);
        let inserted_before = inserted.arena_len();
        for (key, value) in batch {
            inserted.insert(key, value);
        }
        let inserted_delta = arena_delta(inserted_before, inserted.arena_len());

        assert_batch_within_insert_loop(seed, batched_delta, inserted_delta);
    }
    assert!(
        collision_nodes > 0,
        "no seed among 200 created a collision node"
    );
    assert!(
        entry_patches > 0,
        "no seed among 200 patched an entry in place"
    );
}

#[test]
fn batch_with_a_live_checkpoint_copies_each_touched_node_at_most_once() {
    let base = workload(1, 200, 127);
    let batch = workload(2, 150, 127);
    let mut map = naive_map(&base);
    let _held = map.checkpoint();

    let before = *map.tracer();
    map.batch_extend(batch);
    let delta = map.tracer().subtract(&before);

    assert!(delta.copy_node > 0, "the route below the front is copied");
    assert!(
        delta.copy_node <= delta.visit_node,
        "a touched node is copied at most once"
    );
}

#[test]
fn batch_with_inserts_above_the_front_copies_fewer_nodes_than_visited() {
    let base = workload(1, 200, 127);
    let extra = workload(3, 20, 127);
    let batch = workload(2, 150, 127);
    let mut map = naive_map(&base);
    let _held = map.checkpoint();
    for (key, value) in extra {
        map.insert(key, value);
    }

    let before = *map.tracer();
    map.batch_extend(batch);
    let delta = map.tracer().subtract(&before);

    assert!(delta.copy_node > 0, "the route below the front is copied");
    assert!(
        delta.copy_node < delta.visit_node,
        "a node inserted above the front is visited but not copied"
    );
}

#[test]
fn batch_under_a_checkpoint_with_nodes_above_the_front_bounds_allocation() {
    let mut collision_nodes = 0_u64;
    let mut child_patches = 0_u64;
    let mut entry_patches = 0_u64;
    for seed in 0_u64..200 {
        let base = workload_with_forced_collisions(seed, (usize_from_u64(seed) % 40) + 1, 127);
        let extra = workload_with_forced_collisions(
            seed.wrapping_add(20_000),
            (usize_from_u64(seed) % 5) + 1,
            127,
        );
        let batch = workload_with_forced_collisions(
            seed.wrapping_add(50_000),
            (usize_from_u64(seed) % 31) + 1,
            127,
        );

        // A checkpoint held across some inserts leaves the base below its
        // front and the inserted route above it, so the following batch
        // both copies protected nodes and patches unprotected ones.
        let mut batched = naive_map(&base);
        let _held_batched = batched.checkpoint();
        for (key, value) in extra.clone() {
            batched.insert(key, value);
        }
        let batched_before = batched.arena_len();
        let trace_before = *batched.tracer();
        batched.batch_extend(batch.clone());
        let trace_delta = batched.tracer().subtract(&trace_before);
        let batched_delta = arena_delta(batched_before, batched.arena_len());

        assert!(
            trace_delta.copy_node <= trace_delta.visit_node,
            "seed {seed}: a touched node was copied more than once"
        );
        collision_nodes += trace_delta.create_collision_node;
        child_patches += trace_delta.write_child;
        entry_patches += trace_delta.write_entry;

        let mut inserted = naive_map(&base);
        let _held_inserted = inserted.checkpoint();
        for (key, value) in extra {
            inserted.insert(key, value);
        }
        let inserted_before = inserted.arena_len();
        for (key, value) in batch {
            inserted.insert(key, value);
        }
        let inserted_delta = arena_delta(inserted_before, inserted.arena_len());

        assert_batch_within_insert_loop(seed, batched_delta, inserted_delta);
    }
    assert!(
        collision_nodes > 0,
        "no seed among 200 created a collision node"
    );
    assert!(
        child_patches > 0,
        "no seed among 200 patched a child pointer in place"
    );
    assert!(
        entry_patches > 0,
        "no seed among 200 patched an entry in place"
    );
}

/// `count` keys sharing one root fragment absent from `avoid`.
fn keys_for_a_fresh_root_fragment(avoid: u64, count: usize) -> Vec<ControlledHashKey> {
    let mut target = None;
    let mut out = Vec::new();
    for forced in 800_000_u64..900_000 {
        let key = ControlledHashKey::new(u32::try_from(forced).expect("fits u32"), forced);
        let frag = adhash::route_hash(&key) & 0x1F;
        match target {
            None if frag != avoid => {
                target = Some(frag);
                out.push(key);
            }
            Some(t) if frag == t => out.push(key),
            _ => {}
        }
        if out.len() == count {
            return out;
        }
    }
    panic!("failed to find keys for a fresh root fragment");
}

#[test]
fn batch_touching_a_below_front_child_patches_the_above_front_parent() {
    let child = keys_for_root_fragment(3);
    let avoid = adhash::route_hash(&child[0]) & 0x1F;
    let above_front = keys_for_a_fresh_root_fragment(avoid, 2);

    let mut map = naive_map(&[
        (child[0].clone(), 1_u32),
        (child[1].clone(), 2),
        (child[2].clone(), 3),
    ]);
    let _held = map.checkpoint();

    // A second child, created after the checkpoint, forces the root's own
    // record and its children block to move above the front; the first
    // child stays exactly where it was, below the front.
    map.batch_extend([
        (above_front[0].clone(), 10_u32),
        (above_front[1].clone(), 20),
    ]);

    let before = *map.tracer();
    // Overwriting a key inside the below-front child copies the child and
    // repoints the (now above-front) root at the copy.
    map.batch_extend([(child[0].clone(), 4_u32)]);
    let delta = map.tracer().subtract(&before);

    assert_eq!(
        delta.write_child, 1,
        "the root's pointer to the copied child was patched in place"
    );
    assert_eq!(
        delta.copy_node, 1,
        "only the child was copied; the root's own record moved above the front earlier"
    );
    assert_eq!(
        delta.write_node, 1,
        "the root's own record was rewritten in place, not copied"
    );
}
