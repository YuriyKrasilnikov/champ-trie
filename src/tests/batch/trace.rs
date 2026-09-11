//! Trace-counter witnesses of the batch merge: what it copies, reuses and
//! visits compared with an insert loop.

use super::*;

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
    assert_eq!(delta.retain_dead_entry, 0);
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

#[test]
fn batch_without_a_live_checkpoint_allocates_no_more_than_an_insert_loop() {
    fn total((nodes, entries, collisions): (usize, usize, usize)) -> usize {
        nodes + entries + collisions
    }

    for seed in 0_u64..200 {
        let base = workload(seed, (usize_from_u64(seed) % 40) + 1, 127);
        let batch = workload(
            seed.wrapping_add(50_000),
            (usize_from_u64(seed) % 31) + 1,
            127,
        );

        let batched_before = total(naive_map(&base).arena_len());
        let mut batched = naive_map(&base);
        batched.batch_extend(batch.clone());
        let batched_delta = total(batched.arena_len()) - batched_before;

        let mut inserted = naive_map(&base);
        let inserted_before = total(inserted.arena_len());
        for (key, value) in batch {
            inserted.insert(key, value);
        }
        let inserted_delta = total(inserted.arena_len()) - inserted_before;

        assert!(
            batched_delta <= inserted_delta,
            "seed {seed}: batch_extend allocated more than the insert loop \
             ({batched_delta} > {inserted_delta})"
        );
    }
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
