//! Public construction and extension paths.

use crate::ChampMap;

use super::support::{
    Collider, assert_build_path_equivalence, assert_extend_path_equivalence, assert_witnesses_eq,
    insert_loop, witnesses,
};

/// All build paths agree on a duplicate-free input.
#[test]
fn build_paths_agree_on_distinct_keys() {
    let pairs: Vec<(u64, u64)> = (0..200_u64)
        .map(|i| (i, i.wrapping_mul(7) ^ 0x55))
        .collect();
    assert_build_path_equivalence(&pairs);
}

/// All build paths agree on a batch with duplicate keys, and the
/// shared semantics is "last value wins".
#[test]
fn build_paths_agree_on_duplicate_keys() {
    let pairs: Vec<(u64, u64)> = vec![
        (5, 50),
        (1, 10),
        (5, 51),
        (2, 20),
        (1, 11),
        (5, 52),
        (3, 30),
    ];
    assert_build_path_equivalence(&pairs);

    // Pin duplicate-key behavior independently.
    let reference = insert_loop(&pairs);
    assert_eq!(reference.len(), 4);
    assert_eq!(reference.get(&5), Some(&52));
    assert_eq!(reference.get(&1), Some(&11));
}

/// All build paths agree on full-hash collisions with duplicate
/// keys in the batch; inside a bucket a duplicate keeps its first structural
/// position while its last value wins.
#[test]
fn build_paths_agree_on_collisions_with_duplicates() {
    let key_a = Collider::new(1, 0xFEED);
    let key_b = Collider::new(2, 0xFEED);
    let key_c = Collider::new(3, 0xFEED);
    let key_d = Collider::new(4, 0xBEEF);
    let key_e = Collider::new(5, 0x1234);
    let pairs: Vec<(Collider, u64)> = vec![
        (key_a.clone(), 1),
        (key_b.clone(), 2),
        (key_d, 4),
        (key_a.clone(), 9),
        (key_c, 3),
        (key_e, 5),
        (key_b.clone(), 8),
    ];
    assert_build_path_equivalence(&pairs);

    // Duplicate collider semantics: value from the last occurrence, bucket
    // position from the first — the 0xFEED bucket iterates as a, b, c.
    let reference = insert_loop(&pairs);
    assert_eq!(reference.len(), 5);
    assert_eq!(reference.get(&key_a), Some(&9));
    assert_eq!(reference.get(&key_b), Some(&8));
    let bucket_ids: Vec<u32> = reference
        .iter()
        .filter(|(key, _)| key.forced_hash == 0xFEED)
        .map(|(key, _)| key.id)
        .collect();
    assert_eq!(
        bucket_ids,
        vec![1, 2, 3],
        "bucket keeps first-occurrence order"
    );
}

/// Extension paths agree on a batch overlapping a non-empty base:
/// overwrites, in-batch duplicates and fresh keys all land on the tree a
/// direct bulk build of the concatenated input produces.
#[test]
fn extend_paths_agree_on_overlap() {
    let base: Vec<(u64, u64)> = (0..48_u64).map(|i| (i, i)).collect();
    let batch: Vec<(u64, u64)> = vec![
        (3, 333),
        (100, 100),
        (7, 777),
        (7, 778),
        (101, 101),
        (0, 999),
    ];
    assert_extend_path_equivalence(&base, &batch);
}

/// Extension paths agree when the overlap happens inside full-hash
/// collision buckets: overwriting an existing collider and appending a new
/// one behave identically on every path.
#[test]
fn extend_paths_agree_on_collision_overlap() {
    let key_a = Collider::new(1, 0xFACE);
    let key_b = Collider::new(2, 0xFACE);
    let key_c = Collider::new(3, 0xFACE);
    let key_d = Collider::new(4, 0xD00D);
    let key_e = Collider::new(5, 0x0777);
    let base: Vec<(Collider, u64)> = vec![(key_a.clone(), 10), (key_b, 20), (key_d, 40)];
    let batch: Vec<(Collider, u64)> = vec![(key_c, 30), (key_a, 11), (key_e, 50)];
    assert_extend_path_equivalence(&base, &batch);
}

/// Extending an empty map equals building from scratch.
#[test]
fn extend_paths_on_empty_base_match_build() {
    let pairs: Vec<(u64, u64)> = (0..40_u64).map(|i| (i * 5, i)).collect();
    let expected = witnesses(&ChampMap::build_from_iter(pairs.clone()));

    let mut standard = ChampMap::new();
    standard.extend(pairs.clone());
    assert_witnesses_eq("empty-base Extend", &witnesses(&standard), &expected);

    let mut batched = ChampMap::new();
    batched.batch_extend(pairs.clone());
    assert_witnesses_eq("empty-base batch", &witnesses(&batched), &expected);

    let mut rebuilt = ChampMap::new();
    rebuilt.extend_rebuild_whole_map(pairs);
    assert_witnesses_eq("empty-base rebuild", &witnesses(&rebuilt), &expected);
}
