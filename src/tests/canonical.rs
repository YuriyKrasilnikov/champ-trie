//! Canonical-form witnesses: same contents must produce the same live tree.
//!
//! The crate head invariant promises "same contents = same structure modulo
//! full-hash collision-entry order". These tests enforce it with the
//! strongest witness stack available in-process:
//!
//! - `structural_bytes` — the stable in-process description of the live tree,
//! - `len` and `adhash` — content-multiset witnesses,
//! - the collected `iter()` sequence — pins entry order, including
//!   collision-bucket order, which every write path here shares because all
//!   of them keep the first-occurrence position of a key and append new
//!   colliding keys at the bucket tail.
//!
//! Comparisons run across insertion orders and public write paths (insert,
//! bulk build, batch merge, whole-map rebuild, and remove).

use std::fmt::Debug;
use std::hash::{Hash, Hasher};

use crate::adhash;
use crate::node;
use crate::{ChampMap, ChampMapSync};

/// Key with a controllable 64-bit hash (the `CollidingKey` pattern from
/// `tests/collision.rs`): equal `forced_hash` means a full hash collision.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Collider {
    id: u32,
    forced_hash: u64,
}

impl Collider {
    const fn new(id: u32, forced_hash: u64) -> Self {
        Self { id, forced_hash }
    }
}

impl Hash for Collider {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.forced_hash.hash(state);
    }
}

/// The four canonical witnesses of one map state.
#[derive(Debug, PartialEq, Eq)]
struct Witnesses<K, V> {
    structural: Vec<u8>,
    len: usize,
    adhash: u64,
    entries: Vec<(K, V)>,
}

fn witnesses<K, V>(map: &ChampMap<K, V>) -> Witnesses<K, V>
where
    K: Hash + Clone,
    V: Hash + Clone,
{
    Witnesses {
        structural: map.structural_bytes(),
        len: map.len(),
        adhash: map.adhash(),
        entries: map.iter().map(|(k, v)| (k.clone(), v.clone())).collect(),
    }
}

fn sync_witnesses<K, V>(map: &ChampMapSync<K, V>) -> Witnesses<K, V>
where
    K: Hash + Clone,
    V: Hash + Clone,
{
    Witnesses {
        structural: map.structural_bytes(),
        len: map.len(),
        adhash: map.adhash(),
        entries: map.iter().map(|(k, v)| (k.clone(), v.clone())).collect(),
    }
}

/// Compares all four witnesses; the structural byte stream goes last so that a
/// content-level divergence is reported before a purely structural one.
fn assert_witnesses_eq<K, V>(label: &str, actual: &Witnesses<K, V>, expected: &Witnesses<K, V>)
where
    K: Debug + PartialEq,
    V: Debug + PartialEq,
{
    assert_eq!(actual.len, expected.len, "{label}: len diverged");
    assert_eq!(actual.adhash, expected.adhash, "{label}: adhash diverged");
    assert_eq!(
        actual.entries, expected.entries,
        "{label}: iter() sequence diverged"
    );
    assert_eq!(
        actual.structural, expected.structural,
        "{label}: structural bytes diverged"
    );
}

fn insert_loop<K, V>(pairs: &[(K, V)]) -> ChampMap<K, V>
where
    K: Hash + Eq + Clone,
    V: Hash + Clone,
{
    let mut map = ChampMap::new();
    for (key, value) in pairs {
        map.insert(key.clone(), value.clone());
    }
    map
}

/// Builds one input through every public construction path.
fn assert_build_path_equivalence<K, V>(pairs: &[(K, V)])
where
    K: Hash + Eq + Clone + Debug,
    V: Hash + Clone + Debug + PartialEq,
{
    let expected = witnesses(&insert_loop(pairs));
    let direct = ChampMap::build_from_iter(pairs.to_vec());
    assert_witnesses_eq("direct build", &witnesses(&direct), &expected);

    let collected: ChampMap<K, V> = pairs.iter().cloned().collect();
    assert_witnesses_eq("FromIterator", &witnesses(&collected), &expected);

    let mut batched = ChampMap::new();
    batched.batch_extend(pairs.to_vec());
    assert_witnesses_eq("empty-map batch", &witnesses(&batched), &expected);
}

/// Extends a non-empty base through every public extension path.
fn assert_extend_path_equivalence<K, V>(base: &[(K, V)], batch: &[(K, V)])
where
    K: Hash + Eq + Clone + Debug,
    V: Hash + Clone + Debug + PartialEq,
{
    let merged: Vec<(K, V)> = base.iter().chain(batch).cloned().collect();
    let expected = witnesses(&ChampMap::build_from_iter(merged));

    let mut inserted = ChampMap::build_from_iter(base.to_vec());
    for (key, value) in batch.iter().cloned() {
        inserted.insert(key, value);
    }
    assert_witnesses_eq("repeated insert", &witnesses(&inserted), &expected);

    let mut standard = ChampMap::build_from_iter(base.to_vec());
    standard.extend(batch.to_vec());
    assert_witnesses_eq("Extend", &witnesses(&standard), &expected);

    let mut batched = ChampMap::build_from_iter(base.to_vec());
    batched.batch_extend(batch.to_vec());
    assert_witnesses_eq("batch_extend", &witnesses(&batched), &expected);

    let mut rebuilt = ChampMap::build_from_iter(base.to_vec());
    rebuilt.extend_rebuild_whole_map(batch.to_vec());
    assert_witnesses_eq("extend_rebuild_whole_map", &witnesses(&rebuilt), &expected);
}

/// Projects a collider map into a sorted multiset for comparisons that must
/// ignore collision-bucket order.
fn collider_multiset(map: &ChampMap<Collider, u64>) -> Vec<(u64, u32, u64)> {
    let mut set: Vec<(u64, u32, u64)> = map
        .iter()
        .map(|(key, value)| (key.forced_hash, key.id, *value))
        .collect();
    set.sort_unstable();
    set
}

// ---------------------------------------------------------------------------
// Insertion order and write path — byte-level canonicity
// ---------------------------------------------------------------------------

/// Insertion order must not affect the resulting structure: three orders of
/// the same three entries agree on every witness, byte-for-byte.
#[test]
fn insert_order_permutations_share_structure() {
    let orders: [&[(i32, i32)]; 3] = [
        &[(1, 10), (2, 20), (3, 30)],
        &[(3, 30), (2, 20), (1, 10)],
        &[(2, 20), (3, 30), (1, 10)],
    ];

    let expected = witnesses(&insert_loop(orders[0]));
    assert_eq!(expected.len, 3);
    for pairs in &orders[1..] {
        assert_witnesses_eq(
            "permuted insert order",
            &witnesses(&insert_loop(pairs)),
            &expected,
        );
    }
}

/// 100 entries built forward, backward, interleaved and via bulk build from
/// a rotated order — all four ways land on the same bytes. Hash-distinct
/// keys make the whole `iter()` sequence canonical, so it is compared
/// exactly.
#[test]
fn insert_order_100_entries_share_structure() {
    let entries: Vec<(u64, u64)> = (0..100_u64).map(|i| (i, i * 7)).collect();

    let forward = insert_loop(&entries);
    let mut reversed = entries.clone();
    reversed.reverse();
    let backward = insert_loop(&reversed);
    let interleaved_pairs: Vec<(u64, u64)> = entries
        .iter()
        .step_by(2)
        .chain(entries.iter().skip(1).step_by(2))
        .copied()
        .collect();
    let interleaved = insert_loop(&interleaved_pairs);
    let mut rotated = entries;
    rotated.rotate_left(37);
    let bulk = ChampMap::build_from_iter(rotated);

    let expected = witnesses(&forward);
    assert_eq!(expected.len, 100);
    assert_witnesses_eq("backward insert order", &witnesses(&backward), &expected);
    assert_witnesses_eq(
        "interleaved insert order",
        &witnesses(&interleaved),
        &expected,
    );
    assert_witnesses_eq("bulk build of rotated order", &witnesses(&bulk), &expected);
}

/// An overwrite must leave no structural trace: insert-then-overwrite is
/// byte-identical to inserting the final value directly and to a bulk build.
#[test]
fn overwrite_path_matches_direct_build() {
    let mut overwritten = ChampMap::new();
    overwritten.insert(1, 10);
    overwritten.insert(2, 20);
    overwritten.insert(1, 11);

    let direct = insert_loop(&[(2, 20), (1, 11)]);
    let bulk = ChampMap::build_from_iter([(2, 20), (1, 11)]);

    let expected = witnesses(&direct);
    assert_witnesses_eq(
        "overwrite vs direct insert",
        &witnesses(&overwritten),
        &expected,
    );
    assert_witnesses_eq("overwrite vs bulk build", &witnesses(&bulk), &expected);
}

/// A map that went through inserts and removes must be byte-identical to a
/// garbage-free bulk build of the surviving contents — remove has to restore
/// the canonical shape (inlining one-entry subtrees back into parents), and
/// dead COW nodes must stay invisible.
#[test]
fn remove_path_matches_bulk_of_survivors() {
    let mut churned = ChampMap::new();
    for k in 0_u64..96 {
        churned.insert(k, k ^ 0xA5);
    }
    for k in (0_u64..96).step_by(3) {
        assert_eq!(churned.remove(&k), Some(k ^ 0xA5));
    }

    let survivors: Vec<(u64, u64)> = (0_u64..96)
        .filter(|k| k % 3 != 0)
        .map(|k| (k, k ^ 0xA5))
        .collect();
    let bulk = ChampMap::build_from_iter(survivors);

    // Sanity: the insert+remove history really left dead COW nodes behind.
    assert!(churned.arena_len().0 > bulk.arena_len().0);
    assert_witnesses_eq(
        "insert+remove vs bulk of survivors",
        &witnesses(&churned),
        &witnesses(&bulk),
    );
}

/// Deterministic inline witness: two keys sharing the root fragment force a
/// subtree; removing one leaves that subtree with a single entry, which the
/// remove path must inline back into the parent. The result has to be
/// byte-identical to a directly built singleton — a canonical tree cannot
/// contain a one-entry childless subtree.
#[test]
fn remove_collapses_split_subtree_to_inline_entry() {
    let k1 = 0_u64;
    let frag_of = |k: &u64| node::fragment(adhash::route_hash(k), 0);
    let k2 = (1_u64..=4096)
        .find(|k| frag_of(k) == frag_of(&k1) && adhash::route_hash(k) != adhash::route_hash(&k1))
        .expect("some key in 1..=4096 shares the root fragment with key 0");

    let mut map = ChampMap::new();
    map.insert(k1, 10_u64);
    map.insert(k2, 20_u64);
    assert_eq!(map.remove(&k2), Some(20));

    let singleton = ChampMap::build_from_iter([(k1, 10_u64)]);
    assert_witnesses_eq(
        "post-remove inline vs singleton",
        &witnesses(&map),
        &witnesses(&singleton),
    );
}

// ---------------------------------------------------------------------------
// Collision buckets — canonicity modulo bucket order
// ---------------------------------------------------------------------------

/// Full-hash collision bucket built in three insertion orders plus one bulk
/// build: the `iter()` sequences legitimately differ (bucket order is
/// insertion history), yet structural bytes, `adhash`, and `len` agree because
/// the structural encoder sorts collision-bucket fingerprints.
#[test]
fn collision_bucket_insertion_orders_share_structure() {
    let first = Collider::new(1, 0x0C01_11DE);
    let second = Collider::new(2, 0x0C01_11DE);
    let third = Collider::new(3, 0x0C01_11DE);
    let lone = Collider::new(9, 0x0000_5010);
    let value_of = |key: &Collider| u64::from(key.id) * 100;
    let pairs_in = |order: &[&Collider]| -> Vec<(Collider, u64)> {
        let mut pairs: Vec<(Collider, u64)> = order
            .iter()
            .map(|key| ((*key).clone(), value_of(key)))
            .collect();
        pairs.push((lone.clone(), 900));
        pairs
    };

    let reference = insert_loop(&pairs_in(&[&first, &second, &third]));
    let permuted = insert_loop(&pairs_in(&[&third, &first, &second]));
    let bulk = ChampMap::build_from_iter(pairs_in(&[&second, &third, &first]));

    let expected = witnesses(&reference);
    for (label, map) in [
        ("permuted collider order", &permuted),
        ("bulk collider build", &bulk),
    ] {
        let actual = witnesses(map);
        assert_eq!(actual.len, expected.len, "{label}: len diverged");
        assert_eq!(actual.adhash, expected.adhash, "{label}: adhash diverged");
        assert_eq!(
            collider_multiset(map),
            collider_multiset(&reference),
            "{label}: entry multiset diverged"
        );
        assert_eq!(
            actual.structural, expected.structural,
            "{label}: structural bytes diverged"
        );
    }

    // The histories really produce different bucket orders, so the structural
    // equality above comes from normalization rather than identical history.
    assert_ne!(expected.entries, witnesses(&permuted).entries);
}

// ---------------------------------------------------------------------------
// Public construction and extension paths
// ---------------------------------------------------------------------------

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

// ---------------------------------------------------------------------------
// ChampMapSync — the same equivalences through the compatibility facade
// ---------------------------------------------------------------------------

/// Sync construction agrees with the primary facade on duplicate keys.
#[test]
fn sync_build_agrees_on_duplicate_keys() {
    let pairs: Vec<(u64, u64)> = vec![
        (5, 50),
        (1, 10),
        (5, 51),
        (2, 20),
        (1, 11),
        (5, 52),
        (3, 30),
    ];

    let expected = witnesses(&ChampMap::build_from_iter(pairs.clone()));
    let map = ChampMapSync::build_from_iter(pairs.clone());
    assert_witnesses_eq("sync build", &sync_witnesses(&map), &expected);
    let collected: ChampMapSync<_, _> = pairs.into_iter().collect();
    assert_witnesses_eq("sync collect", &sync_witnesses(&collected), &expected);
}

/// Sync build and extension paths preserve full-hash collisions.
#[test]
fn sync_paths_agree_on_collisions_and_extend_overlap() {
    let key_a = Collider::new(1, 0xC0DE);
    let key_b = Collider::new(2, 0xC0DE);
    let key_c = Collider::new(3, 0xC0DE);
    let key_d = Collider::new(4, 0xAB1E);
    let base: Vec<(Collider, u64)> = vec![(key_a.clone(), 10), (key_b.clone(), 20), (key_d, 40)];
    let batch: Vec<(Collider, u64)> =
        vec![(key_c, 30), (key_b, 21), (key_a.clone(), 11), (key_a, 12)];

    let build_expected = witnesses(&ChampMap::build_from_iter(base.clone()));
    let map = ChampMapSync::build_from_iter(base.clone());
    assert_witnesses_eq(
        "sync collision build",
        &sync_witnesses(&map),
        &build_expected,
    );

    let merged: Vec<(Collider, u64)> = base.iter().chain(&batch).cloned().collect();
    let extend_expected = witnesses(&ChampMap::build_from_iter(merged));
    let mut standard = ChampMapSync::build_from_iter(base.clone());
    standard.extend(batch.clone());
    assert_witnesses_eq("sync Extend", &sync_witnesses(&standard), &extend_expected);

    let mut batched = ChampMapSync::build_from_iter(base.clone());
    batched.batch_extend(batch.clone());
    assert_witnesses_eq("sync batch", &sync_witnesses(&batched), &extend_expected);

    let mut rebuilt = ChampMapSync::build_from_iter(base);
    rebuilt.extend_rebuild_whole_map(batch);
    assert_witnesses_eq(
        "sync extend_rebuild_whole_map",
        &sync_witnesses(&rebuilt),
        &extend_expected,
    );
}
