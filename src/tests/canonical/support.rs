//! Shared witness types and build/extend-path helpers for the canonical
//! tests.

use std::fmt::Debug;
use std::hash::{Hash, Hasher};

use crate::{ChampMap, ChampMapSync};

/// Key with a controllable 64-bit hash (the `CollidingKey` pattern from
/// `tests/collision.rs`): equal `forced_hash` means a full hash collision.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Collider {
    pub(super) id: u32,
    pub(super) forced_hash: u64,
}

impl Collider {
    pub(super) const fn new(id: u32, forced_hash: u64) -> Self {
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
pub(super) struct Witnesses<K, V> {
    pub(super) structural: Vec<u8>,
    pub(super) len: usize,
    pub(super) adhash: u64,
    pub(super) entries: Vec<(K, V)>,
}

pub(super) fn witnesses<K, V>(map: &ChampMap<K, V>) -> Witnesses<K, V>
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

pub(super) fn sync_witnesses<K, V>(map: &ChampMapSync<K, V>) -> Witnesses<K, V>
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
pub(super) fn assert_witnesses_eq<K, V>(
    label: &str,
    actual: &Witnesses<K, V>,
    expected: &Witnesses<K, V>,
) where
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

pub(super) fn insert_loop<K, V>(pairs: &[(K, V)]) -> ChampMap<K, V>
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

pub(super) fn sync_insert_loop<K, V>(pairs: &[(K, V)]) -> ChampMapSync<K, V>
where
    K: Hash + Eq + Clone,
    V: Hash + Clone,
{
    let mut map = ChampMapSync::new();
    for (key, value) in pairs {
        map.insert(key.clone(), value.clone());
    }
    map
}

/// Runs `base` followed by `batch` through every public construction and
/// extension path and compares each one with the sequential insert loop over
/// the same sequence, on all four witnesses.
///
/// Construction paths take the whole sequence at once; extension paths take a
/// map the insert loop built from `base` and hand them `batch`.
pub(super) fn assert_paths_match_insert_loop<K, V>(base: &[(K, V)], batch: &[(K, V)])
where
    K: Hash + Eq + Clone + Debug,
    V: Hash + Clone + Debug + PartialEq,
{
    let merged: Vec<(K, V)> = base.iter().chain(batch).cloned().collect();
    let expected = witnesses(&insert_loop(&merged));

    assert_witnesses_eq(
        "build_from_iter",
        &witnesses(&ChampMap::build_from_iter(merged.clone())),
        &expected,
    );
    let collected: ChampMap<K, V> = merged.iter().cloned().collect();
    assert_witnesses_eq("FromIterator", &witnesses(&collected), &expected);
    let mut from_empty = ChampMap::new();
    from_empty.batch_extend(merged.clone());
    assert_witnesses_eq("empty-map batch_extend", &witnesses(&from_empty), &expected);

    let mut extended = insert_loop(base);
    extended.extend(batch.to_vec());
    assert_witnesses_eq("Extend", &witnesses(&extended), &expected);

    let mut batched = insert_loop(base);
    batched.batch_extend(batch.to_vec());
    assert_witnesses_eq("batch_extend", &witnesses(&batched), &expected);

    let mut rebuilt = insert_loop(base);
    rebuilt.extend_rebuild_whole_map(batch.to_vec());
    assert_witnesses_eq("extend_rebuild_whole_map", &witnesses(&rebuilt), &expected);

    let base_witnesses = witnesses(&insert_loop(base));
    let mut held = insert_loop(base);
    let checkpoint = held.checkpoint();
    held.batch_extend(batch.to_vec());
    assert_witnesses_eq(
        "batch_extend under a checkpoint",
        &witnesses(&held),
        &expected,
    );
    held.rollback(checkpoint);
    assert_witnesses_eq("rollback of that batch", &witnesses(&held), &base_witnesses);

    assert_sync_paths_match_insert_loop(base, batch, &merged, &expected);
}

/// The same comparison through the compatibility facade.
fn assert_sync_paths_match_insert_loop<K, V>(
    base: &[(K, V)],
    batch: &[(K, V)],
    merged: &[(K, V)],
    expected: &Witnesses<K, V>,
) where
    K: Hash + Eq + Clone + Debug,
    V: Hash + Clone + Debug + PartialEq,
{
    let built = ChampMapSync::build_from_iter(merged.to_vec());
    assert_witnesses_eq("sync build_from_iter", &sync_witnesses(&built), expected);
    let collected: ChampMapSync<K, V> = merged.iter().cloned().collect();
    assert_witnesses_eq("sync FromIterator", &sync_witnesses(&collected), expected);
    let mut from_empty = ChampMapSync::new();
    from_empty.batch_extend(merged.to_vec());
    assert_witnesses_eq(
        "sync empty-map batch_extend",
        &sync_witnesses(&from_empty),
        expected,
    );

    let mut extended = sync_insert_loop(base);
    extended.extend(batch.to_vec());
    assert_witnesses_eq("sync Extend", &sync_witnesses(&extended), expected);

    let mut batched = sync_insert_loop(base);
    batched.batch_extend(batch.to_vec());
    assert_witnesses_eq("sync batch_extend", &sync_witnesses(&batched), expected);

    let mut rebuilt = sync_insert_loop(base);
    rebuilt.extend_rebuild_whole_map(batch.to_vec());
    assert_witnesses_eq(
        "sync extend_rebuild_whole_map",
        &sync_witnesses(&rebuilt),
        expected,
    );
}

/// Builds one input through every public construction path.
pub(super) fn assert_build_path_equivalence<K, V>(pairs: &[(K, V)])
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
pub(super) fn assert_extend_path_equivalence<K, V>(base: &[(K, V)], batch: &[(K, V)])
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
pub(super) fn collider_multiset(map: &ChampMap<Collider, u64>) -> Vec<(u64, u32, u64)> {
    let mut set: Vec<(u64, u32, u64)> = map
        .iter()
        .map(|(key, value)| (key.forced_hash, key.id, *value))
        .collect();
    set.sort_unstable();
    set
}
