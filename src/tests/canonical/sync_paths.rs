//! `ChampMapSync` — the same equivalences through the compatibility facade.

use crate::{ChampMap, ChampMapSync};

use super::support::{Collider, assert_witnesses_eq, sync_witnesses, witnesses};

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
