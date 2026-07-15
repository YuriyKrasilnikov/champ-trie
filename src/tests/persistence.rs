use std::panic::{AssertUnwindSafe, catch_unwind};

use crate::{ChampMap, ChampMapSync};

#[test]
fn checkpoint_tokens_track_exact_epoch_liveness() {
    let map = ChampMap::<u32, u32>::new();
    assert!(!map.has_live_checkpoints());

    let checkpoint = map.checkpoint();
    assert!(map.has_live_checkpoints());
    let clone = checkpoint.clone();
    drop(clone);
    assert!(map.has_live_checkpoints());
    drop(checkpoint);
    assert!(!map.has_live_checkpoints());
}

#[test]
fn sync_checkpoint_tokens_track_exact_epoch_liveness() {
    let map = ChampMapSync::<u32, u32>::new();
    assert!(!map.has_live_checkpoints());
    let checkpoint = map.checkpoint();
    assert!(map.has_live_checkpoints());
    drop(checkpoint);
    assert!(!map.has_live_checkpoints());
}

/// Checkpoint + insert + rollback = original state.
#[test]
fn rollback_after_insert() {
    let mut map = ChampMap::new();
    map.insert(1, 10);
    map.insert(2, 20);

    let cp = map.checkpoint();
    let saved_len = map.len();
    let saved_adhash = map.adhash();

    map.insert(3, 30);
    map.insert(4, 40);
    assert_eq!(map.len(), 4);

    map.rollback(cp);
    assert_eq!(map.len(), saved_len);
    assert_eq!(map.adhash(), saved_adhash);
    assert_eq!(map.get(&1), Some(&10));
    assert_eq!(map.get(&2), Some(&20));
    assert_eq!(map.get(&3), None);
    assert_eq!(map.get(&4), None);
}

/// Checkpoint + remove + rollback = original state.
#[test]
fn rollback_after_remove() {
    let mut map = ChampMap::new();
    map.insert("a", 1);
    map.insert("b", 2);

    let cp = map.checkpoint();

    map.remove(&"a");
    assert_eq!(map.len(), 1);

    map.rollback(cp);
    assert_eq!(map.len(), 2);
    assert_eq!(map.get(&"a"), Some(&1));
    assert_eq!(map.get(&"b"), Some(&2));
}

/// Checkpoint on empty map + insert + rollback = empty.
#[test]
fn rollback_to_empty() {
    let mut map: ChampMap<i32, i32> = ChampMap::new();
    let cp = map.checkpoint();

    map.insert(1, 1);
    map.insert(2, 2);

    map.rollback(cp);
    assert!(map.is_empty());
    assert_eq!(map.adhash(), 0);
}

/// A checkpoint taken on a branch that a later rollback discarded is stale:
/// replaying it must panic before touching the arena, and the caught panic
/// must leave the map exactly as it was.
///
/// Without epoch invalidation the abandoned checkpoint's saved arena lengths
/// still name live slots that intervening work has reused, so the rollback
/// silently installs a corrupted mix of the two branches instead of panicking.
#[test]
fn abandoned_branch_checkpoint_is_stale_and_panic_leaves_map_intact() {
    let mut map = ChampMap::new();
    map.insert(1, 10);
    let early = map.checkpoint();
    map.insert(2, 20);
    let abandoned = map.checkpoint();

    map.rollback(early);
    map.insert(3, 30);

    // State snapshot the failed rollback must preserve.
    let len_before = map.len();
    let adhash_before = map.adhash();
    let mut pairs_before: Vec<(i32, i32)> = map.iter().map(|(k, v)| (*k, *v)).collect();
    pairs_before.sort_unstable();

    let outcome = catch_unwind(AssertUnwindSafe(|| map.rollback(abandoned)));
    assert!(outcome.is_err(), "abandoned-branch rollback must panic");

    assert_eq!(map.len(), len_before);
    assert_eq!(map.adhash(), adhash_before);
    assert_eq!(map.get(&1), Some(&10));
    assert_eq!(map.get(&2), None);
    assert_eq!(map.get(&3), Some(&30));
    let mut pairs_after: Vec<(i32, i32)> = map.iter().map(|(k, v)| (*k, *v)).collect();
    pairs_after.sort_unstable();
    assert_eq!(pairs_after, pairs_before);
    assert_eq!(pairs_before, vec![(1, 10), (3, 30)]);

    // The map is fully usable after the caught panic.
    assert_eq!(map.insert(4, 40), None);
    assert_eq!(map.len(), 3);
    assert_eq!(map.get(&4), Some(&40));
}

/// Same abandoned-branch staleness contract for the compatibility facade.
#[test]
fn abandoned_branch_checkpoint_is_stale_and_panic_leaves_map_intact_sync() {
    let mut map = ChampMapSync::new();
    map.insert(1, 10);
    let early = map.checkpoint();
    map.insert(2, 20);
    let abandoned = map.checkpoint();

    map.rollback(early);
    map.insert(3, 30);

    let len_before = map.len();
    let adhash_before = map.adhash();
    let mut pairs_before: Vec<(i32, i32)> = map.iter().map(|(k, v)| (*k, *v)).collect();
    pairs_before.sort_unstable();

    let outcome = catch_unwind(AssertUnwindSafe(|| map.rollback(abandoned)));
    assert!(outcome.is_err(), "abandoned-branch rollback must panic");

    assert_eq!(map.len(), len_before);
    assert_eq!(map.adhash(), adhash_before);
    assert_eq!(map.get(&1), Some(&10));
    assert_eq!(map.get(&2), None);
    assert_eq!(map.get(&3), Some(&30));
    let mut pairs_after: Vec<(i32, i32)> = map.iter().map(|(k, v)| (*k, *v)).collect();
    pairs_after.sort_unstable();
    assert_eq!(pairs_after, pairs_before);
    assert_eq!(pairs_before, vec![(1, 10), (3, 30)]);

    assert_eq!(map.insert(4, 40), None);
    assert_eq!(map.len(), 3);
    assert_eq!(map.get(&4), Some(&40));
}

/// Multiple checkpoints: rollback to the earlier one.
#[test]
fn nested_checkpoints() {
    let mut map = ChampMap::new();
    map.insert(1, 10);
    let cp1 = map.checkpoint();

    map.insert(2, 20);
    let _cp2 = map.checkpoint();

    map.insert(3, 30);

    // Rollback to cp1 (before key 2 and 3 were added).
    map.rollback(cp1);
    assert_eq!(map.len(), 1);
    assert_eq!(map.get(&1), Some(&10));
    assert_eq!(map.get(&2), None);
}
