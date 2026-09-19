//! How long a value an overwrite, a removal or a batch's growth displaces
//! stays reachable: dropped at the end of the call that displaces it, or
//! trapped in a block a live checkpoint keeps until release, reuse or a
//! rebuild. Each test tracks a `Weak` alongside the `Arc` it watches, so a
//! surviving strong reference shows up as a nonzero count instead of a
//! silent leak.

use std::sync::{Arc, Weak};

use champ_trie::ChampMap;
use champ_trie::adhash::route_hash;

/// The 5-bit fragment `key` lands on at the map root (shift zero).
fn root_fragment(key: u64) -> u32 {
    u32::try_from(route_hash(&key) & 0x1F).expect("masked to five bits")
}

/// The lowest key, starting from `start`, whose root fragment is not in
/// `taken` — used to grow a root data block by one inline entry without
/// colliding with a fragment already in use. Only 32 fragments exist, so a
/// window of 4096 keys always contains an unused one.
fn next_key_with_fresh_fragment(start: u64, taken: &[u64]) -> u64 {
    let taken_fragments: Vec<u32> = taken.iter().copied().map(root_fragment).collect();
    (start..start + 4096)
        .find(|&key| !taken_fragments.contains(&root_fragment(key)))
        .expect("a window of 4096 keys contains an unused fragment")
}

#[test]
fn in_place_insert_overwrite_drops_the_previous_value_at_the_end_of_the_call() {
    let mut map: ChampMap<u64, Arc<u64>> = ChampMap::new();
    let first = Arc::new(1_u64);
    let weak: Weak<u64> = Arc::downgrade(&first);
    map.insert(0, first);
    assert_eq!(weak.strong_count(), 1);

    // No live checkpoint covers the slot: the overwrite rewrites it in
    // place and drops the displaced value before this call returns, handing
    // the caller a clone taken before the drop.
    let returned = map.insert(0, Arc::new(2));
    assert_eq!(
        weak.strong_count(),
        1,
        "only the caller's clone is left once the call has returned"
    );
    drop(returned);
    assert_eq!(
        weak.strong_count(),
        0,
        "the in-place overwrite dropped the original at the end of the call"
    );
}

#[test]
fn batch_overwrite_without_growth_and_without_a_checkpoint_drops_at_the_end_of_the_call() {
    let mut map: ChampMap<u64, Arc<u64>> = ChampMap::new();
    let first = Arc::new(1_u64);
    let weak: Weak<u64> = Arc::downgrade(&first);
    let sibling = next_key_with_fresh_fragment(1, &[0]);
    // One batch_extend on an empty map builds fresh storage directly, and
    // no checkpoint is ever taken over the result.
    map.batch_extend([(0_u64, first), (sibling, Arc::new(9))]);
    assert_eq!(weak.strong_count(), 1);

    // Same two keys, same bitmap: the batch does not grow the block, and
    // no live checkpoint covers the slot, so both entries rewrite in place
    // and the previous value drops before this call returns.
    map.batch_extend([(0_u64, Arc::new(2)), (sibling, Arc::new(3))]);
    assert_eq!(
        weak.strong_count(),
        0,
        "a batch overwrite in a block it does not grow, with no live \
         checkpoint over the slot, drops the previous value at the end of \
         the call"
    );
}

#[test]
fn batch_overwrite_without_growth_below_a_checkpoint_leaves_one_dead_copy() {
    let mut map: ChampMap<u64, Arc<u64>> = ChampMap::new();
    let first = Arc::new(1_u64);
    let weak: Weak<u64> = Arc::downgrade(&first);
    // One batch_extend on an empty map builds fresh storage directly: no
    // prior block exists yet to leave a copy behind.
    map.batch_extend([(0_u64, first)]);
    assert_eq!(weak.strong_count(), 1);

    let checkpoint = map.checkpoint();
    // Same key, same bitmap: the batch does not grow the block that holds
    // it, but the checkpoint covers the slot, so the block copies instead
    // of patching in place. `batch_extend` never hands a displaced value
    // back to its caller, so the one dead copy the checkpoint kept alive is
    // the whole explanation for a nonzero count here.
    map.batch_extend([(0_u64, Arc::new(2))]);
    assert_eq!(
        weak.strong_count(),
        1,
        "the block below the checkpoint copied instead of patching in place, \
         leaving the one dead copy of the previous value the checkpoint \
         protects"
    );
    drop(checkpoint);
}

#[test]
fn batch_overwrite_with_growth_of_the_same_block_needs_a_rebuild_to_reclaim() {
    let mut map: ChampMap<u64, Arc<u64>> = ChampMap::new();
    let first = Arc::new(1_u64);
    let weak: Weak<u64> = Arc::downgrade(&first);
    map.batch_extend([(0_u64, first)]);
    assert_eq!(weak.strong_count(), 1);

    // A second key on a fragment key 0 does not already use: the root's
    // data block gains an entry, which always copies the block, whether or
    // not any checkpoint is held.
    let sibling = next_key_with_fresh_fragment(1, &[0]);
    map.batch_extend([(0_u64, Arc::new(2)), (sibling, Arc::new(9))]);
    assert_eq!(
        weak.strong_count(),
        1,
        "growing the block copied it and left the previous value behind, \
         unreused"
    );

    map.extend_rebuild_whole_map([]);
    assert_eq!(
        weak.strong_count(),
        0,
        "the rebuild retires the old storage, dropping every block it \
         never reused"
    );
}

#[test]
fn remove_leaves_the_original_until_a_rebuild_reclaims_it() {
    let mut map: ChampMap<u64, Arc<u64>> = ChampMap::new();
    let first = Arc::new(1_u64);
    let weak: Weak<u64> = Arc::downgrade(&first);
    let sibling = next_key_with_fresh_fragment(1, &[0]);
    map.batch_extend([(0_u64, first), (sibling, Arc::new(9))]);
    assert_eq!(weak.strong_count(), 1);

    let returned = map.remove(&0).expect("key 0 is present");
    assert_eq!(
        weak.strong_count(),
        2,
        "remove clones the value for its caller and leaves the original in \
         the block it shrinks"
    );
    drop(returned);
    assert_eq!(
        weak.strong_count(),
        1,
        "the original stays behind in the shrunk block's dead copy"
    );

    map.extend_rebuild_whole_map([]);
    assert_eq!(
        weak.strong_count(),
        0,
        "the rebuild retires the old storage that held it"
    );
}

#[test]
fn a_held_checkpoint_keeps_an_overwritten_value_alive_until_release() {
    let mut map: ChampMap<u64, Arc<u64>> = ChampMap::new();
    let first = Arc::new(1_u64);
    let weak: Weak<u64> = Arc::downgrade(&first);
    map.insert(0, first);
    assert_eq!(weak.strong_count(), 1);

    let checkpoint = map.checkpoint();
    let returned = map.insert(0, Arc::new(2));
    drop(returned);
    assert_eq!(
        weak.strong_count(),
        1,
        "a live checkpoint keeps the block below it from being patched in \
         place, so the previous value stays counted after the call"
    );

    map.rollback(checkpoint);
    assert_eq!(
        weak.strong_count(),
        1,
        "rolling back to the checkpoint keeps the value live in the map \
         rather than reclaiming it"
    );
    assert_eq!(
        map.get(&0).map(|value| **value),
        Some(1),
        "the map itself reads the previous value again after rollback"
    );
}
