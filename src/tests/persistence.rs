use std::panic::{AssertUnwindSafe, catch_unwind};

use crate::arena::ChampArena;
use crate::node::{Entry, Node};
use crate::store::{ChampStore, StoreCheckpoint};
use crate::{ChampCheckpointError, ChampMap, ChampMapSync, CheckpointArena};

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
/// Without per-arena tail-stamp validation, the abandoned checkpoint's saved
/// arena lengths could still name slots that intervening work has reused —
/// even at the exact same lengths, since every allocation is stamped afresh —
/// so a bare length check would silently install a corrupted mix of the two
/// branches instead of panicking.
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

/// Multiple checkpoints: rollback to the earlier one discards the later
/// checkpoint's own prefix too, so replaying it afterward is rejected.
#[test]
fn nested_checkpoints() {
    let mut map = ChampMap::new();
    map.insert(1, 10);
    let cp1 = map.checkpoint();

    map.insert(2, 20);
    let cp2 = map.checkpoint();

    map.insert(3, 30);

    // Rollback to cp1 (before key 2 and 3 were added).
    map.rollback(cp1);
    assert_eq!(map.len(), 1);
    assert_eq!(map.get(&1), Some(&10));
    assert_eq!(map.get(&2), None);

    // `cp2` was taken *after* `cp1` and named a longer prefix that the
    // rollback above discarded, so replaying it is rejected.
    let outcome = catch_unwind(AssertUnwindSafe(|| map.rollback(cp2)));
    assert!(
        outcome.is_err(),
        "a checkpoint newer than the target must be stale"
    );
    assert_eq!(map.len(), 1);
    assert_eq!(map.get(&1), Some(&10));
}

/// Same staleness contract for the compatibility facade.
#[test]
fn nested_checkpoints_sync() {
    let mut map = ChampMapSync::new();
    map.insert(1, 10);
    let cp1 = map.checkpoint();

    map.insert(2, 20);
    let cp2 = map.checkpoint();

    map.insert(3, 30);

    map.rollback(cp1);
    assert_eq!(map.len(), 1);
    assert_eq!(map.get(&1), Some(&10));
    assert_eq!(map.get(&2), None);

    let outcome = catch_unwind(AssertUnwindSafe(|| map.rollback(cp2)));
    assert!(
        outcome.is_err(),
        "a checkpoint newer than the target must be stale"
    );
    assert_eq!(map.len(), 1);
    assert_eq!(map.get(&1), Some(&10));
}

/// B2: rolling back to an inner checkpoint does not by itself invalidate an
/// earlier, outer checkpoint whose shorter prefix was never overwritten, so
/// rolling back further to that outer checkpoint afterward is legal and
/// restores exactly the state it saved.
#[test]
fn outer_checkpoint_survives_rollback_to_a_later_inner_checkpoint() {
    let mut map = ChampMap::new();
    map.insert(1, 10);
    let outer = map.checkpoint();
    let outer_len = map.len();
    let outer_adhash = map.adhash();
    let outer_arena_len = map.arena_len();

    map.insert(2, 20);
    let inner = map.checkpoint();
    map.insert(3, 30);

    map.rollback(inner);
    assert_eq!(map.len(), 2);
    assert_eq!(map.get(&2), Some(&20));

    // `outer` predates `inner`; its prefix in every arena was never
    // overwritten by the rollback above, so it must still validate.
    map.rollback(outer);
    assert_eq!(map.len(), outer_len);
    assert_eq!(map.adhash(), outer_adhash);
    assert_eq!(map.arena_len(), outer_arena_len);
    assert_eq!(map.get(&1), Some(&10));
    assert_eq!(map.get(&2), None);
    assert_eq!(map.get(&3), None);
}

/// Same B2 guarantee through the compatibility facade.
#[test]
fn outer_checkpoint_survives_rollback_to_a_later_inner_checkpoint_sync() {
    let mut map = ChampMapSync::new();
    map.insert(1, 10);
    let outer = map.checkpoint();
    let outer_len = map.len();
    let outer_adhash = map.adhash();
    let outer_arena_len = map.arena_len();

    map.insert(2, 20);
    let inner = map.checkpoint();
    map.insert(3, 30);

    map.rollback(inner);
    assert_eq!(map.len(), 2);

    map.rollback(outer);
    assert_eq!(map.len(), outer_len);
    assert_eq!(map.adhash(), outer_adhash);
    assert_eq!(map.arena_len(), outer_arena_len);
    assert_eq!(map.get(&1), Some(&10));
    assert_eq!(map.get(&2), None);
    assert_eq!(map.get(&3), None);
}

/// A later branch that happens to regrow every arena back to the exact
/// lengths a discarded checkpoint recorded (an ABA on length alone) is still
/// distinguished by each arena's own allocation-tail stamp, and rejected
/// without mutating the map.
#[test]
fn aba_at_equal_arena_length_is_rejected_and_map_is_unchanged() {
    let mut map = ChampMap::new();
    map.insert(1, 10);
    let retained = map.checkpoint();
    map.insert(2, 20);
    let discarded = map.checkpoint();
    let discarded_arena_len = map.arena_len();

    // A clone of `retained` stays alive, so the replacement branch copies
    // exactly what the discarded branch copied and regrows every arena to
    // the same length.
    let held = retained.clone();
    map.rollback(retained);
    map.insert(3, 30);
    drop(held);
    assert_eq!(
        map.arena_len(),
        discarded_arena_len,
        "the replacement branch must reach the discarded checkpoint's arena \
         lengths for this to be a genuine equal-length (ABA) case"
    );

    let before = (
        map.len(),
        map.adhash(),
        map.get(&1).copied(),
        map.get(&3).copied(),
    );
    let outcome = catch_unwind(AssertUnwindSafe(|| map.rollback(discarded)));
    assert!(
        outcome.is_err(),
        "an equal-length stale checkpoint must still be rejected"
    );
    assert_eq!(
        (
            map.len(),
            map.adhash(),
            map.get(&1).copied(),
            map.get(&3).copied()
        ),
        before,
        "a rejected rollback must leave the map untouched"
    );
}

/// Same ABA-rejection contract for the compatibility facade.
#[test]
fn aba_at_equal_arena_length_is_rejected_and_map_is_unchanged_sync() {
    let mut map = ChampMapSync::new();
    map.insert(1, 10);
    let retained = map.checkpoint();
    map.insert(2, 20);
    let discarded = map.checkpoint();
    let discarded_arena_len = map.arena_len();

    // A clone of `retained` stays alive, so the replacement branch copies
    // exactly what the discarded branch copied and regrows every arena to
    // the same length.
    let held = retained.clone();
    map.rollback(retained);
    map.insert(3, 30);
    drop(held);
    assert_eq!(
        map.arena_len(),
        discarded_arena_len,
        "the replacement branch must reach the discarded checkpoint's arena \
         lengths for this to be a genuine equal-length (ABA) case"
    );

    let before = (
        map.len(),
        map.adhash(),
        map.get(&1).copied(),
        map.get(&3).copied(),
    );
    let outcome = catch_unwind(AssertUnwindSafe(|| map.rollback(discarded)));
    assert!(
        outcome.is_err(),
        "an equal-length stale checkpoint must still be rejected"
    );
    assert_eq!(
        (
            map.len(),
            map.adhash(),
            map.get(&1).copied(),
            map.get(&3).copied()
        ),
        before,
        "a rejected rollback must leave the map untouched"
    );
}

/// `ChampStore::validate_checkpoint` checks the nodes, entries, and children
/// arenas before `ChampMap::rollback` mutates any of them, so a checkpoint
/// invalid in only one arena is refused without touching the other two — the
/// three-arena rollback is all-or-nothing.
///
/// Demonstrated directly at the storage layer: a hand-assembled
/// `StoreCheckpoint` reuses one arena's genuinely valid nodes/entries prefix
/// together with a `children` checkpoint that is foreign to it (taken from an
/// unrelated arena). Validation reports exactly that arena and rejects the
/// whole checkpoint. The second half of this test documents *why* validating
/// first matters: skipping straight to the raw, unchecked `rollback` — which
/// truncates each arena in turn without validating any of them first —
/// truncates the nodes arena successfully and only then panics on the
/// foreign children checkpoint, leaving the store visibly,
/// non-transactionally, half rolled back. That
/// failure mode is exactly what `ChampMap::rollback`'s validate-before-mutate
/// order (see `src/map.rs`) makes unreachable through the public API.
#[test]
fn store_checkpoint_validation_rejects_one_bad_arena_without_touching_the_others() {
    fn empty_node(store: &mut ChampArena<u32, u32>) -> safe_bump::Idx<Node<u32, u32>> {
        let data = store.alloc_entries(std::iter::empty::<Entry<u32, u32>>());
        let children = store.alloc_children(std::iter::empty());
        store.alloc_node(Node::Inner {
            data_map: 0,
            node_map: 0,
            data,
            children,
            adhash: 0,
        })
    }

    let mut store: ChampArena<u32, u32> = ChampArena::new();
    let _ = empty_node(&mut store);
    let early = store.checkpoint(); // nodes=1, entries=0, children=0
    let _ = empty_node(&mut store);
    let _ = empty_node(&mut store); // nodes=3, entries=0, children=0

    let mut other: ChampArena<u32, u32> = ChampArena::new();
    let other_node = empty_node(&mut other);
    let _ = other.alloc_children(std::iter::once(other_node));
    let foreign_children = other.checkpoint().children; // foreign to `store`

    let mixed = StoreCheckpoint {
        nodes: early.nodes,
        entries: early.entries,
        children: foreign_children,
    };

    assert_eq!(
        store.validate_checkpoint(mixed),
        Err(ChampCheckpointError::ForeignMap {
            arena: CheckpointArena::Children
        }),
        "the foreign children checkpoint must be reported, independent of the \
         genuinely valid nodes/entries prefix"
    );
    assert_eq!(
        store.arena_len(),
        (3, 0, 0),
        "validation alone must never mutate the store"
    );

    let bypassed = catch_unwind(AssertUnwindSafe(|| store.rollback(mixed)));
    assert!(
        bypassed.is_err(),
        "the raw, unvalidated rollback still panics on the foreign children checkpoint"
    );
    assert_eq!(
        store.arena_len(),
        (early.nodes.len(), 0, 0),
        "but by then the unchecked call already truncated the nodes arena — \
         exactly the partial mutation `ChampMap::rollback` avoids by \
         validating every arena first"
    );
}
