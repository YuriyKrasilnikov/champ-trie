//! Non-panicking checkpoint validation and rollback: which arena rejects a
//! checkpoint, why, and what the map looks like afterwards.

use std::error::Error;
use std::panic::{AssertUnwindSafe, catch_unwind};

use crate::{ChampCheckpointError, ChampMap, ChampMapSync, CheckpointArena};

fn pairs(map: &ChampMap<i32, i32>) -> Vec<(i32, i32)> {
    let mut pairs: Vec<(i32, i32)> = map.iter().map(|(k, v)| (*k, *v)).collect();
    pairs.sort_unstable();
    pairs
}

#[test]
fn validate_accepts_a_live_checkpoint_without_mutating_the_map() {
    let mut map = ChampMap::new();
    map.insert(1, 10);
    let cp = map.checkpoint();
    map.insert(2, 20);
    let before = (map.len(), map.adhash(), map.arena_len(), pairs(&map));

    assert_eq!(map.validate_checkpoint(&cp), Ok(()));
    assert_eq!(
        map.validate_checkpoint(&cp),
        Ok(()),
        "validation is repeatable"
    );
    assert_eq!(
        (map.len(), map.adhash(), map.arena_len(), pairs(&map)),
        before,
        "validation must not touch the map"
    );
    assert!(
        map.has_live_checkpoints(),
        "validation borrows the handle and does not consume it"
    );
    assert_eq!(map.try_rollback(cp), Ok(()));
    assert_eq!(pairs(&map), vec![(1, 10)]);
}

#[test]
fn a_deeper_rollback_leaves_a_later_checkpoint_beyond_the_current_length() {
    let mut map = ChampMap::new();
    map.insert(1, 10);
    let early = map.checkpoint();
    map.insert(2, 20);
    let later = map.checkpoint();
    let (later_nodes, _, _) = map.arena_len();

    map.rollback(early);
    let (current_nodes, _, _) = map.arena_len();
    assert!(current_nodes < later_nodes);

    assert_eq!(
        map.validate_checkpoint(&later),
        Err(ChampCheckpointError::BeyondCurrent {
            arena: CheckpointArena::Nodes,
            checkpoint_len: later_nodes,
            current_len: current_nodes,
        }),
        "the nodes arena is checked first and reports the discarded prefix"
    );
    assert_eq!(
        map.try_rollback(later).unwrap_err().arena(),
        CheckpointArena::Nodes
    );
}

#[test]
fn an_equal_length_replacement_branch_is_reported_as_a_diverged_prefix() {
    let mut map = ChampMap::new();
    map.insert(1, 10);
    let retained = map.checkpoint();
    map.insert(2, 20);
    let discarded = map.checkpoint();
    let discarded_len = map.arena_len();

    // A clone of `retained` stays alive, so the replacement branch copies
    // exactly what the discarded branch copied and regrows every arena to
    // the same length.
    let held = retained.clone();
    map.rollback(retained);
    map.insert(3, 30);
    drop(held);
    assert_eq!(
        map.arena_len(),
        discarded_len,
        "the replacement branch must regrow every arena to the discarded length"
    );

    let error = map.validate_checkpoint(&discarded).unwrap_err();
    assert_eq!(
        error,
        ChampCheckpointError::DivergedPrefix {
            arena: CheckpointArena::Nodes,
            checkpoint_len: discarded_len.0,
        }
    );
    assert_eq!(error.arena(), CheckpointArena::Nodes);
}

#[test]
fn a_checkpoint_of_another_map_is_foreign() {
    let mut owner = ChampMap::new();
    owner.insert(1, 10);
    let cp = owner.checkpoint();

    let mut other: ChampMap<i32, i32> = ChampMap::new();
    assert_eq!(
        other.validate_checkpoint(&cp),
        Err(ChampCheckpointError::ForeignMap {
            arena: CheckpointArena::Nodes
        }),
        "a map that never issued a checkpoint rejects every handle as foreign"
    );
    other.insert(1, 10);
    let _ = other.checkpoint();
    assert_eq!(
        other.validate_checkpoint(&cp),
        Err(ChampCheckpointError::ForeignMap {
            arena: CheckpointArena::Nodes
        }),
        "equal contents on another map do not make its arenas the same arenas"
    );
    assert_eq!(owner.validate_checkpoint(&cp), Ok(()));
}

#[test]
fn a_whole_map_rebuild_makes_earlier_checkpoints_foreign() {
    let mut map = ChampMap::new();
    map.insert(1, 10);
    let cp = map.checkpoint();
    map.extend_rebuild_whole_map(std::iter::once((2, 20)));

    assert_eq!(
        map.validate_checkpoint(&cp),
        Err(ChampCheckpointError::ForeignMap {
            arena: CheckpointArena::Nodes
        })
    );
    assert_eq!(
        map.try_rollback(cp).unwrap_err().arena(),
        CheckpointArena::Nodes
    );
    assert_eq!(pairs(&map), vec![(1, 10), (2, 20)]);
}

#[test]
fn a_rejected_try_rollback_leaves_the_map_unchanged_and_consumes_the_handle() {
    let mut map = ChampMap::new();
    map.insert(1, 10);
    let early = map.checkpoint();
    map.insert(2, 20);
    let abandoned = map.checkpoint();
    map.rollback(early);
    map.insert(3, 30);
    let before = (map.len(), map.adhash(), map.arena_len(), pairs(&map));

    let outcome = map.try_rollback(abandoned);
    assert!(outcome.is_err());
    assert_eq!(
        (map.len(), map.adhash(), map.arena_len(), pairs(&map)),
        before
    );
    assert!(
        !map.has_live_checkpoints(),
        "a rejected handle is consumed and no longer counts as live"
    );
    assert_eq!(map.insert(4, 40), None);
    assert_eq!(pairs(&map), vec![(1, 10), (3, 30), (4, 40)]);
}

#[test]
fn try_rollback_restores_exactly_what_rollback_restores() {
    let build = || {
        let mut map = ChampMap::new();
        for k in 0..64 {
            map.insert(k, k * 3);
        }
        let cp = map.checkpoint();
        for k in 32..96 {
            map.insert(k, k + 1);
        }
        for k in 0..16 {
            map.remove(&k);
        }
        (map, cp)
    };
    let (mut by_panic, cp1) = build();
    let (mut by_result, cp2) = build();
    by_panic.rollback(cp1);
    assert_eq!(by_result.try_rollback(cp2), Ok(()));
    assert_eq!(by_result.len(), by_panic.len());
    assert_eq!(by_result.adhash(), by_panic.adhash());
    assert_eq!(by_result.arena_len(), by_panic.arena_len());
    assert_eq!(pairs(&by_result), pairs(&by_panic));
    assert_eq!(by_result.len(), 64);
}

#[test]
fn rollback_panics_with_the_validation_error_text() {
    let mut map = ChampMap::new();
    map.insert(1, 10);
    let early = map.checkpoint();
    map.insert(2, 20);
    let abandoned = map.checkpoint();
    map.rollback(early);
    map.insert(3, 30);

    let expected = map.validate_checkpoint(&abandoned).unwrap_err().to_string();
    let payload = catch_unwind(AssertUnwindSafe(|| map.rollback(abandoned))).unwrap_err();
    let message = payload
        .downcast_ref::<String>()
        .cloned()
        .or_else(|| payload.downcast_ref::<&str>().map(ToString::to_string))
        .expect("panic payload is a message");
    assert!(message.starts_with("foreign or stale checkpoint: "));
    assert!(message.ends_with(&expected), "{message} vs {expected}");
}

#[test]
fn the_compatibility_facade_exposes_validation_and_try_rollback() {
    let mut map = ChampMapSync::new();
    map.insert(1, 10);
    let cp = map.checkpoint();
    map.insert(2, 20);
    assert_eq!(map.validate_checkpoint(&cp), Ok(()));
    assert_eq!(map.try_rollback(cp), Ok(()));
    assert_eq!(map.len(), 1);
    let mut other: ChampMapSync<i32, i32> = ChampMapSync::new();
    let foreign = map.checkpoint();
    assert_eq!(
        other.try_rollback(foreign),
        Err(ChampCheckpointError::ForeignMap {
            arena: CheckpointArena::Nodes
        })
    );
}

#[test]
fn error_display_names_the_arena_and_the_reason() {
    let foreign = ChampCheckpointError::ForeignMap {
        arena: CheckpointArena::Children,
    };
    let beyond = ChampCheckpointError::BeyondCurrent {
        arena: CheckpointArena::Entries,
        checkpoint_len: 7,
        current_len: 3,
    };
    let diverged = ChampCheckpointError::DivergedPrefix {
        arena: CheckpointArena::Nodes,
        checkpoint_len: 5,
    };
    assert_eq!(
        foreign.to_string(),
        "children arena: checkpoint belongs to another map or to storage a rebuild replaced"
    );
    assert_eq!(
        beyond.to_string(),
        "entries arena: checkpoint length 7 exceeds current length 3"
    );
    assert_eq!(
        diverged.to_string(),
        "nodes arena: prefix of length 5 was discarded and replaced"
    );
    let boxed: Box<dyn Error> = Box::new(beyond);
    assert!(boxed.source().is_none());
    assert_eq!(beyond.arena(), CheckpointArena::Entries);
}
