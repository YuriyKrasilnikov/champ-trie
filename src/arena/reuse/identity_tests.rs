//! Unit witnesses for what a live-history record names: an arena truncation
//! takes every position at or beyond the restored length away, and the
//! regrowth that follows hands the same slots out again under stamps of a
//! second generation. A record of the first generation names none of them.

use safe_bump::{Arena, Idx};

use crate::registry::{Registry, Seq, Ticket};
use crate::{ArenaCounts, CheckpointArena};

use super::{DeadGaps, ReuseState};

const NODES: CheckpointArena = CheckpointArena::Nodes;

/// Positions each generation below covers.
const GENERATIONS: [usize; 3] = [32, 64, 128];

fn lens(nodes: usize) -> ArenaCounts {
    ArenaCounts {
        nodes,
        entries: 0,
        children: 0,
    }
}

/// One arena, the registry issuing checkpoints against it, the reuse state
/// tracking it, and the checkpoints still held.
struct Scene {
    registry: Registry,
    arena: Arena<u64>,
    state: ReuseState<Idx<u64>>,
    held: Vec<Ticket>,
}

/// Runs sweep steps until one examines no record at all: a lap has closed
/// over the whole table with nothing left in it to retire.
fn sweep_until_idle(scene: &mut Scene) {
    let epoch = scene.registry.release_epoch();
    for _ in 0..1024 {
        let before = scene.state.sweep_visits();
        scene.state.sweep(NODES, Some(&scene.registry), epoch);
        if scene.state.sweep_visits() == before {
            return;
        }
    }
    panic!("a walk of the table must reach a lap that examines nothing");
}

/// A first generation of `positions` slots, each recorded live since before
/// any checkpoint existed and carrying the stretch `[1, 2)`, which the
/// checkpoint at sequence number one still holds; then a rollback to the
/// checkpoint at sequence number zero, whose saved length is nothing at
/// all, which takes that holder away, reconciles the state against a
/// restored length of zero, and truncates the arena to empty.
fn truncated_first_generation(positions: usize) -> Scene {
    let registry = Registry::new();
    let anchor = registry.register(lens(0));
    let holder = registry.register(lens(positions));
    assert_eq!(holder.seq(), Seq(1), "the stretches below name this holder");

    let mut arena: Arena<u64> = Arena::new();
    let empty = arena.checkpoint();
    let mut state: ReuseState<Idx<u64>> = ReuseState::new();
    for _ in 0..positions {
        let handle = arena.alloc(0);
        let gaps = DeadGaps(vec![(Seq(1), Seq(2))]);
        state.live_history_insert(handle, Seq(0), gaps, usize::MAX);
    }
    assert_eq!(state.live_history_len(), positions);
    state.assert_index_matches_table();

    registry.prune(anchor);
    state.discard_deaths_after(anchor.seq(), 0, NODES, Some(&registry), usize::MAX);
    state.assert_index_matches_table();
    arena.rollback(empty);

    Scene {
        registry,
        arena,
        state,
        held: vec![anchor, holder],
    }
}

/// The scene above, regrown: a second generation takes the same
/// `positions` slots under fresh stamps, and its last position dies under a
/// held checkpoint, is joined by an equal-length sibling, and revives under
/// a rollback to the first — the shape that records a position live since
/// before any checkpoint existed with a stretch of its own to carry.
fn regrown_second_generation(positions: usize) -> Scene {
    let mut scene = truncated_first_generation(positions);
    let regrown: Vec<Idx<u64>> = (0..positions).map(|_| scene.arena.alloc(0)).collect();
    let last = *regrown
        .last()
        .expect("a generation covers at least one slot");

    let base = scene.registry.register(lens(positions));
    let protection = scene.registry.protection_at(NODES, last.slot());
    scene
        .state
        .die(last, protection, NODES, Some(&scene.registry), usize::MAX);
    scene.state.assert_index_matches_table();

    let sibling = scene.registry.register(lens(positions));
    scene.registry.prune(base);
    scene.state.discard_deaths_after(
        base.seq(),
        scene.arena.len(),
        NODES,
        Some(&scene.registry),
        usize::MAX,
    );
    scene.state.assert_index_matches_table();

    scene.held.push(base);
    scene.held.push(sibling);
    scene
}

/// A rollback restores a length, and every position at or beyond it goes
/// with the suffix the truncation cuts: none of them is left behind as a
/// position the bookkeeping still reads as live.
#[test]
fn a_rollback_to_nothing_leaves_no_record_of_the_truncated_suffix() {
    for positions in GENERATIONS {
        let scene = truncated_first_generation(positions);
        assert_eq!(
            scene.state.live_history_len(),
            0,
            "over {positions} positions, the reconcile left {} records of a \
             suffix the truncation takes away",
            scene.state.live_history_len()
        );
    }
}

/// A record of the table and the index entry naming it are one record: a
/// slot a regrowth hands out again carries a record of its own, and filing
/// it neither hides nor displaces whatever the slot's earlier generation
/// left behind.
#[test]
fn a_regrown_slot_leaves_the_table_and_its_index_naming_the_same_records() {
    for positions in GENERATIONS {
        let scene = regrown_second_generation(positions);
        scene.state.assert_index_matches_table();
    }
}

/// Once every checkpoint has gone, nothing is left for any record to
/// answer: a walk of the table must reach every one of them and retire it.
#[test]
fn releasing_every_audience_drains_the_table() {
    for positions in GENERATIONS {
        let mut scene = regrown_second_generation(positions);
        for ticket in std::mem::take(&mut scene.held) {
            scene.registry.release(ticket);
        }
        sweep_until_idle(&mut scene);
        assert_eq!(
            scene.state.live_history_len(),
            0,
            "over {positions} positions, {} records are still read as live \
             with no checkpoint left to ask about them",
            scene.state.live_history_len()
        );
    }
}
