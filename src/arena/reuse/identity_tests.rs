//! Unit witnesses for what a live-history record names: an arena truncation
//! takes every position at or beyond the restored length away, and the
//! regrowth that follows hands the same slots out again under stamps of a
//! second generation. A record of the first generation names none of them.

use std::collections::BTreeSet;

use safe_bump::{Arena, Idx};

use crate::registry::{Registry, Seq, Ticket};
use crate::{ArenaCounts, CheckpointArena};

use super::{DeadGaps, ReuseState, live_entry_bytes};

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

/// `drop_live_above` pops `live_history`'s back entries only while their
/// slot is at or beyond a truncated length, exact only because the
/// underlying index orders a stamped handle by slot first and stamp
/// second. This pins that fact on a real arena rather than assuming it:
/// four slots are allocated, a checkpoint taken after the first, the rest
/// rolled back and reallocated so slots one through three carry a second
/// generation, and the kept handles are checked against all three
/// properties `drop_live_above`'s suffix argument relies on.
///
/// Flipping this test's own comparisons — asserting `>` where it asserts
/// `<`, or comparing generations instead of slots — fails every assertion
/// below against the same handles, which is what makes this a witness for
/// the dependency's order rather than a tautology about it.
#[test]
fn idx_orders_by_slot_before_generation() {
    let mut arena: Arena<u64> = Arena::new();
    let slot0 = arena.alloc(0);
    let checkpoint = arena.checkpoint();
    let first_gen: Vec<Idx<u64>> = (0..3).map(|_| arena.alloc(0)).collect();
    arena.rollback(checkpoint);
    let second_gen: Vec<Idx<u64>> = (0..3).map(|_| arena.alloc(0)).collect();

    // A first-generation handle of slot `s` (`firsts[s]`) orders before
    // every handle of slot `s + 1`, of either generation.
    let firsts = [slot0, first_gen[0], first_gen[1], first_gen[2]];
    for s in 0..3 {
        assert!(
            firsts[s] < firsts[s + 1],
            "slot {s} must order before slot {}",
            s + 1
        );
        assert!(
            firsts[s] < second_gen[s],
            "slot {s}'s first generation must order before slot {}'s second",
            s + 1
        );
    }

    // The two generations of one slot are unequal, and both order between
    // the neighbouring slots' own handles.
    for s in 1..=3 {
        let older = first_gen[s - 1];
        let newer = second_gen[s - 1];
        assert_ne!(
            older, newer,
            "slot {s}'s two generations must not compare equal"
        );
        assert!(
            firsts[s - 1] < older,
            "slot {s} must order after slot {}",
            s - 1
        );
        assert!(
            firsts[s - 1] < newer,
            "slot {s} must order after slot {}",
            s - 1
        );
        if s < 3 {
            assert!(
                older < firsts[s + 1],
                "slot {s} must order before slot {}",
                s + 1
            );
            assert!(
                newer < firsts[s + 1],
                "slot {s} must order before slot {}",
                s + 1
            );
        }
    }

    // A `BTreeSet` of every handle, both generations included, iterates in
    // non-decreasing slot order.
    let all: BTreeSet<Idx<u64>> = firsts
        .iter()
        .copied()
        .chain(second_gen.iter().copied())
        .collect();
    let visited: Vec<usize> = all.iter().map(|idx| idx.slot()).collect();
    assert!(
        visited.windows(2).all(|pair| pair[0] <= pair[1]),
        "a BTreeSet of the handles must iterate in non-decreasing slot order, got {visited:?}"
    );
}

/// A refusal inside [`ReuseState::live_history_insert`] still removes the
/// record already filed under the same handle: filing a second record for
/// one handle under a budget too small for it leaves the table with no
/// record at all for that handle, not the record the first filing left.
#[test]
fn a_refused_replacement_still_drops_the_record_it_would_have_replaced() {
    let mut arena: Arena<u64> = Arena::new();
    let mut state: ReuseState<Idx<u64>> = ReuseState::new();
    let handle = arena.alloc(0);
    let cost = live_entry_bytes::<Idx<u64>>(0);

    state.live_history_insert(handle, Seq(0), DeadGaps::none(), cost);
    assert_eq!(state.live_history_len(), 1);
    assert_eq!(state.tracking_bytes(), cost);

    state.live_history_insert(handle, Seq(1), DeadGaps::none(), 0);
    assert_eq!(
        state.live_history_len(),
        0,
        "a refused replacement must not leave the record it would have replaced"
    );
    assert_eq!(
        state.tracking_bytes(),
        0,
        "tracked_bytes must go down by the first record's own cost"
    );
    state.assert_index_matches_table();
}
