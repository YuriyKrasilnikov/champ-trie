//! Unit witnesses for [`super::history::sweep`]: how much of the
//! live-history table one step examines, and that a step examines the
//! records a held checkpoint still needs without dropping them.

use safe_bump::{Arena, Idx};

use crate::registry::{Registry, Seq};
use crate::{ArenaCounts, CheckpointArena};

use super::history::SWEEP_STEP;
use super::{DeadGaps, ReuseState};

const NODES: CheckpointArena = CheckpointArena::Nodes;

/// Records the table below holds, and the saved length every checkpoint in
/// it reaches: far more records than one step may examine.
const RECORDS: usize = 512;

fn lens(nodes: usize) -> ArenaCounts {
    ArenaCounts {
        nodes,
        entries: 0,
        children: 0,
    }
}

/// A table of [`RECORDS`] records sharing one `live_from` of zero, each
/// carrying the stretch `[1, 2)`, over an arena of that many slots. The
/// registry holds two checkpoints: one at sequence number zero and one at
/// sequence number one, whose saved length reaches every slot, so every
/// stretch has an audience member and no record is droppable.
fn table_kept_by_one_stretch() -> (Registry, Arena<u64>, ReuseState<Idx<u64>>) {
    let registry = Registry::new();
    let _oldest = registry.register(lens(0));
    let holder = registry.register(lens(RECORDS));
    assert_eq!(holder.seq(), Seq(1), "the stretch below names this holder");

    let mut arena: Arena<u64> = Arena::new();
    let mut state: ReuseState<Idx<u64>> = ReuseState::new();
    for _ in 0..RECORDS {
        let handle = arena.alloc(0);
        let gaps = DeadGaps(vec![(Seq(1), Seq(2))]);
        state.live_history_insert(handle, Seq(0), gaps, usize::MAX);
    }
    assert_eq!(state.live_history_len(), RECORDS);
    (registry, arena, state)
}

/// One sweep call examines at most `SWEEP_STEP` records, wherever inside a
/// `live_from` group it left off, so a group of any size costs one call the
/// same bounded amount of work.
#[test]
fn ten_sweep_calls_examine_at_most_ten_steps_worth_of_records() {
    let (registry, _arena, mut state) = table_kept_by_one_stretch();

    for _ in 0..10 {
        state.sweep(NODES, Some(&registry));
    }

    let visits = state.sweep_visits();
    let allowed = 10 * u64::try_from(SWEEP_STEP).expect("a step width fits u64");
    assert!(
        visits <= allowed,
        "ten sweep calls examined {visits} records, more than the {allowed} \
         a step width of {SWEEP_STEP} allows, against a table of {RECORDS}"
    );
    assert_eq!(
        state.live_history_len(),
        RECORDS,
        "a held checkpoint still falls inside every stretch, so no record \
         may be dropped"
    );
}
