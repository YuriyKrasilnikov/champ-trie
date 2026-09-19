//! Unit witnesses for [`super::history::sweep`]: how much of the
//! live-history table one step examines, what a closed lap costs while the
//! release epoch stands still, and that idling leaves the same table a walk
//! that never idles leaves.

use safe_bump::{Arena, Idx};

use crate::registry::{Registry, Seq, Ticket};
use crate::{ArenaCounts, CheckpointArena};

use super::history::SWEEP_STEP;
use super::introspect::LiveHistorySnapshot;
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
/// sequence number one, whose saved length is `reach`, so every stretch
/// over a slot below `reach` has an audience member and no such record is
/// droppable. A `reach` of [`RECORDS`] keeps them all.
fn table_kept_by_one_stretch(reach: usize) -> (Registry, Arena<u64>, ReuseState<Idx<u64>>, Ticket) {
    let registry = Registry::new();
    let _oldest = registry.register(lens(0));
    let holder = registry.register(lens(reach));
    assert_eq!(holder.seq(), Seq(1), "the stretch below names this holder");

    let mut arena: Arena<u64> = Arena::new();
    let mut state: ReuseState<Idx<u64>> = ReuseState::new();
    for _ in 0..RECORDS {
        let handle = arena.alloc(0);
        let gaps = DeadGaps(vec![(Seq(1), Seq(2))]);
        state.live_history_insert(handle, Seq(0), gaps, usize::MAX);
    }
    assert_eq!(state.live_history_len(), RECORDS);
    state.assert_index_matches_table();
    (registry, arena, state, holder)
}

/// Calls it takes to walk [`RECORDS`] records a step at a time and close
/// the lap on the call that finds nothing left after the last of them.
fn one_lap() -> usize {
    RECORDS.div_ceil(SWEEP_STEP) + 1
}

/// One sweep call examines at most `SWEEP_STEP` records, wherever inside a
/// `live_from` group it left off, so a group of any size costs one call the
/// same bounded amount of work.
#[test]
fn ten_sweep_calls_examine_at_most_ten_steps_worth_of_records() {
    let (registry, _arena, mut state, _holder) = table_kept_by_one_stretch(RECORDS);

    for _ in 0..10 {
        state.sweep(NODES, Some(&registry), registry.release_epoch());
    }

    state.assert_index_matches_table();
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

/// Once a lap has examined every record under one release epoch, nothing in
/// the table can have become droppable: further calls return without
/// examining a record or reading the registry at all.
#[test]
fn a_closed_lap_examines_nothing_until_the_epoch_moves() {
    let (registry, _arena, mut state, _holder) = table_kept_by_one_stretch(RECORDS);
    let epoch = registry.release_epoch();

    for _ in 0..one_lap() {
        state.sweep(NODES, Some(&registry), epoch);
    }
    state.assert_index_matches_table();
    assert_eq!(
        state.live_history_len(),
        RECORDS,
        "a held checkpoint still falls inside every stretch"
    );

    let visits = state.sweep_visits();
    let locks = registry.locks();
    for _ in 0..10 {
        state.sweep(NODES, Some(&registry), epoch);
    }
    assert_eq!(
        state.sweep_visits(),
        visits,
        "a closed lap must examine no further record"
    );
    assert_eq!(
        registry.locks(),
        locks,
        "a closed lap must not read the registry at all"
    );
}

/// Releasing the checkpoint that kept every stretch moves the epoch, which
/// opens a new lap from wherever the cursor stands: one lap's worth of
/// calls is enough for the whole table to drain.
#[test]
fn a_release_drains_the_table_within_one_further_lap() {
    let (registry, _arena, mut state, holder) = table_kept_by_one_stretch(RECORDS);
    for _ in 0..one_lap() {
        state.sweep(NODES, Some(&registry), registry.release_epoch());
    }

    registry.release(holder);
    let epoch = registry.release_epoch();
    for _ in 0..one_lap() {
        state.sweep(NODES, Some(&registry), epoch);
    }
    state.assert_index_matches_table();

    assert_eq!(
        state.live_history_len(),
        0,
        "nothing holds any of these stretches any more, so a lap opened by \
         the release must retire every record"
    );
}

/// Records one run of the scripted schedule below leaves behind, each named
/// by where in that run's own allocation order its handle was taken: two
/// runs allocate under stamps of their own, so the allocation each record
/// names is what the two have in common, and it identifies a position more
/// closely than its slot does.
type ScriptedRecords = Vec<(usize, Seq, Vec<(Seq, Seq)>)>;

/// Names every record of `snapshot` by its handle's place in `handles`.
fn by_allocation(snapshot: &LiveHistorySnapshot<u64>, handles: &[Idx<u64>]) -> ScriptedRecords {
    snapshot
        .iter()
        .map(|(probe, live_from, gaps)| {
            let allocation = handles
                .iter()
                .position(|handle| handle == probe)
                .expect("every record names an allocation of this run");
            (allocation, *live_from, gaps.clone())
        })
        .collect()
}

/// One scripted sequence of deaths, claims, settles, registrations,
/// releases and rollbacks, followed by enough further sweep calls for
/// either walk to have examined the whole table: the records it leaves
/// behind.
fn scripted_table(idling: bool) -> ScriptedRecords {
    const SLOTS: usize = 64;

    let registry = Registry::new();
    let mut arena: Arena<u64> = Arena::new();
    let mut state: ReuseState<Idx<u64>> = ReuseState::new();
    if !idling {
        state.disable_sweep_idling();
    }
    let handles: Vec<Idx<u64>> = (0..SLOTS).map(|_| arena.alloc(0)).collect();

    let die = |state: &mut ReuseState<Idx<u64>>, registry: &Registry, handle: Idx<u64>| {
        let protection = registry.protection_at(NODES, handle.slot());
        state.die(handle, protection, NODES, Some(registry), usize::MAX);
    };
    let reuse = |state: &mut ReuseState<Idx<u64>>, registry: &Registry, arena: &Arena<u64>| {
        for _ in 0..8 {
            if let Some(claim) = state.try_reuse(1, arena, Some(registry), usize::MAX) {
                state.settle_claim(&claim, NODES, Some(registry), usize::MAX);
            }
        }
    };

    let oldest = registry.register(lens(SLOTS));
    for &handle in handles.iter().step_by(2) {
        die(&mut state, &registry, handle);
    }
    let middle = registry.register(lens(SLOTS));
    reuse(&mut state, &registry, &arena);

    state.discard_deaths_after(
        oldest.seq(),
        arena.len(),
        NODES,
        Some(&registry),
        usize::MAX,
    );
    for &handle in handles.iter().step_by(3) {
        die(&mut state, &registry, handle);
    }

    let newest = registry.register(lens(SLOTS));
    reuse(&mut state, &registry, &arena);
    registry.release(middle);
    state.discard_deaths_after(
        newest.seq(),
        arena.len(),
        NODES,
        Some(&registry),
        usize::MAX,
    );
    registry.release(oldest);
    reuse(&mut state, &registry, &arena);

    let epoch = registry.release_epoch();
    for _ in 0..(SLOTS / SWEEP_STEP + 2) {
        state.sweep(NODES, Some(&registry), epoch);
    }
    state.assert_index_matches_table();
    by_allocation(&state.live_history_snapshot(), &handles)
}

/// Idling is a matter of when the work happens, never of what it decides:
/// one schedule leaves the same records behind whether or not a closed lap
/// is allowed to stop reading the registry.
#[test]
fn idling_leaves_the_same_table_a_walk_that_never_idles_leaves() {
    assert_eq!(
        scripted_table(true),
        scripted_table(false),
        "the idle rule must not change which records survive"
    );
    assert!(
        !scripted_table(true).is_empty(),
        "this schedule must leave records behind for the comparison to mean \
         anything"
    );
}

/// The release epoch a death and a settle each carry into their own sweep
/// step comes from the one query each already makes, and a step with
/// nothing left to examine reads the registry not at all: one lock
/// acquisition each, for the protection window and for the settling
/// decision themselves.
#[test]
fn a_death_and_a_settle_pay_one_registry_lock_each() {
    let registry = Registry::new();
    let _held = registry.register(lens(0));
    let mut arena: Arena<u64> = Arena::new();
    let mut state: ReuseState<Idx<u64>> = ReuseState::new();
    let handle = arena.alloc(0);

    let before_death = registry.locks();
    let protection = registry.protection_at(NODES, handle.slot());
    state.die(handle, protection, NODES, Some(&registry), usize::MAX);
    assert_eq!(
        registry.locks() - before_death,
        1,
        "the protection window and the epoch come from one look"
    );

    let claim = state
        .try_reuse(1, &arena, Some(&registry), usize::MAX)
        .expect("no held checkpoint reaches this position, so it is free");
    let before_settle = registry.locks();
    state.settle_claim(&claim, NODES, Some(&registry), usize::MAX);
    state.assert_index_matches_table();
    assert_eq!(
        registry.locks() - before_settle,
        1,
        "the settling decision and the epoch come from one look"
    );
}

/// A lap that begins at the last record of the order and finds it gone —
/// every record left over sorts below where the lap began — never meets
/// its own start again, however often it goes round. It is complete all
/// the same once the walk has been past the end twice: everything that was
/// there when it began and is there still has been examined, so it must
/// close rather than examine the same records on every call for ever.
#[test]
fn a_lap_closes_when_its_own_start_is_gone() {
    // The one record past the holder's saved length is dropped by the
    // first lap, which leaves the cursor exactly there: the next lap
    // begins at a record that no longer exists, with every survivor below
    // it.
    let (registry, _arena, mut state, _holder) = table_kept_by_one_stretch(RECORDS - 1);
    for _ in 0..one_lap() {
        state.sweep(NODES, Some(&registry), registry.release_epoch());
    }
    state.assert_index_matches_table();
    let kept = state.live_history_len();
    assert_eq!(
        kept,
        RECORDS - 1,
        "only the record past the holder's own reach is droppable"
    );

    // A release that leaves every stretch its audience opens a new lap
    // from that cursor.
    let spare = registry.register(lens(RECORDS - 1));
    registry.release(spare);
    let epoch = registry.release_epoch();

    for _ in 0..(kept.div_ceil(SWEEP_STEP) + 2) {
        state.sweep(NODES, Some(&registry), epoch);
    }
    let visits = state.sweep_visits();
    let locks = registry.locks();
    for _ in 0..10 {
        state.sweep(NODES, Some(&registry), epoch);
    }
    state.assert_index_matches_table();

    assert_eq!(
        state.sweep_visits(),
        visits,
        "a lap that has been round the whole order must close, not keep \
         examining records"
    );
    assert_eq!(
        registry.locks(),
        locks,
        "a closed lap must not read the registry at all"
    );
    assert_eq!(
        state.live_history_len(),
        kept,
        "nothing about what is needed changed, so nothing may be dropped"
    );
}
