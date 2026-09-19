//! Unit witnesses for [`super::history`]: the four shapes `needed` tells
//! apart, the sweep's cursor reaching a droppable record that sits behind a
//! legitimately kept one, and a revival that records no stretch when
//! nothing currently held falls inside it.

use safe_bump::{Arena, Idx};

use crate::registry::{Protection, Registry, Seq};
use crate::{ArenaCounts, CheckpointArena};

use super::history::needed;
use super::{DeadGaps, ReuseState};

const NODES: CheckpointArena = CheckpointArena::Nodes;

fn lens(nodes: usize) -> ArenaCounts {
    ArenaCounts {
        nodes,
        entries: 0,
        children: 0,
    }
}

/// No held checkpoint at all reaches back far enough: `newest_before`
/// itself answers `None`, so nothing can be needed.
#[test]
fn needed_shape_no_audience() {
    let registry = Registry::new();
    let held = registry.register(lens(100));
    // `held` is the only checkpoint and it is the oldest by construction;
    // nothing lies strictly before it.
    let bound = registry.newest_before(NODES, held.seq());
    assert!(
        bound.is_none(),
        "nothing is held before the very first checkpoint"
    );
    assert!(!needed(bound, Seq(0), 5));
}

/// A checkpoint is held, but only at or after `live_from`: it is not part
/// of the audience `needed`'s `floor = Seq(0)` case (a plain reach test)
/// looks for.
#[test]
fn needed_shape_audience_only_at_or_after_live_from() {
    let registry = Registry::new();
    let held = registry.register(lens(100));
    let live_from = held.seq();
    // The only held checkpoint is `held` itself, at `live_from`, not
    // strictly before it.
    let bound = registry.newest_before(NODES, live_from);
    assert!(bound.is_none());
    assert!(!needed(bound, Seq(0), 5));
}

/// A checkpoint held strictly before `live_from`, with a saved length past
/// the position: needed.
#[test]
fn needed_shape_audience_before_live_from() {
    let registry = Registry::new();
    let _old = registry.register(lens(100));
    let newer = registry.register(lens(200));
    let live_from = Seq(newer.seq().0 + 1);
    let bound = registry.newest_before(NODES, live_from);
    assert_eq!(bound, Some((newer.seq(), 200)));
    assert!(
        needed(bound, Seq(0), 5),
        "newer reaches position 5 and predates live_from"
    );
    assert!(
        !needed(bound, Seq(0), 500),
        "newer's saved length does not reach position 500"
    );
}

/// A gap `[a, b)`: an audience member is a held checkpoint whose sequence
/// number lies inside it *and* whose saved length reaches the position;
/// one whose saved length falls short of the position does not count, even
/// though its sequence number is inside the same gap.
#[test]
fn needed_shape_gap_audience_versus_short_saved_length() {
    let registry = Registry::new();
    let inside_reaching = registry.register(lens(50));
    let gap = (inside_reaching.seq(), Seq(inside_reaching.seq().0 + 1));

    let bound = registry.newest_before(NODES, gap.1);
    assert!(
        needed(bound, gap.0, 10),
        "a checkpoint inside the gap reaches position 10"
    );
    assert!(
        !needed(bound, gap.0, 500),
        "the same checkpoint's saved length does not reach position 500"
    );
}

/// The sweep walks a ring that cycles through every record in
/// `(live_from, slot)` order, so a droppable record with a later
/// `live_from` than one a held checkpoint still legitimately needs is
/// neither hidden behind it nor dropped along with it.
#[test]
fn sweep_reaches_a_droppable_record_behind_a_kept_one() {
    let registry = Registry::new();
    let _anchor = registry.register(lens(10));

    let mut arena: Arena<u64> = Arena::new();
    let mut state: ReuseState<Idx<u64>> = ReuseState::new();

    let kept = arena.alloc(0); // slot 0, within the anchor's saved length of 10
    for _ in 0..12 {
        arena.alloc(0);
    }
    let droppable = arena.alloc(0); // slot 13, past the anchor's saved length

    state.live_history_insert(kept, Seq(5), DeadGaps::none(), usize::MAX);
    state.live_history_insert(droppable, Seq(10), DeadGaps::none(), usize::MAX);
    assert_eq!(state.live_history_len(), 2);

    // The step examines the smaller `live_from` first (kept): the anchor
    // predates it and reaches slot 0, so it survives untouched. The cursor
    // then moves on to the droppable one, which the anchor does not reach.
    state.sweep(NODES, Some(&registry), registry.release_epoch());
    assert!(
        state.live_history.contains_key(&kept),
        "the anchor still needs the kept record"
    );
    assert_eq!(
        state.live_history_len(),
        1,
        "the cursor must reach the droppable record despite the kept one sitting in front of it"
    );
}

/// A revival's closing stretch is recorded only when some currently held
/// checkpoint's own sequence number actually falls inside it: one
/// registered and released again before the rollback advances `next_seq`
/// without ever leaving anything behind to ask about it.
///
/// `outermost`, an even older checkpoint whose own saved length already
/// reaches the position, stays held throughout so the revived record
/// itself survives the sweep the rollback reconcile also runs: without it,
/// this low a `live_from` would need no record at all (the same shape
/// `sweep_reaches_a_droppable_record_behind_a_kept_one` exercises), and
/// this witness needs the record to still be there to check its stretches.
#[test]
fn a_revival_records_no_stretch_when_nothing_held_falls_inside_it() {
    let registry = Registry::new();
    let _outermost = registry.register(lens(1));
    let outer = registry.register(lens(10));

    let mut arena: Arena<u64> = Arena::new();
    let mut state: ReuseState<Idx<u64>> = ReuseState::new();
    let handle = arena.alloc(0);

    // As if a reuse had already settled here once, under `outer`.
    state.live_history_insert(handle, outer.seq(), DeadGaps::none(), usize::MAX);

    let death_seq = registry.next_seq();
    state.die(
        handle,
        Protection {
            window: Some((outer.seq(), outer.seq(), death_seq)),
            epoch: registry.release_epoch(),
        },
        NODES,
        Some(&registry),
        usize::MAX,
    );

    // A checkpoint registered after the death and released before the
    // rollback advances `next_seq` past `death_seq` without staying held.
    let transient = registry.register(lens(10));
    registry.release(transient);

    state.discard_deaths_after(outer.seq(), arena.len(), NODES, Some(&registry), usize::MAX);

    let entry = state
        .live_history
        .get(&handle)
        .expect("outermost still reaches this position, so the revival must be recorded live");
    assert!(
        entry.gaps.is_empty(),
        "no currently held checkpoint falls inside the closed stretch, so none should be recorded"
    );
    assert!(!state.gapped.contains(&handle));
}

/// Pruning a live entry's own stretches in place must credit back exactly
/// the bytes the pruned stretches no longer cost: `outermost` keeps the
/// revived position needed throughout, so it is `sibling`, held only
/// across the first reconcile, that first makes the closing stretch
/// needed — recorded — and then, once released, makes it not — pruned by
/// the second reconcile. `tracking_bytes` must equal a full recount after
/// each step, including the one that shrinks a stretch table in place
/// rather than removing the whole entry.
#[test]
fn pruning_a_live_entrys_stretch_credits_its_bytes_back() {
    let registry = Registry::new();
    let _outermost = registry.register(lens(1));
    let outer = registry.register(lens(10));

    let mut arena: Arena<u64> = Arena::new();
    let mut state: ReuseState<Idx<u64>> = ReuseState::new();
    let handle = arena.alloc(0);

    state.live_history_insert(handle, outer.seq(), DeadGaps::none(), usize::MAX);
    let next_seq = registry.next_seq();
    state.die(
        handle,
        Protection {
            window: Some((outer.seq(), outer.seq(), next_seq)),
            epoch: registry.release_epoch(),
        },
        NODES,
        Some(&registry),
        usize::MAX,
    );

    let sibling = registry.register(lens(10));
    state.discard_deaths_after(outer.seq(), arena.len(), NODES, Some(&registry), usize::MAX);
    assert!(
        state.gapped.contains(&handle),
        "sibling is held across the closing stretch, so it must be recorded"
    );
    assert_eq!(
        state.tracking_bytes(),
        state.recomputed_tracking_bytes(),
        "byte accounting must be exact with the stretch still needed"
    );

    registry.release(sibling);
    state.discard_deaths_after(outer.seq(), arena.len(), NODES, Some(&registry), usize::MAX);
    assert_eq!(
        state.tracking_bytes(),
        state.recomputed_tracking_bytes(),
        "pruning the now-unneeded stretch in place must credit its bytes back"
    );
}

/// Registry locks the second of two rollback reconciles takes, both run at
/// one release epoch over a table of `records` live entries, each carrying
/// one stretch that neither covers the rollback target nor has lost its own
/// audience. Every size passed here exceeds one sweep step, so the sweep
/// each reconcile also runs costs both runs the same.
fn locks_for_a_repeated_reconcile(records: usize) -> u64 {
    let registry = Registry::new();
    let target = registry.register(lens(records));
    let _inside = registry.register(lens(records));
    let _newest = registry.register(lens(records));

    let mut arena: Arena<u64> = Arena::new();
    let mut state: ReuseState<Idx<u64>> = ReuseState::new();
    for _ in 0..records {
        let handle = arena.alloc(0);
        let gaps = DeadGaps(vec![(Seq(1), Seq(2))]);
        state.live_history_insert(handle, Seq(0), gaps, usize::MAX);
    }

    state.discard_deaths_after(
        target.seq(),
        arena.len(),
        NODES,
        Some(&registry),
        usize::MAX,
    );
    let before = registry.locks();
    state.discard_deaths_after(
        target.seq(),
        arena.len(),
        NODES,
        Some(&registry),
        usize::MAX,
    );
    assert_eq!(
        state.live_history_len(),
        records,
        "every record is live under this target and keeps its stretch"
    );
    registry.locks() - before
}

/// A stretch stops being needed only when a checkpoint leaves the held
/// list, so a rollback that follows another at one release epoch must not
/// walk the stretch tables again: what it costs must not grow with how many
/// records carry one.
#[test]
fn a_reconcile_repeated_at_one_epoch_costs_the_same_at_any_table_size() {
    let small = locks_for_a_repeated_reconcile(16);
    let large = locks_for_a_repeated_reconcile(64);
    assert_eq!(
        small, large,
        "the second reconcile took {small} registry locks over 16 records \
         and {large} over 64: it is walking stretches no release has \
         touched since the first one pruned them"
    );
}
