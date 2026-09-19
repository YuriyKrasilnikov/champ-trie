//! Depth-first enumeration of every short checkpoint history over a tiny key
//! set: insert and remove for each key, checkpoint while fewer than three
//! are held, and rollback or release for every currently held checkpoint.
//! Every defect this bookkeeping has ever shown needed at most nine such
//! calls and one or two keys, so walking all of them, rather than sampling
//! them at random, finds a defect the moment the walk reaches it.
//!
//! Every node replays its own full history from an empty map, model and
//! held list: no state is shared between sibling histories, and no move's
//! effect on one history can leak into another the way a shared map's own
//! checkpoint registry would (a `Rollback` inside one sibling can discard a
//! checkpoint no other sibling ever named). A printed failing history is
//! exactly reproducible by replaying it alone from an empty map.

use std::collections::BTreeMap;

use crate::arena::REGIME_COUNT;
use crate::{ChampCheckpoint, ChampMap};

const MAX_HELD: usize = 3;

#[derive(Clone, Copy, Debug)]
enum Move {
    Insert(u64),
    Remove(u64),
    Checkpoint,
    Rollback(usize),
    Release(usize),
}

struct HeldCkpt {
    handle: ChampCheckpoint<u64, u64>,
    snapshot: BTreeMap<u64, u64>,
}

fn apply(
    mv: Move,
    map: &mut ChampMap<u64, u64>,
    model: &mut BTreeMap<u64, u64>,
    held: &mut Vec<HeldCkpt>,
    fresh: &mut u64,
) {
    match mv {
        Move::Insert(k) => {
            let v = *fresh;
            *fresh += 1;
            map.insert(k, v);
            model.insert(k, v);
        }
        Move::Remove(k) => {
            map.remove(&k);
            model.remove(&k);
        }
        Move::Checkpoint => {
            held.push(HeldCkpt {
                handle: map.checkpoint(),
                snapshot: model.clone(),
            });
        }
        Move::Rollback(i) => {
            let target = held[i].handle.clone();
            let snapshot = held[i].snapshot.clone();
            map.rollback(target);
            *model = snapshot;
            held.retain(|h| map.validate_checkpoint(&h.handle).is_ok());
        }
        Move::Release(i) => {
            held.remove(i);
        }
    }
}

/// Asserts every property a history must have after its own last step: map
/// content matches the model, every checkpoint the model still holds
/// validates, arena accounting is a strict identity, `dead_tracking_bytes`
/// matches a full recount, and no dead, deferred or free position is
/// reachable from the current root.
fn assert_invariants(
    map: &ChampMap<u64, u64>,
    model: &BTreeMap<u64, u64>,
    held: &[HeldCkpt],
    history: &[Move],
) {
    let content: BTreeMap<u64, u64> = map.iter().map(|(k, v)| (*k, *v)).collect();
    assert_eq!(
        &content, model,
        "history {history:?}: map content diverged from the model"
    );
    for h in held {
        assert!(
            map.validate_checkpoint(&h.handle).is_ok(),
            "history {history:?}: a checkpoint the model still holds failed validation"
        );
    }

    let evictions = map.budget_evictions();
    assert_eq!(
        evictions,
        (0, 0, 0),
        "history {history:?}: this tiny workload must never evict"
    );
    let report = map.memory_report();
    let (nodes, entries, children) = map.arena_len();
    assert_eq!(
        report.live.nodes + report.reusable.nodes,
        nodes,
        "history {history:?}: nodes: live plus reusable must equal allocated"
    );
    assert_eq!(
        report.live.entries + report.reusable.entries,
        entries,
        "history {history:?}: entries: live plus reusable must equal allocated"
    );
    assert_eq!(
        report.live.children + report.reusable.children,
        children,
        "history {history:?}: children: live plus reusable must equal allocated"
    );
    let tracked = report.dead_tracking_bytes;
    assert_eq!(
        (tracked.nodes, tracked.entries, tracked.children),
        map.recomputed_dead_tracking_bytes(),
        "history {history:?}: dead_tracking_bytes must match a full recount"
    );
    map.assert_reuse_index_matches_tables();

    let (dead, free) = map.reusable_positions();
    let (live_nodes, live_entries, live_children) = map.reachable_from_current();
    let live_nodes: std::collections::HashSet<usize> = live_nodes.into_iter().collect();
    let live_entries: std::collections::HashSet<usize> = live_entries.into_iter().collect();
    let live_children: std::collections::HashSet<usize> = live_children.into_iter().collect();
    let disjoint = |positions: &[usize], live: &std::collections::HashSet<usize>, label: &str| {
        assert!(
            positions.iter().all(|p| !live.contains(p)),
            "history {history:?}: a {label} position is reachable from the current root"
        );
    };
    disjoint(&dead.0, &live_nodes, "dead node");
    disjoint(&dead.1, &live_entries, "dead entry");
    disjoint(&dead.2, &live_children, "dead child");
    disjoint(&free.0, &live_nodes, "free node");
    disjoint(&free.1, &live_entries, "free entry");
    disjoint(&free.2, &live_children, "free child");
}

/// Every move legal from a state currently holding `held_len` checkpoints
/// over `keys`, with `model` describing what is currently present: a
/// `Remove` of an absent key is a true no-op and is skipped, but an
/// `Insert` of a present key is kept, since it overwrites rather than
/// repeating the state it started from.
fn legal_moves(keys: &[u64], model: &BTreeMap<u64, u64>, held_len: usize) -> Vec<Move> {
    let mut moves = Vec::with_capacity(2 * keys.len() + 1 + 2 * held_len);
    for &k in keys {
        moves.push(Move::Insert(k));
        if model.contains_key(&k) {
            moves.push(Move::Remove(k));
        }
    }
    if held_len < MAX_HELD {
        moves.push(Move::Checkpoint);
    }
    for i in 0..held_len {
        moves.push(Move::Rollback(i));
        moves.push(Move::Release(i));
    }
    moves
}

/// Replays `history` from an empty map, model and held list, checking
/// invariants only once — right after the history's own last move, since
/// every shorter prefix was already checked when it was its own node.
/// Adds the regime visits that last move alone caused (the difference
/// between the running counts just before and just after it) into
/// `regime_totals`. Returns the replayed model and held list, for the
/// caller to compute its own children's legal moves from.
fn replay_and_check(
    history: &[Move],
    regime_totals: &mut [u64; REGIME_COUNT],
) -> (BTreeMap<u64, u64>, Vec<HeldCkpt>) {
    let mut map: ChampMap<u64, u64> = ChampMap::new();
    let mut model: BTreeMap<u64, u64> = BTreeMap::new();
    let mut held: Vec<HeldCkpt> = Vec::new();
    let mut fresh: u64 = 0;
    let Some((&last, prefix)) = history.split_last() else {
        return (model, held);
    };
    for &mv in prefix {
        apply(mv, &mut map, &mut model, &mut held, &mut fresh);
    }
    let before = map.regime_counts();
    apply(last, &mut map, &mut model, &mut held, &mut fresh);
    let after = map.regime_counts();
    for i in 0..REGIME_COUNT {
        regime_totals[i] += after[i] - before[i];
    }
    assert_invariants(&map, &model, &held, history);
    (model, held)
}

/// Depth-first walk: at every node, replays its own full history afresh
/// (see [`replay_and_check`]), then tries every move legal from the
/// replayed state, recursing one level deeper for each.
fn walk(
    keys: &[u64],
    history: &mut Vec<Move>,
    depth_remaining: usize,
    histories: &mut u64,
    steps: &mut u64,
    regime_totals: &mut [u64; REGIME_COUNT],
) {
    *histories += 1;
    let (model, held) = replay_and_check(history, regime_totals);
    if depth_remaining == 0 {
        return;
    }
    for mv in legal_moves(keys, &model, held.len()) {
        history.push(mv);
        *steps += 1;
        walk(
            keys,
            history,
            depth_remaining - 1,
            histories,
            steps,
            regime_totals,
        );
        history.pop();
    }
}

/// Runs the exhaustive walk over `keys` to `depth`, returning the number of
/// histories visited (every prefix, including the empty one), the number
/// of steps applied, and the regime visit counts summed over every
/// history's own last move (see [`replay_and_check`]): "regimes entered by
/// some history of length at most `depth`."
fn explore(keys: &[u64], depth: usize) -> (u64, u64, [u64; REGIME_COUNT]) {
    let mut history: Vec<Move> = Vec::new();
    let mut histories: u64 = 0;
    let mut steps: u64 = 0;
    let mut regime_totals = [0u64; REGIME_COUNT];
    walk(
        keys,
        &mut history,
        depth,
        &mut histories,
        &mut steps,
        &mut regime_totals,
    );
    (histories, steps, regime_totals)
}

/// One key, depth 8: the largest depth this walk reaches in well under 20
/// seconds in a dev build.
#[test]
fn exhaustive_one_key_small_depth() {
    let start = std::time::Instant::now();
    let (histories, steps, _) = explore(&[0], 8);
    println!(
        "exhaustive_one_key_small_depth: {histories} histories, {steps} steps, {:?}",
        start.elapsed()
    );
    assert!(histories > 0);
}

/// Two keys, depth 6: the largest depth this walk reaches in well under 20
/// seconds in a dev build with the wider alphabet two keys add.
#[test]
fn exhaustive_two_keys_small_depth() {
    let start = std::time::Instant::now();
    let (histories, steps, _) = explore(&[0, 1], 6);
    println!(
        "exhaustive_two_keys_small_depth: {histories} histories, {steps} steps, {:?}",
        start.elapsed()
    );
    assert!(histories > 0);
}

/// One key, depth 9, release only: every regime this bookkeeping can reach
/// is entered within eight public calls over one key (proved separately),
/// so this depth covers all of them with a call to spare. Run with
/// `cargo test --release -- --ignored`. Prints the regime table this walk
/// reached: a regime it never enters needs a longer history than nine
/// calls over one key to reach.
#[test]
#[ignore = "release-only, exhaustive walk; run with --release -- --ignored"]
fn exhaustive_one_key_deepest_witness() {
    let start = std::time::Instant::now();
    let (histories, steps, regimes) = explore(&[0], 9);
    println!(
        "exhaustive_one_key_deepest_witness: {histories} histories, {steps} steps, {:?}",
        start.elapsed()
    );
    for (i, regime) in crate::arena::ALL_REGIMES.into_iter().enumerate() {
        println!("regime {}: {}", regime.name(), regimes[i]);
    }
    assert!(histories > 0);
}
