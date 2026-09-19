//! A rollback that discards no checkpoint leaves the held set exactly as it
//! was, so nothing the live-history table holds can have stopped being
//! needed. Repeating such a rollback must cost the sweep nothing: once its
//! walk has been round the whole table, further calls examine no record at
//! all until a checkpoint actually goes away.

use crate::{ChampMap, MemoryPolicy};

use super::discard_plan_order::{ForcedKey, fragment_buckets, three_forkable_pairs};

/// Windows of repeated rollbacks the sweep is given to settle, and the
/// number of rollbacks in each.
const WINDOW: usize = 32;

fn total(counts: (u64, u64, u64)) -> u64 {
    counts.0 + counts.1 + counts.2
}

/// Four keys in two pairs, each pair forking one top-level fragment into a
/// child node of two entries.
fn two_forked_pairs() -> [ForcedKey; 4] {
    let buckets = fragment_buckets(30_000);
    let pairs = three_forkable_pairs(&buckets);
    assert!(
        pairs.len() >= 2,
        "need two disjoint forkable top-level fragments within the scan window"
    );
    let (_, (first, second)) = pairs[0].clone();
    let (_, (third, fourth)) = pairs[1].clone();
    [first, second, third, fourth]
}

/// Repeated rollbacks to one checkpoint, with every checkpoint of the run
/// still held: the first of them discards the checkpoints above its target,
/// and every one after it discards nothing at all. The sweep must go quiet
/// over such a run rather than examine a step's worth of records on every
/// call for ever.
#[test]
fn rollbacks_that_discard_nothing_leave_the_sweep_idle() {
    let policy = MemoryPolicy::new().with_dead_tracking_bytes(usize::MAX);
    let mut map: ChampMap<ForcedKey, u64> = ChampMap::with_policy(policy);
    let [first, second, third, fourth] = two_forked_pairs();
    map.batch_extend([
        (first.clone(), 1),
        (second, 2),
        (third.clone(), 3),
        (fourth, 4),
    ]);

    // Overwrites under checkpoints that are all held: every one copies the
    // route it touches and records what the reuse it settles is live from.
    let mut held = Vec::new();
    for round in 0..32_u64 {
        held.push(map.checkpoint());
        map.insert(first.clone(), round);
    }
    drop(held);

    let oldest = map.checkpoint();
    map.insert(first, 100);
    let target = map.checkpoint();
    map.insert(third, 200);
    let newest = map.checkpoint();
    drop(map.checkpoint());
    map.rollback(newest.clone());
    drop(map.checkpoint());
    map.rollback(target.clone());

    for _ in 0..WINDOW {
        map.rollback(target.clone());
    }
    let settled = total(map.sweep_visits());
    for _ in 0..WINDOW {
        map.rollback(target.clone());
    }
    let after = total(map.sweep_visits());

    assert!(
        settled > 0,
        "this history must make the sweep examine records for the bound \
         below to mean anything"
    );
    assert_eq!(
        after,
        settled,
        "{WINDOW} rollbacks that discard no checkpoint examined \
         {} further records: the sweep's walk never settles",
        after - settled
    );
    drop(oldest);
    drop(target);
    drop(newest);
}
