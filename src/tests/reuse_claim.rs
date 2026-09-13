//! A candidate `try_reuse` hands out from the persistent free list or dead
//! deque is on loan to the plan that claimed it: a panic in user code later
//! in the same preparation must leave the map's reusable inventory and
//! dead-tracking bytes exactly as they were, and a later successful
//! operation of the same shape must still be able to claim the same
//! candidate.

use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use crate::ChampMap;
use crate::adhash::route_hash;
use crate::node;

#[derive(Clone, Eq, PartialEq)]
struct ForcedKey(u64);

impl Hash for ForcedKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

/// A value whose clone panics once armed, so a batch merge that must clone a
/// survivor entry into a freshly forked subtree can be made to fail partway
/// through preparation, after any allocation earlier in the same plan has
/// already run.
struct ArmedValue {
    id: u64,
    armed: Arc<AtomicBool>,
}

impl ArmedValue {
    fn new(id: u64) -> Self {
        Self {
            id,
            armed: Arc::new(AtomicBool::new(false)),
        }
    }

    fn armed_handle(&self) -> Arc<AtomicBool> {
        Arc::clone(&self.armed)
    }
}

impl Clone for ArmedValue {
    fn clone(&self) -> Self {
        assert!(
            !self.armed.load(Ordering::SeqCst),
            "injected preparation clone panic"
        );
        Self {
            id: self.id,
            armed: Arc::clone(&self.armed),
        }
    }
}

impl Hash for ArmedValue {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.id.hash(state);
    }
}

/// Groups forced keys `0..scan` by their top-level (shift 0) route-hash
/// fragment.
fn fragment_buckets(scan: u64) -> HashMap<u32, Vec<ForcedKey>> {
    let mut buckets: HashMap<u32, Vec<ForcedKey>> = HashMap::new();
    for forced in 0..scan {
        let key = ForcedKey(forced);
        let fragment = node::fragment(route_hash(&key), 0);
        buckets.entry(fragment).or_default().push(key);
    }
    buckets
}

/// Three fragments, each shared by at least two forced keys within the scan
/// window, sorted so the second is strictly below the third: used to order
/// events within one batch's per-fragment merge loop, which visits fragments
/// in ascending order.
fn three_disjoint_forkable_fragments(buckets: &HashMap<u32, Vec<ForcedKey>>) -> (u32, u32, u32) {
    let mut forkable: Vec<u32> = buckets
        .iter()
        .filter(|(_, keys)| keys.len() >= 2)
        .map(|(&fragment, _)| fragment)
        .collect();
    forkable.sort_unstable();
    assert!(
        forkable.len() >= 3,
        "need three disjoint colliding top-level fragments within the scan window"
    );
    let len = forkable.len();
    (forkable[0], forkable[len - 2], forkable[len - 1])
}

#[test]
fn a_claimed_node_survives_a_thousand_panicking_preparations() {
    let buckets = fragment_buckets(20_000);
    let (collapse_fragment, claim_fragment, fork_fragment) =
        three_disjoint_forkable_fragments(&buckets);

    let node_a = buckets[&collapse_fragment][0].clone();
    let node_b = buckets[&collapse_fragment][1].clone();
    // `claim_fragment` sits strictly below `fork_fragment`, so the batch's
    // per-fragment loop (ascending order) allocates the fresh child this
    // pair forces before it ever reaches the fork that clones `victim`.
    let batch_a = buckets[&claim_fragment][0].clone();
    let batch_b = buckets[&claim_fragment][1].clone();
    let victim = buckets[&fork_fragment][0].clone();
    let attacker = buckets[&fork_fragment][1].clone();

    let mut map: ChampMap<ForcedKey, ArmedValue> = ChampMap::new();
    map.insert(node_a, ArmedValue::new(1));
    map.insert(node_b.clone(), ArmedValue::new(2));
    // `node_b`'s insert forked `node_a`'s inline entry into a new child
    // node; removing `node_b` again collapses that child back into a single
    // inline entry at the root, freeing the child node itself — no
    // checkpoint exists anywhere in this map's history, so it is free the
    // instant it dies rather than merely dead and protected.
    map.remove(&node_b);

    let victim_value = ArmedValue::new(3);
    let armed = victim_value.armed_handle();
    map.insert(victim, victim_value);

    let before = map.memory_report();
    assert!(
        before.reusable.nodes >= 1,
        "the collapsed child node must be free once node_b is removed"
    );

    for _ in 0..1000 {
        armed.store(true, Ordering::SeqCst);
        let result = catch_unwind(AssertUnwindSafe(|| {
            map.batch_extend([
                (batch_a.clone(), ArmedValue::new(10)),
                (batch_b.clone(), ArmedValue::new(11)),
                (attacker.clone(), ArmedValue::new(12)),
            ]);
        }));
        armed.store(false, Ordering::SeqCst);
        assert!(
            result.is_err(),
            "the batch must expose the injected clone panic"
        );

        let after = map.memory_report();
        assert_eq!(
            after.reusable, before.reusable,
            "reusable slots drifted after a panicking preparation"
        );
        assert_eq!(
            after.allocated, before.allocated,
            "allocated slots drifted after a panicking preparation"
        );
        assert_eq!(
            after.dead_tracking_bytes, before.dead_tracking_bytes,
            "dead-tracking bytes drifted after a panicking preparation"
        );
    }

    // A successful batch of the same shape now actually claims the node a
    // thousand panicking preparations left in place: `reusable.nodes` drops
    // by exactly one, and `allocated.nodes` does not grow to cover it.
    let before_success = map.memory_report();
    map.batch_extend([
        (batch_a, ArmedValue::new(20)),
        (batch_b, ArmedValue::new(21)),
    ]);
    let after_success = map.memory_report();
    assert_eq!(
        after_success.reusable.nodes,
        before_success.reusable.nodes - 1,
        "the successful batch must reuse the node every earlier attempt only claimed and lost"
    );
    assert_eq!(
        after_success.allocated.nodes, before_success.allocated.nodes,
        "reusing the node must not grow the nodes arena"
    );
}

/// A discarded plan reverts the claim `try_reuse` handed out, but not the
/// unrelated dead-deque candidates the same call reclassified along the
/// way. With a non-empty dead deque of nodes that die under a held
/// checkpoint and become unprotected once it releases, `reusable` and
/// `allocated` return to where they started on every failing repetition,
/// `dead_tracking_bytes` only ever falls, and it settles from the second
/// repetition on: the first repetition's `try_reuse` call reclassifies
/// every reachable candidate it will ever reclassify.
#[test]
fn a_discarded_plan_stabilizes_dead_tracking_bytes() {
    let buckets = fragment_buckets(20_000);
    let mut forkable: Vec<u32> = buckets
        .iter()
        .filter(|(_, keys)| keys.len() >= 2)
        .map(|(&fragment, _)| fragment)
        .collect();
    forkable.sort_unstable();
    assert!(
        forkable.len() >= 4,
        "need four disjoint colliding top-level fragments within the scan window"
    );
    let collapse_fragment_1 = forkable[0];
    let collapse_fragment_2 = forkable[1];
    // `claim_fragment` sits strictly below `fork_fragment`, so the batch's
    // per-fragment loop (ascending order) allocates and claims the fresh
    // child this pair forces before it ever reaches the fork that clones
    // `victim` and panics.
    let claim_fragment = forkable[2];
    let fork_fragment = forkable[forkable.len() - 1];

    let mut map: ChampMap<ForcedKey, ArmedValue> = ChampMap::new();
    map.insert(buckets[&collapse_fragment_1][0].clone(), ArmedValue::new(1));
    map.insert(buckets[&collapse_fragment_1][1].clone(), ArmedValue::new(2));
    map.insert(buckets[&collapse_fragment_2][0].clone(), ArmedValue::new(3));
    map.insert(buckets[&collapse_fragment_2][1].clone(), ArmedValue::new(4));
    // Both children die under `cp`, landing in the dead deque protected by
    // it rather than free at once; releasing `cp` leaves both unprotected,
    // so a later allocation's `try_reuse` call can reclassify them.
    let cp = map.checkpoint();
    map.remove(&buckets[&collapse_fragment_1][1].clone());
    map.remove(&buckets[&collapse_fragment_2][1].clone());
    drop(cp);

    let batch_a = buckets[&claim_fragment][0].clone();
    let batch_b = buckets[&claim_fragment][1].clone();

    let victim_value = ArmedValue::new(5);
    let armed = victim_value.armed_handle();
    map.insert(buckets[&fork_fragment][0].clone(), victim_value);
    let attacker = buckets[&fork_fragment][1].clone();

    let before = map.memory_report();
    assert!(
        before.dead_tracking_bytes.nodes > 0,
        "the collapsed children must still be tracked as dead, unprotected"
    );

    let mut previous = None;
    for repetition in 0..1000 {
        armed.store(true, Ordering::SeqCst);
        let result = catch_unwind(AssertUnwindSafe(|| {
            map.batch_extend([
                (batch_a.clone(), ArmedValue::new(10)),
                (batch_b.clone(), ArmedValue::new(11)),
                (attacker.clone(), ArmedValue::new(12)),
            ]);
        }));
        armed.store(false, Ordering::SeqCst);
        assert!(
            result.is_err(),
            "the batch must expose the injected clone panic"
        );

        let after = map.memory_report();
        assert_eq!(
            after.reusable, before.reusable,
            "reusable slots drifted after a discarded plan"
        );
        assert_eq!(
            after.allocated, before.allocated,
            "allocated slots drifted after a discarded plan"
        );
        assert!(
            after.dead_tracking_bytes.nodes <= before.dead_tracking_bytes.nodes,
            "dead_tracking_bytes.nodes must never rise across a discarded plan"
        );
        if let Some(previous) = previous {
            assert_eq!(
                after.dead_tracking_bytes, previous,
                "repetition {repetition}: dead_tracking_bytes must be stable \
                 from the second failing repetition on"
            );
        }
        previous = Some(after.dead_tracking_bytes);
        assert_eq!(
            map.len(),
            3,
            "content must be unchanged by a discarded plan"
        );
    }

    // A successful batch now reuses the node a thousand discarded plans
    // only claimed and lost.
    let before_success = map.memory_report();
    map.batch_extend([
        (batch_a, ArmedValue::new(20)),
        (batch_b, ArmedValue::new(21)),
    ]);
    let after_success = map.memory_report();
    assert_eq!(
        after_success.reusable.nodes,
        before_success.reusable.nodes - 1,
        "the successful batch must reuse the node every discarded plan only claimed and lost"
    );
    assert_eq!(
        after_success.allocated.nodes, before_success.allocated.nodes,
        "reusing the node must not grow the nodes arena"
    );
}

/// Builds a live width-three child at each of `fragments`, then grows every
/// one of them to width four under one checkpoint taken in between: each
/// growth rebuilds that fragment's entries block, leaving the width-three
/// one dead and, once the checkpoint drops, unprotected.
fn die_width_three_children_under_one_checkpoint(
    map: &mut ChampMap<ForcedKey, ArmedValue>,
    buckets: &HashMap<u32, Vec<ForcedKey>>,
    fragments: &[u32],
) {
    for &fragment in fragments {
        let group = &buckets[&fragment];
        map.batch_extend(
            group[..3]
                .iter()
                .cloned()
                .map(|key| (key, ArmedValue::new(0))),
        );
    }
    let cp_hist = map.checkpoint();
    for &fragment in fragments {
        map.insert(buckets[&fragment][3].clone(), ArmedValue::new(0));
    }
    drop(cp_hist);
}

/// Same discard mechanics as [`a_discarded_plan_stabilizes_dead_tracking_bytes`],
/// with a dead deque longer than one `try_reuse` inspection window: 30
/// width-3 entries blocks die under one held checkpoint, at fragments
/// distinct from the one a repeated failing batch later forks for real
/// (width 2), so every inspected candidate is the wrong width for that
/// fork's own claim and none of them settle into it. `dead_tracking_bytes`
/// falls on four successive repetitions (30 candidates, 8 inspected per
/// call) before it holds, not on the second.
#[test]
fn a_discarded_plan_drains_a_long_dead_deque_in_bounded_steps() {
    const NOISE_GROUPS: usize = 30;
    // Mirrors `arena::reuse::DEAD_INSPECTION_BUDGET`, private to that module.
    const INSPECTION_BUDGET: usize = 8;

    let buckets = fragment_buckets(20_000);
    let mut forkable: Vec<u32> = buckets
        .iter()
        .filter(|(_, keys)| keys.len() >= 4)
        .map(|(&fragment, _)| fragment)
        .collect();
    forkable.sort_unstable();
    // `NOISE_GROUPS` fragments build the wrong-width noise, one more
    // (`claim_fragment`) is the fork the batch actually completes, and one
    // more still (`fork_fragment`) is the fork that panics; ascending order
    // guarantees `claim_fragment` is processed before `fork_fragment`.
    assert!(
        forkable.len() >= NOISE_GROUPS + 2,
        "need {} disjoint fragments with at least four colliding keys",
        NOISE_GROUPS + 2
    );

    let mut map: ChampMap<ForcedKey, ArmedValue> = ChampMap::new();

    // `claim_fragment`'s survivor and `fork_fragment`'s victim go in first,
    // each a lone key at a fragment the noise below never touches, so their
    // own entries allocations run while the dead deque is still empty and
    // never disturb the noise this witness is about to build.
    let claim_fragment = forkable[NOISE_GROUPS];
    let claim_survivor = buckets[&claim_fragment][0].clone();
    let claim_attacker = buckets[&claim_fragment][1].clone();
    map.insert(claim_survivor, ArmedValue::new(0));

    let fork_fragment = forkable[NOISE_GROUPS + 1];
    let victim_value = ArmedValue::new(1);
    let armed = victim_value.armed_handle();
    map.insert(buckets[&fork_fragment][0].clone(), victim_value);
    let attacker = buckets[&fork_fragment][1].clone();

    die_width_three_children_under_one_checkpoint(&mut map, &buckets, &forkable[..NOISE_GROUPS]);

    let before = map.memory_report();
    assert!(
        before.dead_tracking_bytes.entries > 0,
        "the width-three entries blocks must still be tracked as dead, unprotected"
    );
    let content_len = map.len();

    // At most this many repetitions are needed before every one of the
    // `NOISE_GROUPS` candidates has passed through the inspection window
    // once; zero-indexed, so the doc's "repetition n + 1" is `repetition ==
    // SETTLE_AT` here.
    let settle_at = NOISE_GROUPS.div_ceil(INSPECTION_BUDGET);

    let mut sequence = Vec::new();
    let mut previous: Option<usize> = None;
    let mut settled: Option<usize> = None;
    for repetition in 0..(settle_at + 6) {
        armed.store(true, Ordering::SeqCst);
        let result = catch_unwind(AssertUnwindSafe(|| {
            map.batch_extend([
                (claim_attacker.clone(), ArmedValue::new(10)),
                (attacker.clone(), ArmedValue::new(11)),
            ]);
        }));
        armed.store(false, Ordering::SeqCst);
        assert!(
            result.is_err(),
            "the batch must expose the injected clone panic"
        );

        let after = map.memory_report();
        assert_eq!(
            after.reusable, before.reusable,
            "reusable slots drifted after a discarded plan"
        );
        assert_eq!(
            after.allocated, before.allocated,
            "allocated slots drifted after a discarded plan"
        );
        assert_eq!(
            map.len(),
            content_len,
            "content must be unchanged by a discarded plan"
        );

        let entries_bytes = after.dead_tracking_bytes.entries;
        if let Some(previous) = previous {
            assert!(
                entries_bytes <= previous,
                "repetition {repetition}: dead_tracking_bytes.entries rose from {previous} to {entries_bytes}"
            );
        }
        if repetition == settle_at {
            settled = Some(entries_bytes);
        }
        if let Some(settled) = settled {
            assert_eq!(
                entries_bytes,
                settled,
                "repetition {repetition}: dead_tracking_bytes must be stable \
                 from repetition {} on",
                settle_at + 1
            );
        }
        sequence.push(entries_bytes);
        previous = Some(entries_bytes);
    }
    // Measured: [1248, 1056, 864, 720, 720, 720, ...] — deltas of 192, 192,
    // 144 bytes, i.e. 8, 8, 6 promotions of 24 bytes each, draining the
    // 30-candidate deque eight at a time before it holds at 720. In
    // particular the second repetition still falls, unlike the two-candidate
    // shape above.
    assert_ne!(
        sequence[0], sequence[1],
        "a dead deque of {NOISE_GROUPS} candidates must still be falling on the second \
         repetition, {INSPECTION_BUDGET} candidates inspected per call"
    );
}
