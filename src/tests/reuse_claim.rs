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
