//! A discarded plan must restore every structural claim it took before it
//! runs any destructor of its own buffered entries. `discard_plan` used to
//! truncate the entry buffer first — running user destructors — and only
//! then restore the node, entry and child claims a `try_reuse` call had
//! handed out; a destructor that panics during that truncation skips the
//! restoration, so a claimed slot stays allocated: not live, not reusable,
//! and gone from both.

use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use crate::ChampMap;
use crate::adhash::route_hash;
use crate::node;

#[derive(Clone, Eq, PartialEq)]
pub(super) struct ForcedKey(u64);

impl Hash for ForcedKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

/// A value that can be armed to panic once on `Clone` and, independently,
/// once on `Drop`. A drop that runs while a panic is already unwinding is
/// counted separately from an ordinary one.
struct Payload {
    armed_clone: Arc<AtomicBool>,
    armed_drop: Arc<AtomicBool>,
    during_unwind: Arc<AtomicUsize>,
}

impl Payload {
    fn new(during_unwind: &Arc<AtomicUsize>) -> Self {
        Self {
            armed_clone: Arc::new(AtomicBool::new(false)),
            armed_drop: Arc::new(AtomicBool::new(false)),
            during_unwind: Arc::clone(during_unwind),
        }
    }
}

impl Clone for Payload {
    fn clone(&self) -> Self {
        assert!(
            !self.armed_clone.load(Ordering::SeqCst),
            "injected clone panic"
        );
        Self {
            armed_clone: Arc::clone(&self.armed_clone),
            armed_drop: Arc::new(AtomicBool::new(false)),
            during_unwind: Arc::clone(&self.during_unwind),
        }
    }
}

impl Hash for Payload {
    fn hash<H: Hasher>(&self, _state: &mut H) {}
}

impl Drop for Payload {
    fn drop(&mut self) {
        if std::thread::panicking() {
            self.during_unwind.fetch_add(1, Ordering::SeqCst);
            return;
        }
        assert!(
            !self.armed_drop.swap(false, Ordering::SeqCst),
            "injected drop panic"
        );
    }
}

/// Groups forced keys `0..scan` by their top-level (shift 0) route-hash
/// fragment.
pub(super) fn fragment_buckets(scan: u64) -> HashMap<u32, Vec<ForcedKey>> {
    let mut buckets: HashMap<u32, Vec<ForcedKey>> = HashMap::new();
    for raw in 0..scan {
        let key = ForcedKey(raw);
        let fragment = node::fragment(route_hash(&key), 0);
        buckets.entry(fragment).or_default().push(key);
    }
    buckets
}

/// Two members of `bucket` whose *next* route-hash fragment (shift
/// `BITS_PER_LEVEL`) differ, so the pair forks into a plain two-entry child
/// instead of colliding one level deeper too.
fn pair_with_distinct_next_fragment(bucket: &[ForcedKey]) -> Option<(ForcedKey, ForcedKey)> {
    for (i, left) in bucket.iter().enumerate() {
        for right in &bucket[i + 1..] {
            if node::fragment(route_hash(left), node::BITS_PER_LEVEL)
                != node::fragment(route_hash(right), node::BITS_PER_LEVEL)
            {
                return Some((left.clone(), right.clone()));
            }
        }
    }
    None
}

/// Three disjoint top-level fragments, each with a pair of keys forking
/// cleanly into a two-entry child, found in ascending fragment order.
pub(super) fn three_forkable_pairs(
    buckets: &HashMap<u32, Vec<ForcedKey>>,
) -> Vec<(u32, (ForcedKey, ForcedKey))> {
    let mut candidates: Vec<u32> = buckets
        .iter()
        .filter(|(_, keys)| keys.len() >= 2)
        .map(|(&fragment, _)| fragment)
        .collect();
    candidates.sort_unstable();
    let mut found = Vec::new();
    for fragment in candidates {
        if let Some(pair) = pair_with_distinct_next_fragment(&buckets[&fragment]) {
            found.push((fragment, pair));
            if found.len() == 3 {
                break;
            }
        }
    }
    found
}

/// A discarded plan restores its structural claims before it runs any
/// destructor: keys `survivor` and `sibling` fork the root into a
/// two-entry child, then removing `sibling` collapses it back to one
/// inline entry and frees that child node. `victim` lives alone at a third
/// fragment. A batch of `[child_one, child_two, attacker, latecomer]`
/// forks a fresh child for `child_one`/`child_two` — claiming the freed
/// node — then forks `victim`'s existing entry with `attacker`, cloning
/// `victim`'s value; that clone panics while `attacker` is already staged
/// for the same fork, so `attacker`'s own value unwinds normally as an
/// ordinary local, ahead of and unrelated to the plan being discarded.
/// `latecomer`'s incoming value, still waiting in the entry buffer at that
/// point — the batch's own merge never reaches its fragment before the
/// panic — panics once on drop when the discarded plan destroys it. At the
/// identity the claimed node is never restored: `live + reusable <
/// allocated` for the nodes arena, and the assertion below observes it
/// directly.
#[test]
fn discarded_plan_restores_claims_before_destroying_its_buffer() {
    let buckets = fragment_buckets(30_000);
    let forkable = three_forkable_pairs(&buckets);
    assert_eq!(
        forkable.len(),
        3,
        "need three disjoint forkable top-level fragments within the scan window"
    );
    let (_, (child_one, child_two)) = forkable[0].clone();
    let (fragment_fork, (victim, attacker)) = forkable[1].clone();
    let (fragment_root, (survivor, sibling)) = forkable[2].clone();
    let fragment_latecomer = *buckets
        .keys()
        .filter(|&&fragment| fragment > fragment_fork && fragment != fragment_root)
        .min()
        .expect("need a fragment above fragment_fork, distinct from fragment_root, for latecomer");
    let latecomer = buckets[&fragment_latecomer][0].clone();

    // `during_unwind` is dedicated to `latecomer`: the value the discarded
    // plan itself is responsible for, still waiting in the entry buffer
    // when `discard_plan` runs. Every other value here may legitimately
    // unwind as an ordinary local while `victim`'s clone panics during
    // preparation, ahead of and unrelated to `discard_plan` — that is the
    // boundary documented elsewhere, not what this test observes.
    let during_unwind = Arc::new(AtomicUsize::new(0));
    let untracked = Arc::new(AtomicUsize::new(0));
    let mut map: ChampMap<ForcedKey, Payload> = ChampMap::new();

    map.insert(survivor, Payload::new(&untracked));
    map.insert(sibling.clone(), Payload::new(&untracked));
    // `sibling`'s removal collapses its child back to a single inline
    // entry at `survivor`, freeing the child node itself — no checkpoint
    // anywhere in this map's history, so it is free the instant it dies
    // rather than merely dead and protected.
    map.remove(&sibling);

    let victim_value = Payload::new(&untracked);
    let clone_armed = Arc::clone(&victim_value.armed_clone);
    map.insert(victim, victim_value);

    let before = map.memory_report();
    assert!(
        before.reusable.nodes >= 1,
        "sibling's removal must leave at least one free node for the batch to claim"
    );

    let latecomer_value = Payload::new(&during_unwind);
    latecomer_value.armed_drop.store(true, Ordering::SeqCst);
    clone_armed.store(true, Ordering::SeqCst);

    let batch = catch_unwind(AssertUnwindSafe(|| {
        map.batch_extend([
            (child_one, Payload::new(&untracked)),
            (child_two, Payload::new(&untracked)),
            (attacker, Payload::new(&untracked)),
            (latecomer, latecomer_value),
        ]);
    }));
    assert!(
        batch.is_err(),
        "cloning victim's existing value panics while forking it with attacker"
    );

    assert_eq!(
        during_unwind.load(Ordering::SeqCst),
        0,
        "latecomer, still waiting in the entry buffer, was not destroyed while a panic unwound"
    );
    let after = map.memory_report();
    assert_eq!(
        after.live.nodes + after.reusable.nodes,
        after.allocated.nodes,
        "the claimed node must come back live, reusable or neither never happens"
    );
    assert_eq!(
        after.live.entries + after.reusable.entries,
        after.allocated.entries,
        "the claimed entry block must come back live, reusable or neither never happens"
    );
    assert_eq!(
        after.live.children + after.reusable.children,
        after.allocated.children,
        "the claimed child block must come back live, reusable or neither never happens"
    );
}
