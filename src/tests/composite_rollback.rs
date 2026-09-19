//! Composite randomized witness over a mixed history of insertions,
//! removals, batch extensions, checkpoints, checkpoint clones, drops and
//! rollbacks. Equal-length checkpoints, repeated rollbacks to the same
//! target, and rollbacks after further mutations all arise naturally from
//! the random schedule rather than being singled out as special cases.
//!
//! Four properties are checked after every step: every checkpoint this run
//! still holds restores exactly the content recorded at its creation; no
//! free-list position is reachable from the current root or from any held
//! checkpoint's own root, since nothing protects a free position at all;
//! no dead position is reachable from the current root — a dead position
//! may still be exactly what an older held checkpoint's own root names,
//! since that is what protecting it means, but it must never also be part
//! of the live trie the current root reaches; and reusable plus live never
//! exceeds what was allocated, an exact identity as long as tracking has
//! never turned an addition away for exceeding its byte budget.

use std::cmp::Reverse;
use std::collections::{BTreeMap, HashSet};

use safe_bump::Idx;

use crate::node::Node;
use crate::policy::MemoryPolicy;
use crate::{ChampCheckpoint, ChampMap};

/// Held checkpoints beyond this count stop accumulating new ones for the
/// rest of a run: bounds the per-step verification cost, which is
/// proportional to how many are held at once.
const MAX_HELD: usize = 10;

/// Deterministic xorshift64*.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    fn below(&mut self, bound: usize) -> usize {
        let bound = u64::try_from(bound).expect("bound fits u64");
        usize::try_from(self.next() % bound).expect("a value below a usize bound fits usize")
    }
}

/// One checkpoint a run still holds, alongside the content it must restore
/// and the arena lengths it saved.
struct Held {
    handle: ChampCheckpoint<u64, u64>,
    snapshot: BTreeMap<u64, u64>,
    lens: (usize, usize, usize),
}

fn contents(map: &ChampMap<u64, u64>) -> BTreeMap<u64, u64> {
    map.iter().map(|(k, v)| (*k, *v)).collect()
}

fn sum_lens(lens: (usize, usize, usize)) -> usize {
    lens.0 + lens.1 + lens.2
}

/// Mutates `map`, currently holding `current`, so its content becomes
/// `target`: inserts every key whose value in `target` differs from or is
/// missing from `current`, then removes every key `current` has that
/// `target` does not. Rollback has no inverse, so returning to a content
/// rolled away from is done this way instead of by rolling forward again.
fn replay_to(
    map: &mut ChampMap<u64, u64>,
    current: &BTreeMap<u64, u64>,
    target: &BTreeMap<u64, u64>,
) {
    for (&key, &value) in target {
        if current.get(&key) != Some(&value) {
            map.insert(key, value);
        }
    }
    for &key in current.keys() {
        if !target.contains_key(&key) {
            map.remove(&key);
        }
    }
}

/// Positions currently tracked dead, and currently tracked free, per arena,
/// each as a set.
struct DeadFree {
    dead: (HashSet<usize>, HashSet<usize>, HashSet<usize>),
    free: (HashSet<usize>, HashSet<usize>, HashSet<usize>),
}

fn dead_free_positions(map: &ChampMap<u64, u64>) -> DeadFree {
    let (dead, free) = map.reusable_positions();
    let to_sets = |(nodes, entries, children): (Vec<usize>, Vec<usize>, Vec<usize>)| {
        (
            nodes.into_iter().collect::<HashSet<_>>(),
            entries.into_iter().collect::<HashSet<_>>(),
            children.into_iter().collect::<HashSet<_>>(),
        )
    };
    DeadFree {
        dead: to_sets(dead),
        free: to_sets(free),
    }
}

/// Asserts that no free-list position names a position reachable from
/// `root`: nothing protects a free position, so nothing may still reach it.
fn assert_free_unreachable_from(
    map: &ChampMap<u64, u64>,
    dead_free: &DeadFree,
    root: Option<Idx<Node<u64, u64>>>,
    context: &str,
) {
    let (live_nodes, live_entries, live_children) = map.reachable_positions(root);
    assert!(
        dead_free.free.0.is_disjoint(&live_nodes),
        "{context}: a free node is reachable"
    );
    assert!(
        dead_free.free.1.is_disjoint(&live_entries),
        "{context}: a free entry-block position is reachable"
    );
    assert!(
        dead_free.free.2.is_disjoint(&live_children),
        "{context}: a free child-block position is reachable"
    );
}

/// Asserts that a live slot is never also counted reusable, in every arena:
/// as long as tracking has never turned an addition away for exceeding its
/// byte budget, this holds as an exact identity; once it has, some position
/// in that arena is left allocated but untracked forever, and only the
/// never-overcounts direction can still be asked for.
fn check_reuse_accounting(map: &ChampMap<u64, u64>, seed: u64, step: u64) {
    let report = map.memory_report();
    let (nodes, entries, children) = map.arena_len();
    let evictions = map.budget_evictions();

    let check =
        |budget_evictions: u64, reusable: usize, live: usize, allocated: usize, label: &str| {
            if budget_evictions == 0 {
                assert_eq!(
                    reusable + live,
                    allocated,
                    "seed {seed} step {step}: with no budget eviction, reusable \
                 plus live must equal allocated {label}"
                );
            } else {
                assert!(
                    reusable + live <= allocated,
                    "seed {seed} step {step}: a live {label} must not also be \
                 counted reusable"
                );
            }
        };
    check(
        evictions.0,
        report.reusable.nodes,
        report.live.nodes,
        nodes,
        "nodes",
    );
    check(
        evictions.1,
        report.reusable.entries,
        report.live.entries,
        entries,
        "entries",
    );
    check(
        evictions.2,
        report.reusable.children,
        report.live.children,
        children,
        "children",
    );
    map.assert_reuse_index_matches_tables();
}

/// Applies one randomly chosen mutation to `map` and `model` together,
/// keeping `held` consistent with whatever the registry still actually
/// holds afterward.
fn apply_random_step(
    rng: &mut Rng,
    map: &mut ChampMap<u64, u64>,
    model: &mut BTreeMap<u64, u64>,
    held: &mut Vec<Held>,
) {
    match rng.below(100) {
        0..=34 => {
            let key = u64::try_from(rng.below(48)).expect("below fits u64");
            let value = rng.next();
            assert_eq!(map.insert(key, value), model.insert(key, value));
        }
        35..=54 => {
            let key = u64::try_from(rng.below(48)).expect("below fits u64");
            assert_eq!(map.remove(&key), model.remove(&key));
        }
        55..=69 if held.len() < MAX_HELD => {
            held.push(Held {
                handle: map.checkpoint(),
                snapshot: model.clone(),
                lens: map.arena_len(),
            });
        }
        70..=79 if !held.is_empty() && held.len() < MAX_HELD => {
            let i = rng.below(held.len());
            let clone = held[i].handle.clone();
            let snapshot = held[i].snapshot.clone();
            let lens = held[i].lens;
            held.push(Held {
                handle: clone,
                snapshot,
                lens,
            });
        }
        80..=86 if !held.is_empty() => {
            let i = rng.below(held.len());
            drop(held.swap_remove(i));
        }
        87..=96 if !held.is_empty() => {
            let i = rng.below(held.len());
            let target = held.swap_remove(i);
            let clone = target.handle.clone();
            map.rollback(target.handle);
            *model = target.snapshot.clone();
            // Every other held checkpoint whose saved lengths exceed the
            // target's is discarded by this same rollback: undo is along
            // the map's one arena history, not branching persistence, so
            // such a checkpoint can never come back.
            held.retain(|h| map.validate_checkpoint(&h.handle).is_ok());
            held.push(Held {
                handle: clone,
                snapshot: target.snapshot,
                lens: target.lens,
            });
        }
        _ => {
            let count = 2 + rng.below(5);
            let pairs: Vec<(u64, u64)> = (0..count)
                .map(|_| {
                    (
                        u64::try_from(rng.below(48)).expect("below fits u64"),
                        rng.next(),
                    )
                })
                .collect();
            map.batch_extend(pairs.clone());
            for (key, value) in pairs {
                model.insert(key, value);
            }
        }
    }
}

/// Asserts that no position currently tracked dead is reachable from the
/// current root, that no position tracked free is reachable from the
/// current root or from any held checkpoint's own root, and reports the
/// dead and free positions found for the caller's own use.
fn check_dead_and_free(map: &ChampMap<u64, u64>, held: &[Held], seed: u64, step: u64) -> DeadFree {
    let dead_free = dead_free_positions(map);
    let (live_nodes, live_entries, live_children) = map.reachable_from_current();
    assert!(
        dead_free.dead.0.is_disjoint(&live_nodes),
        "seed {seed} step {step}: current root reaches a dead node"
    );
    assert!(
        dead_free.dead.1.is_disjoint(&live_entries),
        "seed {seed} step {step}: current root reaches a dead entry block"
    );
    assert!(
        dead_free.dead.2.is_disjoint(&live_children),
        "seed {seed} step {step}: current root reaches a dead child block"
    );
    assert!(
        dead_free.free.0.is_disjoint(&live_nodes),
        "seed {seed} step {step}: current root reaches a free node"
    );
    assert!(
        dead_free.free.1.is_disjoint(&live_entries),
        "seed {seed} step {step}: current root reaches a free entry block"
    );
    assert!(
        dead_free.free.2.is_disjoint(&live_children),
        "seed {seed} step {step}: current root reaches a free child block"
    );
    for h in held {
        assert_free_unreachable_from(
            map,
            &dead_free,
            h.handle.root,
            &format!("seed {seed} step {step}: held checkpoint"),
        );
    }
    dead_free
}

/// Verifies every currently held checkpoint restores exactly the content
/// recorded at its creation, then leaves `map`, `model` and `held` back at
/// the content and registrations they had on entry. Returns the number of
/// checkpoints verified.
///
/// Newest (longest saved lengths) first: rolling back to a shorter
/// checkpoint before a longer one is checked would discard the longer one
/// from the registry before its turn. Undo has no inverse — a checkpoint of
/// the state just rolled away from cannot itself be rolled forward to again
/// — so returning to the pre-verification content after each dip replays
/// the difference the model already tracks instead.
fn verify_held_checkpoints(
    map: &mut ChampMap<u64, u64>,
    model: &mut BTreeMap<u64, u64>,
    held: &mut Vec<Held>,
    seed: u64,
    step: u64,
) -> u64 {
    if held.is_empty() {
        return 0;
    }
    let mut checked = 0_u64;
    let outer_model = model.clone();
    let mut order: Vec<usize> = (0..held.len()).collect();
    order.sort_by_key(|&i| Reverse(sum_lens(held[i].lens)));

    for i in order {
        if map.validate_checkpoint(&held[i].handle).is_err() {
            // A checkpoint longer than some other one already verified
            // earlier in this same pass.
            continue;
        }
        map.rollback(held[i].handle.clone());
        assert_eq!(
            contents(map),
            held[i].snapshot,
            "seed {seed} step {step}: a held checkpoint did not restore \
             the content recorded at its creation"
        );
        checked += 1;
        replay_to(map, &held[i].snapshot, &outer_model);
    }
    assert_eq!(
        contents(map),
        outer_model,
        "seed {seed} step {step}: replay after verification drifted"
    );
    *model = outer_model;
    // Verifying a shorter checkpoint discards every longer one already
    // verified in this same pass; only what the registry still actually
    // holds remains for later steps to draw on.
    held.retain(|h| map.validate_checkpoint(&h.handle).is_ok());
    checked
}

/// Runs one randomized history under `policy`, returning the number of
/// steps executed, the number of held-checkpoint restores verified against
/// their own recorded snapshot, and the run's own regime visit counts, read
/// from the map just before it drops.
pub fn run(
    seed: u64,
    steps: u64,
    policy: MemoryPolicy,
) -> (u64, u64, [u64; crate::arena::REGIME_COUNT]) {
    let mut rng = Rng(seed | 1);
    let mut map: ChampMap<u64, u64> = ChampMap::with_policy(policy);
    let mut model: BTreeMap<u64, u64> = BTreeMap::new();
    let mut held: Vec<Held> = Vec::new();
    let mut checkpoints_checked: u64 = 0;

    for step in 0..steps {
        apply_random_step(&mut rng, &mut map, &mut model, &mut held);
        assert_eq!(
            contents(&map),
            model,
            "seed {seed} step {step}: map content drifted from the model"
        );
        check_dead_and_free(&map, &held, seed, step);
        check_reuse_accounting(&map, seed, step);
        checkpoints_checked += verify_held_checkpoints(&mut map, &mut model, &mut held, seed, step);
    }
    (steps, checkpoints_checked, map.regime_counts())
}

#[test]
fn every_held_checkpoint_restores_its_own_snapshot_and_no_free_slot_is_reachable() {
    const SEEDS: u64 = 220;
    const STEPS: u64 = 40;

    let mut total_steps: u64 = 0;
    let mut total_checked: u64 = 0;
    for policy in [
        MemoryPolicy::new(),
        MemoryPolicy::new().with_dead_tracking_bytes(0),
    ] {
        for seed in 1..=SEEDS {
            let (steps, checked, _) = run(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15), STEPS, policy);
            total_steps += steps;
            total_checked += checked;
        }
    }
    println!(
        "composite_rollback: {total_steps} steps, {total_checked} \
         checkpoint restores verified across {} runs",
        2 * SEEDS
    );
    assert!(
        total_checked > total_steps,
        "checked {total_checked} checkpoint restores over {total_steps} steps: \
         too few held checkpoints were ever exercised"
    );
}
