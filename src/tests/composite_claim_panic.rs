//! Composite randomized witness over the same mixed history
//! `composite_rollback.rs` runs, with one addition: a batch extend whose
//! merge must clone a survivor value is sometimes armed to have that clone
//! panic partway through preparation, after `try_reuse` may already have
//! claimed a candidate for an earlier pair in the same batch. Catching
//! that panic exercises `discard_plan`'s own `restore_claim` calls on
//! shapes a plain insert-or-remove schedule never reaches: ordinary
//! insert, remove and rollback claims settle or restore one at a time, but
//! a batch's own plan can hold several claims at once when it unwinds.
//!
//! Two invariants are checked after every step, whether or not that step's
//! own batch panicked: reusable plus live never exceeds what was
//! allocated, in every arena, and no position is tracked both dead and
//! free at once.

use std::cell::Cell;
use std::collections::{BTreeMap, HashSet};
use std::panic::{AssertUnwindSafe, catch_unwind};

use crate::ChampMap;

thread_local! {
    /// Armed immediately before a batch extend whose merge is expected to
    /// clone a survivor value, disarmed again right after — never left set
    /// across any other call, so an ordinary clone elsewhere (a checkpoint
    /// snapshot, a model update) never panics.
    static PANIC_ON_CLONE: Cell<bool> = const { Cell::new(false) };
}

/// A `u64` payload whose clone panics whenever [`PANIC_ON_CLONE`] is set at
/// the moment it runs, the same shape `reuse_claim.rs`'s `ArmedValue` uses
/// at the unit level.
#[derive(PartialEq, Eq, PartialOrd, Ord, Debug, Hash)]
struct PanicValue(u64);

impl Clone for PanicValue {
    fn clone(&self) -> Self {
        assert!(
            !PANIC_ON_CLONE.with(Cell::get),
            "injected preparation clone panic"
        );
        Self(self.0)
    }
}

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

fn contents(map: &ChampMap<u64, PanicValue>) -> BTreeMap<u64, u64> {
    map.iter().map(|(k, v)| (*k, v.0)).collect()
}

/// Asserts reusable plus live never exceeds allocated, and that no
/// position is tracked both dead and free, in every arena.
fn check_invariants(map: &ChampMap<u64, PanicValue>, seed: u64, step: u64) {
    let report = map.memory_report();
    let (nodes, entries, children) = map.arena_len();
    assert!(
        report.reusable.nodes + report.live.nodes <= nodes,
        "seed {seed} step {step}: a live node must not also be counted reusable"
    );
    assert!(
        report.reusable.entries + report.live.entries <= entries,
        "seed {seed} step {step}: a live entry must not also be counted reusable"
    );
    assert!(
        report.reusable.children + report.live.children <= children,
        "seed {seed} step {step}: a live child block must not also be counted reusable"
    );

    let (dead, free) = map.reusable_positions();
    let disjoint = |dead: Vec<usize>, free: Vec<usize>, label: &str| {
        let dead: HashSet<usize> = dead.into_iter().collect();
        let free: HashSet<usize> = free.into_iter().collect();
        assert!(
            dead.is_disjoint(&free),
            "seed {seed} step {step}: a {label} position is tracked both \
             dead and free"
        );
    };
    disjoint(dead.0, free.0, "node");
    disjoint(dead.1, free.1, "entry");
    disjoint(dead.2, free.2, "child");
    map.assert_reuse_index_matches_tables();
}

/// Runs one randomized history, returning the number of batch-extend
/// clones this run actually caught a panic from, the run's own reuse
/// regime visit counts, read from the map just before it drops, and its
/// own driver-level regime visit counts.
pub fn run(
    seed: u64,
    steps: u64,
) -> (
    u64,
    [u64; crate::arena::REGIME_COUNT],
    [u64; super::driver_regimes::DRIVER_REGIME_COUNT],
) {
    let mut rng = Rng(seed | 1);
    let mut map: ChampMap<u64, PanicValue> = ChampMap::new();
    let mut model: BTreeMap<u64, u64> = BTreeMap::new();
    let mut held: Vec<crate::ChampCheckpoint<u64, PanicValue>> = Vec::new();
    let mut panics_caught = 0_u64;
    let mut driver_regimes = super::driver_regimes::DriverRegimeCounts::default();

    for step in 0..steps {
        match rng.below(100) {
            0..=34 => {
                let key = u64::try_from(rng.below(48)).expect("fits");
                let value = rng.next();
                assert_eq!(
                    map.insert(key, PanicValue(value)).map(|v| v.0),
                    model.insert(key, value)
                );
            }
            35..=49 => {
                let key = u64::try_from(rng.below(48)).expect("fits");
                assert_eq!(map.remove(&key).map(|v| v.0), model.remove(&key));
            }
            50..=59 if held.len() < 6 => {
                held.push(map.checkpoint());
            }
            60..=64 if !held.is_empty() => {
                let index = rng.below(held.len());
                drop(held.swap_remove(index));
            }
            65..=74 if !held.is_empty() => {
                let index = rng.below(held.len());
                let target = held.swap_remove(index);
                if map.try_rollback(target).is_ok() {
                    // Rolling back to an untracked target content would
                    // need the same replay technique composite_rollback.rs
                    // uses; this witness only needs the invariants to keep
                    // holding across the attempt, not the model rebuilt.
                    model = contents(&map);
                }
            }
            _ => {
                // A batch mixing existing keys with new ones: overwriting
                // an existing key merges into a subtree a survivor entry
                // elsewhere in the same node must be cloned to preserve,
                // exactly the clone `reuse_claim.rs` targets at the unit
                // level.
                let count = 3 + rng.below(5);
                let pairs: Vec<(u64, u64)> = (0..count)
                    .map(|_| (u64::try_from(rng.below(48)).expect("fits"), rng.next()))
                    .collect();
                let arm = rng.below(2) == 0;
                if arm {
                    PANIC_ON_CLONE.with(|c| c.set(true));
                }
                let before = contents(&map);
                let prepared: Vec<(u64, PanicValue)> =
                    pairs.iter().map(|&(k, v)| (k, PanicValue(v))).collect();
                let outcome = catch_unwind(AssertUnwindSafe(|| {
                    map.batch_extend(prepared);
                }));
                PANIC_ON_CLONE.with(|c| c.set(false));
                if outcome.is_ok() {
                    for &(k, v) in &pairs {
                        model.insert(k, v);
                    }
                } else {
                    panics_caught += 1;
                    driver_regimes.note(super::driver_regimes::DriverRegime::PlanDiscardedByPanic);
                    assert_eq!(
                        contents(&map),
                        before,
                        "seed {seed} step {step}: a panicking batch must \
                         leave the map exactly as it found it"
                    );
                }
            }
        }
        check_invariants(&map, seed, step);
    }
    (panics_caught, map.regime_counts(), driver_regimes.counts())
}

#[test]
fn a_panicking_batch_clone_leaves_the_reuse_invariants_intact() {
    const SEEDS: u64 = 480;
    const STEPS: u64 = 320;

    let mut total_panics = 0_u64;
    for seed in 1..=SEEDS {
        total_panics += run(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15), STEPS).0;
    }
    println!(
        "composite_claim_panic: {} steps over {SEEDS} seeds, {total_panics} \
         batch clones caught a panic",
        SEEDS * STEPS
    );
    assert!(
        total_panics > 0,
        "the schedule must actually exercise a panicking batch clone at \
         least once"
    );
}
