//! Composite randomized witness over the same mixed history
//! `composite_claim_panic.rs` runs, checked a stricter way: a snapshot is
//! taken at every checkpoint, and a rollback must restore exactly that
//! snapshot's content, not merely leave the map in some state the model is
//! then resynced to. A claim `try_reuse` handed out to a batch that later
//! discards, mid-plan, because an injected panic interrupted preparation,
//! must return to exactly where it came from — otherwise a later rollback
//! could hand back content that position never actually held.

use std::cell::Cell;
use std::collections::BTreeMap;
use std::panic::{AssertUnwindSafe, catch_unwind};

use crate::{ChampCheckpoint, ChampMap};

thread_local! {
    /// Armed immediately before a batch extend whose merge is expected to
    /// clone a survivor value, disarmed again right after.
    static PANIC_ON_CLONE: Cell<bool> = const { Cell::new(false) };
}

/// A `u64` payload whose clone panics whenever [`PANIC_ON_CLONE`] is set at
/// the moment it runs.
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

/// Runs one randomized history: batch extends sometimes armed to panic
/// mid-preparation, checkpoints taken with a content snapshot, and
/// rollbacks that must restore exactly that snapshot. Returns how many
/// batch clones this run actually caught a panic from.
fn run(seed: u64, steps: u64) -> u64 {
    let mut rng = Rng(seed | 1);
    let mut map: ChampMap<u64, PanicValue> = ChampMap::new();
    let mut model: BTreeMap<u64, u64> = BTreeMap::new();
    let mut held: Vec<(ChampCheckpoint<u64, PanicValue>, BTreeMap<u64, u64>)> = Vec::new();
    let mut panics_caught = 0_u64;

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
                held.push((map.checkpoint(), model.clone()));
            }
            60..=64 if !held.is_empty() => {
                let index = rng.below(held.len());
                drop(held.swap_remove(index));
            }
            65..=79 if !held.is_empty() => {
                let index = rng.below(held.len());
                let (handle, snapshot) = held.swap_remove(index);
                let clone = handle.clone();
                map.rollback(handle);
                model = snapshot.clone();
                held.retain(|(h, _)| map.validate_checkpoint(h).is_ok());
                held.push((clone, snapshot));
            }
            _ => {
                // A batch mixing existing keys with new ones: overwriting
                // an existing key merges into a subtree a survivor entry
                // elsewhere in the same node must be cloned to preserve —
                // exactly where `try_reuse` may already have claimed a
                // candidate for an earlier pair in the same batch, so a
                // panic here exercises `discard_plan`'s `restore_claim` on
                // several outstanding claims at once.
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
                    assert_eq!(
                        contents(&map),
                        before,
                        "seed {seed} step {step}: a panicking batch must \
                         leave the map exactly as it found it"
                    );
                }
            }
        }
        assert_eq!(
            contents(&map),
            model,
            "seed {seed} step {step}: content diverged from the model"
        );
        map.assert_reuse_index_matches_tables();
    }
    panics_caught
}

#[test]
fn a_panic_mid_plan_interleaved_with_rollbacks_restores_the_exact_snapshot() {
    const SEEDS: u64 = 300;
    const STEPS: u64 = 200;

    let mut total_panics = 0_u64;
    for seed in 1..=SEEDS {
        total_panics += run(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15), STEPS);
    }
    println!(
        "composite_claim_panic_rollback: {} steps over {SEEDS} seeds, {total_panics} \
         batch clones caught a panic",
        SEEDS * STEPS
    );
    assert!(
        total_panics > 0,
        "the schedule must actually exercise a panicking batch clone at \
         least once"
    );
}
