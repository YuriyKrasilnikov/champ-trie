//! Randomized tree-shaped checkpoint histories over a tiny key space, so
//! that reuse keeps arena lengths equal across many checkpoints: the shape
//! most likely to expose a rollback that tells two same-length targets
//! apart by when each was created rather than by how long a prefix each
//! saved.
//!
//! Every step chooses one of insert, remove, batch, checkpoint, drop or
//! rollback, at most five checkpoints held at once. After each step, content
//! must match an independent model map, and no arena may ever count a slot
//! both live and reusable, or, absent any budget eviction, count reusable
//! plus live short of what that arena has allocated.

use std::collections::BTreeMap;

use crate::{ChampCheckpoint, ChampMap};

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, bound: u64) -> u64 {
        self.next() % bound
    }
}

/// One checkpoint a run still holds, alongside the content it must restore.
struct Held {
    checkpoint: ChampCheckpoint<u64, u64>,
    content: BTreeMap<u64, u64>,
}

fn content(map: &ChampMap<u64, u64>) -> BTreeMap<u64, u64> {
    map.iter().map(|(k, v)| (*k, *v)).collect()
}

/// Asserts that no arena ever counts a slot both live and reusable, and that
/// reusable plus live matches what was allocated exactly whenever that
/// arena has never turned an addition away for exceeding its byte budget.
fn assert_strict_identity(map: &ChampMap<u64, u64>, seed: u64, step: usize) {
    let report = map.memory_report();
    let (nodes, entries, children) = map.arena_len();
    let evictions = map.budget_evictions();
    let check = |evictions: u64, reusable: usize, live: usize, allocated: usize, label: &str| {
        assert!(
            reusable + live <= allocated,
            "seed {seed} step {step}: a live {label} must not also be counted reusable"
        );
        if evictions == 0 {
            assert_eq!(
                reusable + live,
                allocated,
                "seed {seed} step {step}: with no budget eviction, reusable \
                 plus live must equal allocated {label}"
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
    let tracked = report.dead_tracking_bytes;
    assert_eq!(
        (tracked.nodes, tracked.entries, tracked.children),
        map.recomputed_dead_tracking_bytes(),
        "seed {seed} step {step}: dead_tracking_bytes must match a full recount"
    );
    map.assert_reuse_index_matches_tables();
}

/// Runs one randomized history of `steps` steps over `keys` distinct keys,
/// holding at most `max_held` checkpoints at once. Panics on the first
/// disagreement with the model or the first strict-identity violation.
/// Returns the run's own regime visit counts, read from the map just before
/// it drops.
pub fn run(
    seed: u64,
    steps: usize,
    keys: u64,
    max_held: usize,
) -> [u64; crate::arena::REGIME_COUNT] {
    let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let mut map: ChampMap<u64, u64> = ChampMap::new();
    let mut model: BTreeMap<u64, u64> = BTreeMap::new();
    let mut held: Vec<Held> = Vec::new();

    for step in 0..steps {
        match rng.below(100) {
            0..=29 => {
                let key = rng.below(keys);
                let value = rng.next() % 1000;
                map.insert(key, value);
                model.insert(key, value);
            }
            30..=54 => {
                let key = rng.below(keys);
                map.remove(&key);
                model.remove(&key);
            }
            55..=59 => {
                let count = 2 + rng.below(4);
                let batch: Vec<(u64, u64)> = (0..count)
                    .map(|_| (rng.below(keys), rng.next() % 1000))
                    .collect();
                for &(key, value) in &batch {
                    model.insert(key, value);
                }
                map.batch_extend(batch);
            }
            60..=74 => {
                if held.len() < max_held {
                    held.push(Held {
                        checkpoint: map.checkpoint(),
                        content: model.clone(),
                    });
                }
            }
            75..=84 => {
                if !held.is_empty() {
                    let bound = u64::try_from(held.len()).expect("held length fits u64");
                    let i = usize::try_from(rng.below(bound)).expect("index fits usize");
                    held.swap_remove(i);
                }
            }
            _ => {
                if !held.is_empty() {
                    let bound = u64::try_from(held.len()).expect("held length fits u64");
                    let i = usize::try_from(rng.below(bound)).expect("index fits usize");
                    let clone = held[i].checkpoint.clone();
                    if map.validate_checkpoint(&clone).is_ok() {
                        map.rollback(clone);
                        model = held[i].content.clone();
                        assert_eq!(
                            content(&map),
                            model,
                            "seed {seed} step {step}: content after a rollback"
                        );
                        held.retain(|h| map.validate_checkpoint(&h.checkpoint).is_ok());
                    } else {
                        held.swap_remove(i);
                    }
                }
            }
        }
        assert_eq!(
            content(&map),
            model,
            "seed {seed} step {step}: map contents must match the model"
        );
        assert_strict_identity(&map, seed, step);
    }

    // Every checkpoint still standing at the end restores its own snapshot.
    while let Some(h) = held.pop() {
        if map.validate_checkpoint(&h.checkpoint).is_ok() {
            map.rollback(h.checkpoint);
            assert_eq!(
                content(&map),
                h.content,
                "seed {seed}: a checkpoint held to the end must restore its own snapshot"
            );
        }
    }
    map.regime_counts()
}

/// 600 seeds of randomized tree-shaped history, each over a one-to-four-key
/// space and at most five held checkpoints: small enough that reuse keeps
/// many checkpoints at equal arena lengths throughout, the shape a rollback
/// must tell apart by creation time rather than by saved length alone.
#[test]
fn random_tree_history_matches_the_model_and_stays_strict() {
    for seed in 1..=600u64 {
        let keys = 1 + seed % 4;
        run(seed, 400, keys, 5);
    }
}
