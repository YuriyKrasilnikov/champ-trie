//! Checkpoint validity against an independent history model.
//!
//! The model keeps every checkpoint's arena lengths and the contents at its
//! creation. A rollback to a checkpoint invalidates every checkpoint whose
//! saved prefix is longer in any arena, and nothing whose prefix is not
//! longer. Equal lengths do not mean equal contents: a removal that empties
//! the map allocates nothing and changes only the root, so two checkpoints at
//! the same lengths can hold different states, and each restores its own. A
//! whole-map rebuild invalidates every checkpoint, unless the map has no
//! live entry and no arena has ever allocated a slot, in which case it does
//! nothing at all. The map must agree with the model on every held handle
//! after every step, and a valid handle must restore exactly the contents
//! recorded for it.
//!
//! Two judges are checked against the model separately: the three arenas
//! alone, which inspect the saved prefixes, and the checkpoint registry,
//! which only records lengths and rollbacks. The public validation, which
//! requires both to agree, is checked as well. The registry's front must
//! equal the per-arena maximum of the lengths saved by the held, valid
//! handles.

use std::collections::BTreeMap;

use crate::{ChampCheckpoint, ChampMap};

use super::driver_regimes::{CreationRank, DriverRegime, DriverRegimeCounts, rank_by_creation};

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        // xorshift64*; deterministic per seed.
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    fn below(&mut self, bound: u64) -> u64 {
        self.next() % bound
    }
}

struct Held {
    handle: ChampCheckpoint<u64, u64>,
    created: u64,
    /// Number of whole-map rebuilds before the handle was taken.
    epoch: u64,
    lens: (usize, usize, usize),
    contents: BTreeMap<u64, u64>,
    valid: bool,
}

fn longer_in_some_arena(a: (usize, usize, usize), b: (usize, usize, usize)) -> bool {
    a.0 > b.0 || a.1 > b.1 || a.2 > b.2
}

fn contents(map: &ChampMap<u64, u64>) -> BTreeMap<u64, u64> {
    map.iter().map(|(k, v)| (*k, *v)).collect()
}

fn check_agreement(
    map: &ChampMap<u64, u64>,
    model: &BTreeMap<u64, u64>,
    held: &[Held],
    epoch: u64,
    step: u64,
) {
    assert_eq!(contents(map), *model, "map contents must match the model");
    assert_eq!(map.len(), model.len());
    let mut front = (0, 0, 0);
    for h in held {
        let verdict = if h.valid { "valid" } else { "rejected" };
        assert_eq!(
            map.arena_validates(&h.handle).is_ok(),
            h.valid,
            "arenas: handle created at step {} must be {verdict}",
            h.created,
        );
        assert_eq!(
            map.validate_checkpoint(&h.handle).is_ok(),
            h.valid,
            "public validation: handle created at step {} must be {verdict}",
            h.created,
        );
        assert_eq!(
            map.registry_holds(&h.handle),
            h.valid,
            "registry: handle created at step {} must be {verdict}",
            h.created,
        );
        if h.valid {
            front = (
                front.0.max(h.lens.0),
                front.1.max(h.lens.1),
                front.2.max(h.lens.2),
            );
        }
    }
    let actual = map.checkpoint_front();
    assert_eq!(
        (actual.nodes, actual.entries, actual.children),
        front,
        "the front must be the per-arena maximum over the held, valid handles"
    );
    assert_eq!(
        map.has_live_checkpoints(),
        held.iter().any(|h| h.epoch == epoch),
        "only handles of the current storage count as live"
    );
    let report = map.memory_report();
    assert_eq!(report.live.entries, map.len());
    let (nodes, entries, children) = map.arena_len();
    let reusable = report.reusable;
    let evictions = map.budget_evictions();
    // A live slot is never also offered back for reuse: reusable plus live
    // never exceeds what was allocated, in every arena. This holds as an
    // exact identity as long as tracking has never turned an addition away
    // for exceeding its byte budget; once it has, some position in that
    // arena is left allocated but untracked forever, and only the
    // never-overcounts direction can still be asked for.
    if evictions.0 == 0 {
        assert_eq!(
            reusable.nodes + report.live.nodes,
            nodes,
            "step {step}: with no budget eviction, reusable plus live must equal allocated nodes"
        );
    } else {
        assert!(
            reusable.nodes + report.live.nodes <= nodes,
            "a live node must not also be counted reusable"
        );
    }
    if evictions.1 == 0 {
        assert_eq!(
            reusable.entries + report.live.entries,
            entries,
            "step {step}: with no budget eviction, reusable plus live must equal allocated entries"
        );
    } else {
        assert!(
            reusable.entries + report.live.entries <= entries,
            "a live entry must not also be counted reusable"
        );
    }
    if evictions.2 == 0 {
        assert_eq!(
            reusable.children + report.live.children,
            children,
            "step {step}: with no budget eviction, reusable plus live must equal allocated children"
        );
    } else {
        assert!(
            reusable.children + report.live.children <= children,
            "a live child block must not also be counted reusable"
        );
    }
    assert_eq!(
        map.tracer().user_code_in_write,
        0,
        "no user callback may run inside a write window"
    );
    let tracked = report.dead_tracking_bytes;
    assert_eq!(
        (tracked.nodes, tracked.entries, tracked.children),
        map.recomputed_dead_tracking_bytes(),
        "step {step}: dead_tracking_bytes must match a full recount"
    );
    map.assert_reuse_index_matches_tables();
}

/// Whether `extend_rebuild_whole_map(std::iter::empty())` actually runs
/// against a map currently holding `model`'s content at `arena_len`: mirrors
/// `prepare_rebuild_input`'s own early return, since `run` never calls it
/// with anything but an empty iterator.
fn rebuild_runs(model: &BTreeMap<u64, u64>, arena_len: (usize, usize, usize)) -> bool {
    let (nodes, entries, children) = arena_len;
    !model.is_empty() || nodes > 0 || entries > 0 || children > 0
}

/// Notes which driver regime a valid rollback `target` falls into, by
/// creation order and by an equal-length sibling created later, among the
/// checkpoints `held` alongside it (which does not itself include it).
fn classify_rollback(target: &Held, held: &[Held], driver_regimes: &mut DriverRegimeCounts) {
    match rank_by_creation(target.created, held.iter().map(|h| h.created)) {
        CreationRank::Newest => driver_regimes.note(DriverRegime::RollbackToNewestHeld),
        CreationRank::Middle => driver_regimes.note(DriverRegime::RollbackToMiddleHeld),
        CreationRank::Oldest => driver_regimes.note(DriverRegime::RollbackToOldestHeld),
    }
    if held
        .iter()
        .any(|h| h.created > target.created && h.lens == target.lens)
    {
        driver_regimes.note(DriverRegime::RollbackWithNewerEqualLengthSiblingHeld);
    }
}

/// Notes which driver regime a release `target` falls into, by creation
/// order among the checkpoints `held` alongside it (which does not itself
/// include it).
fn classify_release(target: &Held, held: &[Held], driver_regimes: &mut DriverRegimeCounts) {
    match rank_by_creation(target.created, held.iter().map(|h| h.created)) {
        CreationRank::Newest => driver_regimes.note(DriverRegime::ReleaseNewest),
        CreationRank::Middle => driver_regimes.note(DriverRegime::ReleaseMiddle),
        CreationRank::Oldest => driver_regimes.note(DriverRegime::ReleaseOldest),
    }
}

#[allow(clippy::too_many_lines)]
pub fn run(
    seed: u64,
    steps: u64,
) -> (
    [u64; crate::arena::REGIME_COUNT],
    [u64; super::driver_regimes::DRIVER_REGIME_COUNT],
) {
    let mut rng = Rng(seed | 1);
    let mut map: ChampMap<u64, u64> = ChampMap::new();
    let mut model: BTreeMap<u64, u64> = BTreeMap::new();
    let mut held: Vec<Held> = Vec::new();
    let mut rollbacks = 0;
    let mut rejected = 0;
    let mut epoch = 0;
    let mut driver_regimes = DriverRegimeCounts::default();

    for step in 0..steps {
        match rng.below(100) {
            0..=44 => {
                let key = rng.below(256);
                let value = rng.next();
                assert_eq!(map.insert(key, value), model.insert(key, value));
            }
            45..=64 => {
                let key = rng.below(256);
                assert_eq!(map.remove(&key), model.remove(&key));
            }
            65..=79 => {
                held.push(Held {
                    handle: map.checkpoint(),
                    created: step,
                    epoch,
                    lens: map.arena_len(),
                    contents: model.clone(),
                    valid: true,
                });
            }
            80..=91 if !held.is_empty() => {
                let i = usize::try_from(rng.below(u64::try_from(held.len()).expect("len fits")))
                    .expect("index fits");
                let target = held.swap_remove(i);
                let clone = target.handle.clone();
                let before = (map.len(), map.adhash(), map.arena_len(), contents(&map));
                if target.valid {
                    classify_rollback(&target, &held, &mut driver_regimes);
                    assert_eq!(map.try_rollback(target.handle), Ok(()));
                    model = target.contents.clone();
                    for h in &mut held {
                        if longer_in_some_arena(h.lens, target.lens) {
                            h.valid = false;
                        }
                    }
                    // A clone of the applied checkpoint names the current
                    // prefix and stays valid.
                    assert_eq!(map.validate_checkpoint(&clone), Ok(()));
                    held.push(Held {
                        handle: clone,
                        created: target.created,
                        epoch,
                        lens: target.lens,
                        contents: target.contents,
                        valid: true,
                    });
                    rollbacks += 1;
                } else {
                    assert!(map.try_rollback(target.handle).is_err());
                    assert_eq!(
                        (map.len(), map.adhash(), map.arena_len(), contents(&map)),
                        before,
                        "a rejected rollback leaves the map untouched"
                    );
                    assert!(map.validate_checkpoint(&clone).is_err());
                    rejected += 1;
                }
            }
            92..=95 if !held.is_empty() => {
                let i = usize::try_from(rng.below(u64::try_from(held.len()).expect("len fits")))
                    .expect("index fits");
                let target = held.swap_remove(i);
                classify_release(&target, &held, &mut driver_regimes);
                drop(target);
            }
            96 => {
                let runs = rebuild_runs(&model, map.arena_len());
                if runs {
                    driver_regimes.note(DriverRegime::RebuildThatRuns);
                }
                map.extend_rebuild_whole_map(std::iter::empty());
                if runs {
                    epoch += 1;
                    for h in &mut held {
                        h.valid = false;
                    }
                }
            }
            _ => {
                let count = usize::try_from(rng.below(7) + 2).expect("2..=8 fits usize");
                let mut pairs: Vec<(u64, u64)> =
                    (0..count).map(|_| (rng.below(256), rng.next())).collect();
                if count >= 3 {
                    // A batch of at least three pairs repeats its first key
                    // as its last pair with a different value, so the last
                    // value in the batch is the one that must survive.
                    let last = count - 1;
                    pairs[last].0 = pairs[0].0;
                    pairs[last].1 = pairs[0].1 ^ (rng.next() | 1);
                }
                map.batch_extend(pairs.clone());
                for (key, value) in pairs {
                    model.insert(key, value);
                }
            }
        }
        check_agreement(&map, &model, &held, epoch, step);
    }
    assert!(
        rollbacks > 0 && rejected > 0,
        "seed {seed}: the run must exercise both accepted and rejected rollbacks \
         ({rollbacks} accepted, {rejected} rejected)"
    );
    (map.regime_counts(), driver_regimes.counts())
}

#[test]
fn checkpoint_validity_agrees_with_the_history_model() {
    for seed in 1..=2000u64 {
        run(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15), 400);
    }
}

/// Removing the last key allocates nothing: the checkpoint taken after it
/// has the same arena lengths as the one taken before, and a different root.
/// A rollback to either leaves the other valid, in both orders, repeatedly.
#[test]
fn equal_length_checkpoints_with_different_roots_both_stay_valid() {
    let mut map: ChampMap<u64, u64> = ChampMap::new();
    map.insert(7, 10);
    let full = map.checkpoint();
    let lens = map.arena_len();
    assert_eq!(map.remove(&7), Some(10));
    let empty = map.checkpoint();
    assert_eq!(map.arena_len(), lens, "the removal allocated nothing");
    assert!(map.is_empty());

    for _ in 0..3 {
        assert_eq!(map.try_rollback(full.clone()), Ok(()));
        assert_eq!(contents(&map), BTreeMap::from([(7, 10)]));
        assert_eq!(map.validate_checkpoint(&empty), Ok(()));
        assert!(map.registry_holds(&empty));

        assert_eq!(map.try_rollback(empty.clone()), Ok(()));
        assert!(map.is_empty());
        assert_eq!(map.adhash(), 0);
        assert_eq!(map.validate_checkpoint(&full), Ok(()));
        assert!(map.registry_holds(&full));
    }
    assert_eq!(map.checkpoint_front(), map.memory_report().allocated);
}
