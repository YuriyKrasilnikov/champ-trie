//! Absolute `AdHash` oracle.
//!
//! Unlike the differential tests elsewhere in this suite, which compare two
//! `ChampMap` instances against each other, this fuzz recomputes the
//! expected fingerprint from scratch after every operation: the wrapping sum
//! of `entry_adhash(key_fingerprint(k), value_fingerprint(v))` over an
//! independent `HashMap` model. A bug that made both the map and its
//! differential twin drift identically would still be caught here.

use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::panic::{AssertUnwindSafe, catch_unwind};

use crate::ChampMap;
use crate::adhash::{entry_adhash, key_fingerprint, value_fingerprint};

fn u16_from_u64(value: u64) -> u16 {
    u16::try_from(value).expect("test value fits u16")
}

fn usize_from_u64(value: u64) -> usize {
    usize::try_from(value).expect("test value fits usize")
}

/// A key whose `Hash` groups several ids under a shared bucket. Most buckets
/// spread ids out normally; one produces a genuine full 64-bit route-hash
/// collision across every id sharing it (exercising `Collision` nodes
/// alongside plain `Inner` ones); the last is poisoned and panics mid-`Hash`,
/// reusing the panic-safety suite's injection style so the transactional
/// rollback guarantee is checked against this same absolute oracle.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct FuzzKey {
    id: u16,
    bucket: u8,
}

/// Number of "normal" route-grouping buckets: ids sharing a bucket share a
/// route prefix (their bucket hashes first) without colliding on the full
/// 64-bit hash.
const NORMAL_BUCKETS: u8 = 6;
const FULL_COLLISION_BUCKET: u8 = 100;
const POISON_BUCKET: u8 = 255;

impl Hash for FuzzKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        match self.bucket {
            POISON_BUCKET => panic!("poisoned FuzzKey hashed"),
            FULL_COLLISION_BUCKET => 0x00C0_FFEE_u32.hash(state),
            normal => {
                normal.hash(state);
                self.id.hash(state);
            }
        }
    }
}

struct Lcg(u64);

impl Lcg {
    fn next_u64(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1);
        self.0 >> 32
    }

    fn below(&mut self, n: u64) -> u64 {
        assert!(n > 0, "below() needs a positive bound");
        self.next_u64() % n
    }
}

fn random_key(rng: &mut Lcg, model: &HashMap<FuzzKey, u64>, existing: bool) -> FuzzKey {
    if existing && !model.is_empty() {
        // `HashMap`'s iteration order is randomized per process (it seeds a
        // fresh `RandomState` at startup), so indexing straight into
        // `model.keys()` would make a seeded `Lcg` trace non-reproducible
        // across runs. Sorting first makes the choice a pure function of
        // `rng` and the model's live key set.
        let mut keys: Vec<&FuzzKey> = model.keys().collect();
        keys.sort_unstable();
        let len = u64::try_from(keys.len()).expect("model length fits u64");
        let index = usize_from_u64(rng.below(len));
        return keys[index].clone();
    }
    let bucket = if rng.below(10) == 0 {
        FULL_COLLISION_BUCKET
    } else {
        u8::try_from(rng.below(u64::from(NORMAL_BUCKETS))).expect("small value fits u8")
    };
    FuzzKey {
        id: u16_from_u64(rng.below(40)),
        bucket,
    }
}

/// Builds `n` random `(key, value)` pairs, applying each to `model` as it is
/// generated (last-key-wins, matching the map's own batch/extend semantics).
fn random_batch(rng: &mut Lcg, model: &mut HashMap<FuzzKey, u64>, n: usize) -> Vec<(FuzzKey, u64)> {
    let mut batch = Vec::with_capacity(n);
    for _ in 0..n {
        let existing = rng.below(2) == 0;
        let key = random_key(rng, model, existing);
        let value = rng.next_u64();
        model.insert(key.clone(), value);
        batch.push((key, value));
    }
    batch
}

fn oracle_adhash(model: &HashMap<FuzzKey, u64>) -> u64 {
    model.iter().fold(0_u64, |acc, (key, value)| {
        acc.wrapping_add(entry_adhash(key_fingerprint(key), value_fingerprint(value)))
    })
}

fn assert_matches_oracle(map: &ChampMap<FuzzKey, u64>, model: &HashMap<FuzzKey, u64>, label: &str) {
    assert_eq!(map.len(), model.len(), "{label}: len");
    assert_eq!(map.adhash(), oracle_adhash(model), "{label}: adhash");
    for (key, value) in model {
        assert_eq!(map.get(key), Some(value), "{label}: get {key:?}");
    }
}

fn fuzz_one(seed: u64, steps: usize) {
    let mut rng = Lcg(seed);
    let mut map: ChampMap<FuzzKey, u64> = ChampMap::new();
    let mut model: HashMap<FuzzKey, u64> = HashMap::new();
    // A stack of (checkpoint, model snapshot): rollback always targets the
    // most recently pushed checkpoint, so the expected post-rollback model
    // is unambiguous regardless of how `ChampMap::rollback` itself decides
    // validity.
    let mut checkpoints: Vec<(crate::ChampCheckpoint<FuzzKey, u64>, HashMap<FuzzKey, u64>)> =
        Vec::new();

    for step in 0..steps {
        let label = format!("seed {seed} step {step}");
        match rng.below(9) {
            0 => {
                let key = random_key(&mut rng, &model, false);
                let value = rng.next_u64();
                let expected = model.insert(key.clone(), value);
                assert_eq!(map.insert(key, value), expected, "{label}: insert");
            }
            1 => {
                let key = random_key(&mut rng, &model, true);
                let expected = model.remove(&key);
                assert_eq!(map.remove(&key), expected, "{label}: remove");
            }
            2 => {
                // One-pass COW batch merge.
                let n = usize_from_u64(rng.below(9));
                let batch = random_batch(&mut rng, &mut model, n);
                map.batch_extend(batch);
            }
            3 => {
                // The public `Extend` boundary (single insert vs. batch merge).
                let n = usize_from_u64(rng.below(4));
                let batch = random_batch(&mut rng, &mut model, n);
                map.extend(batch);
            }
            4 => {
                // Direct bulk construction from the live model, shuffled.
                let mut entries: Vec<(FuzzKey, u64)> = model
                    .iter()
                    .map(|(key, value)| (key.clone(), *value))
                    .collect();
                for i in (1..entries.len()).rev() {
                    let j = usize_from_u64(rng.below(u64::try_from(i).expect("bounded") + 1));
                    entries.swap(i, j);
                }
                map = ChampMap::build_from_iter(entries);
                // A fresh map has a fresh arena identity; every outstanding
                // checkpoint from the replaced map is now foreign.
                checkpoints.clear();
            }
            5 => {
                // Explicit whole-map rebuild; invalidates outstanding checkpoints.
                let extra = usize_from_u64(rng.below(4));
                let batch = random_batch(&mut rng, &mut model, extra);
                map.extend_rebuild_whole_map(batch);
                checkpoints.clear();
            }
            6 => {
                checkpoints.push((map.checkpoint(), model.clone()));
            }
            7 => {
                if let Some((checkpoint, snapshot)) = checkpoints.pop() {
                    map.rollback(checkpoint);
                    model = snapshot;
                }
            }
            _ => {
                // Panic injection: a poisoned key's `Hash` panics mid-operation.
                // Both the single-insert and the batch-merge path must roll
                // back their own allocations and leave the published state —
                // checked against the same absolute oracle — untouched.
                let poison = FuzzKey {
                    id: 0,
                    bucket: POISON_BUCKET,
                };
                let before = (map.len(), map.adhash());
                if rng.below(2) == 0 {
                    let result = catch_unwind(AssertUnwindSafe(|| map.insert(poison.clone(), 0)));
                    assert!(result.is_err(), "{label}: poisoned insert must panic");
                } else {
                    let good_key = random_key(&mut rng, &model, false);
                    let result = catch_unwind(AssertUnwindSafe(|| {
                        map.batch_extend([(good_key.clone(), 0), (poison.clone(), 0)]);
                    }));
                    assert!(result.is_err(), "{label}: poisoned batch must panic");
                }
                assert_eq!(
                    (map.len(), map.adhash()),
                    before,
                    "{label}: a caught panic must not change published state"
                );
            }
        }
        assert_matches_oracle(&map, &model, &label);
    }
}

/// Every mutating path — direct insert/remove, batch merge, bulk build,
/// whole-map rebuild, checkpoint/rollback, and panic injection — keeps the
/// map's `AdHash` and contents equal to an oracle computed from scratch by an
/// independent model after every single operation.
#[test]
fn absolute_adhash_oracle_after_every_operation() {
    for seed in 1_u64..=60 {
        fuzz_one(seed, 200);
    }
}
