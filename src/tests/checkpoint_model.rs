//! Checkpoint validity against an independent history model.
//!
//! The model keeps every checkpoint's arena lengths and the contents at its
//! creation. A rollback to a checkpoint invalidates every checkpoint whose
//! saved prefix is longer in any arena, and nothing whose prefix is not
//! longer: a later checkpoint taken at the same lengths saw no allocation in
//! between, so it names the same prefix and the same contents. A whole-map
//! rebuild invalidates every checkpoint. The map must agree with the model on
//! every held handle after every step, and a valid handle must restore
//! exactly the recorded contents.

use std::collections::BTreeMap;

use crate::{ChampCheckpoint, ChampMap};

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

fn check_agreement(map: &ChampMap<u64, u64>, model: &BTreeMap<u64, u64>, held: &[Held]) {
    assert_eq!(contents(map), *model, "map contents must match the model");
    assert_eq!(map.len(), model.len());
    for h in held {
        assert_eq!(
            map.validate_checkpoint(&h.handle).is_ok(),
            h.valid,
            "handle created at step {} must be {}",
            h.created,
            if h.valid { "valid" } else { "rejected" }
        );
    }
    let report = map.memory_report();
    assert_eq!(report.live.entries, map.len());
}

fn run(seed: u64, steps: u64) {
    let mut rng = Rng(seed | 1);
    let mut map: ChampMap<u64, u64> = ChampMap::new();
    let mut model: BTreeMap<u64, u64> = BTreeMap::new();
    let mut held: Vec<Held> = Vec::new();
    let mut rollbacks = 0;
    let mut rejected = 0;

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
                    assert_eq!(map.try_rollback(target.handle), Ok(()));
                    model = target.contents.clone();
                    for h in &mut held {
                        if longer_in_some_arena(h.lens, target.lens) {
                            h.valid = false;
                        } else if h.valid && h.lens == target.lens {
                            assert_eq!(
                                h.contents, target.contents,
                                "a checkpoint at the target's exact lengths saw no allocation \
                                 since it and must hold the same contents"
                            );
                        }
                    }
                    // A clone of the applied checkpoint names the current
                    // prefix and stays valid.
                    assert_eq!(map.validate_checkpoint(&clone), Ok(()));
                    held.push(Held {
                        handle: clone,
                        created: target.created,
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
                drop(held.swap_remove(i));
            }
            96 => {
                map.extend_rebuild_whole_map(std::iter::empty());
                for h in &mut held {
                    h.valid = false;
                }
            }
            _ => {}
        }
        check_agreement(&map, &model, &held);
    }
    assert!(
        rollbacks > 0 && rejected > 0,
        "seed {seed}: the run must exercise both accepted and rejected rollbacks \
         ({rollbacks} accepted, {rejected} rejected)"
    );
}

#[test]
fn checkpoint_validity_agrees_with_the_history_model() {
    for seed in 1..=12u64 {
        run(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15), 400);
    }
}
