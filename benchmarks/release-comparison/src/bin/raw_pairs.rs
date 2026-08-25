#[path = "../../../../benches/support/mod.rs"]
mod support;

use std::hint::black_box;
use std::time::Instant;

// Baseline is champ-trie v0.2.0; candidate is the current working version.
use champ_trie_current::{ChampMap as CandidateMap, ChampMapSync as CandidateSync};
use champ_trie_release_comparison::{parameters, workloads};
use champ_trie_v2::{ChampMap as BaselineMap, ChampMapSync as BaselineSync};
use support::{
    CollidingKey, colliding_entries, disjoint_entries, overlapping_entries, unique_entries,
    usize_to_u64,
};

const WARMUPS: usize = 2;
const DEFAULT_REPETITIONS: usize = 15;

#[derive(Clone, Copy)]
struct Observation {
    elapsed_ns: u64,
    witness: u64,
}

struct Progress {
    expected: Vec<(&'static str, usize)>,
    completed_workloads: usize,
    repetitions: usize,
}

impl Progress {
    fn new(repetitions: usize) -> Self {
        Self {
            expected: workloads(),
            completed_workloads: 0,
            repetitions,
        }
    }

    fn begin_workload(&self, group: &str, parameter: usize) {
        let expected = self
            .expected
            .get(self.completed_workloads)
            .copied()
            .unwrap_or_else(|| panic!("unexpected raw workload: {group}/{parameter}"));
        assert_eq!(
            expected,
            (group, parameter),
            "raw workload order differs from the closed manifest"
        );
        eprintln!(
            "benchmark_progress phase=3/6 workload={}/{} repetition=0/{} name={group}/{parameter} status=warmup",
            self.completed_workloads + 1,
            self.expected.len(),
            self.repetitions,
        );
    }

    fn complete_repetition(&self, group: &str, parameter: usize, repetition: usize) {
        eprintln!(
            "benchmark_progress phase=3/6 workload={}/{} repetition={}/{} name={group}/{parameter} status=complete",
            self.completed_workloads + 1,
            self.expected.len(),
            repetition + 1,
            self.repetitions,
        );
    }

    fn complete_workload(&mut self) {
        self.completed_workloads += 1;
    }

    fn finish(self) {
        assert_eq!(
            self.completed_workloads,
            self.expected.len(),
            "raw workload matrix is incomplete"
        );
    }
}

fn elapsed_ns(started: Instant) -> u64 {
    let elapsed = u64::try_from(started.elapsed().as_nanos())
        .expect("benchmark interval fits u64 nanoseconds");
    assert!(
        elapsed > 0,
        "zero-length benchmark interval: the clock cannot resolve this observation"
    );
    elapsed
}

fn repetitions() -> usize {
    let arguments: Vec<_> = std::env::args().collect();
    match arguments.as_slice() {
        [_] => DEFAULT_REPETITIONS,
        [_, flag, value] if flag == "--repetitions" => value
            .parse::<usize>()
            .ok()
            .filter(|value| *value > 0)
            .unwrap_or_else(|| panic!("repetitions must be a positive integer")),
        _ => panic!("usage: raw_pairs [--repetitions N]"),
    }
}

fn mix_witness(state: u64, value: u64) -> u64 {
    state
        .rotate_left(11)
        .wrapping_mul(0x9E37_79B9_7F4A_7C15)
        .wrapping_add(value ^ 0xD6E8_FEB8_6659_FD93)
}

fn content_witness<K>(len: usize, keys: &[K], mut lookup: impl FnMut(&K) -> Option<u64>) -> u64 {
    let mut state = usize_to_u64(len);
    for (ordinal, key) in keys.iter().enumerate() {
        let value = lookup(key).unwrap_or(u64::MAX);
        state = mix_witness(state, usize_to_u64(ordinal));
        state = mix_witness(state, value);
    }
    state
}

fn timed<T>(operation: impl FnOnce() -> T, witness: impl FnOnce(&T) -> u64) -> Observation {
    let started = Instant::now();
    let value = black_box(operation());
    let elapsed_ns = elapsed_ns(started);
    Observation {
        elapsed_ns,
        witness: witness(&value),
    }
}

fn emit(
    group: &str,
    parameter: usize,
    repetition: usize,
    order: &str,
    position: usize,
    version: &str,
    observation: Observation,
) {
    println!(
        "{group}:{parameter}:{repetition}\t{group}\t{parameter}\t{repetition}\t{order}\t{position}\t{version}\t{}\t{:016x}",
        observation.elapsed_ns, observation.witness
    );
}

fn run_pairs(
    progress: &mut Progress,
    group: &str,
    parameter: usize,
    repetitions: usize,
    mut baseline: impl FnMut() -> Observation,
    mut candidate: impl FnMut() -> Observation,
) {
    progress.begin_workload(group, parameter);
    for _ in 0..WARMUPS {
        black_box(baseline());
        black_box(candidate());
    }

    for repetition in 0..repetitions {
        let pair_id = format!("{group}:{parameter}:{repetition}");
        if repetition % 2 == 0 {
            let before = baseline();
            let after = candidate();
            assert_eq!(
                before.witness, after.witness,
                "content witness mismatch for {pair_id}"
            );
            emit(
                group,
                parameter,
                repetition,
                "baseline-candidate",
                0,
                "v0.2.0",
                before,
            );
            emit(
                group,
                parameter,
                repetition,
                "baseline-candidate",
                1,
                "v0.3.0",
                after,
            );
        } else {
            let before = candidate();
            let after = baseline();
            assert_eq!(
                before.witness, after.witness,
                "content witness mismatch for {pair_id}"
            );
            emit(
                group,
                parameter,
                repetition,
                "candidate-baseline",
                0,
                "v0.3.0",
                before,
            );
            emit(
                group,
                parameter,
                repetition,
                "candidate-baseline",
                1,
                "v0.2.0",
                after,
            );
        }
        progress.complete_repetition(group, parameter, repetition);
    }
    progress.complete_workload();
}

fn construction(progress: &mut Progress, repetitions: usize) {
    let group = "release/construction";
    for size in parameters(group) {
        let entries = unique_entries(size);
        let keys: Vec<_> = entries.iter().map(|(key, _)| *key).collect();
        run_pairs(
            progress,
            group,
            size,
            repetitions,
            || {
                timed(
                    || BaselineMap::from_iter(black_box(entries.as_slice()).iter().copied()),
                    |map| content_witness(map.len(), &keys, |key| map.get(key).copied()),
                )
            },
            || {
                timed(
                    || CandidateMap::from_iter(black_box(entries.as_slice()).iter().copied()),
                    |map| content_witness(map.len(), &keys, |key| map.get(key).copied()),
                )
            },
        );
    }
}

fn sync_construction(progress: &mut Progress, repetitions: usize) {
    let group = "release/sync_construction";
    for size in parameters(group) {
        let entries = unique_entries(size);
        let keys: Vec<_> = entries.iter().map(|(key, _)| *key).collect();
        run_pairs(
            progress,
            group,
            size,
            repetitions,
            || {
                timed(
                    || BaselineSync::from_iter(black_box(entries.as_slice()).iter().copied()),
                    |map| content_witness(map.len(), &keys, |key| map.get(key).copied()),
                )
            },
            || {
                timed(
                    || CandidateSync::from_iter(black_box(entries.as_slice()).iter().copied()),
                    |map| content_witness(map.len(), &keys, |key| map.get(key).copied()),
                )
            },
        );
    }
}

fn lookup(progress: &mut Progress, repetitions: usize) {
    let group = "release/lookup_present";
    for size in parameters(group) {
        let entries = unique_entries(size);
        let queries: Vec<_> = entries.iter().map(|(key, _)| *key).collect();
        let baseline = BaselineMap::from_iter(entries.iter().copied());
        let candidate = CandidateMap::from_iter(entries.iter().copied());
        let baseline_witness =
            content_witness(baseline.len(), &queries, |key| baseline.get(key).copied());
        let candidate_witness =
            content_witness(candidate.len(), &queries, |key| candidate.get(key).copied());
        assert_eq!(
            baseline_witness, candidate_witness,
            "lookup fixtures differ across versions"
        );
        let expected_checksum = entries
            .iter()
            .map(|(_, value)| *value)
            .fold(0_u64, u64::wrapping_add);
        run_pairs(
            progress,
            group,
            size,
            repetitions,
            || {
                timed(
                    || {
                        black_box(queries.as_slice())
                            .iter()
                            .map(|key| *baseline.get(key).expect("key is present"))
                            .fold(0_u64, u64::wrapping_add)
                    },
                    |checksum| {
                        assert_eq!(*checksum, expected_checksum);
                        baseline_witness
                    },
                )
            },
            || {
                timed(
                    || {
                        black_box(queries.as_slice())
                            .iter()
                            .map(|key| *candidate.get(key).expect("key is present"))
                            .fold(0_u64, u64::wrapping_add)
                    },
                    |checksum| {
                        assert_eq!(*checksum, expected_checksum);
                        candidate_witness
                    },
                )
            },
        );
    }
}

fn build_and_extend(progress: &mut Progress, repetitions: usize) {
    let group = "release/build_and_extend_disjoint";
    for size in parameters(group) {
        let base = unique_entries(size);
        let batch = disjoint_entries(size, size);
        let keys: Vec<_> = base
            .iter()
            .chain(batch.iter())
            .map(|(key, _)| *key)
            .collect();
        run_pairs(
            progress,
            group,
            size,
            repetitions,
            || {
                timed(
                    || {
                        let mut map =
                            BaselineMap::from_iter(black_box(base.as_slice()).iter().copied());
                        map.extend(black_box(batch.as_slice()).iter().copied());
                        map
                    },
                    |map| content_witness(map.len(), &keys, |key| map.get(key).copied()),
                )
            },
            || {
                timed(
                    || {
                        let mut map =
                            CandidateMap::from_iter(black_box(base.as_slice()).iter().copied());
                        map.extend(black_box(batch.as_slice()).iter().copied());
                        map
                    },
                    |map| content_witness(map.len(), &keys, |key| map.get(key).copied()),
                )
            },
        );
    }
}

fn extend_disjoint_update_only(progress: &mut Progress, repetitions: usize) {
    let group = "release/extend_disjoint_update_only";
    for size in parameters(group) {
        let base = unique_entries(size);
        let batch = disjoint_entries(size, size);
        let keys: Vec<_> = base
            .iter()
            .chain(batch.iter())
            .map(|(key, _)| *key)
            .collect();
        run_pairs(
            progress,
            group,
            size,
            repetitions,
            || {
                let mut map = BaselineMap::from_iter(base.iter().copied());
                let started = Instant::now();
                map.extend(black_box(batch.as_slice()).iter().copied());
                let elapsed_ns = elapsed_ns(started);
                let witness = content_witness(map.len(), &keys, |key| map.get(key).copied());
                Observation {
                    elapsed_ns,
                    witness,
                }
            },
            || {
                let mut map = CandidateMap::from_iter(base.iter().copied());
                let started = Instant::now();
                map.extend(black_box(batch.as_slice()).iter().copied());
                let elapsed_ns = elapsed_ns(started);
                let witness = content_witness(map.len(), &keys, |key| map.get(key).copied());
                Observation {
                    elapsed_ns,
                    witness,
                }
            },
        );
    }
}

fn extend_full_overlap_update_only(progress: &mut Progress, repetitions: usize) {
    let group = "release/extend_full_overlap_update_only";
    for size in parameters(group) {
        let base = unique_entries(size);
        let batch = overlapping_entries(size);
        let keys: Vec<_> = base.iter().map(|(key, _)| *key).collect();
        run_pairs(
            progress,
            group,
            size,
            repetitions,
            || {
                let mut map = BaselineMap::from_iter(base.iter().copied());
                let started = Instant::now();
                map.extend(black_box(batch.as_slice()).iter().copied());
                let elapsed_ns = elapsed_ns(started);
                let witness = content_witness(map.len(), &keys, |key| map.get(key).copied());
                Observation {
                    elapsed_ns,
                    witness,
                }
            },
            || {
                let mut map = CandidateMap::from_iter(base.iter().copied());
                let started = Instant::now();
                map.extend(black_box(batch.as_slice()).iter().copied());
                let elapsed_ns = elapsed_ns(started);
                let witness = content_witness(map.len(), &keys, |key| map.get(key).copied());
                Observation {
                    elapsed_ns,
                    witness,
                }
            },
        );
    }
}

fn rollback(progress: &mut Progress, repetitions: usize) {
    let group = "release/speculative_insert_rollback";
    for batch_len in parameters(group) {
        let base = unique_entries(1_024);
        let batch = disjoint_entries(1_024, batch_len);
        let keys: Vec<_> = base.iter().map(|(key, _)| *key).collect();
        let mut baseline = BaselineMap::from_iter(base.iter().copied());
        let mut candidate = CandidateMap::from_iter(base.iter().copied());
        run_pairs(
            progress,
            group,
            batch_len,
            repetitions,
            || {
                let started = Instant::now();
                let checkpoint = baseline.checkpoint();
                baseline.extend(black_box(batch.as_slice()).iter().copied());
                baseline.rollback(checkpoint);
                let elapsed_ns = elapsed_ns(started);
                let witness =
                    content_witness(baseline.len(), &keys, |key| baseline.get(key).copied());
                Observation {
                    elapsed_ns,
                    witness,
                }
            },
            || {
                let started = Instant::now();
                let checkpoint = candidate.checkpoint();
                candidate.extend(black_box(batch.as_slice()).iter().copied());
                candidate.rollback(checkpoint);
                let elapsed_ns = elapsed_ns(started);
                let witness =
                    content_witness(candidate.len(), &keys, |key| candidate.get(key).copied());
                Observation {
                    elapsed_ns,
                    witness,
                }
            },
        );
    }
}

fn collision_lookup(progress: &mut Progress, repetitions: usize) {
    let group = "release/full_collision_lookup_last";
    for size in parameters(group) {
        let entries = colliding_entries(size);
        let baseline = BaselineMap::from_iter(entries.iter().cloned());
        let candidate = CandidateMap::from_iter(entries.iter().cloned());
        let key = CollidingKey::new(usize_to_u64(size - 1));
        run_pairs(
            progress,
            group,
            size,
            repetitions,
            || {
                timed(
                    || baseline.get(black_box(&key)).copied(),
                    |value| value.unwrap_or(u64::MAX),
                )
            },
            || {
                timed(
                    || candidate.get(black_box(&key)).copied(),
                    |value| value.unwrap_or(u64::MAX),
                )
            },
        );
    }
}

fn main() {
    let repetitions = repetitions();
    let mut progress = Progress::new(repetitions);
    println!("champ-trie-paired-raw-v2");
    println!(
        "pair_id\tgroup\tparameter\trepetition\torder\tposition\tversion\telapsed_ns\twitness"
    );
    construction(&mut progress, repetitions);
    sync_construction(&mut progress, repetitions);
    lookup(&mut progress, repetitions);
    build_and_extend(&mut progress, repetitions);
    extend_disjoint_update_only(&mut progress, repetitions);
    extend_full_overlap_update_only(&mut progress, repetitions);
    rollback(&mut progress, repetitions);
    collision_lookup(&mut progress, repetitions);
    progress.finish();
}
