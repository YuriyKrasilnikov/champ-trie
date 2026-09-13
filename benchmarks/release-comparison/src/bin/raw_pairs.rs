#[path = "../../../../benches/support/mod.rs"]
mod support;

use std::hint::black_box;
use std::time::Instant;

use champ_trie_release_comparison::{
    CandidateMap, CandidateSync, Participant, V2Map, V2Sync, V3Map, V3Sync, parameters, workloads,
};
use support::{
    CollidingKey, colliding_entries, disjoint_entries, overlapping_entries, unique_entries,
    usize_to_u64,
};

const WARMUPS: usize = 2;
const DEFAULT_REPETITIONS: usize = 15;

/// The two published releases the candidate is measured against, in the
/// fixed order every workload runs them.
const BASELINES: [&str; 2] = ["v0.2.0", "v0.3.0"];

type V2MapU64 = V2Map<u64, u64>;
type V2SyncU64 = V2Sync<u64, u64>;
type V3MapU64 = V3Map<u64, u64>;
type V3SyncU64 = V3Sync<u64, u64>;
type CandidateMapU64 = CandidateMap<u64, u64>;
type CandidateSyncU64 = CandidateSync<u64, u64>;
type V2Collision = V2Map<CollidingKey, u64>;
type V3Collision = V3Map<CollidingKey, u64>;
type CandidateCollision = CandidateMap<CollidingKey, u64>;

#[derive(Clone, Copy)]
struct Observation {
    elapsed_ns: u64,
    witness: u64,
}

/// One baseline-versus-candidate paired series to run: which workload, which
/// published release it measures against the candidate, and for how many
/// repetitions.
struct WorkloadCall<'a> {
    progress: &'a Progress,
    group: &'static str,
    parameter: usize,
    baseline_label: &'static str,
    repetitions: usize,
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

    fn complete_repetition(&self, group: &str, parameter: usize, baseline: &str, repetition: usize) {
        eprintln!(
            "benchmark_progress phase=3/6 workload={}/{} repetition={}/{} name={group}/{parameter} baseline={baseline} status=complete",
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

/// One raw-pair output row, everything but the elapsed/witness measurement.
struct EmitRow<'a> {
    group: &'a str,
    parameter: usize,
    repetition: usize,
    baseline: &'a str,
    order: &'a str,
    position: usize,
    version: &'a str,
}

fn emit(row: EmitRow<'_>, observation: Observation) {
    let EmitRow {
        group,
        parameter,
        repetition,
        baseline,
        order,
        position,
        version,
    } = row;
    println!(
        "{group}:{parameter}:{baseline}:{repetition}\t{group}\t{parameter}\t{repetition}\t{baseline}\t{order}\t{position}\t{version}\t{}\t{:016x}",
        observation.elapsed_ns, observation.witness
    );
}

/// Runs one baseline-versus-candidate paired series across every repetition
/// for one workload, alternating execution order by repetition parity.
fn run_pairs(
    call: &WorkloadCall<'_>,
    mut baseline: impl FnMut() -> Observation,
    mut candidate: impl FnMut() -> Observation,
) {
    for _ in 0..WARMUPS {
        black_box(baseline());
        black_box(candidate());
    }

    let WorkloadCall {
        progress,
        group,
        parameter,
        baseline_label,
        repetitions,
    } = *call;

    for repetition in 0..repetitions {
        let pair_id = format!("{group}:{parameter}:{baseline_label}:{repetition}");
        if repetition % 2 == 0 {
            let before = baseline();
            let after = candidate();
            assert_eq!(
                before.witness, after.witness,
                "content witness mismatch for {pair_id}"
            );
            emit(
                EmitRow {
                    group,
                    parameter,
                    repetition,
                    baseline: baseline_label,
                    order: "baseline-candidate",
                    position: 0,
                    version: baseline_label,
                },
                before,
            );
            emit(
                EmitRow {
                    group,
                    parameter,
                    repetition,
                    baseline: baseline_label,
                    order: "baseline-candidate",
                    position: 1,
                    version: "candidate",
                },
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
                EmitRow {
                    group,
                    parameter,
                    repetition,
                    baseline: baseline_label,
                    order: "candidate-baseline",
                    position: 0,
                    version: "candidate",
                },
                before,
            );
            emit(
                EmitRow {
                    group,
                    parameter,
                    repetition,
                    baseline: baseline_label,
                    order: "candidate-baseline",
                    position: 1,
                    version: baseline_label,
                },
                after,
            );
        }
        progress.complete_repetition(group, parameter, baseline_label, repetition);
    }
}

fn run_pairs_construct<B, C>(call: &WorkloadCall<'_>, entries: &[(u64, u64)], keys: &[u64])
where
    B: Participant<u64, u64>,
    C: Participant<u64, u64>,
{
    run_pairs(
        call,
        || {
            timed(
                || B::build(black_box(entries).iter().copied()),
                |map| content_witness(map.len(), keys, |key| map.get(key).copied()),
            )
        },
        || {
            timed(
                || C::build(black_box(entries).iter().copied()),
                |map| content_witness(map.len(), keys, |key| map.get(key).copied()),
            )
        },
    );
}

fn run_pairs_lookup<B, C>(call: &WorkloadCall<'_>, entries: &[(u64, u64)], queries: &[u64])
where
    B: Participant<u64, u64>,
    C: Participant<u64, u64>,
{
    let baseline = B::build(entries.iter().copied());
    let candidate = C::build(entries.iter().copied());
    let baseline_witness =
        content_witness(baseline.len(), queries, |key| baseline.get(key).copied());
    let candidate_witness =
        content_witness(candidate.len(), queries, |key| candidate.get(key).copied());
    assert_eq!(
        baseline_witness, candidate_witness,
        "lookup fixtures differ across versions"
    );
    let expected_checksum = entries
        .iter()
        .map(|(_, value)| *value)
        .fold(0_u64, u64::wrapping_add);
    run_pairs(
        call,
        || {
            timed(
                || {
                    black_box(queries)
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
                    black_box(queries)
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

struct ExtendFixture<'a> {
    base: &'a [(u64, u64)],
    batch: &'a [(u64, u64)],
    keys: &'a [u64],
}

fn run_pairs_build_and_extend<B, C>(call: &WorkloadCall<'_>, fixture: ExtendFixture<'_>)
where
    B: Participant<u64, u64>,
    C: Participant<u64, u64>,
{
    let ExtendFixture { base, batch, keys } = fixture;
    run_pairs(
        call,
        || {
            timed(
                || {
                    let mut map = B::build(black_box(base).iter().copied());
                    map.extend_batch(black_box(batch).iter().copied());
                    map
                },
                |map| content_witness(map.len(), keys, |key| map.get(key).copied()),
            )
        },
        || {
            timed(
                || {
                    let mut map = C::build(black_box(base).iter().copied());
                    map.extend_batch(black_box(batch).iter().copied());
                    map
                },
                |map| content_witness(map.len(), keys, |key| map.get(key).copied()),
            )
        },
    );
}

fn run_pairs_extend_only<B, C>(call: &WorkloadCall<'_>, fixture: ExtendFixture<'_>)
where
    B: Participant<u64, u64>,
    C: Participant<u64, u64>,
{
    let ExtendFixture { base, batch, keys } = fixture;
    run_pairs(
        call,
        || {
            let mut map = B::build(base.iter().copied());
            let started = Instant::now();
            map.extend_batch(black_box(batch).iter().copied());
            let elapsed_ns = elapsed_ns(started);
            let witness = content_witness(map.len(), keys, |key| map.get(key).copied());
            Observation {
                elapsed_ns,
                witness,
            }
        },
        || {
            let mut map = C::build(base.iter().copied());
            let started = Instant::now();
            map.extend_batch(black_box(batch).iter().copied());
            let elapsed_ns = elapsed_ns(started);
            let witness = content_witness(map.len(), keys, |key| map.get(key).copied());
            Observation {
                elapsed_ns,
                witness,
            }
        },
    );
}

fn run_pairs_rollback<B, C>(call: &WorkloadCall<'_>, fixture: ExtendFixture<'_>)
where
    B: Participant<u64, u64>,
    C: Participant<u64, u64>,
{
    let ExtendFixture { base, batch, keys } = fixture;
    let mut baseline = B::build(base.iter().copied());
    let mut candidate = C::build(base.iter().copied());
    run_pairs(
        call,
        || {
            let started = Instant::now();
            let checkpoint = baseline.checkpoint();
            baseline.extend_batch(black_box(batch).iter().copied());
            baseline.rollback(checkpoint);
            let elapsed_ns = elapsed_ns(started);
            let witness = content_witness(baseline.len(), keys, |key| baseline.get(key).copied());
            Observation {
                elapsed_ns,
                witness,
            }
        },
        || {
            let started = Instant::now();
            let checkpoint = candidate.checkpoint();
            candidate.extend_batch(black_box(batch).iter().copied());
            candidate.rollback(checkpoint);
            let elapsed_ns = elapsed_ns(started);
            let witness =
                content_witness(candidate.len(), keys, |key| candidate.get(key).copied());
            Observation {
                elapsed_ns,
                witness,
            }
        },
    );
}

fn run_pairs_collision_lookup<B, C>(call: &WorkloadCall<'_>, entries: &[(CollidingKey, u64)])
where
    B: Participant<CollidingKey, u64>,
    C: Participant<CollidingKey, u64>,
{
    let baseline = B::build(entries.iter().cloned());
    let candidate = C::build(entries.iter().cloned());
    let key = CollidingKey::new(usize_to_u64(call.parameter - 1));
    run_pairs(
        call,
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

fn construction(progress: &mut Progress, repetitions: usize) {
    let group = "release/construction";
    for size in parameters(group) {
        let entries = unique_entries(size);
        let keys: Vec<_> = entries.iter().map(|(key, _)| *key).collect();
        progress.begin_workload(group, size);
        run_pairs_construct::<V2MapU64, CandidateMapU64>(
            &WorkloadCall {
                progress,
                group,
                parameter: size,
                baseline_label: BASELINES[0],
                repetitions,
            },
            &entries,
            &keys,
        );
        run_pairs_construct::<V3MapU64, CandidateMapU64>(
            &WorkloadCall {
                progress,
                group,
                parameter: size,
                baseline_label: BASELINES[1],
                repetitions,
            },
            &entries,
            &keys,
        );
        progress.complete_workload();
    }
}

fn sync_construction(progress: &mut Progress, repetitions: usize) {
    let group = "release/sync_construction";
    for size in parameters(group) {
        let entries = unique_entries(size);
        let keys: Vec<_> = entries.iter().map(|(key, _)| *key).collect();
        progress.begin_workload(group, size);
        run_pairs_construct::<V2SyncU64, CandidateSyncU64>(
            &WorkloadCall {
                progress,
                group,
                parameter: size,
                baseline_label: BASELINES[0],
                repetitions,
            },
            &entries,
            &keys,
        );
        run_pairs_construct::<V3SyncU64, CandidateSyncU64>(
            &WorkloadCall {
                progress,
                group,
                parameter: size,
                baseline_label: BASELINES[1],
                repetitions,
            },
            &entries,
            &keys,
        );
        progress.complete_workload();
    }
}

fn lookup(progress: &mut Progress, repetitions: usize) {
    let group = "release/lookup_present";
    for size in parameters(group) {
        let entries = unique_entries(size);
        let queries: Vec<_> = entries.iter().map(|(key, _)| *key).collect();
        progress.begin_workload(group, size);
        run_pairs_lookup::<V2MapU64, CandidateMapU64>(
            &WorkloadCall {
                progress,
                group,
                parameter: size,
                baseline_label: BASELINES[0],
                repetitions,
            },
            &entries,
            &queries,
        );
        run_pairs_lookup::<V3MapU64, CandidateMapU64>(
            &WorkloadCall {
                progress,
                group,
                parameter: size,
                baseline_label: BASELINES[1],
                repetitions,
            },
            &entries,
            &queries,
        );
        progress.complete_workload();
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
        progress.begin_workload(group, size);
        run_pairs_build_and_extend::<V2MapU64, CandidateMapU64>(
            &WorkloadCall {
                progress,
                group,
                parameter: size,
                baseline_label: BASELINES[0],
                repetitions,
            },
            ExtendFixture {
                base: &base,
                batch: &batch,
                keys: &keys,
            },
        );
        run_pairs_build_and_extend::<V3MapU64, CandidateMapU64>(
            &WorkloadCall {
                progress,
                group,
                parameter: size,
                baseline_label: BASELINES[1],
                repetitions,
            },
            ExtendFixture {
                base: &base,
                batch: &batch,
                keys: &keys,
            },
        );
        progress.complete_workload();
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
        progress.begin_workload(group, size);
        run_pairs_extend_only::<V2MapU64, CandidateMapU64>(
            &WorkloadCall {
                progress,
                group,
                parameter: size,
                baseline_label: BASELINES[0],
                repetitions,
            },
            ExtendFixture {
                base: &base,
                batch: &batch,
                keys: &keys,
            },
        );
        run_pairs_extend_only::<V3MapU64, CandidateMapU64>(
            &WorkloadCall {
                progress,
                group,
                parameter: size,
                baseline_label: BASELINES[1],
                repetitions,
            },
            ExtendFixture {
                base: &base,
                batch: &batch,
                keys: &keys,
            },
        );
        progress.complete_workload();
    }
}

fn extend_full_overlap_update_only(progress: &mut Progress, repetitions: usize) {
    let group = "release/extend_full_overlap_update_only";
    for size in parameters(group) {
        let base = unique_entries(size);
        let batch = overlapping_entries(size);
        let keys: Vec<_> = base.iter().map(|(key, _)| *key).collect();
        progress.begin_workload(group, size);
        run_pairs_extend_only::<V2MapU64, CandidateMapU64>(
            &WorkloadCall {
                progress,
                group,
                parameter: size,
                baseline_label: BASELINES[0],
                repetitions,
            },
            ExtendFixture {
                base: &base,
                batch: &batch,
                keys: &keys,
            },
        );
        run_pairs_extend_only::<V3MapU64, CandidateMapU64>(
            &WorkloadCall {
                progress,
                group,
                parameter: size,
                baseline_label: BASELINES[1],
                repetitions,
            },
            ExtendFixture {
                base: &base,
                batch: &batch,
                keys: &keys,
            },
        );
        progress.complete_workload();
    }
}

fn rollback(progress: &mut Progress, repetitions: usize) {
    let group = "release/speculative_insert_rollback";
    for batch_len in parameters(group) {
        let base = unique_entries(1_024);
        let batch = disjoint_entries(1_024, batch_len);
        let keys: Vec<_> = base.iter().map(|(key, _)| *key).collect();
        progress.begin_workload(group, batch_len);
        run_pairs_rollback::<V2MapU64, CandidateMapU64>(
            &WorkloadCall {
                progress,
                group,
                parameter: batch_len,
                baseline_label: BASELINES[0],
                repetitions,
            },
            ExtendFixture {
                base: &base,
                batch: &batch,
                keys: &keys,
            },
        );
        run_pairs_rollback::<V3MapU64, CandidateMapU64>(
            &WorkloadCall {
                progress,
                group,
                parameter: batch_len,
                baseline_label: BASELINES[1],
                repetitions,
            },
            ExtendFixture {
                base: &base,
                batch: &batch,
                keys: &keys,
            },
        );
        progress.complete_workload();
    }
}

fn collision_lookup(progress: &mut Progress, repetitions: usize) {
    let group = "release/full_collision_lookup_last";
    for size in parameters(group) {
        let entries = colliding_entries(size);
        progress.begin_workload(group, size);
        run_pairs_collision_lookup::<V2Collision, CandidateCollision>(
            &WorkloadCall {
                progress,
                group,
                parameter: size,
                baseline_label: BASELINES[0],
                repetitions,
            },
            &entries,
        );
        run_pairs_collision_lookup::<V3Collision, CandidateCollision>(
            &WorkloadCall {
                progress,
                group,
                parameter: size,
                baseline_label: BASELINES[1],
                repetitions,
            },
            &entries,
        );
        progress.complete_workload();
    }
}

fn main() {
    let repetitions = repetitions();
    let mut progress = Progress::new(repetitions);
    println!("champ-trie-paired-raw-v3");
    println!(
        "pair_id\tgroup\tparameter\trepetition\tbaseline\torder\tposition\tversion\telapsed_ns\twitness"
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
