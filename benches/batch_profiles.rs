//! Six pre-registered write shapes for batch and single-key mutation costs.
//!
//! Every profile builds its input once per sample and times exactly one
//! operation: `batch_extend` for a bulk write, `insert` for a single
//! overwrite. The shapes are an empty-map build, a batch that fully
//! overlaps an existing map, one that is fully disjoint from it, one whose
//! keys force a full hash collision, one applied while a checkpoint is
//! held, and a single insert into an already-built map.

mod support;

use std::hash::{Hash, Hasher};
use std::hint::black_box;

use champ_trie::ChampMap;
use criterion::{BenchmarkId, Criterion, Throughput, criterion_group, criterion_main};

use support::{disjoint_entries, mix, overlapping_entries, unique_entries, usize_to_u64};

const EMPTY_BUILD_LEN: usize = 100_000;
const FULL_OVERLAP_LEN: usize = 100_000;
const DISJOINT_LEN: usize = 100_000;
const COLLISION_LEN: usize = 20_000;
const HELD_CHECKPOINT_BASE_LEN: usize = 100_000;
const HELD_CHECKPOINT_BATCH_LEN: usize = 50_000;
const WARMED_MAP_LEN: usize = 100_000;

/// Key whose hash folds every 8 consecutive ids onto one 64-bit value,
/// forcing a full hash collision across each group of 8.
#[derive(Clone, Debug, Eq, PartialEq)]
struct CollisionGroupKey(u64);

impl Hash for CollisionGroupKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        (self.0 / 8).hash(state);
    }
}

fn collision_group_entries(len: usize, value_offset: u64) -> Vec<(CollisionGroupKey, u64)> {
    (0..len)
        .map(|index| {
            let id = usize_to_u64(index);
            (CollisionGroupKey(id), mix(id).wrapping_add(value_offset))
        })
        .collect()
}

/// Batch-building 100 000 keys into an empty map.
fn empty_build(c: &mut Criterion) {
    let mut group = c.benchmark_group("batch_profiles/empty_build");
    let batch = unique_entries(EMPTY_BUILD_LEN);
    group.throughput(Throughput::Elements(usize_to_u64(EMPTY_BUILD_LEN)));

    group.bench_with_input(
        BenchmarkId::from_parameter(EMPTY_BUILD_LEN),
        &EMPTY_BUILD_LEN,
        |b, _| {
            b.iter(|| {
                let mut map = ChampMap::new();
                map.batch_extend(black_box(batch.as_slice()).iter().copied());
                black_box(map)
            });
        },
    );

    group.finish();
}

/// A batch that overwrites every key already in a 100 000-key map.
fn full_overlap(c: &mut Criterion) {
    let mut group = c.benchmark_group("batch_profiles/full_overlap");
    let base = unique_entries(FULL_OVERLAP_LEN);
    let batch = overlapping_entries(FULL_OVERLAP_LEN);
    group.throughput(Throughput::Elements(usize_to_u64(FULL_OVERLAP_LEN)));

    group.bench_with_input(
        BenchmarkId::from_parameter(FULL_OVERLAP_LEN),
        &FULL_OVERLAP_LEN,
        |b, _| {
            b.iter(|| {
                let mut map = ChampMap::build_from_iter(black_box(base.as_slice()).iter().copied());
                map.batch_extend(black_box(batch.as_slice()).iter().copied());
                black_box(map)
            });
        },
    );

    group.finish();
}

/// A batch of 100 000 keys disjoint from an existing 100 000-key map.
fn disjoint(c: &mut Criterion) {
    let mut group = c.benchmark_group("batch_profiles/disjoint");
    let base = unique_entries(DISJOINT_LEN);
    let batch = disjoint_entries(DISJOINT_LEN, DISJOINT_LEN);
    group.throughput(Throughput::Elements(usize_to_u64(DISJOINT_LEN)));

    group.bench_with_input(
        BenchmarkId::from_parameter(DISJOINT_LEN),
        &DISJOINT_LEN,
        |b, _| {
            b.iter(|| {
                let mut map = ChampMap::build_from_iter(black_box(base.as_slice()).iter().copied());
                map.batch_extend(black_box(batch.as_slice()).iter().copied());
                black_box(map)
            });
        },
    );

    group.finish();
}

/// A batch overwrite of 20 000 keys whose hashes collide 8-to-1.
fn forced_collisions(c: &mut Criterion) {
    let mut group = c.benchmark_group("batch_profiles/forced_collisions");
    let base = collision_group_entries(COLLISION_LEN, 0);
    let batch = collision_group_entries(COLLISION_LEN, 1);
    group.throughput(Throughput::Elements(usize_to_u64(COLLISION_LEN)));

    group.bench_with_input(
        BenchmarkId::from_parameter(COLLISION_LEN),
        &COLLISION_LEN,
        |b, _| {
            b.iter(|| {
                let mut map = ChampMap::build_from_iter(black_box(base.as_slice()).iter().cloned());
                map.batch_extend(black_box(batch.as_slice()).iter().cloned());
                black_box(map)
            });
        },
    );

    group.finish();
}

/// A half-overlap, half-disjoint batch applied while one checkpoint of a
/// 100 000-key map is held, forcing the touched nodes to copy.
fn held_checkpoint(c: &mut Criterion) {
    let mut group = c.benchmark_group("batch_profiles/held_checkpoint");
    let base = unique_entries(HELD_CHECKPOINT_BASE_LEN);
    let half = HELD_CHECKPOINT_BATCH_LEN / 2;
    let mut batch = overlapping_entries(half);
    batch.extend(disjoint_entries(HELD_CHECKPOINT_BASE_LEN, half));
    group.throughput(Throughput::Elements(usize_to_u64(
        HELD_CHECKPOINT_BATCH_LEN,
    )));

    group.bench_with_input(
        BenchmarkId::from_parameter(HELD_CHECKPOINT_BATCH_LEN),
        &HELD_CHECKPOINT_BATCH_LEN,
        |b, _| {
            b.iter(|| {
                let mut map = ChampMap::build_from_iter(black_box(base.as_slice()).iter().copied());
                let checkpoint = map.checkpoint();
                map.batch_extend(black_box(batch.as_slice()).iter().copied());
                black_box((map, checkpoint))
            });
        },
    );

    group.finish();
}

/// A single `insert` overwriting one key of an already-built 100 000-key
/// map: the steady-state single-key path with no checkpoint held.
fn warmed_overwrite(c: &mut Criterion) {
    let mut group = c.benchmark_group("batch_profiles/warmed_overwrite");
    let mut map = ChampMap::build_from_iter(unique_entries(WARMED_MAP_LEN));
    let mut value = mix(0);
    group.throughput(Throughput::Elements(1));

    group.bench_with_input(
        BenchmarkId::from_parameter(WARMED_MAP_LEN),
        &WARMED_MAP_LEN,
        |b, _| {
            b.iter(|| {
                value = value.wrapping_add(1);
                black_box(map.insert(black_box(0_u64), black_box(value)))
            });
        },
    );

    group.finish();
}

criterion_group!(
    benches,
    empty_build,
    full_overlap,
    disjoint,
    forced_collisions,
    held_checkpoint,
    warmed_overwrite
);
criterion_main!(benches);
