#[path = "../../../benches/support/mod.rs"]
mod support;

use std::hint::black_box;

use champ_trie_current::{ChampMap as CurrentMap, ChampMapSync as CurrentSync};
use champ_trie_release_comparison::parameters;
use champ_trie_v2::{ChampMap as PreviousMap, ChampMapSync as PreviousSync};
use criterion::{BatchSize, BenchmarkId, Criterion, Throughput, criterion_group, criterion_main};

use support::{
    CollidingKey, colliding_entries, disjoint_entries, overlapping_entries, unique_entries,
    usize_to_u64,
};

fn construction(c: &mut Criterion) {
    let mut group = c.benchmark_group("release/construction");

    for size in parameters("release/construction") {
        let entries = unique_entries(size);
        group.throughput(Throughput::Elements(usize_to_u64(size)));

        group.bench_with_input(BenchmarkId::new("v0.2.0", size), &size, |b, _| {
            b.iter(|| {
                black_box(PreviousMap::from_iter(
                    black_box(entries.as_slice()).iter().copied(),
                ))
            });
        });

        group.bench_with_input(BenchmarkId::new("v0.3.0", size), &size, |b, _| {
            b.iter(|| {
                black_box(CurrentMap::from_iter(
                    black_box(entries.as_slice()).iter().copied(),
                ))
            });
        });
    }

    group.finish();
}

fn sync_construction(c: &mut Criterion) {
    let mut group = c.benchmark_group("release/sync_construction");

    for size in parameters("release/sync_construction") {
        let entries = unique_entries(size);
        group.throughput(Throughput::Elements(usize_to_u64(size)));

        group.bench_with_input(BenchmarkId::new("v0.2.0", size), &size, |b, _| {
            b.iter(|| {
                black_box(PreviousSync::from_iter(
                    black_box(entries.as_slice()).iter().copied(),
                ))
            });
        });

        group.bench_with_input(BenchmarkId::new("v0.3.0", size), &size, |b, _| {
            b.iter(|| {
                black_box(CurrentSync::from_iter(
                    black_box(entries.as_slice()).iter().copied(),
                ))
            });
        });
    }

    group.finish();
}

fn lookup(c: &mut Criterion) {
    let mut group = c.benchmark_group("release/lookup_present");

    for size in parameters("release/lookup_present") {
        let entries = unique_entries(size);
        let previous = PreviousMap::from_iter(entries.iter().copied());
        let current = CurrentMap::from_iter(entries.iter().copied());
        let queries: Vec<_> = (0..size).map(usize_to_u64).collect();
        group.throughput(Throughput::Elements(usize_to_u64(size)));

        group.bench_with_input(BenchmarkId::new("v0.2.0", size), &size, |b, _| {
            b.iter(|| {
                let checksum = black_box(queries.as_slice())
                    .iter()
                    .map(|key| *previous.get(key).expect("key is present"))
                    .fold(0_u64, u64::wrapping_add);
                black_box(checksum)
            });
        });

        group.bench_with_input(BenchmarkId::new("v0.3.0", size), &size, |b, _| {
            b.iter(|| {
                let checksum = black_box(queries.as_slice())
                    .iter()
                    .map(|key| *current.get(key).expect("key is present"))
                    .fold(0_u64, u64::wrapping_add);
                black_box(checksum)
            });
        });
    }

    group.finish();
}

fn build_and_extend(c: &mut Criterion) {
    let mut group = c.benchmark_group("release/build_and_extend_disjoint");

    for size in parameters("release/build_and_extend_disjoint") {
        let base = unique_entries(size);
        let batch = disjoint_entries(size, size);
        group.throughput(Throughput::Elements(usize_to_u64(size)));

        group.bench_with_input(BenchmarkId::new("v0.2.0", size), &size, |b, _| {
            b.iter(|| {
                let mut map = PreviousMap::from_iter(black_box(base.as_slice()).iter().copied());
                map.extend(black_box(batch.as_slice()).iter().copied());
                black_box(map)
            });
        });

        group.bench_with_input(BenchmarkId::new("v0.3.0", size), &size, |b, _| {
            b.iter(|| {
                let mut map = CurrentMap::from_iter(black_box(base.as_slice()).iter().copied());
                map.extend(black_box(batch.as_slice()).iter().copied());
                black_box(map)
            });
        });
    }

    group.finish();
}

fn extend_disjoint_update_only(c: &mut Criterion) {
    let mut group = c.benchmark_group("release/extend_disjoint_update_only");

    for size in parameters("release/extend_disjoint_update_only") {
        let base = unique_entries(size);
        let batch = disjoint_entries(size, size);
        group.throughput(Throughput::Elements(usize_to_u64(size)));

        group.bench_with_input(BenchmarkId::new("v0.2.0", size), &size, |b, _| {
            b.iter_batched(
                || PreviousMap::from_iter(black_box(base.as_slice()).iter().copied()),
                |mut map| {
                    map.extend(black_box(batch.as_slice()).iter().copied());
                    black_box(map)
                },
                BatchSize::LargeInput,
            );
        });

        group.bench_with_input(BenchmarkId::new("v0.3.0", size), &size, |b, _| {
            b.iter_batched(
                || CurrentMap::from_iter(black_box(base.as_slice()).iter().copied()),
                |mut map| {
                    map.extend(black_box(batch.as_slice()).iter().copied());
                    black_box(map)
                },
                BatchSize::LargeInput,
            );
        });
    }

    group.finish();
}

fn extend_full_overlap_update_only(c: &mut Criterion) {
    let mut group = c.benchmark_group("release/extend_full_overlap_update_only");

    for size in parameters("release/extend_full_overlap_update_only") {
        let base = unique_entries(size);
        let batch = overlapping_entries(size);
        group.throughput(Throughput::Elements(usize_to_u64(size)));

        group.bench_with_input(BenchmarkId::new("v0.2.0", size), &size, |b, _| {
            b.iter_batched(
                || PreviousMap::from_iter(black_box(base.as_slice()).iter().copied()),
                |mut map| {
                    map.extend(black_box(batch.as_slice()).iter().copied());
                    black_box(map)
                },
                BatchSize::LargeInput,
            );
        });

        group.bench_with_input(BenchmarkId::new("v0.3.0", size), &size, |b, _| {
            b.iter_batched(
                || CurrentMap::from_iter(black_box(base.as_slice()).iter().copied()),
                |mut map| {
                    map.extend(black_box(batch.as_slice()).iter().copied());
                    black_box(map)
                },
                BatchSize::LargeInput,
            );
        });
    }

    group.finish();
}

fn rollback(c: &mut Criterion) {
    let mut group = c.benchmark_group("release/speculative_insert_rollback");

    for batch_len in parameters("release/speculative_insert_rollback") {
        let base = unique_entries(1_024);
        let batch = disjoint_entries(1_024, batch_len);
        let mut previous = PreviousMap::from_iter(base.iter().copied());
        let mut current = CurrentMap::from_iter(base.iter().copied());
        group.throughput(Throughput::Elements(usize_to_u64(batch_len)));

        group.bench_with_input(BenchmarkId::new("v0.2.0", batch_len), &batch_len, |b, _| {
            b.iter(|| {
                let checkpoint = previous.checkpoint();
                previous.extend(black_box(batch.as_slice()).iter().copied());
                previous.rollback(checkpoint);
                black_box((previous.len(), previous.adhash()))
            });
        });

        group.bench_with_input(BenchmarkId::new("v0.3.0", batch_len), &batch_len, |b, _| {
            b.iter(|| {
                let checkpoint = current.checkpoint();
                current.extend(black_box(batch.as_slice()).iter().copied());
                current.rollback(checkpoint);
                black_box((current.len(), current.adhash()))
            });
        });
    }

    group.finish();
}

fn collision_lookup(c: &mut Criterion) {
    let mut group = c.benchmark_group("release/full_collision_lookup_last");

    // v0.2 stores collision length in u8 and panics above 255. Keep the
    // timing comparison inside the shared valid domain; the expanded v0.3
    // domain has a separate deterministic quality witness.
    for size in parameters("release/full_collision_lookup_last") {
        let entries = colliding_entries(size);
        let previous = PreviousMap::from_iter(entries.iter().cloned());
        let current = CurrentMap::from_iter(entries.iter().cloned());
        let key = CollidingKey::new(usize_to_u64(size - 1));

        group.bench_with_input(BenchmarkId::new("v0.2.0", size), &size, |b, _| {
            b.iter(|| black_box(previous.get(black_box(&key))));
        });

        group.bench_with_input(BenchmarkId::new("v0.3.0", size), &size, |b, _| {
            b.iter(|| black_box(current.get(black_box(&key))));
        });
    }

    group.finish();
}

criterion_group!(
    benches,
    construction,
    sync_construction,
    lookup,
    build_and_extend,
    extend_disjoint_update_only,
    extend_full_overlap_update_only,
    rollback,
    collision_lookup
);
criterion_main!(benches);
