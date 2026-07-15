mod support;

use std::hint::black_box;

use champ_trie::ChampMap;
use criterion::{BenchmarkId, Criterion, Throughput, criterion_group, criterion_main};

use support::{disjoint_entries, overlapping_entries, unique_entries, usize_to_u64};

const EMPTY_BATCH_SIZES: [usize; 5] = [1, 2, 64, 1_024, 65_536];
const EXISTING_BATCH_SIZES: [usize; 3] = [2, 1_024, 65_536];

fn extend_empty(c: &mut Criterion) {
    let mut group = c.benchmark_group("batch/empty");

    for size in EMPTY_BATCH_SIZES {
        let batch = unique_entries(size);
        group.throughput(Throughput::Elements(usize_to_u64(size)));

        group.bench_with_input(BenchmarkId::new("public_extend", size), &size, |b, _| {
            b.iter(|| {
                let mut map = ChampMap::new();
                map.extend(black_box(batch.as_slice()).iter().copied());
                black_box(map)
            });
        });

        group.bench_with_input(BenchmarkId::new("explicit_batch", size), &size, |b, _| {
            b.iter(|| {
                let mut map = ChampMap::new();
                map.batch_extend(black_box(batch.as_slice()).iter().copied());
                black_box(map)
            });
        });

        group.bench_with_input(BenchmarkId::new("insert_loop", size), &size, |b, _| {
            b.iter(|| {
                let mut map = ChampMap::new();
                for &(key, value) in black_box(batch.as_slice()) {
                    black_box(map.insert(key, value));
                }
                black_box(map)
            });
        });
    }

    group.finish();
}

fn extend_existing_disjoint(c: &mut Criterion) {
    let mut group = c.benchmark_group("batch/existing_disjoint_end_to_end");

    for size in EXISTING_BATCH_SIZES {
        let base = unique_entries(size);
        let batch = disjoint_entries(size, size);
        group.throughput(Throughput::Elements(usize_to_u64(size)));

        group.bench_with_input(BenchmarkId::new("public_extend", size), &size, |b, _| {
            b.iter(|| {
                let mut map = ChampMap::build_from_iter(black_box(base.as_slice()).iter().copied());
                map.extend(black_box(batch.as_slice()).iter().copied());
                black_box(map)
            });
        });

        group.bench_with_input(BenchmarkId::new("insert_loop", size), &size, |b, _| {
            b.iter(|| {
                let mut map = ChampMap::build_from_iter(black_box(base.as_slice()).iter().copied());
                for &(key, value) in black_box(batch.as_slice()) {
                    black_box(map.insert(key, value));
                }
                black_box(map)
            });
        });

        group.bench_with_input(
            BenchmarkId::new("whole_map_rebuild", size),
            &size,
            |b, _| {
                b.iter(|| {
                    let mut map =
                        ChampMap::build_from_iter(black_box(base.as_slice()).iter().copied());
                    map.extend_rebuild_whole_map(black_box(batch.as_slice()).iter().copied());
                    black_box(map)
                });
            },
        );
    }

    group.finish();
}

fn extend_existing_overlap(c: &mut Criterion) {
    let mut group = c.benchmark_group("batch/existing_full_overlap_end_to_end");

    for size in EXISTING_BATCH_SIZES {
        let base = unique_entries(size);
        let batch = overlapping_entries(size);
        group.throughput(Throughput::Elements(usize_to_u64(size)));

        group.bench_with_input(BenchmarkId::new("public_extend", size), &size, |b, _| {
            b.iter(|| {
                let mut map = ChampMap::build_from_iter(black_box(base.as_slice()).iter().copied());
                map.extend(black_box(batch.as_slice()).iter().copied());
                black_box(map)
            });
        });

        group.bench_with_input(BenchmarkId::new("insert_loop", size), &size, |b, _| {
            b.iter(|| {
                let mut map = ChampMap::build_from_iter(black_box(base.as_slice()).iter().copied());
                for &(key, value) in black_box(batch.as_slice()) {
                    black_box(map.insert(key, value));
                }
                black_box(map)
            });
        });

        group.bench_with_input(
            BenchmarkId::new("whole_map_rebuild", size),
            &size,
            |b, _| {
                b.iter(|| {
                    let mut map =
                        ChampMap::build_from_iter(black_box(base.as_slice()).iter().copied());
                    map.extend_rebuild_whole_map(black_box(batch.as_slice()).iter().copied());
                    black_box(map)
                });
            },
        );
    }

    group.finish();
}

criterion_group!(
    benches,
    extend_empty,
    extend_existing_disjoint,
    extend_existing_overlap
);
criterion_main!(benches);
