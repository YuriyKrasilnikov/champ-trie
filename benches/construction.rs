mod support;

use std::collections::HashMap;
use std::hint::black_box;

use champ_trie::ChampMap;
use criterion::{BenchmarkId, Criterion, Throughput, criterion_group, criterion_main};

use support::{duplicate_entries, unique_entries, usize_to_u64};

const UNIQUE_SIZES: [usize; 4] = [1, 64, 1_024, 65_536];
const DUPLICATE_SIZES: [usize; 3] = [64, 1_024, 65_536];

fn unique(c: &mut Criterion) {
    let mut group = c.benchmark_group("construction/unique");

    for size in UNIQUE_SIZES {
        let entries = unique_entries(size);
        group.throughput(Throughput::Elements(usize_to_u64(size)));

        group.bench_with_input(BenchmarkId::new("champ_bulk", size), &size, |b, _| {
            b.iter(|| {
                black_box(ChampMap::build_from_iter(
                    black_box(entries.as_slice()).iter().copied(),
                ))
            });
        });

        group.bench_with_input(
            BenchmarkId::new("champ_insert_loop", size),
            &size,
            |b, _| {
                b.iter(|| {
                    let mut map = ChampMap::new();
                    for &(key, value) in black_box(entries.as_slice()) {
                        black_box(map.insert(key, value));
                    }
                    black_box(map)
                });
            },
        );

        group.bench_with_input(BenchmarkId::new("std_hash_map", size), &size, |b, _| {
            b.iter(|| {
                let mut map = HashMap::with_capacity(size);
                map.extend(black_box(entries.as_slice()).iter().copied());
                black_box(map)
            });
        });
    }

    group.finish();
}

fn duplicate_heavy(c: &mut Criterion) {
    let mut group = c.benchmark_group("construction/duplicate_heavy");

    for size in DUPLICATE_SIZES {
        let entries = duplicate_entries(size);
        group.throughput(Throughput::Elements(usize_to_u64(size)));

        group.bench_with_input(BenchmarkId::new("champ_bulk", size), &size, |b, _| {
            b.iter(|| {
                black_box(ChampMap::build_from_iter(
                    black_box(entries.as_slice()).iter().copied(),
                ))
            });
        });

        group.bench_with_input(
            BenchmarkId::new("champ_insert_loop", size),
            &size,
            |b, _| {
                b.iter(|| {
                    let mut map = ChampMap::new();
                    for &(key, value) in black_box(entries.as_slice()) {
                        black_box(map.insert(key, value));
                    }
                    black_box(map)
                });
            },
        );

        group.bench_with_input(BenchmarkId::new("std_hash_map", size), &size, |b, _| {
            b.iter(|| {
                let mut map = HashMap::with_capacity(size.div_ceil(4));
                map.extend(black_box(entries.as_slice()).iter().copied());
                black_box(map)
            });
        });
    }

    group.finish();
}

criterion_group!(benches, unique, duplicate_heavy);
criterion_main!(benches);
