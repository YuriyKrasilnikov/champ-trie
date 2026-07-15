mod support;

use std::collections::HashMap;
use std::hint::black_box;

use champ_trie::ChampMap;
use criterion::{BenchmarkId, Criterion, Throughput, criterion_group, criterion_main};

use support::{mix, unique_entries, usize_to_u64};

const SIZES: [usize; 3] = [64, 1_024, 65_536];

fn present_queries(size: usize) -> Vec<u64> {
    let modulus = usize_to_u64(size);
    (0..size)
        .map(|index| mix(usize_to_u64(index)) % modulus)
        .collect()
}

fn missing_queries(size: usize) -> Vec<u64> {
    let offset = usize_to_u64(size).wrapping_add(1_000_000);
    (0..size)
        .map(|index| offset.wrapping_add(usize_to_u64(index)))
        .collect()
}

fn lookup_present(c: &mut Criterion) {
    let mut group = c.benchmark_group("lookup/present");

    for size in SIZES {
        let entries = unique_entries(size);
        let champ = ChampMap::build_from_iter(entries.iter().copied());
        let standard: HashMap<_, _> = entries.iter().copied().collect();
        let queries = present_queries(size);
        group.throughput(Throughput::Elements(usize_to_u64(queries.len())));

        group.bench_with_input(BenchmarkId::new("champ", size), &size, |b, _| {
            b.iter(|| {
                let mut checksum = 0_u64;
                for key in black_box(queries.as_slice()) {
                    checksum = checksum.wrapping_add(*champ.get(key).expect("key is present"));
                }
                black_box(checksum)
            });
        });

        group.bench_with_input(BenchmarkId::new("std_hash_map", size), &size, |b, _| {
            b.iter(|| {
                let mut checksum = 0_u64;
                for key in black_box(queries.as_slice()) {
                    checksum = checksum.wrapping_add(*standard.get(key).expect("key is present"));
                }
                black_box(checksum)
            });
        });
    }

    group.finish();
}

fn lookup_missing(c: &mut Criterion) {
    let mut group = c.benchmark_group("lookup/missing");

    for size in SIZES {
        let entries = unique_entries(size);
        let champ = ChampMap::build_from_iter(entries.iter().copied());
        let standard: HashMap<_, _> = entries.iter().copied().collect();
        let queries = missing_queries(size);
        group.throughput(Throughput::Elements(usize_to_u64(queries.len())));

        group.bench_with_input(BenchmarkId::new("champ", size), &size, |b, _| {
            b.iter(|| {
                let misses = black_box(queries.as_slice())
                    .iter()
                    .filter(|key| champ.get(key).is_none())
                    .count();
                black_box(misses)
            });
        });

        group.bench_with_input(BenchmarkId::new("std_hash_map", size), &size, |b, _| {
            b.iter(|| {
                let misses = black_box(queries.as_slice())
                    .iter()
                    .filter(|key| !standard.contains_key(key))
                    .count();
                black_box(misses)
            });
        });
    }

    group.finish();
}

fn iteration(c: &mut Criterion) {
    let mut group = c.benchmark_group("lookup/iteration");

    for size in SIZES {
        let entries = unique_entries(size);
        let champ = ChampMap::build_from_iter(entries.iter().copied());
        let standard: HashMap<_, _> = entries.iter().copied().collect();
        group.throughput(Throughput::Elements(usize_to_u64(size)));

        group.bench_with_input(BenchmarkId::new("champ", size), &size, |b, _| {
            b.iter(|| {
                black_box(champ.iter().fold(0_u64, |checksum, (key, value)| {
                    checksum.wrapping_add(*key ^ *value)
                }))
            });
        });

        group.bench_with_input(BenchmarkId::new("std_hash_map", size), &size, |b, _| {
            b.iter(|| {
                black_box(standard.iter().fold(0_u64, |checksum, (key, value)| {
                    checksum.wrapping_add(*key ^ *value)
                }))
            });
        });
    }

    group.finish();
}

fn constant_time_fingerprint(c: &mut Criterion) {
    let mut group = c.benchmark_group("lookup/adhash");

    for size in SIZES {
        let champ = ChampMap::build_from_iter(unique_entries(size));
        group.bench_with_input(BenchmarkId::from_parameter(size), &size, |b, _| {
            b.iter(|| black_box(champ.adhash()));
        });
    }

    group.finish();
}

criterion_group!(
    benches,
    lookup_present,
    lookup_missing,
    iteration,
    constant_time_fingerprint
);
criterion_main!(benches);
