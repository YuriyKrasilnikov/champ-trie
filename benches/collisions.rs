mod support;

use std::collections::HashMap;
use std::hint::black_box;

use champ_trie::ChampMap;
use criterion::{BenchmarkId, Criterion, Throughput, criterion_group, criterion_main};

use support::{CollidingKey, colliding_entries, usize_to_u64};

const SIZES: [usize; 4] = [2, 8, 64, 1_024];

fn construction(c: &mut Criterion) {
    let mut group = c.benchmark_group("collisions/construction");

    for size in SIZES {
        let entries = colliding_entries(size);
        group.throughput(Throughput::Elements(usize_to_u64(size)));

        group.bench_with_input(BenchmarkId::new("champ_bulk", size), &size, |b, _| {
            b.iter(|| {
                black_box(ChampMap::build_from_iter(
                    black_box(entries.as_slice()).iter().cloned(),
                ))
            });
        });

        group.bench_with_input(
            BenchmarkId::new("champ_insert_loop", size),
            &size,
            |b, _| {
                b.iter(|| {
                    let mut map = ChampMap::new();
                    for (key, value) in black_box(entries.as_slice()) {
                        black_box(map.insert(key.clone(), *value));
                    }
                    black_box(map)
                });
            },
        );

        group.bench_with_input(BenchmarkId::new("std_hash_map", size), &size, |b, _| {
            b.iter(|| {
                let mut map = HashMap::with_capacity(size);
                map.extend(black_box(entries.as_slice()).iter().cloned());
                black_box(map)
            });
        });
    }

    group.finish();
}

fn lookup_position(c: &mut Criterion, position: &str, select: fn(usize) -> usize) {
    let mut group = c.benchmark_group(format!("collisions/lookup_{position}"));

    for size in SIZES {
        let entries = colliding_entries(size);
        let champ = ChampMap::build_from_iter(entries.iter().cloned());
        let standard: HashMap<_, _> = entries.iter().cloned().collect();
        let key = CollidingKey::new(usize_to_u64(select(size)));

        group.bench_with_input(BenchmarkId::new("champ", size), &size, |b, _| {
            b.iter(|| black_box(champ.get(black_box(&key))));
        });

        group.bench_with_input(BenchmarkId::new("std_hash_map", size), &size, |b, _| {
            b.iter(|| black_box(standard.get(black_box(&key))));
        });
    }

    group.finish();
}

fn lookup_first(c: &mut Criterion) {
    lookup_position(c, "first", |_| 0);
}

fn lookup_last(c: &mut Criterion) {
    lookup_position(c, "last", |size| size - 1);
}

fn lookup_missing(c: &mut Criterion) {
    let mut group = c.benchmark_group("collisions/lookup_missing");

    for size in SIZES {
        let entries = colliding_entries(size);
        let champ = ChampMap::build_from_iter(entries.iter().cloned());
        let standard: HashMap<_, _> = entries.iter().cloned().collect();
        let key = CollidingKey::new(usize_to_u64(size).wrapping_add(1));

        group.bench_with_input(BenchmarkId::new("champ", size), &size, |b, _| {
            b.iter(|| black_box(champ.get(black_box(&key))));
        });

        group.bench_with_input(BenchmarkId::new("std_hash_map", size), &size, |b, _| {
            b.iter(|| black_box(standard.get(black_box(&key))));
        });
    }

    group.finish();
}

criterion_group!(
    benches,
    construction,
    lookup_first,
    lookup_last,
    lookup_missing
);
criterion_main!(benches);
