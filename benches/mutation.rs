mod support;

use std::collections::HashMap;
use std::hint::black_box;

use champ_trie::ChampMap;
use criterion::{BenchmarkId, Criterion, Throughput, criterion_group, criterion_main};

use support::{mix, usize_to_u64};

const TRACE_SIZES: [usize; 4] = [64, 1_024, 16_384, 65_536];

#[derive(Clone, Copy)]
enum Mutation {
    Insert(u64, u64),
    Remove(u64),
}

fn mutation_trace(len: usize) -> Vec<Mutation> {
    (0..len)
        .map(|index| {
            let key = usize_to_u64(index / 4);
            match index % 4 {
                0 => Mutation::Insert(key, mix(key)),
                1 => Mutation::Insert(key, mix(key).wrapping_add(1)),
                2 => Mutation::Remove(key),
                _ => Mutation::Remove(key.wrapping_add(usize_to_u64(len))),
            }
        })
        .collect()
}

fn mixed_trace(c: &mut Criterion) {
    let mut group = c.benchmark_group("mutation/mixed_trace");

    for size in TRACE_SIZES {
        let trace = mutation_trace(size);
        group.throughput(Throughput::Elements(usize_to_u64(trace.len())));

        group.bench_with_input(BenchmarkId::new("champ", size), &size, |b, _| {
            b.iter(|| {
                let mut map = ChampMap::new();
                let mut checksum = 0_u64;
                for operation in black_box(trace.as_slice()) {
                    let previous = match *operation {
                        Mutation::Insert(key, value) => map.insert(key, value),
                        Mutation::Remove(key) => map.remove(&key),
                    };
                    checksum = checksum.wrapping_add(previous.unwrap_or_default());
                }
                black_box((map, checksum))
            });
        });

        group.bench_with_input(BenchmarkId::new("std_hash_map", size), &size, |b, _| {
            b.iter(|| {
                let mut map = HashMap::new();
                let mut checksum = 0_u64;
                for operation in black_box(trace.as_slice()) {
                    let previous = match *operation {
                        Mutation::Insert(key, value) => map.insert(key, value),
                        Mutation::Remove(key) => map.remove(&key),
                    };
                    checksum = checksum.wrapping_add(previous.unwrap_or_default());
                }
                black_box((map, checksum))
            });
        });
    }

    group.finish();
}

criterion_group!(benches, mixed_trace);
criterion_main!(benches);
