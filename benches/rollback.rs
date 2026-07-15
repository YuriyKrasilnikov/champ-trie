mod support;

use std::hint::black_box;

use champ_trie::ChampMap;
use criterion::{BenchmarkId, Criterion, Throughput, criterion_group, criterion_main};

use support::{disjoint_entries, unique_entries, usize_to_u64};

const BASE_LEN: usize = 1_024;

fn checkpoint(c: &mut Criterion) {
    let mut group = c.benchmark_group("rollback/checkpoint");

    for size in [0, 1_024, 65_536] {
        let map = ChampMap::build_from_iter(unique_entries(size));
        group.bench_with_input(BenchmarkId::from_parameter(size), &size, |b, _| {
            b.iter(|| black_box(map.checkpoint()));
        });
    }

    group.finish();
}

fn speculative_extend(c: &mut Criterion) {
    let mut group = c.benchmark_group("rollback/speculative_extend");

    for batch_len in [1, 2, 64, 1_024, 65_536] {
        let mut map = ChampMap::build_from_iter(unique_entries(BASE_LEN));
        let batch = disjoint_entries(BASE_LEN, batch_len);
        let expected_len = map.len();
        let expected_adhash = map.adhash();
        group.throughput(Throughput::Elements(usize_to_u64(batch_len)));

        group.bench_with_input(
            BenchmarkId::from_parameter(batch_len),
            &batch_len,
            |b, _| {
                b.iter(|| {
                    let checkpoint = map.checkpoint();
                    map.extend(black_box(batch.as_slice()).iter().copied());
                    map.rollback(checkpoint);
                    black_box((map.len(), map.adhash()))
                });
            },
        );

        assert_eq!(map.len(), expected_len);
        assert_eq!(map.adhash(), expected_adhash);
    }

    group.finish();
}

fn speculative_remove(c: &mut Criterion) {
    let mut group = c.benchmark_group("rollback/speculative_remove");

    for remove_len in [1, 64, 1_024] {
        let mut map = ChampMap::build_from_iter(unique_entries(BASE_LEN));
        let keys: Vec<_> = (0..remove_len).map(usize_to_u64).collect();
        let expected_len = map.len();
        let expected_adhash = map.adhash();
        group.throughput(Throughput::Elements(usize_to_u64(remove_len)));

        group.bench_with_input(
            BenchmarkId::from_parameter(remove_len),
            &remove_len,
            |b, _| {
                b.iter(|| {
                    let checkpoint = map.checkpoint();
                    for key in black_box(keys.as_slice()) {
                        black_box(map.remove(key));
                    }
                    map.rollback(checkpoint);
                    black_box((map.len(), map.adhash()))
                });
            },
        );

        assert_eq!(map.len(), expected_len);
        assert_eq!(map.adhash(), expected_adhash);
    }

    group.finish();
}

criterion_group!(benches, checkpoint, speculative_extend, speculative_remove);
criterion_main!(benches);
