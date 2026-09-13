#[path = "../../../benches/support/mod.rs"]
mod support;

use std::hint::black_box;

use champ_trie_release_comparison::{
    CandidateMap, CandidateSync, Participant, V2Map, V2Sync, V3Map, V3Sync, parameters,
};
use criterion::measurement::WallTime;
use criterion::{
    BatchSize, BenchmarkGroup, BenchmarkId, Criterion, Throughput, criterion_group, criterion_main,
};

use support::{
    CollidingKey, colliding_entries, disjoint_entries, overlapping_entries, unique_entries,
    usize_to_u64,
};

type V2MapU64 = V2Map<u64, u64>;
type V2SyncU64 = V2Sync<u64, u64>;
type V3MapU64 = V3Map<u64, u64>;
type V3SyncU64 = V3Sync<u64, u64>;
type CandidateMapU64 = CandidateMap<u64, u64>;
type CandidateSyncU64 = CandidateSync<u64, u64>;
type V2Collision = V2Map<CollidingKey, u64>;
type V3Collision = V3Map<CollidingKey, u64>;
type CandidateCollision = CandidateMap<CollidingKey, u64>;

fn bench_construct<P>(group: &mut BenchmarkGroup<'_, WallTime>, size: usize, entries: &[(u64, u64)])
where
    P: Participant<u64, u64>,
{
    group.bench_with_input(BenchmarkId::new(P::VERSION, size), &size, |b, _| {
        b.iter(|| black_box(P::build(black_box(entries).iter().copied())));
    });
}

fn construction(c: &mut Criterion) {
    let mut group = c.benchmark_group("release/construction");

    for size in parameters("release/construction") {
        let entries = unique_entries(size);
        group.throughput(Throughput::Elements(usize_to_u64(size)));

        bench_construct::<V2MapU64>(&mut group, size, &entries);
        bench_construct::<V3MapU64>(&mut group, size, &entries);
        bench_construct::<CandidateMapU64>(&mut group, size, &entries);
    }

    group.finish();
}

fn sync_construction(c: &mut Criterion) {
    let mut group = c.benchmark_group("release/sync_construction");

    for size in parameters("release/sync_construction") {
        let entries = unique_entries(size);
        group.throughput(Throughput::Elements(usize_to_u64(size)));

        bench_construct::<V2SyncU64>(&mut group, size, &entries);
        bench_construct::<V3SyncU64>(&mut group, size, &entries);
        bench_construct::<CandidateSyncU64>(&mut group, size, &entries);
    }

    group.finish();
}

fn bench_lookup<P>(
    group: &mut BenchmarkGroup<'_, WallTime>,
    size: usize,
    entries: &[(u64, u64)],
    queries: &[u64],
) where
    P: Participant<u64, u64>,
{
    let map = P::build(entries.iter().copied());
    group.bench_with_input(BenchmarkId::new(P::VERSION, size), &size, |b, _| {
        b.iter(|| {
            let checksum = black_box(queries)
                .iter()
                .map(|key| *map.get(key).expect("key is present"))
                .fold(0_u64, u64::wrapping_add);
            black_box(checksum)
        });
    });
}

fn lookup(c: &mut Criterion) {
    let mut group = c.benchmark_group("release/lookup_present");

    for size in parameters("release/lookup_present") {
        let entries = unique_entries(size);
        let queries: Vec<_> = (0..size).map(usize_to_u64).collect();
        group.throughput(Throughput::Elements(usize_to_u64(size)));

        bench_lookup::<V2MapU64>(&mut group, size, &entries, &queries);
        bench_lookup::<V3MapU64>(&mut group, size, &entries, &queries);
        bench_lookup::<CandidateMapU64>(&mut group, size, &entries, &queries);
    }

    group.finish();
}

fn bench_build_and_extend(
    group: &mut BenchmarkGroup<'_, WallTime>,
    size: usize,
    base: &[(u64, u64)],
    batch: &[(u64, u64)],
) {
    fn run<P>(
        group: &mut BenchmarkGroup<'_, WallTime>,
        size: usize,
        base: &[(u64, u64)],
        batch: &[(u64, u64)],
    ) where
        P: Participant<u64, u64>,
    {
        group.bench_with_input(BenchmarkId::new(P::VERSION, size), &size, |b, _| {
            b.iter(|| {
                let mut map = P::build(black_box(base).iter().copied());
                map.extend_batch(black_box(batch).iter().copied());
                black_box(map)
            });
        });
    }

    run::<V2MapU64>(group, size, base, batch);
    run::<V3MapU64>(group, size, base, batch);
    run::<CandidateMapU64>(group, size, base, batch);
}

fn build_and_extend(c: &mut Criterion) {
    let mut group = c.benchmark_group("release/build_and_extend_disjoint");

    for size in parameters("release/build_and_extend_disjoint") {
        let base = unique_entries(size);
        let batch = disjoint_entries(size, size);
        group.throughput(Throughput::Elements(usize_to_u64(size)));

        bench_build_and_extend(&mut group, size, &base, &batch);
    }

    group.finish();
}

fn bench_extend_only(
    group: &mut BenchmarkGroup<'_, WallTime>,
    size: usize,
    base: &[(u64, u64)],
    batch: &[(u64, u64)],
) {
    fn run<P>(
        group: &mut BenchmarkGroup<'_, WallTime>,
        size: usize,
        base: &[(u64, u64)],
        batch: &[(u64, u64)],
    ) where
        P: Participant<u64, u64>,
    {
        group.bench_with_input(BenchmarkId::new(P::VERSION, size), &size, |b, _| {
            b.iter_batched(
                || P::build(base.iter().copied()),
                |mut map| {
                    map.extend_batch(black_box(batch).iter().copied());
                    black_box(map)
                },
                BatchSize::LargeInput,
            );
        });
    }

    run::<V2MapU64>(group, size, base, batch);
    run::<V3MapU64>(group, size, base, batch);
    run::<CandidateMapU64>(group, size, base, batch);
}

fn extend_disjoint_update_only(c: &mut Criterion) {
    let mut group = c.benchmark_group("release/extend_disjoint_update_only");

    for size in parameters("release/extend_disjoint_update_only") {
        let base = unique_entries(size);
        let batch = disjoint_entries(size, size);
        group.throughput(Throughput::Elements(usize_to_u64(size)));

        bench_extend_only(&mut group, size, &base, &batch);
    }

    group.finish();
}

fn extend_full_overlap_update_only(c: &mut Criterion) {
    let mut group = c.benchmark_group("release/extend_full_overlap_update_only");

    for size in parameters("release/extend_full_overlap_update_only") {
        let base = unique_entries(size);
        let batch = overlapping_entries(size);
        group.throughput(Throughput::Elements(usize_to_u64(size)));

        bench_extend_only(&mut group, size, &base, &batch);
    }

    group.finish();
}

fn rollback(c: &mut Criterion) {
    let mut group = c.benchmark_group("release/speculative_insert_rollback");

    fn run<P>(
        group: &mut BenchmarkGroup<'_, WallTime>,
        batch_len: usize,
        base: &[(u64, u64)],
        batch: &[(u64, u64)],
    ) where
        P: Participant<u64, u64>,
    {
        let mut map = P::build(base.iter().copied());
        group.bench_with_input(BenchmarkId::new(P::VERSION, batch_len), &batch_len, |b, _| {
            b.iter(|| {
                let checkpoint = map.checkpoint();
                map.extend_batch(black_box(batch).iter().copied());
                map.rollback(checkpoint);
                black_box((map.len(), map.adhash()))
            });
        });
    }

    for batch_len in parameters("release/speculative_insert_rollback") {
        let base = unique_entries(1_024);
        let batch = disjoint_entries(1_024, batch_len);

        run::<V2MapU64>(&mut group, batch_len, &base, &batch);
        run::<V3MapU64>(&mut group, batch_len, &base, &batch);
        run::<CandidateMapU64>(&mut group, batch_len, &base, &batch);
    }

    group.finish();
}

fn collision_lookup(c: &mut Criterion) {
    let mut group = c.benchmark_group("release/full_collision_lookup_last");

    fn run<P>(group: &mut BenchmarkGroup<'_, WallTime>, size: usize, entries: &[(CollidingKey, u64)])
    where
        P: Participant<CollidingKey, u64>,
    {
        let map = P::build(entries.iter().cloned());
        let key = CollidingKey::new(usize_to_u64(size - 1));
        group.bench_with_input(BenchmarkId::new(P::VERSION, size), &size, |b, _| {
            b.iter(|| black_box(map.get(black_box(&key))));
        });
    }

    // v0.2 stores collision length in u8 and panics above 255. Keep the
    // timing comparison inside the shared valid domain; the expanded v0.3
    // and candidate domain has a separate deterministic quality witness.
    for size in parameters("release/full_collision_lookup_last") {
        let entries = colliding_entries(size);

        run::<V2Collision>(&mut group, size, &entries);
        run::<V3Collision>(&mut group, size, &entries);
        run::<CandidateCollision>(&mut group, size, &entries);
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
