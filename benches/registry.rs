//! Checkpoint registry cost against the number of held checkpoints.
//!
//! Every group is measured with R held checkpoints alive, so a cost that
//! grows with R shows as a slope across the parameter values.

mod support;

use std::hint::black_box;

use champ_trie::{ChampCheckpoint, ChampMap};
use criterion::{BatchSize, BenchmarkId, Criterion, criterion_group, criterion_main};

use support::unique_entries;

const HELD: [usize; 3] = [1, 1_000, 10_000];
const HELD_STAGGERED: [usize; 4] = [1, 1_000, 10_000, 100_000];
const BASE_LEN: usize = 1_024;
/// Live key count the `_decoupled` benches hold fixed while H grows.
const DECOUPLED_LIVE_KEYS: usize = 64;
/// A key outside `0..DECOUPLED_LIVE_KEYS` and the late keys `_decoupled`
/// benches insert afterward, inserted, checkpointed and removed once per
/// staggered checkpoint so it never adds to the live map those benches
/// measure over.
const DECOUPLED_THROWAWAY_KEY: u64 = u64::MAX - 1_000;

fn held(map: &ChampMap<u64, u64>, count: usize) -> Vec<ChampCheckpoint<u64, u64>> {
    (0..count).map(|_| map.checkpoint()).collect()
}

/// Builds `count` checkpoints with strictly increasing saved lengths
/// without growing `map`'s live key count: each one follows an insert of
/// [`DECOUPLED_THROWAWAY_KEY`] and precedes that key's own removal, so the
/// checkpoint's saved length reaches the insert and protects the removal's
/// death from reuse — the arena grows every iteration, but the throwaway
/// key is gone again before the next one starts.
fn decoupled_staggered(
    map: &mut ChampMap<u64, u64>,
    count: usize,
) -> Vec<ChampCheckpoint<u64, u64>> {
    let mut staggered = Vec::with_capacity(count);
    for _ in 0..count {
        map.insert(black_box(DECOUPLED_THROWAWAY_KEY), 0);
        staggered.push(map.checkpoint());
        map.remove(&DECOUPLED_THROWAWAY_KEY);
    }
    staggered
}

/// Creating one more checkpoint while R are held.
fn create(c: &mut Criterion) {
    let mut group = c.benchmark_group("registry/create");
    for count in HELD {
        let map = ChampMap::build_from_iter(unique_entries(BASE_LEN));
        let _held = held(&map, count);
        group.bench_with_input(BenchmarkId::from_parameter(count), &count, |b, _| {
            b.iter(|| black_box(map.checkpoint()));
        });
    }
    group.finish();
}

/// Dropping the newest of R held checkpoints: the one that holds the front.
fn drop_newest(c: &mut Criterion) {
    let mut group = c.benchmark_group("registry/drop_newest");
    for count in HELD {
        let map = ChampMap::build_from_iter(unique_entries(BASE_LEN));
        let _held = held(&map, count);
        group.bench_with_input(BenchmarkId::from_parameter(count), &count, |b, _| {
            b.iter_batched(|| map.checkpoint(), drop, BatchSize::SmallInput);
        });
    }
    group.finish();
}

/// Dropping a checkpoint from the middle of R held ones.
fn drop_inner(c: &mut Criterion) {
    let mut group = c.benchmark_group("registry/drop_inner");
    for count in HELD {
        let map = ChampMap::build_from_iter(unique_entries(BASE_LEN));
        let older = held(&map, count / 2);
        let newer = held(&map, count - count / 2);
        group.bench_with_input(BenchmarkId::from_parameter(count), &count, |b, _| {
            b.iter_batched(
                || {
                    let inner = map.checkpoint();
                    let shield = map.checkpoint();
                    (inner, shield)
                },
                |(inner, shield)| {
                    drop(inner);
                    black_box(shield)
                },
                BatchSize::SmallInput,
            );
        });
        drop(older);
        drop(newer);
    }
    group.finish();
}

/// Rolling back one insert while R checkpoints are held: the registry
/// discards nothing, the arenas truncate a handful of slots.
fn rollback_tiny(c: &mut Criterion) {
    let mut group = c.benchmark_group("registry/rollback_tiny");
    for count in HELD {
        let mut map = ChampMap::build_from_iter(unique_entries(BASE_LEN));
        let _held = held(&map, count);
        group.bench_with_input(BenchmarkId::from_parameter(count), &count, |b, _| {
            b.iter(|| {
                let target = map.checkpoint();
                map.insert(black_box(u64::MAX), 1);
                map.rollback(target);
                black_box(map.len())
            });
        });
    }
    group.finish();
}

/// Taking and dropping one checkpoint with none held, and the same after a
/// peak of 10 000 held checkpoints was released.
fn churn_none_held(c: &mut Criterion) {
    let mut group = c.benchmark_group("registry/churn_none_held");
    for (label, peak) in [("fresh", 0), ("after_10k_peak", 10_000)] {
        let map = ChampMap::build_from_iter(unique_entries(BASE_LEN));
        drop(held(&map, peak));
        group.bench_with_input(BenchmarkId::from_parameter(label), &peak, |b, _| {
            b.iter(|| drop(black_box(map.checkpoint())));
        });
    }
    group.finish();
}

/// Checkpoints taken at strictly increasing arena lengths (grow,
/// checkpoint, grow, checkpoint, ...), so a key allocated right before the
/// last one is reached by that checkpoint's saved length alone: every
/// earlier one, taken sooner, falls short. Each iteration protects the
/// key's current node with one fresh checkpoint, overwrites it — the fresh
/// checkpoint is the only held one reaching its position — then releases
/// that checkpoint, so H stays the same for the next iteration; both the
/// checkpoint and its release are timed along with the overwrite itself.
///
/// Building H this way also grows the live map to H keys, so the curve
/// mixes the registry's own cost with the cost of a wider, deeper trie —
/// [`mutation_late_block_decoupled`] holds the live map fixed instead.
fn mutation_late_block(c: &mut Criterion) {
    let mut group = c.benchmark_group("registry/mutation_late_block");
    for count in HELD_STAGGERED {
        let mut map = ChampMap::new();
        let mut staggered = Vec::with_capacity(count);
        for step in 0..count {
            map.insert(black_box(u64::try_from(step).expect("count fits u64")), 0);
            staggered.push(map.checkpoint());
        }
        map.insert(u64::MAX, 0);
        group.bench_with_input(BenchmarkId::from_parameter(count), &count, |b, _| {
            b.iter(|| {
                let protecting = map.checkpoint();
                map.insert(black_box(u64::MAX), black_box(1));
                drop(protecting);
            });
        });
        drop(staggered);
    }
    group.finish();
}

/// The same staggered-checkpoint shape as [`mutation_late_block`], but one
/// batch overwrites 32 late keys at once: the per-commit total of
/// `protection_at`'s walk across every block the batch kills. Grows the
/// live map to H keys for the same reason as [`mutation_late_block`]; see
/// [`mutation_late_block_batch32_decoupled`] for H isolated from map size.
fn mutation_late_block_batch32(c: &mut Criterion) {
    let mut group = c.benchmark_group("registry/mutation_late_block_batch32");
    let late_keys: Vec<u64> = (0..32).map(|offset| u64::MAX - offset).collect();
    for count in HELD_STAGGERED {
        let mut map = ChampMap::new();
        let mut staggered = Vec::with_capacity(count);
        for step in 0..count {
            map.insert(black_box(u64::try_from(step).expect("count fits u64")), 0);
            staggered.push(map.checkpoint());
        }
        map.extend(late_keys.iter().map(|&k| (k, 0)));
        group.bench_with_input(BenchmarkId::from_parameter(count), &count, |b, _| {
            b.iter(|| {
                let protecting = map.checkpoint();
                map.batch_extend(late_keys.iter().map(|&k| (k, black_box(1))));
                drop(protecting);
            });
        });
        drop(staggered);
    }
    group.finish();
}

/// A live map of [`DECOUPLED_LIVE_KEYS`] keys plus one late key, held fixed
/// while H grows: building each of the H checkpoints inserts one throwaway
/// key, takes the checkpoint, then removes that key again, so the death the
/// removal causes is reachable from the checkpoint just taken and stays
/// protected for as long as every staggered checkpoint stays held — the
/// arena keeps growing and every checkpoint's saved length is strictly
/// greater than the last, exactly as in [`mutation_late_block`], but the
/// live map never grows past `DECOUPLED_LIVE_KEYS + 1` keys. Isolates the
/// registry's own H-dependence from route depth and cache effects a wider
/// trie would add.
fn mutation_late_block_decoupled(c: &mut Criterion) {
    let mut group = c.benchmark_group("registry/mutation_late_block_decoupled");
    for count in HELD_STAGGERED {
        let mut map = ChampMap::build_from_iter(unique_entries(DECOUPLED_LIVE_KEYS));
        let staggered = decoupled_staggered(&mut map, count);
        map.insert(u64::MAX, 0);
        group.bench_with_input(BenchmarkId::from_parameter(count), &count, |b, _| {
            b.iter(|| {
                let protecting = map.checkpoint();
                map.insert(black_box(u64::MAX), black_box(1));
                drop(protecting);
            });
        });
        drop(staggered);
    }
    group.finish();
}

/// The same decoupled shape as [`mutation_late_block_decoupled`], but one
/// batch overwrites 32 late keys at once, matching
/// [`mutation_late_block_batch32`] with the live map held fixed instead of
/// growing to H keys.
fn mutation_late_block_batch32_decoupled(c: &mut Criterion) {
    let mut group = c.benchmark_group("registry/mutation_late_block_batch32_decoupled");
    let late_keys: Vec<u64> = (0..32).map(|offset| u64::MAX - offset).collect();
    for count in HELD_STAGGERED {
        let mut map = ChampMap::build_from_iter(unique_entries(DECOUPLED_LIVE_KEYS));
        let staggered = decoupled_staggered(&mut map, count);
        map.extend(late_keys.iter().map(|&k| (k, 0)));
        group.bench_with_input(BenchmarkId::from_parameter(count), &count, |b, _| {
            b.iter(|| {
                let protecting = map.checkpoint();
                map.batch_extend(late_keys.iter().map(|&k| (k, black_box(1))));
                drop(protecting);
            });
        });
        drop(staggered);
    }
    group.finish();
}

criterion_group!(
    benches,
    create,
    drop_newest,
    drop_inner,
    rollback_tiny,
    churn_none_held,
    mutation_late_block,
    mutation_late_block_batch32,
    mutation_late_block_decoupled,
    mutation_late_block_batch32_decoupled
);
criterion_main!(benches);
