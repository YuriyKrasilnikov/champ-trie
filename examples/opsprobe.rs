//! Allocator and wall-clock cost of six write shapes under a counting
//! global allocator.
//!
//! Each profile builds its input, then times exactly one operation:
//! `batch_extend` for a bulk write, `insert` for a single overwrite. One
//! JSON line is printed per profile with these fields:
//!
//! - `ops` — entries touched by the timed operation (a batch length, or 1
//!   for the single insert).
//! - `allocations` — calls the timed operation made to the allocator
//!   (`alloc` and `realloc` each count once; `dealloc` does not).
//! - `allocated_bytes` — bytes requested across those calls (a `realloc`
//!   counts its full new size, not the growth delta).
//! - `allocations_per_op`, `bytes_per_op` — the two counts above divided
//!   by `ops`.
//! - `ns_per_op` — wall-clock time for the timed operation divided by
//!   `ops`. This comes from one untimed `Instant` measurement, not a
//!   Criterion sample: no warm-up, no repeated trials, no statistics. It
//!   is a rough cross-check, not a substitute for `cargo bench`.
//! - `rustc_version`, `host` — what built and ran this probe.
//!
//! ```text
//! cargo run --release --example opsprobe
//! ```

use std::alloc::{GlobalAlloc, Layout, System};
use std::hash::{Hash, Hasher};
use std::hint::black_box;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use champ_trie::ChampMap;

struct Counting;

static ALLOCATIONS: AtomicU64 = AtomicU64::new(0);
static ALLOCATED_BYTES: AtomicU64 = AtomicU64::new(0);

fn bytes(size: usize) -> u64 {
    u64::try_from(size).unwrap_or(u64::MAX)
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

// SAFETY: every method forwards to the system allocator with the caller's
// layout and pointer unchanged; the counters are plain atomics.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: forwarded unchanged.
        let pointer = unsafe { System.alloc(layout) };
        if !pointer.is_null() {
            ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
            ALLOCATED_BYTES.fetch_add(bytes(layout.size()), Ordering::Relaxed);
        }
        pointer
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        // SAFETY: forwarded unchanged.
        unsafe { System.dealloc(pointer, layout) };
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        // SAFETY: forwarded unchanged.
        let replacement = unsafe { System.realloc(pointer, layout, new_size) };
        if !replacement.is_null() {
            ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
            ALLOCATED_BYTES.fetch_add(bytes(new_size), Ordering::Relaxed);
        }
        replacement
    }
}

fn usize_to_u64(value: usize) -> u64 {
    u64::try_from(value).expect("probe size fits u64")
}

const fn mix(mut value: u64) -> u64 {
    value = value.wrapping_add(0x9E37_79B9_7F4A_7C15);
    value = (value ^ (value >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    value = (value ^ (value >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    value ^ (value >> 31)
}

fn unique_entries(len: usize) -> Vec<(u64, u64)> {
    (0..len)
        .map(|index| {
            let key = usize_to_u64(index);
            (key, mix(key))
        })
        .collect()
}

fn disjoint_entries(base_len: usize, len: usize) -> Vec<(u64, u64)> {
    (0..len)
        .map(|offset| {
            let key = usize_to_u64(base_len + offset);
            (key, mix(key))
        })
        .collect()
}

fn overlapping_entries(len: usize) -> Vec<(u64, u64)> {
    (0..len)
        .map(|index| {
            let key = usize_to_u64(index);
            (key, mix(key).wrapping_add(1))
        })
        .collect()
}

/// Key whose hash folds every 8 consecutive ids onto one 64-bit value,
/// forcing a full hash collision across each group of 8.
#[derive(Clone, Eq, PartialEq)]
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

const EMPTY_BUILD_LEN: usize = 100_000;
const FULL_OVERLAP_LEN: usize = 100_000;
const DISJOINT_LEN: usize = 100_000;
const COLLISION_LEN: usize = 20_000;
const HELD_CHECKPOINT_BASE_LEN: usize = 100_000;
const HELD_CHECKPOINT_BATCH_LEN: usize = 50_000;
const WARMED_MAP_LEN: usize = 100_000;
const WARMED_MAP_LARGE_LEN: usize = 1_000_000;

struct Profile {
    name: &'static str,
    ops: u64,
    allocations: u64,
    allocated_bytes: u64,
    ns: u64,
}

/// Runs `op` alone and reports the allocator calls and wall-clock time it
/// caused; setup done before calling this is excluded from both.
fn measure<F: FnOnce()>(op: F) -> (u64, u64) {
    let allocations_before = ALLOCATIONS.load(Ordering::Relaxed);
    let bytes_before = ALLOCATED_BYTES.load(Ordering::Relaxed);
    op();
    (
        ALLOCATIONS.load(Ordering::Relaxed) - allocations_before,
        ALLOCATED_BYTES.load(Ordering::Relaxed) - bytes_before,
    )
}

fn elapsed_ns(start: Instant) -> u64 {
    u64::try_from(start.elapsed().as_nanos()).unwrap_or(u64::MAX)
}

fn empty_build() -> Profile {
    let batch = unique_entries(EMPTY_BUILD_LEN);
    let mut map = ChampMap::new();
    let start = Instant::now();
    let (allocations, allocated_bytes) = measure(|| {
        map.batch_extend(black_box(batch.as_slice()).iter().copied());
    });
    let ns = elapsed_ns(start);
    black_box(&map);
    Profile {
        name: "empty_build",
        ops: usize_to_u64(EMPTY_BUILD_LEN),
        allocations,
        allocated_bytes,
        ns,
    }
}

fn full_overlap() -> Profile {
    let base = unique_entries(FULL_OVERLAP_LEN);
    let batch = overlapping_entries(FULL_OVERLAP_LEN);
    let mut map = ChampMap::build_from_iter(base);
    let start = Instant::now();
    let (allocations, allocated_bytes) = measure(|| {
        map.batch_extend(black_box(batch.as_slice()).iter().copied());
    });
    let ns = elapsed_ns(start);
    black_box(&map);
    Profile {
        name: "full_overlap",
        ops: usize_to_u64(FULL_OVERLAP_LEN),
        allocations,
        allocated_bytes,
        ns,
    }
}

fn disjoint() -> Profile {
    let base = unique_entries(DISJOINT_LEN);
    let batch = disjoint_entries(DISJOINT_LEN, DISJOINT_LEN);
    let mut map = ChampMap::build_from_iter(base);
    let start = Instant::now();
    let (allocations, allocated_bytes) = measure(|| {
        map.batch_extend(black_box(batch.as_slice()).iter().copied());
    });
    let ns = elapsed_ns(start);
    black_box(&map);
    Profile {
        name: "disjoint",
        ops: usize_to_u64(DISJOINT_LEN),
        allocations,
        allocated_bytes,
        ns,
    }
}

fn forced_collisions() -> Profile {
    let base = collision_group_entries(COLLISION_LEN, 0);
    let batch = collision_group_entries(COLLISION_LEN, 1);
    let mut map = ChampMap::build_from_iter(base);
    let start = Instant::now();
    let (allocations, allocated_bytes) = measure(|| {
        map.batch_extend(black_box(batch.as_slice()).iter().cloned());
    });
    let ns = elapsed_ns(start);
    black_box(&map);
    Profile {
        name: "forced_collisions",
        ops: usize_to_u64(COLLISION_LEN),
        allocations,
        allocated_bytes,
        ns,
    }
}

fn held_checkpoint() -> Profile {
    let base = unique_entries(HELD_CHECKPOINT_BASE_LEN);
    let half = HELD_CHECKPOINT_BATCH_LEN / 2;
    let mut batch = overlapping_entries(half);
    batch.extend(disjoint_entries(HELD_CHECKPOINT_BASE_LEN, half));
    let mut map = ChampMap::build_from_iter(base);
    let checkpoint = map.checkpoint();
    let start = Instant::now();
    let (allocations, allocated_bytes) = measure(|| {
        map.batch_extend(black_box(batch.as_slice()).iter().copied());
    });
    let ns = elapsed_ns(start);
    drop(checkpoint);
    black_box(&map);
    Profile {
        name: "held_checkpoint",
        ops: usize_to_u64(HELD_CHECKPOINT_BATCH_LEN),
        allocations,
        allocated_bytes,
        ns,
    }
}

fn warmed_overwrite_at(name: &'static str, len: usize) -> Profile {
    let mut map = ChampMap::build_from_iter(unique_entries(len));
    // Two prior overwrites warm up every reused scratch buffer the insert
    // path touches, so the timed call reflects steady state, not first use.
    map.insert(0_u64, mix(0).wrapping_add(1));
    map.insert(0_u64, mix(0).wrapping_add(2));
    let value = mix(0).wrapping_add(3);
    let start = Instant::now();
    let (allocations, allocated_bytes) = measure(|| {
        black_box(map.insert(black_box(0_u64), black_box(value)));
    });
    let ns = elapsed_ns(start);
    black_box(&map);
    Profile {
        name,
        ops: 1,
        allocations,
        allocated_bytes,
        ns,
    }
}

fn warmed_overwrite() -> Profile {
    warmed_overwrite_at("warmed_overwrite", WARMED_MAP_LEN)
}

/// Same profile at a map size past the crossover where a per-slot
/// distinctness structure sized in bytes rather than bits would push the
/// default memory policy's retained-scratch ceiling over its bound and drop
/// every warm buffer after each call.
fn warmed_overwrite_large() -> Profile {
    warmed_overwrite_at("warmed_overwrite_large", WARMED_MAP_LARGE_LEN)
}

/// `numerator / denominator` as an `f64`, computed without `as`: both
/// operands are widened through `u32`, which every value here fits.
fn ratio(numerator: u64, denominator: u64) -> f64 {
    if denominator == 0 {
        return 0.0;
    }
    let num = f64::from(u32::try_from(numerator).unwrap_or(u32::MAX));
    let den = f64::from(u32::try_from(denominator).unwrap_or(u32::MAX));
    num / den
}

fn rustc_version() -> String {
    std::process::Command::new("rustc")
        .arg("--version")
        .output()
        .ok()
        .and_then(|output| String::from_utf8(output.stdout).ok())
        .map_or_else(|| "unknown".to_string(), |text| text.trim().to_string())
}

fn host() -> String {
    let name = std::fs::read_to_string("/proc/sys/kernel/hostname")
        .ok()
        .map_or_else(|| "unknown".to_string(), |text| text.trim().to_string());
    format!(
        "{name} ({}-{})",
        std::env::consts::OS,
        std::env::consts::ARCH
    )
}

fn print_profile(profile: &Profile, rustc: &str, host: &str) {
    println!(
        "{{\"profile\":\"{}\",\"ops\":{},\"allocations\":{},\
         \"allocated_bytes\":{},\"allocations_per_op\":{:.6},\
         \"bytes_per_op\":{:.6},\"ns_per_op\":{:.3},\
         \"rustc_version\":\"{rustc}\",\"host\":\"{host}\"}}",
        profile.name,
        profile.ops,
        profile.allocations,
        profile.allocated_bytes,
        ratio(profile.allocations, profile.ops),
        ratio(profile.allocated_bytes, profile.ops),
        ratio(profile.ns, profile.ops),
    );
}

fn main() {
    let rustc = rustc_version();
    let host = host();
    for profile in [
        empty_build(),
        full_overlap(),
        disjoint(),
        forced_collisions(),
        held_checkpoint(),
        warmed_overwrite(),
        warmed_overwrite_large(),
    ] {
        print_profile(&profile, &rustc, &host);
    }
}
