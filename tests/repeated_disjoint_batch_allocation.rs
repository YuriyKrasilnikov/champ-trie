//! A map extended by many separate batches of disjoint, never-before-seen
//! keys keeps the entry and child block width buckets its growing nodes
//! recycle warm across those calls: an inner node's data or children count
//! only ever falls in `1..=32`, so the working set of widths those batches
//! touch stays small and should cost close to no allocation once warmed,
//! regardless of how many separate calls exercise it.
//!
//! The model behind the two bounds below is two-part: the first
//! [`WARMUP_BATCHES`] calls pay a one-time cost — the plan buffers, the
//! merge and build scratch pools, and the initial width buckets — bounded on
//! its own total rather than per key, since it does not scale with how many
//! more batches follow; every batch after that is steady state, where the
//! per-key cost is the number that matters.
//!
//! This lives outside `src/` for the same reason as
//! `batch_reserve_allocation.rs`: counting allocations needs a
//! `#[global_allocator]`, which needs `unsafe impl GlobalAlloc`, forbidden
//! under `src/`.
//!
//! Runs with `harness = false`: libtest schedules each test on its own
//! spawned thread, and any allocation that thread performs while alive
//! would count against the process-wide allocator installed below.

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering};

use champ_trie::{ChampMap, MemoryPolicy};

struct CountingAllocator;

static ALLOC_EVENTS: AtomicUsize = AtomicUsize::new(0);

// SAFETY: every method forwards to the system allocator with the caller's
// layout and pointer unchanged; the counter is a plain atomic.
unsafe impl GlobalAlloc for CountingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOC_EVENTS.fetch_add(1, Ordering::Relaxed);
        // SAFETY: forwarded unchanged.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        // SAFETY: forwarded unchanged.
        unsafe { System.dealloc(pointer, layout) };
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        ALLOC_EVENTS.fetch_add(1, Ordering::Relaxed);
        // SAFETY: forwarded unchanged.
        unsafe { System.realloc(pointer, layout, new_size) }
    }
}

#[global_allocator]
static ALLOCATOR: CountingAllocator = CountingAllocator;

const BASE_LEN: u64 = 100_000;
const BATCH_LEN: u64 = 1_000;
const BATCH_COUNT: u64 = 100;
/// Batches whose allocations count toward the one-time warm-up bound
/// instead of the per-key steady-state bound.
const WARMUP_BATCHES: usize = 20;
/// Total allocation events the warm-up batches together may cost: a
/// one-time price, not one that scales with `BATCH_COUNT`. It also does not
/// scale with `BATCH_LEN`: doubling `BATCH_LEN` from 1 000 to 2 000 keys
/// moves the measured count from 392 to 417, a change far smaller than the
/// per-key steady-state rate would predict (0.01 per key over the extra
/// 20 000 warm-up keys is 200 events on its own). The bound carries a
/// two-fold allowance over the measured 392 to absorb allocator and
/// toolchain differences; the 408 events of slack would hide a per-key
/// term up to 0.02 per key, twice the steady-state rate, and expose any
/// larger one.
const WARMUP_EVENTS_BOUND: usize = 800;
/// Allocation events per key the steady-state batches may cost.
const STEADY_STATE_PER_KEY_BOUND: f64 = 0.01;

fn a_hundred_disjoint_batches_stay_within_the_per_key_allocation_bound() {
    let base: Vec<(u64, u64)> = (0..BASE_LEN).map(|key| (key, key)).collect();
    let batches: Vec<Vec<(u64, u64)>> = (0..BATCH_COUNT)
        .map(|batch_index| {
            let start = BASE_LEN + batch_index * BATCH_LEN;
            (start..start + BATCH_LEN).map(|key| (key, key)).collect()
        })
        .collect();
    let mut map: ChampMap<u64, u64> =
        ChampMap::with_policy(MemoryPolicy::new().with_retained_scratch_bytes(usize::MAX));
    map.batch_extend(base);

    let mut warmup_events = 0_usize;
    let mut steady_state_events = 0_usize;
    for (batch_index, batch) in batches.into_iter().enumerate() {
        let before = ALLOC_EVENTS.load(Ordering::Relaxed);
        map.batch_extend(batch);
        let events = ALLOC_EVENTS.load(Ordering::Relaxed) - before;
        if batch_index < WARMUP_BATCHES {
            warmup_events += events;
        } else {
            steady_state_events += events;
        }
    }
    let steady_state_batches = BATCH_COUNT - u64::try_from(WARMUP_BATCHES).expect("fits u64");
    let steady_state_inserted = BATCH_LEN * steady_state_batches;
    let steady_state_per_key = ratio(steady_state_events, steady_state_inserted);

    assert!(
        warmup_events <= WARMUP_EVENTS_BOUND,
        "the first {WARMUP_BATCHES} batches of {BATCH_LEN} disjoint fresh keys performed \
         {warmup_events} one-time warm-up allocation events, more than the pre-registered \
         bound of {WARMUP_EVENTS_BOUND}"
    );
    println!("check: warm-up batches stay within the one-time allocation bound ... ok");
    assert!(
        steady_state_per_key <= STEADY_STATE_PER_KEY_BOUND,
        "batches {WARMUP_BATCHES}..{BATCH_COUNT} of {BATCH_LEN} disjoint fresh keys performed \
         {steady_state_events} allocation events over {steady_state_inserted} inserted keys \
         ({steady_state_per_key:.6} per key), more than the pre-registered bound of \
         {STEADY_STATE_PER_KEY_BOUND}"
    );
    println!("check: steady-state batches stay within the per-key allocation bound ... ok");
}

fn main() {
    a_hundred_disjoint_batches_stay_within_the_per_key_allocation_bound();
}

/// `numerator / denominator` as an `f64`, computed without `as`: both
/// operands are widened through `u32`, which every value here fits.
fn ratio(numerator: usize, denominator: u64) -> f64 {
    let num = f64::from(u32::try_from(numerator).unwrap_or(u32::MAX));
    let den = f64::from(u32::try_from(denominator).unwrap_or(u32::MAX));
    num / den
}
