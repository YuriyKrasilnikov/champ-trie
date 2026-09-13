//! A map extended by many separate batches of disjoint, never-before-seen
//! keys keeps the entry and child block width buckets its growing nodes
//! recycle warm across those calls: an inner node's data or children count
//! only ever falls in `1..=32`, so the working set of widths those batches
//! touch stays small and should cost close to no allocation once warmed,
//! regardless of how many separate calls exercise it.
//!
//! This lives outside `src/` for the same reason as
//! `batch_reserve_allocation.rs`: counting allocations needs a
//! `#[global_allocator]`, which needs `unsafe impl GlobalAlloc`, forbidden
//! under `src/`.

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

#[test]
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

    let before = ALLOC_EVENTS.load(Ordering::Relaxed);
    for batch in batches {
        map.batch_extend(batch);
    }
    let allocations = ALLOC_EVENTS.load(Ordering::Relaxed) - before;
    let inserted = BATCH_LEN * BATCH_COUNT;
    let allocations_per_key = ratio(allocations, inserted);

    assert!(
        allocations_per_key <= 0.01,
        "100 batches of {BATCH_LEN} disjoint fresh keys performed {allocations} \
         allocation events over {inserted} inserted keys ({allocations_per_key:.6} per \
         key), more than the pre-registered bound of 0.01"
    );
}

/// `numerator / denominator` as an `f64`, computed without `as`: both
/// operands are widened through `u32`, which every value here fits.
fn ratio(numerator: usize, denominator: u64) -> f64 {
    let num = f64::from(u32::try_from(numerator).unwrap_or(u32::MAX));
    let den = f64::from(u32::try_from(denominator).unwrap_or(u32::MAX));
    num / den
}
