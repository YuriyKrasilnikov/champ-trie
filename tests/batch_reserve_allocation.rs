//! `batch_extend` reserves its entry buffers once, from the deduplicated
//! batch size, instead of growing them one push at a time; its per-depth
//! merge and subtree-build scratch live on the map's own storage instead of
//! a fresh pool per call, so a warmed batch that only overwrites existing
//! keys allocates only a handful of times regardless of how many nodes it
//! visits or how large the batch is.
//!
//! This lives outside `src/` for the same reason as
//! `warmed_overwrite_allocation.rs`: counting allocations needs a
//! `#[global_allocator]`, which needs `unsafe impl GlobalAlloc`, forbidden
//! under `src/`. Both checks share one `fn main` and its one pair of
//! `batch_extend` calls: a second, concurrently running check in this file
//! would allocate on its own and corrupt the shared allocation counter
//! mid-measurement.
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

fn a_first_batch_costs_close_to_no_more_than_a_repeat() {
    // A fresh key is irreducibly new storage: even on the most warmed map,
    // inserting one allocates at least its own entry, so no batch shape
    // drives total allocations to zero. `reserve_plan` reserves the entry
    // buffer and entry_targets once, from the deduplicated batch size, and
    // the batch's per-depth merge scratch is allocated only on the first
    // call that ever needs one — so growing everything from empty on the
    // first of two otherwise identical 100 000-entry overwrite batches
    // costs more allocation events than the repeat, which finds every one
    // of those pools already warm. A 100 000-entry batch's own typed plan
    // buffers exceed the one-mebibyte default retention ceiling on their
    // own, which would otherwise drop every scratch buffer — this one
    // included — at the end of each call regardless of how warm it was;
    // raising the ceiling isolates what this test measures from that
    // already separately tested behavior.
    let keys: Vec<(u64, u64)> = (0..100_000_u64).map(|k| (k, k)).collect();
    let mut map: ChampMap<u64, u64> =
        ChampMap::with_policy(MemoryPolicy::new().with_retained_scratch_bytes(usize::MAX));
    map.extend(keys.clone());

    let before = ALLOC_EVENTS.load(Ordering::Relaxed);
    map.batch_extend(keys.iter().map(|&(k, v)| (k, v + 1)));
    let first = ALLOC_EVENTS.load(Ordering::Relaxed) - before;

    let before = ALLOC_EVENTS.load(Ordering::Relaxed);
    map.batch_extend(keys.iter().map(|&(k, v)| (k, v + 2)));
    let repeat = ALLOC_EVENTS.load(Ordering::Relaxed) - before;

    let cold_start_tax = first.saturating_sub(repeat);
    assert!(
        cold_start_tax <= 80,
        "the first of two identical 100 000-entry batches performed {cold_start_tax} \
         more allocation events than the repeat, more than the pre-registered bound \
         (first={first}, repeat={repeat})"
    );
    println!("check: first batch's cold-start tax over the repeat is within bound ... ok");

    // The repeat call is a warmed, full-overlap 100 000-entry overwrite
    // batch: every key already exists and every pool it needs — the plan's
    // typed buffers, its per-depth merge scratch, and its distinctness
    // scratch — is already warm, so grouping the input and rebuilding each
    // touched node in place costs only a handful of allocation events
    // regardless of how many nodes the batch visits or how large it is.
    assert!(
        repeat <= 5,
        "a warmed 100 000-entry full-overlap overwrite batch performed {repeat} \
         allocation events, more than the pre-registered bound of 5"
    );
    println!("check: warmed full-overlap overwrite batch is within its allocation bound ... ok");
}

fn main() {
    a_first_batch_costs_close_to_no_more_than_a_repeat();
}
