//! `batch_extend` reserves its entry buffers once, from the deduplicated
//! batch size, instead of growing them one push at a time, and a warmed
//! batch that only overwrites existing keys allocates a bounded, small
//! number of times regardless of how many nodes it visits.
//!
//! This lives outside `src/` for the same reason as
//! `warmed_overwrite_allocation.rs`: counting allocations needs a
//! `#[global_allocator]`, which needs `unsafe impl GlobalAlloc`, forbidden
//! under `src/`. Both witnesses share one `#[test]` function and its one
//! pair of `batch_extend` calls — a second, concurrently scheduled test in
//! this file would allocate on its own thread and corrupt the shared
//! allocation counter mid-measurement.

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering};

use champ_trie::ChampMap;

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

#[test]
fn a_first_batch_costs_close_to_no_more_than_a_repeat() {
    // A fresh key is irreducibly new storage: even on the most warmed map,
    // inserting one allocates at least its own entry, so no batch shape
    // isolates `reserve_plan`'s effect down to zero total allocations —
    // `merge_node`'s per-node fragment buckets and the batch's own
    // deduplication scratch allocate on every call, warmed or not, and
    // dominate the count at this size. What `reserve_plan` removes
    // specifically is entry_targets' and the entry buffer's own share of
    // that cost: on a fresh map, growing both one push at a time from
    // empty to the batch's size cost 24 more allocation events on the
    // first of two otherwise identical 10 000-entry overwrite batches
    // before `reserve_plan`; reserving once up front leaves only the
    // other, unreserved plan buffers' ordinary warm-up between the two
    // calls.
    let keys: Vec<(u64, u64)> = (0..10_000_u64).map(|k| (k, k)).collect();
    let mut map: ChampMap<u64, u64> = ChampMap::build_from_iter(keys.clone());

    let before = ALLOC_EVENTS.load(Ordering::Relaxed);
    map.batch_extend(keys.iter().map(|&(k, v)| (k, v + 1)));
    let first = ALLOC_EVENTS.load(Ordering::Relaxed) - before;

    let before = ALLOC_EVENTS.load(Ordering::Relaxed);
    map.batch_extend(keys.iter().map(|&(k, v)| (k, v + 2)));
    let repeat = ALLOC_EVENTS.load(Ordering::Relaxed) - before;

    let cold_start_tax = first.saturating_sub(repeat);
    assert!(
        cold_start_tax <= 40,
        "the first of two identical 10 000-entry batches performed {cold_start_tax} \
         more allocation events than the repeat, more than the pre-registered bound \
         (first={first}, repeat={repeat})"
    );

    // The repeat call is a warmed 10 000-entry overwrite batch: every key
    // already exists, so grouping the input and rebuilding each touched node
    // in place should not scale allocation events with how many nodes the
    // batch happens to visit.
    assert!(
        repeat <= 200,
        "a warmed 10 000-entry overwrite batch performed {repeat} allocation \
         events, more than the pre-registered bound of 200"
    );
}
