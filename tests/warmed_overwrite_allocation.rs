//! A warmed single-key overwrite must not touch the heap allocator.
//!
//! This lives outside `src/` because counting allocations needs a
//! `#[global_allocator]`, which needs `unsafe impl GlobalAlloc`; the library
//! crate forbids unsafe code everywhere under `src/`, including its own test
//! modules, so the counting allocator can only live in a separate crate that
//! merely links against the public API, same as `examples/memprobe.rs`.
//!
//! Runs with `harness = false`: libtest schedules each test on its own
//! spawned thread, and any allocation that thread performs while alive
//! would count against the process-wide allocator installed below.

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

fn warmed_single_key_overwrite_allocates_nothing() {
    let mut map: ChampMap<u64, u64> = ChampMap::new();
    map.insert(1, 10);
    // Two overwrites warm up every reused scratch buffer along the path.
    map.insert(1, 20);
    map.insert(1, 30);

    let before = ALLOC_EVENTS.load(Ordering::Relaxed);
    let old = map.insert(1, 40);
    let after = ALLOC_EVENTS.load(Ordering::Relaxed);

    assert_eq!(old, Some(30));
    assert_eq!(after, before, "a warmed overwrite must not allocate");
    println!("check: warmed single-key overwrite allocates nothing ... ok");
}

fn main() {
    warmed_single_key_overwrite_allocates_nothing();
}
