//! A retention ceiling far below a one-million-key map's own distinctness
//! bitmaps must still keep a warmed single-key overwrite's plan-proportional
//! scratch warm, and allocate nothing.
//!
//! Release-only and ignored by default: same reasons as
//! `warmed_overwrite_million_allocation.rs`, and kept in its own file so
//! this test's counting allocator cannot race a concurrently scheduled one.
//!
//! ```text
//! cargo test --release --test warmed_overwrite_scratch_ceiling -- --ignored
//! ```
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

fn a_low_ceiling_still_keeps_a_million_key_overwrite_warm() {
    let mut map: ChampMap<u64, u64> = ChampMap::build_from_iter((0..1_000_000_u64).map(|k| (k, k)));
    map.set_memory_policy(MemoryPolicy::new().with_retained_scratch_bytes(150_000));
    // Two overwrites warm up every reused scratch buffer along the path,
    // including the distinctness bitmaps a plan at this size touches.
    map.insert(0, 1);
    map.insert(0, 2);

    let before = ALLOC_EVENTS.load(Ordering::Relaxed);
    let old = map.insert(0, 3);
    let after = ALLOC_EVENTS.load(Ordering::Relaxed);

    assert_eq!(old, Some(2));
    assert_eq!(
        after, before,
        "a warmed overwrite on a million-key map must not allocate even \
         under a retention ceiling far below the arena-proportional \
         distinctness bitmaps' own size"
    );
    println!("check: a low retention ceiling still keeps a million-key overwrite warm ... ok");
}

fn main() {
    if std::env::args().any(|arg| arg == "--ignored") {
        a_low_ceiling_still_keeps_a_million_key_overwrite_warm();
    } else {
        println!("skip: release-only, million-entry workload; run with --release -- --ignored");
    }
}
