//! A warmed single-key overwrite on a one-million-key map, under the
//! default memory policy, must not touch the heap allocator.
//!
//! The retention ceiling governs only plan-proportional scratch; the
//! plan's per-arena distinctness bitmaps stay warm regardless of the
//! map's size (see `warmed_overwrite_scratch_ceiling.rs` for a ceiling set
//! well below their own size). Release-only and ignored by default: a
//! million-entry build is too slow for the default `cargo test` run.
//!
//! This lives outside `src/` for the same reason as
//! `warmed_overwrite_allocation.rs`: counting allocations needs a
//! `#[global_allocator]`, which needs `unsafe impl GlobalAlloc`, forbidden
//! under `src/`. One check only: `fn main` runs it directly, so nothing
//! else in this binary can allocate and corrupt the shared counter
//! mid-measurement.
//!
//! ```text
//! cargo test --release --test warmed_overwrite_million_allocation -- --ignored
//! ```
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

fn warmed_single_key_overwrite_on_a_million_keys_allocates_nothing() {
    let mut map: ChampMap<u64, u64> = ChampMap::build_from_iter((0..1_000_000_u64).map(|k| (k, k)));
    // Two overwrites warm up every reused scratch buffer along the path.
    map.insert(0, 1);
    map.insert(0, 2);

    let before = ALLOC_EVENTS.load(Ordering::Relaxed);
    let old = map.insert(0, 3);
    let after = ALLOC_EVENTS.load(Ordering::Relaxed);

    assert_eq!(old, Some(2));
    assert_eq!(
        after, before,
        "a warmed overwrite on a million-key map must not allocate under the default policy"
    );
    println!("check: warmed single-key overwrite on a million keys allocates nothing ... ok");
}

fn main() {
    if std::env::args().any(|arg| arg == "--ignored") {
        warmed_single_key_overwrite_on_a_million_keys_allocates_nothing();
    } else {
        println!("skip: release-only, million-entry workload; run with --release -- --ignored");
    }
}
