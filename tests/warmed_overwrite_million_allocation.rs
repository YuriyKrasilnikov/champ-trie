//! A warmed single-key overwrite on a one-million-key map, under the
//! default memory policy, must not touch the heap allocator.
//!
//! The plan's per-arena distinctness bitmaps retain one bit per slot ever
//! touched, so a million-key map's worth of them stays well under the
//! default `retained_scratch_bytes` ceiling; a wider per-slot structure
//! could push that ceiling past its bound at this size and drop every warm
//! buffer after every call. Release-only and ignored by default: a
//! million-entry build is too slow for the default `cargo test` run.
//!
//! This lives outside `src/` for the same reason as
//! `warmed_overwrite_allocation.rs`: counting allocations needs a
//! `#[global_allocator]`, which needs `unsafe impl GlobalAlloc`, forbidden
//! under `src/`. One `#[test]` function only, so no concurrently scheduled
//! test in this file can allocate on its own thread and corrupt the shared
//! counter mid-measurement.
//!
//! ```text
//! cargo test --release --test warmed_overwrite_million_allocation -- --ignored
//! ```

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
#[ignore = "release-only, million-entry workload; run with --release --ignored"]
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
}
