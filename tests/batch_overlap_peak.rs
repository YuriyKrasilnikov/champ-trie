//! Peak memory of one batch overwrite against the write plan's own
//! pre-registered scratch budget: entry buffer, entry targets, fingerprint
//! patches and distinct scratch, and nothing beyond them.
//!
//! Release-only and ignored by default: measuring a process-wide allocator
//! peak needs a `#[global_allocator]`, forbidden under `src/`, and a
//! million-entry workload is too slow for the default `cargo test` run.
//!
//! ```text
//! cargo test --release --test batch_overlap_peak -- --ignored
//! ```

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicU64, Ordering};

use champ_trie::ChampMap;

struct Counting;

static LIVE: AtomicU64 = AtomicU64::new(0);
static PEAK: AtomicU64 = AtomicU64::new(0);

fn bytes(size: usize) -> u64 {
    u64::try_from(size).expect("allocation size fits u64")
}

fn add_live(size: u64) {
    let live = LIVE.fetch_add(size, Ordering::Relaxed) + size;
    PEAK.fetch_max(live, Ordering::Relaxed);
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
            add_live(bytes(layout.size()));
        }
        pointer
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        // SAFETY: forwarded unchanged.
        unsafe { System.dealloc(pointer, layout) };
        LIVE.fetch_sub(bytes(layout.size()), Ordering::Relaxed);
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        // SAFETY: forwarded unchanged.
        let replacement = unsafe { System.realloc(pointer, layout, new_size) };
        if !replacement.is_null() {
            let old = bytes(layout.size());
            let new = bytes(new_size);
            if new >= old {
                add_live(new - old);
            } else {
                LIVE.fetch_sub(old - new, Ordering::Relaxed);
            }
        }
        replacement
    }
}

#[test]
#[ignore = "release-only, million-entry workload; run with --release --ignored"]
fn overwriting_a_million_keys_stays_within_the_registered_scratch_budget() {
    let count = 1_000_000_u64;
    let mut map: ChampMap<u64, u64> = ChampMap::build_from_iter((0..count).map(|key| (key, key)));

    let live_before = LIVE.load(Ordering::Relaxed);
    PEAK.store(live_before, Ordering::Relaxed);
    map.batch_extend((0..count).map(|key| (key, key + 1)));
    let peak = PEAK.load(Ordering::Relaxed);

    // Entry buffer (32 B/entry) plus entry targets (16 B/entry), the
    // dominant terms of the write plan's own pre-registered scratch, plus a
    // 16 MiB allowance for fingerprint patches and distinct scratch.
    let registered_budget = count * 48 + 16 * 1024 * 1024;
    let over = peak
        .saturating_sub(live_before)
        .saturating_sub(registered_budget);
    assert!(
        peak - live_before <= registered_budget,
        "overwrite peak {} B over live_before {} B ({} B above the {} B \
         registered budget)",
        peak - live_before,
        live_before,
        over,
        registered_budget,
    );
}
