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

    let entry_bytes = bytes(map.memory_report().slot_bytes.entries);
    let (_, entries_arena_len, _) = map.arena_len();

    // Entry buffer (one entry slot per key) plus entry targets (half an
    // entry slot per key), the dominant terms of the write plan's own
    // pre-registered scratch.
    let entries_and_targets = (count + count / 2) * entry_bytes;
    // Fingerprint patches, node and child patches, and their distinctness
    // scratch, each reserved at the next power-of-two capacity: 16 MiB
    // covers all of them together.
    let patch_scratch = 16 * 1024 * 1024;
    // Entry-target distinctness bitmap: one bit per slot of the entries
    // arena, correctness scratch rather than plan-sized scratch.
    let bitmap = bytes(entries_arena_len).div_ceil(8);
    // First allocation of the batch merge's per-depth entry and child
    // pools, warmed once and reused by later batches.
    let merge_pools = 64 * 1024;
    let registered_budget = entries_and_targets + patch_scratch + bitmap + merge_pools;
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
