//! Peak memory of one batch overwrite against a budget derived from the
//! write plan's own reported scratch: the entry buffer and entry targets,
//! the fingerprint/node/child patch buffers, the entry-target/node-patch/
//! child-patch distinctness bits, and the per-depth merge and build
//! pools, plus one stated 5% headroom multiplier over their sum.
//!
//! Release-only and ignored by default: measuring a process-wide allocator
//! peak needs a `#[global_allocator]`, forbidden under `src/`, and a
//! million-entry workload is too slow for the default `cargo test` run.
//!
//! ```text
//! cargo test --release --test batch_overlap_peak -- --ignored
//! ```
//!
//! Runs with `harness = false`: libtest schedules each test on its own
//! spawned thread, and any allocation that thread performs while alive
//! would count against the process-wide allocator installed below.

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicU64, Ordering};

use champ_trie::{ChampMap, MemoryPolicy};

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

fn overwriting_a_million_keys_stays_within_the_registered_scratch_budget() {
    let count = 1_000_000_u64;
    let mut map: ChampMap<u64, u64> = ChampMap::build_from_iter((0..count).map(|key| (key, key)));
    // Keeps the plan's scratch warm past the end of the call below, so the
    // report read afterward still shows the capacities that call reached,
    // instead of the default policy resetting them all first.
    map.set_memory_policy(MemoryPolicy::new().with_retained_scratch_bytes(usize::MAX));

    let live_before = LIVE.load(Ordering::Relaxed);
    PEAK.store(live_before, Ordering::Relaxed);
    map.batch_extend((0..count).map(|key| (key, key + 1)));
    let peak = PEAK.load(Ordering::Relaxed);

    let report = map.memory_report();
    let scratch = report.scratch;

    // Entry buffer (one entry slot per key) and entry targets (one index
    // per key, at the report's own per-item size for that buffer): the two
    // terms that scale with the batch itself.
    let entries_and_targets =
        count * bytes(report.slot_bytes.entries) + count * bytes(scratch.entry_targets.item_bytes);
    // Fingerprint, node and child patch buffers, at the capacities this
    // overwrite's own plan actually reserved.
    let patch_scratch = bytes(scratch.fingerprint_patches.bytes())
        + bytes(scratch.node_patches.bytes())
        + bytes(scratch.child_patches.bytes());
    // Per-slot distinctness bits for entry targets, node patches and
    // child patches, at their reserved capacities.
    let distinctness_bits = bytes(scratch.entry_target_bits.bytes())
        + bytes(scratch.node_patch_bits.bytes())
        + bytes(scratch.child_patch_bits.bytes());
    // Per-depth batch-merge and subtree-build pools, warmed once on first
    // use and reused by later batches.
    let pools = bytes(scratch.merge_scratch_bytes) + bytes(scratch.build_scratch_bytes);

    let structural = entries_and_targets + patch_scratch + distinctness_bits + pools;
    // One stated 5% headroom over the structural sum: allocator and `Vec`
    // growth rounding, not an unexplained margin.
    let registered_budget = structural + structural / 20;

    let over = peak
        .saturating_sub(live_before)
        .saturating_sub(registered_budget);
    assert!(
        peak - live_before <= registered_budget,
        "overwrite peak {} B over live_before {} B ({} B above the {} B \
         registered budget: entries_and_targets={} patch_scratch={} \
         distinctness_bits={} pools={})",
        peak - live_before,
        live_before,
        over,
        registered_budget,
        entries_and_targets,
        patch_scratch,
        distinctness_bits,
        pools,
    );
    println!("check: overwriting a million keys stays within the registered scratch budget ... ok");
}

fn main() {
    if std::env::args().any(|arg| arg == "--ignored") {
        overwriting_a_million_keys_stays_within_the_registered_scratch_budget();
    } else {
        println!("skip: release-only, million-entry workload; run with --release -- --ignored");
    }
}
