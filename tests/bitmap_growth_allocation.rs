//! Small insert plans reserve each distinctness bitmap when its matching
//! arena reserves more slots.  This harness records process-wide allocator
//! traffic, but attributes bitmap growth from the map's observed arena and
//! bitmap capacities: after a bitmap first becomes active, every later
//! bitmap-capacity increase needs a matching increase in that arena's
//! reported capacity.  Thus the bound is one first reservation plus the
//! number of observed arena-capacity increases, with no assumption about
//! how an arena or `Vec` chooses its next capacity.
//!
//! Runs with `harness = false`: libtest's worker thread allocates while it
//! is alive, which would contaminate this process-wide counter.

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use champ_trie::{ArenaCounts, BufferCounts, ChampMap, ScratchCounts};

struct CountingAllocator;

static ALLOC_EVENTS: AtomicUsize = AtomicUsize::new(0);
static COUNTING: AtomicBool = AtomicBool::new(false);

// SAFETY: every method forwards the caller's allocation unchanged.
unsafe impl GlobalAlloc for CountingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if COUNTING.load(Ordering::Relaxed) {
            ALLOC_EVENTS.fetch_add(1, Ordering::Relaxed);
        }
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        unsafe { System.dealloc(pointer, layout) };
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        if COUNTING.load(Ordering::Relaxed) {
            ALLOC_EVENTS.fetch_add(1, Ordering::Relaxed);
        }
        unsafe { System.realloc(pointer, layout, new_size) }
    }
}

#[global_allocator]
static ALLOCATOR: CountingAllocator = CountingAllocator;

const INSERTS: u64 = 10_000;
const BITS_PER_WORD: usize = 64;
const MIN_WORDS: usize = 4;

fn target_words(capacity: usize) -> usize {
    capacity.div_ceil(BITS_PER_WORD).max(MIN_WORDS)
}

const fn bitmap_counts(scratch: &ScratchCounts) -> [BufferCounts; 3] {
    [
        scratch.node_patch_bits,
        scratch.entry_target_bits,
        scratch.child_patch_bits,
    ]
}

const fn arena_counts(capacity: ArenaCounts) -> [usize; 3] {
    [capacity.nodes, capacity.entries, capacity.children]
}

fn small_insert_plans_follow_observed_arena_capacity() {
    let mut map: ChampMap<u64, u64> = ChampMap::new();
    let mut prior_capacity = [0; 3];
    let mut prior_bitmap_words = [0; 3];
    let mut first_reservations = [0; 3];
    let mut arena_capacity_increases = [0; 3];
    let mut bitmap_capacity_increases = [0; 3];

    for key in 0..INSERTS {
        COUNTING.store(true, Ordering::Relaxed);
        map.insert(key, key);
        COUNTING.store(false, Ordering::Relaxed);
        let report = map.memory_report();
        let capacities = arena_counts(report.capacity);
        let bitmaps = bitmap_counts(&report.scratch);
        for index in 0..3 {
            let words = bitmaps[index].capacity;
            if capacities[index] > prior_capacity[index] {
                arena_capacity_increases[index] += 1;
            }
            if words > prior_bitmap_words[index] {
                bitmap_capacity_increases[index] += 1;
                if prior_bitmap_words[index] == 0 {
                    first_reservations[index] += 1;
                }
            }
            prior_capacity[index] = capacities[index];
            prior_bitmap_words[index] = words;
        }
    }
    let allocator_events = ALLOC_EVENTS.load(Ordering::Relaxed);

    for index in 0..3 {
        let bound = first_reservations[index] + arena_capacity_increases[index];
        assert!(
            bitmap_capacity_increases[index] <= bound,
            "bitmap {index} grew {} times after {} small insert plans, exceeding its first active reservation plus {} observed matching-arena capacity increases ({bound}); allocator recorded {allocator_events} total events",
            bitmap_capacity_increases[index],
            INSERTS,
            arena_capacity_increases[index]
        );
    }
    map.batch_extend((0..INSERTS).map(|key| (key, key + 1)));
    let settled = map.memory_report();
    for (index, (bitmap, capacity)) in bitmap_counts(&settled.scratch)
        .into_iter()
        .zip(arena_counts(settled.capacity))
        .enumerate()
    {
        if bitmap.capacity > 0 {
            assert!(
                bitmap.capacity >= target_words(capacity),
                "bitmap {index} has {} words, below the {}/64-word reservation target for observed arena capacity {capacity}",
                bitmap.capacity,
                capacity.div_ceil(BITS_PER_WORD)
            );
        }
    }
    println!(
        "bitmap growth: allocator_events={allocator_events}, first={first_reservations:?}, arena_growth={arena_capacity_increases:?}, bitmap_growth={bitmap_capacity_increases:?}"
    );
}

fn main() {
    small_insert_plans_follow_observed_arena_capacity();
}
