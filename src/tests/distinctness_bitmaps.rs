//! Each per-arena distinctness bitmap's reserved capacity, in words,
//! is reserved from that arena's own capacity: an active bitmap requests
//! `⌈capacity / 64⌉` words, or a four-word minimum below that, independent
//! of how many separate plans it took to grow the arena. Its reported
//! capacity can exceed that request. This survives a zero
//! `retained_scratch_bytes` ceiling and does not grow with the number of
//! operations.

use std::hash::{Hash, Hasher};

use crate::{ArenaCounts, BufferCounts, ChampMap, MemoryPolicy, ScratchCounts};

/// Word width a bitmap packs one bit per slot into.
const BITS_PER_WORD: usize = 64;

/// The word count an active bitmap requests from the arena's capacity.
const MIN_WORDS: usize = 4;

#[derive(Clone, PartialEq, Eq)]
struct FullCollisionKey(u32);

impl Hash for FullCollisionKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        0_u64.hash(state);
    }
}

fn target_words(capacity: usize) -> usize {
    capacity.div_ceil(BITS_PER_WORD).max(MIN_WORDS)
}

/// One thousand five hundred distinct keys, inserted one at a time into an
/// empty map activates every bitmap after its matching arena has reserved
/// enough slots to exceed the four-word floor.
#[test]
fn each_active_bitmap_covers_its_arena_capacity() {
    let mut map: ChampMap<u64, u64> = ChampMap::new();
    for key in 0..1500_u64 {
        map.insert(key, key);
    }
    map.batch_extend((0..1500_u64).map(|key| (key, key + 1)));

    let capacity = map.memory_report().capacity;
    let bitmaps = map.distinctness_bitmap_words();
    for (label, capacity_words, arena_len) in [
        ("nodes", bitmaps[0].0, capacity.nodes),
        ("entries", bitmaps[1].0, capacity.entries),
        ("children", bitmaps[2].0, capacity.children),
    ] {
        let target = target_words(arena_len);
        assert!(
            capacity_words >= target,
            "{label}: bitmap capacity {capacity_words} words falls below \
             the {target}-word request for arena capacity {arena_len} \
             ({MIN_WORDS}-word minimum)"
        );
    }
}

/// An odd arena capacity needs a fifth word for 257 slots. The bitmap's
/// reported capacity may be larger, but must cover that five-word request.
#[test]
fn an_odd_arena_capacity_rounds_the_bitmap_request_to_a_word() {
    let mut map: ChampMap<FullCollisionKey, u64> =
        ChampMap::build_from_iter((0..257_u32).map(|key| (FullCollisionKey(key), u64::from(key))));
    map.insert(FullCollisionKey(0), 999);

    let report = map.memory_report();
    let bits = report.scratch.entry_target_bits;
    assert_eq!(report.capacity.entries, 257);
    assert!(bits.capacity >= target_words(report.capacity.entries));
    assert_eq!(bits.bytes(), bits.capacity * bits.item_bytes);
}

fn overwrite_batch(n: u64) -> Vec<(u64, u64)> {
    (0..n).map(|k| (k, k + 1)).collect()
}

/// A batch of brand-new keys, starting past every key `n` already covers:
/// large enough to force several existing nodes to grow a child, small
/// enough to stay cheap no matter how large the map already is.
fn new_key_batch(n: u64) -> Vec<(u64, u64)> {
    (n..n + 4096).map(|k| (k, k)).collect()
}

/// Every active bitmap's reported capacity covers the reservation target
/// for its arena's observed capacity. `Vec` may return more capacity than
/// requested, so this is intentionally a lower bound on reported words.
fn assert_reserved(label: &str, bits: BufferCounts, capacity: usize) {
    if bits.capacity > 0 {
        assert!(
            bits.capacity >= target_words(capacity),
            "{label}: {} words fall below the {}-word request for {capacity} reserved slots",
            bits.capacity,
            target_words(capacity)
        );
    }
}

fn assert_all_reserved(scratch: &ScratchCounts, capacity: ArenaCounts) {
    assert_reserved(
        "entry_target_bits",
        scratch.entry_target_bits,
        capacity.entries,
    );
    assert_reserved("node_patch_bits", scratch.node_patch_bits, capacity.nodes);
    assert_reserved(
        "child_patch_bits",
        scratch.child_patch_bits,
        capacity.children,
    );
}

fn bits_triple(scratch: &ScratchCounts) -> (usize, usize, usize) {
    (
        scratch.entry_target_bits.capacity,
        scratch.node_patch_bits.capacity,
        scratch.child_patch_bits.capacity,
    )
}

fn distinctness_bitmaps_track_the_arena_at(n: u64) {
    let mut map: ChampMap<u64, u64> = ChampMap::build_from_iter((0..n).map(|k| (k, k)));
    map.batch_extend(overwrite_batch(n));

    let settled = map.memory_report();
    assert_all_reserved(&settled.scratch, settled.capacity);

    // A zero retained-scratch ceiling drops every plan-proportional buffer
    // but never these three: they follow the arena, not the plan.
    map.set_memory_policy(MemoryPolicy::new().with_retained_scratch_bytes(0));
    map.insert(0, 999);
    let after_zero = map.memory_report();
    assert_eq!(after_zero.scratch.plan_scratch_bytes(), 0);
    assert_eq!(
        after_zero.capacity, settled.capacity,
        "an in-place overwrite of an existing key must not grow any arena"
    );
    assert_eq!(
        bits_triple(&after_zero.scratch),
        bits_triple(&settled.scratch),
        "a zero retention ceiling must not reset the distinctness bitmaps"
    );

    // A thousand further operations that only overwrite already-touched,
    // already-live keys name no slot past what `settled` already covers,
    // so the bitmaps must not grow: their capacity tracks the arena, never
    // the number of operations run against it.
    for i in 0..1_000_u64 {
        map.insert(i % n, i);
    }
    let after_ops = map.memory_report();
    assert_eq!(
        after_ops.capacity, settled.capacity,
        "1 000 overwrites of already-live keys must not grow any arena"
    );
    assert_eq!(
        bits_triple(&after_ops.scratch),
        bits_triple(&settled.scratch),
        "distinctness bitmap capacity must not grow with operation count"
    );

    // Restructuring the trie with a batch of brand-new keys grows the
    // children arena's own reserved count and, with it, `child_patch_bits`
    // — still bounded by the arena's now larger reserved slot count.
    map.batch_extend(new_key_batch(n));
    map.batch_extend(overwrite_batch(n + 4096));
    let grown = map.memory_report();
    assert_all_reserved(&grown.scratch, grown.capacity);
    assert!(
        grown.scratch.child_patch_bits.capacity > 0,
        "a batch of brand-new keys must patch at least one existing child slot"
    );
}

#[test]
fn distinctness_bitmaps_track_the_arena_at_ten_thousand_keys() {
    distinctness_bitmaps_track_the_arena_at(10_000);
}

#[test]
fn distinctness_bitmaps_track_the_arena_at_three_hundred_thousand_keys() {
    distinctness_bitmaps_track_the_arena_at(300_000);
}
