//! Each per-arena distinctness bitmap's reserved capacity, in words,
//! tracks that arena's own current length exactly: `⌈length / 64⌉` words,
//! or a four-word minimum below that, independent of how many separate
//! plans it took to grow the arena to that length. Against the arena's
//! reserved slots that gives the bound `⌈reserved / 64⌉` words with the same
//! minimum, which holds at any map size, survives a zero
//! `retained_scratch_bytes` ceiling and does not grow with the number of
//! operations.

use crate::{ArenaCounts, BufferCounts, ChampMap, MemoryPolicy, ScratchCounts};

/// Word width a bitmap packs one bit per slot into.
const BITS_PER_WORD: usize = 64;

/// The word count a bitmap's capacity never exceeds relative to the
/// arena's own length: four words below that, `⌈length / 64⌉` at or
/// above it.
const MIN_WORDS: usize = 4;

fn bound_words(length: usize) -> usize {
    length.div_ceil(BITS_PER_WORD).max(MIN_WORDS)
}

/// One thousand five hundred distinct keys, inserted one at a time into an
/// empty map: enough distinct entries and node slots, well past the
/// four-word floor, that a bitmap growing one word at a time under `Vec`'s
/// own amortized doubling would have reserved more than the owning
/// arena's own length calls for — capacity roughly doubling at 4, 8, 16,
/// 32 words while that length crosses each of those thresholds by one,
/// leaving capacity up to twice the tight bound by the time length
/// reaches into the twenties.
#[test]
fn each_bitmap_s_capacity_tracks_its_own_arena_length() {
    let mut map: ChampMap<u64, u64> = ChampMap::new();
    for key in 0..1500_u64 {
        map.insert(key, key);
    }

    let (nodes, entries, children) = map.arena_len();
    let bitmaps = map.distinctness_bitmap_words();
    for (label, capacity_words, arena_len) in [
        ("nodes", bitmaps[0].0, nodes),
        ("entries", bitmaps[1].0, entries),
        ("children", bitmaps[2].0, children),
    ] {
        let bound = bound_words(arena_len);
        assert_eq!(
            capacity_words, bound,
            "{label}: bitmap capacity {capacity_words} words does not \
             match the tight bound {bound} words for an arena length of \
             {arena_len} ({MIN_WORDS}-word minimum)"
        );
    }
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

/// Upper bound on a distinctness bitmap's reserved bytes for an arena
/// holding `reserved` slots: one bit per slot, packed into `u64` words and
/// reserved exactly, so at most `⌈reserved / 64⌉` words, or the four-word
/// minimum when that is larger.
fn bitmap_bound_bytes(reserved: usize) -> usize {
    bound_words(reserved) * 8
}

fn assert_bounded(label: &str, bits: BufferCounts, reserved: usize) {
    let bound = bitmap_bound_bytes(reserved);
    assert!(
        bits.bytes() <= bound,
        "{label}: {} reserved bytes exceed the bound {bound} for {reserved} reserved slots",
        bits.bytes()
    );
}

fn assert_all_bounded(scratch: &ScratchCounts, capacity: ArenaCounts) {
    assert_bounded(
        "entry_target_bits",
        scratch.entry_target_bits,
        capacity.entries,
    );
    assert_bounded("node_patch_bits", scratch.node_patch_bits, capacity.nodes);
    assert_bounded(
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
    assert_all_bounded(&settled.scratch, settled.capacity);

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
    let grown = map.memory_report();
    assert_all_bounded(&grown.scratch, grown.capacity);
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
