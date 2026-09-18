//! Each per-arena distinctness bitmap's reserved capacity, in words,
//! tracks that arena's own current length exactly: `⌈length / 64⌉` words,
//! or a four-word minimum below that, independent of how many separate
//! plans it took to grow the arena to that length.

use crate::ChampMap;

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
