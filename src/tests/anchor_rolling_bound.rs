//! A checkpoint held for the whole run, far behind everything that happens
//! afterward, must not force every later reuse to be tracked forever: its
//! own saved length is fixed at construction time, so no position an arena
//! reaches only later — every position a reuse after that point can ever
//! settle at, since the arena only grows in between — is ever reachable
//! from it. A record about such a position matters only to checkpoints
//! newer than the anchor, and once the rolling checkpoint that made one
//! needed moves past it, nothing holds it any more; the anchor itself never
//! did.

use crate::ChampMap;

const KEYS: u64 = 100_000;
const WINDOW: u64 = 1_000;
const WINDOWS: u64 = 300;

/// Window index ranges compared against each other: both well past the cold
/// start, and far enough apart that a table growing with every window
/// passed, rather than with how much of it a held checkpoint could still
/// reach, would show a stark difference between them.
const EARLY: std::ops::Range<usize> = 20..60;
const LATE: std::ops::Range<usize> = 250..300;

/// Per-arena counts, nodes then entries then children.
type PerArena = (usize, usize, usize);

/// Builds `KEYS` keys, optionally takes and holds an `anchor` checkpoint
/// over the whole rest of the run, then runs `WINDOWS` windows of {take a
/// checkpoint, release the previous one, insert `WINDOW` new keys},
/// sampling `live_history_len` at each window boundary. Returns the
/// samples and the arena counts actually allocated by the end.
fn run(anchor: bool) -> (Vec<PerArena>, PerArena) {
    let mut map: ChampMap<u64, u64> = ChampMap::new();
    for key in 0..KEYS {
        map.insert(key, key);
    }
    let held_anchor = anchor.then(|| map.checkpoint());

    let mut rolling = None;
    let mut samples = Vec::with_capacity(usize::try_from(WINDOWS).expect("WINDOWS fits usize"));
    let mut next_key = KEYS;
    for _ in 0..WINDOWS {
        rolling = Some(map.checkpoint());
        samples.push(map.live_history_len());
        for _ in 0..WINDOW {
            map.insert(next_key, next_key);
            next_key += 1;
        }
    }
    drop(rolling);
    drop(held_anchor);
    (samples, map.arena_len())
}

/// Asserts that holding the anchor allocated at most as much of one arena
/// as a run that never held it, plus every slot of that same arena the
/// anchor's own saved length reaches, times a margin: a node, entry or
/// child block still reachable from the anchor's own root can die at most
/// once while the anchor holds it, since the anchor's own saved version
/// genuinely still needs that exact content and the block can never join
/// the free list again until the anchor releases — one extra allocation
/// per slot the anchor could ever protect, on top of what the same run
/// needs without holding it. That block also stays at the front of the
/// dead deque forever, so every later allocation's own bounded inspection
/// of that deque spends part of its budget on blocks it already knows it
/// cannot reuse, reaching a genuinely free one less often than the same
/// run without the anchor does; the 10% margin covers that throughput
/// cost, which grows with how much of an arena's own reuse this workload
/// already needs beyond a bare minimum, not a second one-time cost.
fn assert_within_anchors_own_reach(
    with_anchor: usize,
    without_anchor: usize,
    anchor_saved: usize,
    label: &str,
) {
    let allowed = (without_anchor + anchor_saved) * 110 / 100;
    assert!(
        with_anchor <= allowed,
        "holding the anchor allocated {with_anchor} {label}, more than the \
         {without_anchor} the same run allocates without it plus the \
         {anchor_saved} {label} the anchor's own saved length reaches, \
         with 10% slack ({allowed} allowed)"
    );
}

/// `KEYS` keys, an `anchor` checkpoint held for the whole run, then 300
/// windows of {checkpoint, release the previous one, 1 000 inserts}:
/// `budget_evictions` must stay zero (the default policy is generous enough
/// that nothing here should ever need it), `live_history_len` in the late
/// windows must not run away from the early ones, and each arena's own
/// allocated count must stay within reach of a run that never held the
/// anchor at all — see `assert_within_anchors_own_reach` for what that
/// reach is.
#[test]
fn budget_evictions_stay_zero_and_live_history_tracks_the_rolling_window() {
    let mut map: ChampMap<u64, u64> = ChampMap::new();
    for key in 0..KEYS {
        map.insert(key, key);
    }
    let anchor_saved = map.arena_len();
    let anchor = map.checkpoint();
    let mut rolling = None;
    let mut samples = Vec::with_capacity(usize::try_from(WINDOWS).expect("WINDOWS fits usize"));
    let mut next_key = KEYS;
    for _ in 0..WINDOWS {
        rolling = Some(map.checkpoint());
        samples.push(map.live_history_len());
        for _ in 0..WINDOW {
            map.insert(next_key, next_key);
            next_key += 1;
        }
    }
    let evictions = map.budget_evictions();
    assert_eq!(
        evictions,
        (0, 0, 0),
        "the default policy must never need to evict here, got {evictions:?}"
    );

    let nodes_early: Vec<usize> = samples[EARLY].iter().map(|&(n, _, _)| n).collect();
    let nodes_late: Vec<usize> = samples[LATE].iter().map(|&(n, _, _)| n).collect();
    let early_max = *nodes_early.iter().max().expect("EARLY is nonempty");
    let late_max = *nodes_late.iter().max().expect("LATE is nonempty");
    assert!(
        early_max > 0,
        "no live_history node entries at all in windows {EARLY:?}; this \
         workload must cause reuse for the bound below to mean anything"
    );
    assert!(
        late_max <= 3 * early_max,
        "live_history holds up to {late_max} node entries in windows \
         {LATE:?}, more than three times the {early_max} windows {EARLY:?} \
         reach at most: a checkpoint far behind everything happening now \
         must not keep every later reuse recorded forever"
    );

    drop(rolling);
    drop(anchor);
    let with_anchor = map.arena_len();
    let (_, without_anchor) = run(false);
    assert_within_anchors_own_reach(with_anchor.0, without_anchor.0, anchor_saved.0, "nodes");
    assert_within_anchors_own_reach(with_anchor.1, without_anchor.1, anchor_saved.1, "entries");
    assert_within_anchors_own_reach(with_anchor.2, without_anchor.2, anchor_saved.2, "children");
}
