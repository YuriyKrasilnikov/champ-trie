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

/// Builds `KEYS` keys, optionally takes and holds an `anchor` checkpoint
/// over the whole rest of the run, then runs `WINDOWS` windows of {take a
/// checkpoint, release the previous one, insert `WINDOW` new keys},
/// sampling `live_history_len` at each window boundary. Returns the samples
/// and the nodes actually allocated by the end.
fn run(anchor: bool) -> (Vec<(usize, usize, usize)>, usize) {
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
    let (nodes, _, _) = map.arena_len();
    (samples, nodes)
}

/// `KEYS` keys, an `anchor` checkpoint held for the whole run, then 300
/// windows of {checkpoint, release the previous one, 1 000 inserts}:
/// `budget_evictions` must stay zero (the default policy is generous enough
/// that nothing here should ever need it), `live_history_len` in the late
/// windows must not run away from the early ones, and the nodes actually
/// allocated must stay within reach of a run that never held the anchor at
/// all.
///
/// That last margin is wider than the anchor's own live-history cost
/// alone: every node still reachable from the anchor's own root that a
/// later window's insert copies away dies protected by the anchor for
/// good — the anchor's own saved version genuinely still needs that exact
/// content, so it can never join the free list while the anchor is held,
/// however its own bookkeeping is tracked. At this scale essentially every
/// node the anchor could ever protect ends up touched at least once, so
/// the margin below is measured, not guessed: over 900 windows, holding
/// the anchor allocates 344 643 nodes against 311 577 without it, a ratio
/// of 1.106; over these 300 windows the same shape measures 130 117
/// against 99 537, a ratio of 1.307 — the fixed, one-time cost of touching
/// the anchor's own reachable nodes amortizes over fewer insertions here.
#[test]
fn budget_evictions_stay_zero_and_live_history_tracks_the_rolling_window() {
    let mut map: ChampMap<u64, u64> = ChampMap::new();
    for key in 0..KEYS {
        map.insert(key, key);
    }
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
    let (nodes_with_anchor, _, _) = map.arena_len();
    let (_, nodes_without_anchor) = run(false);
    assert!(
        nodes_with_anchor <= nodes_without_anchor * 14 / 10,
        "holding the anchor allocated {nodes_with_anchor} nodes, more than \
         1.40x the {nodes_without_anchor} the same run allocates without \
         it — see this test's own doc for the margin this bound leaves for \
         the anchor's fixed, one-time node-touching cost"
    );
}
