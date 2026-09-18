//! A checkpoint taken and the previous one released every 1 000 inserts,
//! never rolled back, is exactly the shape `live_history` must not grow
//! without bound against: every reuse the held checkpoint's own window
//! protects settles a fresh entry, and once that checkpoint is gone the
//! entries its window's reuses left behind become exactly what
//! `live_from_index`'s front can retire — incrementally, the moment either
//! the next reuse settles or the next death happens, never waiting for a
//! rollback this workload never performs.

use crate::ChampMap;

const WINDOW: u64 = 1_000;
const WINDOWS: u64 = 100;

/// Window index ranges compared against each other: both well past the cold
/// start, where nothing has died yet, and far enough apart that a workload
/// which never retires anything shows a stark difference between them, while
/// a bounded one only grows as fast as the trie's own depth does over the
/// second half of the run.
const EARLY: std::ops::Range<usize> = 10..30;
const LATE: std::ops::Range<usize> = 80..100;

/// 100 000 inserts, a checkpoint taken and the previous one released every
/// 1 000 of them, no rollback ever: `live_history`'s node count, measured at
/// every window boundary, must not multiply from an early, already
/// representative range of windows to a much later one — it may still grow
/// somewhat, since deeper tries touch more nodes per insert, but not by
/// accumulating one entry per reuse for the rest of the run.
/// `dead_tracking_bytes` for nodes is held to the same bound, scaled by the
/// same ratio.
#[test]
fn live_history_stays_bounded_without_a_rollback() {
    let mut map: ChampMap<u64, u64> = ChampMap::new();
    let mut checkpoint = None;
    let mut live_history_nodes = Vec::new();
    let mut tracking_bytes_nodes = Vec::new();

    for key in 0..(WINDOW * WINDOWS) {
        if key % WINDOW == 0 {
            checkpoint = Some(map.checkpoint());
            let (nodes, _, _) = map.live_history_len();
            live_history_nodes.push(nodes);
            tracking_bytes_nodes.push(map.memory_report().dead_tracking_bytes.nodes);
        }
        map.insert(key, key);
    }
    drop(checkpoint);

    let early_max = live_history_nodes[EARLY]
        .iter()
        .copied()
        .max()
        .expect("EARLY is nonempty");
    assert!(
        early_max > 0,
        "no live_history node entries at all in windows {EARLY:?}; this \
         workload must cause reuse for the bound below to mean anything"
    );
    let late_max = live_history_nodes[LATE]
        .iter()
        .copied()
        .max()
        .expect("LATE is nonempty");
    assert!(
        late_max <= 3 * early_max,
        "live_history holds up to {late_max} node entries in windows \
         {LATE:?}, more than three times the {early_max} windows {EARLY:?} \
         reach at most: it must stay bounded by the reuses of a few \
         windows, not by how many windows have passed"
    );

    let early_bytes_max = tracking_bytes_nodes[EARLY]
        .iter()
        .copied()
        .max()
        .expect("EARLY is nonempty");
    let late_bytes_max = tracking_bytes_nodes[LATE]
        .iter()
        .copied()
        .max()
        .expect("LATE is nonempty");
    assert!(
        late_bytes_max <= 3 * early_bytes_max.max(1),
        "dead_tracking_bytes for nodes reaches {late_bytes_max} in windows \
         {LATE:?}, more than three times the {early_bytes_max} windows \
         {EARLY:?} reach at most"
    );
}
