//! A rollback that undoes a single, recent insert must not pay for the size
//! of `live_history` as a whole: an anchor held for the whole run plus a
//! rolling checkpoint over a hundred windows of a thousand fresh inserts and
//! a thousand overwrites of the same base keys builds a table with tens of
//! thousands of entries, but undoing one insert only ever needs to look at
//! what that one insert itself touched.

use crate::ChampMap;

const BASE_KEYS: u64 = 1_000;
const WINDOW: u64 = 1_000;
const WINDOWS: u64 = 100;
const VISIT_BOUND: u64 = 64;

/// Deterministic counters only: how many `live_history` entries a rollback
/// reconcile examines as candidates for demotion must grow by at most a
/// small constant per rollback undoing one insert, not with the size of the
/// table a hundred windows of churn under a held anchor built up.
#[test]
fn ten_rollbacks_each_undoing_one_insert_visit_a_small_constant_of_live_history() {
    let mut map: ChampMap<u64, u64> = ChampMap::new();
    for key in 0..BASE_KEYS {
        map.insert(key, key);
    }
    let anchor = map.checkpoint();

    let mut rolling = None;
    let mut next_key = BASE_KEYS;
    for window in 0..WINDOWS {
        rolling = Some(map.checkpoint());
        for _ in 0..WINDOW {
            map.insert(next_key, next_key);
            next_key += 1;
        }
        for key in 0..BASE_KEYS {
            map.insert(key, key + window);
        }
    }
    let (ln, le, lc) = map.live_history_len();
    let table_size = ln + le + lc;
    assert!(
        table_size > 1_000,
        "this workload must actually build a large live_history table for \
         the bound below to mean anything; got {table_size}"
    );
    let (sn, se, sc) = map.sweep_visits();
    assert!(
        sn + se + sc > 0,
        "a hundred windows of settles and deaths must have run the sweep \
         at least once"
    );

    for round in 0..10_u64 {
        let (before_n, before_e, before_c) = map.reconcile_visited();
        let checkpoint = map.checkpoint();
        map.insert(next_key, next_key);
        next_key += 1;
        map.rollback(checkpoint);
        let (after_n, after_e, after_c) = map.reconcile_visited();
        let visited = (after_n - before_n) + (after_e - before_e) + (after_c - before_c);
        assert!(
            visited <= VISIT_BOUND,
            "round {round}: undoing one insert made the reconcile examine \
             {visited} live_history entries, more than {VISIT_BOUND}, \
             against a table of {table_size} entries"
        );
    }

    drop(rolling);
    drop(anchor);
}
