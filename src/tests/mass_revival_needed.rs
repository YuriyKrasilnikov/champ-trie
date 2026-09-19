//! `promote_suffix` must not insert a live-history record for a revived
//! position nothing needs: two groups of keys each die once unprotected,
//! then get reused under their own checkpoint — so each group's revived
//! record would carry that checkpoint's own `live_from`, two distinct
//! values — before dying again under `target`, the only checkpoint held
//! at the final rollback. Neither group's `live_from` predates anything
//! still held, and neither carries a stretch, so a rollback to `target`
//! must not record either one, however many distinct `live_from` values
//! a mass revival spans.

use crate::{ChampMap, MemoryPolicy};

const GROUP: u64 = 6_000;
const KEYS: u64 = 2 * GROUP;

#[test]
fn a_mass_revival_with_nothing_needed_records_no_live_history() {
    let policy = MemoryPolicy::new().with_dead_tracking_bytes(usize::MAX);
    let mut map: ChampMap<u64, u64> = ChampMap::with_policy(policy);
    map.extend((0..KEYS).map(|k| (k, k)));

    // Every key dies once, protected only by `warm`; releasing it leaves
    // every one of those deaths unprotected and reusable.
    let warm = map.checkpoint();
    for key in 0..KEYS {
        map.insert(key, key + 1);
    }
    drop(warm);

    // The first group reuses those free positions and settles under
    // `group_a`'s own `live_from`.
    let group_a = map.checkpoint();
    for key in 0..GROUP {
        map.insert(key, key + 2);
    }
    drop(group_a);

    // The second group settles under `group_b`'s own, later `live_from`.
    let group_b = map.checkpoint();
    for key in GROUP..KEYS {
        map.insert(key, key + 2);
    }
    drop(group_b);

    // `target`, registered after both groups settled, is the only
    // checkpoint held once both die again below, protected by it alone.
    let target = map.checkpoint();
    for key in 0..KEYS {
        map.insert(key, key + 3);
    }

    let protected = map.memory_report().dead().entries;
    assert!(
        protected >= 10_000,
        "this workload must protect at least 10 000 dead entries for the \
         bound below to mean anything; got {protected}"
    );

    map.rollback(target);

    let live_history = map.live_history_len();
    assert_eq!(
        live_history,
        (0, 0, 0),
        "target is the only checkpoint held, and it predates both \
         groups' own live_from, so neither revived record is needed; \
         got {live_history:?}"
    );
    let evictions = map.budget_evictions();
    assert_eq!(evictions, (0, 0, 0));

    let report = map.memory_report();
    let (nodes, entries, children) = map.arena_len();
    assert_eq!(
        report.live.nodes + report.reusable.nodes,
        nodes,
        "nodes: live plus reusable must equal allocated"
    );
    assert_eq!(
        report.live.entries + report.reusable.entries,
        entries,
        "entries: live plus reusable must equal allocated"
    );
    assert_eq!(
        report.live.children + report.reusable.children,
        children,
        "children: live plus reusable must equal allocated"
    );

    for key in 0..KEYS {
        assert_eq!(map.get(&key), Some(&(key + 2)), "key {key} after rollback");
    }
}
