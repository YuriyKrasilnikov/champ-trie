//! `discard_deaths_after`'s cost against how many dead entries a rollback
//! actually needs to discard, as opposed to how many an arena's dead deque
//! holds in total: a checkpoint taken before a long run of protected
//! overwrites, held throughout, keeps every one of those deaths in the dead
//! deque; repeated rollbacks to a newer checkpoint taken after them must not
//! need to look at any of those older, still-protected entries to see that
//! none of them is discarded.

use crate::{ChampMap, MemoryPolicy};

const KEYS: u64 = 100_000;

/// Two held checkpoints and at least 100 000 protected deaths between them:
/// ten rollbacks to the newer one must together visit zero dead entries.
#[test]
fn ten_rollbacks_to_a_newer_checkpoint_visit_no_older_protected_death() {
    let policy = MemoryPolicy::new().with_dead_tracking_bytes(usize::MAX);
    let mut map: ChampMap<u64, u64> = ChampMap::with_policy(policy);
    map.extend((0..KEYS).map(|k| (k, k)));
    let outer = map.checkpoint();

    // Every one of these overwrites replaces content `outer`'s own saved
    // length still reaches, so each old node and entry block it displaces
    // is recorded dead, protected by `outer`, rather than freed at once.
    for key in 0..KEYS {
        map.insert(key, key + 1);
    }
    let inner = map.checkpoint();

    let (nodes_before, entries_before, children_before) = map.dead_discard_visited();
    for _ in 0..10 {
        map.rollback(inner.clone());
    }
    let (nodes_after, entries_after, children_after) = map.dead_discard_visited();

    eprintln!(
        "ten_rollbacks_to_inner: nodes {} entries {} children {} visited",
        nodes_after - nodes_before,
        entries_after - entries_before,
        children_after - children_before
    );
    assert_eq!(
        nodes_after, nodes_before,
        "ten rollbacks to inner must not visit any older protected dead node"
    );
    assert_eq!(
        entries_after, entries_before,
        "ten rollbacks to inner must not visit any older protected dead entry block"
    );
    assert_eq!(
        children_after, children_before,
        "ten rollbacks to inner must not visit any older protected dead child block"
    );

    for key in 0..KEYS {
        assert_eq!(map.get(&key), Some(&(key + 1)), "key {key} after rollback");
    }
    drop(outer);
}
