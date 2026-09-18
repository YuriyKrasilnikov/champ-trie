//! A position a rollback revives, then loses again, must stay exactly
//! accounted for by a later rollback to an even earlier checkpoint — one
//! whose own version never reached it in the first place.

use crate::ChampMap;

/// Every arena's allocated count must split exactly into live plus
/// reusable, with nothing stranded: allocated but counted in neither.
fn assert_nothing_stranded(map: &ChampMap<u64, u64>, key: u64) {
    let report = map.memory_report();
    let (nodes, entries, children) = map.arena_len();
    assert_eq!(
        report.live.nodes + report.reusable.nodes,
        nodes,
        "key {key}: nodes: live plus reusable must equal allocated"
    );
    assert_eq!(
        report.live.entries + report.reusable.entries,
        entries,
        "key {key}: entries: live plus reusable must equal allocated"
    );
    assert_eq!(
        report.live.children + report.reusable.children,
        children,
        "key {key}: children: live plus reusable must equal allocated"
    );
}

/// Inserts `key`, checkpoints (`a`), removes it — dying for the first
/// time — checkpoints again (`b`, right after that death, reaching none of
/// what came before it), rolls back to `a` (reviving the removed node),
/// removes it again — dying a second time — then rolls back to `b`: `b`'s
/// own version predates the revival entirely, so it must find the position
/// dead, not resurrect content its own root never held.
fn run(key: u64, value: u64) {
    let mut map: ChampMap<u64, u64> = ChampMap::new();
    map.insert(key, value);
    let a = map.checkpoint();
    map.remove(&key);
    let b = map.checkpoint();
    map.rollback(a.clone());
    map.remove(&key);
    map.rollback(b.clone());
    assert_nothing_stranded(&map, key);
    drop(a);
    drop(b);
}

#[test]
fn a_position_revived_then_dead_again_leaves_nothing_stranded_under_an_earlier_checkpoint() {
    for round in 0..200_u64 {
        run(round, round.wrapping_mul(7) + 1);
    }
}
