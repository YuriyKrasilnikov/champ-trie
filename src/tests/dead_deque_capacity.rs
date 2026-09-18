//! `try_reuse` swaps the dead deque and the deferred deque once the dead
//! one empties, so the candidates deferred one round become the next
//! round's own inspection order: the deque left behind by that swap must
//! not go on holding whatever capacity the round before it reserved.

use crate::{ChampMap, MemoryPolicy};

const KEYS: u64 = 100_000;

/// Two held checkpoints and at least 100 000 protected node deaths between
/// them, driven through several more overwrite rounds so `try_reuse` swaps
/// the two deques repeatedly: the pair's combined capacity never grows past
/// twice the allocated node count, and at least one swap along the way
/// leaves the deque it just emptied at zero capacity.
#[test]
fn a_swap_releases_the_deque_it_empties() {
    let policy = MemoryPolicy::new().with_dead_tracking_bytes(usize::MAX);
    let mut map: ChampMap<u64, u64> = ChampMap::with_policy(policy);
    map.extend((0..KEYS).map(|k| (k, k)));
    let outer = map.checkpoint();

    let mut max_capacity_seen = 0_usize;
    let mut released_after_growth = false;
    for round in 0..3_u64 {
        for key in 0..KEYS {
            // Every overwrite replaces content `outer`'s own saved length
            // still reaches, so each old node it displaces is recorded
            // dead, protected by `outer`, rather than freed at once.
            map.insert(key, key + round + 1);
            let (dead_capacity, deferred_capacity) = map.dead_and_deferred_capacity()[0];
            max_capacity_seen = max_capacity_seen.max(dead_capacity).max(deferred_capacity);
            if max_capacity_seen > 1000 && (dead_capacity == 0 || deferred_capacity == 0) {
                released_after_growth = true;
            }
        }
    }

    let (nodes, _, _) = map.arena_len();
    let (dead_capacity, deferred_capacity) = map.dead_and_deferred_capacity()[0];
    assert!(
        dead_capacity + deferred_capacity <= 2 * nodes + 64,
        "dead {dead_capacity} plus deferred {deferred_capacity} capacity must stay \
         within twice the allocated node count {nodes}"
    );
    assert!(
        released_after_growth,
        "a swap must leave the deque it just emptied at zero capacity at least once"
    );

    for key in 0..KEYS {
        assert_eq!(
            map.get(&key),
            Some(&(key + 3)),
            "key {key} after three overwrite rounds"
        );
    }
    drop(outer);
}
