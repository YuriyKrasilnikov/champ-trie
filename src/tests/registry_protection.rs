//! `Registry::protection_at`'s cost against the number of held checkpoints:
//! a late-allocated node's position is reached only by the newest of many
//! held checkpoints, taken at strictly increasing arena lengths. The
//! by-length index answers this with one range probe, so settling such a
//! death touches no registry record at all — `registry_visits()`, which
//! `release` and rollback still advance, stays flat regardless of H — while
//! `registry_protection_probes()`, the number of `protection_at` calls the
//! settlement makes, is nonzero at every H: a witness distinct from
//! `registry_visits()`, which `protection_at` does not touch at all.

use crate::ChampMap;

const HELD: [usize; 4] = [1, 1_000, 10_000, 100_000];

/// A single key's node, protected by only the newest of `H` held
/// checkpoints.
#[test]
fn a_single_late_block_s_death_touches_no_registry_record() {
    for &count in &HELD {
        let mut map: ChampMap<u64, u64> = ChampMap::new();
        let mut held = Vec::with_capacity(count);
        for step in 0..count {
            map.insert(u64::try_from(step).expect("HELD fits u64"), 0);
            if step + 1 == count {
                // This key's node exists only from here on: every earlier
                // checkpoint's saved length falls short of its position, and
                // only the one taken right after it reaches that far.
                map.insert(u64::MAX, 0);
            }
            held.push(map.checkpoint());
        }

        let before_visited = map.registry_visits();
        let before_probes = map.registry_protection_probes();
        map.insert(u64::MAX, 1);
        let visited = map.registry_visits() - before_visited;
        let probes = map.registry_protection_probes() - before_probes;

        eprintln!("single_late_block H={count} visited={visited} probes={probes}");
        assert_eq!(
            visited, 0,
            "H={count}: settling this death must not walk any registry record"
        );
        assert!(
            probes > 0,
            "H={count}: settling this death must probe protection_at at least once"
        );
        drop(held);
    }
}

/// A batch overwriting 32 keys whose nodes are all protected by only the
/// newest of `H` held checkpoints.
#[test]
fn a_batch_of_32_late_blocks_dying_touches_no_registry_record() {
    for &count in &HELD {
        let mut map: ChampMap<u64, u64> = ChampMap::new();
        let mut held = Vec::with_capacity(count);
        let late_keys: Vec<u64> = (0..32).map(|i| u64::MAX - i).collect();
        for step in 0..count {
            map.insert(u64::try_from(step).expect("HELD fits u64"), 0);
            if step + 1 == count {
                map.extend(late_keys.iter().map(|&k| (k, 0)));
            }
            held.push(map.checkpoint());
        }

        let before_visited = map.registry_visits();
        let before_probes = map.registry_protection_probes();
        map.batch_extend(late_keys.iter().map(|&k| (k, 1)));
        let visited = map.registry_visits() - before_visited;
        let probes = map.registry_protection_probes() - before_probes;

        eprintln!("batch32_late_blocks H={count} visited={visited} probes={probes}");
        assert_eq!(
            visited, 0,
            "H={count}: settling these 32 deaths must not walk any registry record"
        );
        assert!(
            probes > 0,
            "H={count}: settling these 32 deaths must probe protection_at at least once"
        );
        drop(held);
    }
}
