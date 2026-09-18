//! `Registry::protection_at`'s cost against the number of held checkpoints:
//! a late-allocated node's position is reached only by the newest of many
//! held checkpoints, taken at strictly increasing arena lengths. The
//! by-length index answers this with one range probe, so settling such a
//! death touches no registry record at all — `registry_visits()`, which
//! `release` and rollback still advance, stays flat regardless of H — while
//! `registry_protection_probes()`, the number of `protection_at` calls the
//! settlement makes, is nonzero at every H: a witness distinct from
//! `registry_visits()`, which `protection_at` does not touch at all.

use crate::registry::Registry;
use crate::{ArenaCounts, ChampMap, CheckpointArena};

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

/// Three held checkpoints of nondecreasing node length: `a` short, `b` long
/// enough to cover the probed position, `c` longer still and newest. A
/// two-step query for that position, floored at `c`'s own sequence number,
/// reads `c` as the floor in its first lock acquisition; releasing `c`
/// before the second acquisition leaves `b` as the newest still held, so
/// the two-step answer names a floor above its own newest — `first` above
/// `last` — a shape the one-lock `protection_at_or_after` can never
/// produce, since it reads both from one unchanging held set.
#[test]
fn a_release_between_a_two_step_querys_two_reads_can_put_first_above_last() {
    let registry = Registry::new();
    let a = registry.register(ArenaCounts {
        nodes: 1,
        entries: 0,
        children: 0,
    });
    let b = registry.register(ArenaCounts {
        nodes: 10,
        entries: 0,
        children: 0,
    });
    let c = registry.register(ArenaCounts {
        nodes: 20,
        entries: 0,
        children: 0,
    });

    let folded = registry.protection_at_or_after(CheckpointArena::Nodes, 5, c.seq());
    let (folded_first, folded_last, _) = folded.expect("b covers the probed position");
    assert!(
        folded_first <= folded_last,
        "one lock acquisition must never put first ({folded_first:?}) above \
         last ({folded_last:?})"
    );

    let two_step =
        registry.protection_at_or_after_two_step(CheckpointArena::Nodes, 5, c.seq(), || {
            registry.release(c);
        });
    let (first, last, _) = two_step.expect("b still covers the probed position");
    assert!(
        first > last,
        "a release between the two reads must be able to put first ({first:?}) \
         above last ({last:?})"
    );
    assert_eq!(
        last,
        b.seq(),
        "b is the newest checkpoint the second read still finds held"
    );

    registry.release(b);
    registry.release(a);
}
