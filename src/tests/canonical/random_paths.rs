//! Every path against the insert loop on randomized workloads large enough
//! to leave the sort's insertion-sort threshold behind.

use super::support::{Collider, assert_paths_match_insert_loop};

/// First forced hash of the collision groups; the groups take consecutive
/// values from here, far from the hashes of the keys that collide with
/// nothing.
const GROUP_BASE: u64 = 0x00C0_0000;
/// Forced-hash offset of a key that belongs to no collision group.
const LONE_BASE: u64 = 0x1_0000_0000;
/// One in this many keys is drawn again later in the sequence, so batches
/// carry both in-batch duplicates and overwrites of base keys.
const REPEAT_ONE_IN: usize = 4;
/// Unique keys per collision group, targeted by [`group_count`].
const KEYS_PER_GROUP: usize = 64;
/// Smallest number of collision groups a workload has.
const MIN_GROUPS: usize = 4;
/// Every third key joins a collision group.
const GROUPED_ONE_IN: u32 = 3;

/// Reproducible 64-bit linear congruential source.
struct Source(u64);

impl Source {
    const fn new(seed: u64) -> Self {
        Self(seed.wrapping_mul(2_862_933_555_777_941_757).wrapping_add(7))
    }

    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0
    }

    /// Draws a value in `0..bound`.
    fn below(&mut self, bound: usize) -> usize {
        let draw = usize::try_from(self.next() >> 32).expect("32-bit draw fits usize");
        draw % bound
    }
}

/// How many collision groups a workload of `unique_keys` spreads its
/// colliding keys over, keeping each group's bucket a few dozen entries wide
/// however large the workload is.
fn group_count(unique_keys: usize) -> usize {
    (unique_keys / KEYS_PER_GROUP).max(MIN_GROUPS)
}

/// The key for `id`: every third one joins a collision group, the rest carry
/// a hash of their own.
fn key_of(id: u32, groups: usize) -> Collider {
    if id.is_multiple_of(GROUPED_ONE_IN) {
        let group = usize::try_from(id / GROUPED_ONE_IN).expect("id fits usize") % groups;
        let group = u64::try_from(group).expect("group index fits u64");
        Collider::new(id, GROUP_BASE + group)
    } else {
        Collider::new(id, LONE_BASE + u64::from(id))
    }
}

/// A shuffled sequence over `unique_keys` distinct keys with about one in
/// [`REPEAT_ONE_IN`] of them drawn a second time, every occurrence carrying a
/// value of its own.
fn workload(seed: u64, unique_keys: usize) -> Vec<(Collider, u64)> {
    let groups = group_count(unique_keys);
    let mut source = Source::new(seed);
    let mut ids: Vec<u32> = (0..unique_keys)
        .map(|id| u32::try_from(id).expect("key id fits u32"))
        .collect();
    for position in (1..ids.len()).rev() {
        let other = source.below(position + 1);
        ids.swap(position, other);
    }

    let mut pairs: Vec<(Collider, u64)> = Vec::with_capacity(unique_keys + unique_keys / 2);
    let mut drawn: Vec<u32> = Vec::with_capacity(unique_keys);
    let mut value = 0_u64;
    for id in ids {
        if !drawn.is_empty() && source.below(REPEAT_ONE_IN) == 0 {
            let repeat = drawn[source.below(drawn.len())];
            pairs.push((key_of(repeat, groups), value));
            value += 1;
        }
        pairs.push((key_of(id, groups), value));
        value += 1;
        drawn.push(id);
    }
    pairs
}

/// Splits each seed's workload into a base and a batch and runs every path
/// against the insert loop over the whole sequence.
fn assert_seeds(unique_keys: usize, seeds: u64) {
    for seed in 0..seeds {
        let pairs = workload(seed, unique_keys);
        let (base, batch) = pairs.split_at(pairs.len() / 3);
        assert_paths_match_insert_loop(base, batch);
    }
}

#[test]
fn twenty_one_key_workloads_match_the_insert_loop() {
    assert_seeds(21, 200);
}

#[test]
fn sixty_four_key_workloads_match_the_insert_loop() {
    assert_seeds(64, 200);
}

#[test]
fn thousand_key_workloads_match_the_insert_loop() {
    assert_seeds(1_000, 5);
}

#[test]
#[ignore = "release-only, twenty thousand keys through every path"]
fn twenty_thousand_key_workloads_match_the_insert_loop() {
    assert_seeds(20_000, 5);
}
