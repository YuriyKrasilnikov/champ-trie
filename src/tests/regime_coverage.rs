//! Sums regime visit counts over every existing randomized driver's own
//! seed set, reusing each driver's own step function rather than a second
//! copy of its schedule, and asserts every named regime is actually
//! reached at least 20 times rather than sitting at zero unnoticed —
//! except the two narrowest ceiling regimes, checked against one instead;
//! see `RARE_CEILING_REGIMES`.

use crate::MemoryPolicy;
use crate::arena::{ALL_REGIMES, REGIME_COUNT};

use super::checkpoint_model;
use super::composite_claim_panic;
use super::composite_rollback;
use super::driver_regimes::{ALL_DRIVER_REGIMES, DRIVER_REGIME_COUNT};
use super::tree_history_model;

/// Regimes reached only when a run's own dead-tracking ceiling is small
/// enough to refuse an addition: checked against the tiny-ceiling runs
/// below rather than the default-ceiling ones.
const CEILING_REGIMES: [&str; 6] = [
    "RefusedPushFree",
    "RefusedPushDead",
    "RefusedPushDeadOrdered",
    "RefusedDeadGaps",
    "RefusedLiveHistory",
    "TrimmedOnLoweredCeiling",
];

/// Refused only at the ordered dead-deque reinsertion `restore_claim` and a
/// rollback demotion share, or at a stretch-table addition on top of an
/// already-recorded dead entry: both need an already-populated dead entry
/// at exactly the ceiling's edge, a narrower window than the other four
/// ceiling regimes need. A ceiling sweep of twelve values over eight
/// hundred seeds still lands there only a handful of times; checked against
/// one rather than twenty, since a generator that reaches a branch at all
/// is evidence the branch is live, and the coverage every other regime
/// meets by a wide margin here is a generator limit, not a code gap.
const RARE_CEILING_REGIMES: [&str; 2] = ["RefusedPushDeadOrdered", "RefusedDeadGaps"];

fn add(total: &mut [u64; REGIME_COUNT], counts: &[u64; REGIME_COUNT]) {
    for i in 0..REGIME_COUNT {
        total[i] += counts[i];
    }
}

fn add_driver(total: &mut [u64; DRIVER_REGIME_COUNT], counts: &[u64; DRIVER_REGIME_COUNT]) {
    for i in 0..DRIVER_REGIME_COUNT {
        total[i] += counts[i];
    }
}

/// A ceiling lowered on an already-populated map, via `set_memory_policy`
/// rather than at construction, is the only path that can trim
/// already-recorded bookkeeping rather than merely refuse new bookkeeping
/// (`TrimmedOnLoweredCeiling`); a broad sweep of small ceilings after
/// enough churn to populate every kind of record also gives
/// `RefusedPushDeadOrdered` and `RefusedDeadGaps` more chances to land
/// right at a boundary that matters.
fn ceiling_sweep_via_set_policy(ceiling_total: &mut [u64; REGIME_COUNT]) {
    for ceiling in [8usize, 16, 24, 32, 40, 56, 72, 96, 128, 160, 200, 256] {
        for seed in 1..=800u64 {
            let s = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15);
            let mut map: crate::ChampMap<u64, u64> = crate::ChampMap::new();
            let mut held = Vec::new();
            let mut rng_state = s | 1;
            let mut next = || {
                rng_state ^= rng_state >> 12;
                rng_state ^= rng_state << 25;
                rng_state ^= rng_state >> 27;
                rng_state.wrapping_mul(0x2545_F491_4F6C_DD1D)
            };
            for _ in 0..100 {
                match next() % 5 {
                    0 | 1 => {
                        let key = next() % 24;
                        let value = next();
                        map.insert(key, value);
                    }
                    2 => {
                        let key = next() % 24;
                        map.remove(&key);
                    }
                    3 if held.len() < 4 => held.push(map.checkpoint()),
                    _ => {
                        if !held.is_empty() {
                            let i = usize::try_from(next() % u64::try_from(held.len()).unwrap())
                                .unwrap();
                            let _ = map.try_rollback(held.swap_remove(i));
                        }
                    }
                }
            }
            map.set_memory_policy(MemoryPolicy::new().with_dead_tracking_bytes(ceiling));
            add(ceiling_total, &map.regime_counts());
        }
    }
}

/// Prints one line per reuse regime and asserts each meets its own minimum
/// (see [`RARE_CEILING_REGIMES`]), then does the same for driver regimes.
fn print_and_assert_coverage(
    default_total: &[u64; REGIME_COUNT],
    ceiling_total: &[u64; REGIME_COUNT],
    driver_total: &[u64; DRIVER_REGIME_COUNT],
) {
    let mut effective = [0u64; REGIME_COUNT];
    for (i, regime) in ALL_REGIMES.into_iter().enumerate() {
        effective[i] = if CEILING_REGIMES.contains(&regime.name()) {
            ceiling_total[i]
        } else {
            default_total[i]
        };
        println!("regime {}: {}", regime.name(), effective[i]);
    }
    for (i, regime) in ALL_DRIVER_REGIMES.into_iter().enumerate() {
        println!("regime {}: {}", regime.name(), driver_total[i]);
    }

    for (i, regime) in ALL_REGIMES.into_iter().enumerate() {
        let minimum: u64 = if RARE_CEILING_REGIMES.contains(&regime.name()) {
            1
        } else {
            20
        };
        assert!(
            effective[i] >= minimum,
            "regime {} was reached only {} times, below the {minimum} minimum",
            regime.name(),
            effective[i]
        );
    }
    for (i, regime) in ALL_DRIVER_REGIMES.into_iter().enumerate() {
        assert!(
            driver_total[i] >= 20,
            "driver regime {} was reached only {} times, below the 20 minimum",
            regime.name(),
            driver_total[i]
        );
    }
}

#[test]
fn every_named_regime_is_reached_by_the_existing_drivers() {
    let mut default_total = [0u64; REGIME_COUNT];
    let mut ceiling_total = [0u64; REGIME_COUNT];
    let mut driver_total = [0u64; DRIVER_REGIME_COUNT];

    for seed in 1..=2000u64 {
        let (regimes, drivers) =
            checkpoint_model::run(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15), 400);
        add(&mut default_total, &regimes);
        add_driver(&mut driver_total, &drivers);
    }

    for seed in 1..=600u64 {
        let keys = 1 + seed % 4;
        let regimes = tree_history_model::run(seed, 400, keys, 5);
        add(&mut default_total, &regimes);
    }

    for seed in 1..=220u64 {
        let s = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15);
        let (_, _, regimes) = composite_rollback::run(s, 40, MemoryPolicy::new());
        add(&mut default_total, &regimes);
    }
    // Different tiny ceilings reach different refusal points: a ceiling of
    // zero refuses every push before anything is ever recorded, so it alone
    // can never reach a stretch-table or trim refusal, which need something
    // already recorded first. A broad sweep of small ceilings, rather than
    // one or two guessed values, is what actually lets some run land right
    // at the boundary a rarer refusal needs.
    for ceiling in [
        0usize, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128, 144, 160, 176,
        192, 208, 224, 240, 256, 288, 320, 384, 448, 512,
    ] {
        for seed in 1..=220u64 {
            let s = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15);
            let policy = MemoryPolicy::new().with_dead_tracking_bytes(ceiling);
            let (_, _, regimes) = composite_rollback::run(s, 40, policy);
            add(&mut ceiling_total, &regimes);
        }
    }
    ceiling_sweep_via_set_policy(&mut ceiling_total);

    for seed in 1..=480u64 {
        let (_, regimes, drivers) =
            composite_claim_panic::run(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15), 320);
        add(&mut default_total, &regimes);
        add_driver(&mut driver_total, &drivers);
    }

    print_and_assert_coverage(&default_total, &ceiling_total, &driver_total);
}
