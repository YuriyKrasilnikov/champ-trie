//! Every path against the insert loop over an exhaustively enumerated
//! domain of colliding and plain keys.

use super::support::{Collider, assert_paths_match_insert_loop};

/// Forced hash shared by the four-member collision group.
const GROUP_ONE: u64 = 0x0B01_0000;
/// Forced hash shared by the two-member collision group.
const GROUP_TWO: u64 = 0x0B02_0000;

/// Batch length the dev profile enumerates exhaustively.
const BATCH_LEN: usize = 3;
/// Batch length the release-only run enumerates exhaustively.
const DEEP_BATCH_LEN: usize = 4;

/// Four ids on one forced hash, two on a second, two keys with hashes of
/// their own.
fn domain() -> Vec<Collider> {
    vec![
        Collider::new(1, GROUP_ONE),
        Collider::new(2, GROUP_ONE),
        Collider::new(3, GROUP_ONE),
        Collider::new(4, GROUP_ONE),
        Collider::new(5, GROUP_TWO),
        Collider::new(6, GROUP_TWO),
        Collider::new(7, 0x0707_0000),
        Collider::new(8, 0x0808_0000),
    ]
}

/// The base shapes a batch can land on: nothing, a lone inline member of the
/// large group, a collision node of two, one of three, and a base that holds
/// both groups and both plain keys.
fn bases() -> Vec<Vec<(Collider, u64)>> {
    let key = |index: usize| domain()[index].clone();
    let pair = |index: usize| {
        (
            key(index),
            u64::try_from(index).expect("index fits u64") + 10,
        )
    };
    vec![
        Vec::new(),
        vec![pair(0), pair(6)],
        vec![pair(0), pair(1)],
        vec![pair(0), pair(1), pair(2)],
        vec![pair(0), pair(1), pair(4), pair(6), pair(7)],
    ]
}

/// Distinct value for the occurrence at `position` of a batch, so that a
/// repeated key is distinguishable at every one of its occurrences.
fn value_at(position: usize) -> u64 {
    1_000 + u64::try_from(position).expect("batch position fits u64")
}

/// Enumerates every batch sequence of length `1..=max_len` over the domain
/// against every base shape, and returns how many (base, batch) cases ran.
fn enumerate_batches(max_len: usize) -> usize {
    let domain = domain();
    let width = domain.len();
    let bases = bases();
    let mut cases = 0_usize;
    for base in &bases {
        for len in 1..=max_len {
            for code in 0..width.pow(u32::try_from(len).expect("batch length fits u32")) {
                let mut rest = code;
                let batch: Vec<(Collider, u64)> = (0..len)
                    .map(|position| {
                        let index = rest % width;
                        rest /= width;
                        (domain[index].clone(), value_at(position))
                    })
                    .collect();
                assert_paths_match_insert_loop(base, &batch);
                cases += 1;
            }
        }
    }
    cases
}

/// Every batch of up to three keys over the domain, on every base shape.
#[test]
fn every_short_batch_over_the_domain_matches_the_insert_loop() {
    assert_eq!(enumerate_batches(BATCH_LEN), 2_920);
}

/// The same enumeration one key deeper, which reaches batches that both
/// overwrite a base collider and repeat a fresh one.
#[test]
#[ignore = "release-only, exhaustive over 23400 base-batch pairs"]
fn every_four_key_batch_over_the_domain_matches_the_insert_loop() {
    assert_eq!(enumerate_batches(DEEP_BATCH_LEN), 23_400);
}
