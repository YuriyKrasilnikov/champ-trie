//! Collision buckets — canonicity modulo bucket order.

use crate::ChampMap;

use super::support::{Collider, collider_multiset, insert_loop, witnesses};

/// Full-hash collision bucket built in three insertion orders plus one bulk
/// build: the `iter()` sequences legitimately differ (bucket order is
/// insertion history), yet structural bytes, `adhash`, and `len` agree because
/// the structural encoder sorts collision-bucket fingerprints.
#[test]
fn collision_bucket_insertion_orders_share_structure() {
    let first = Collider::new(1, 0x0C01_11DE);
    let second = Collider::new(2, 0x0C01_11DE);
    let third = Collider::new(3, 0x0C01_11DE);
    let lone = Collider::new(9, 0x0000_5010);
    let value_of = |key: &Collider| u64::from(key.id) * 100;
    let pairs_in = |order: &[&Collider]| -> Vec<(Collider, u64)> {
        let mut pairs: Vec<(Collider, u64)> = order
            .iter()
            .map(|key| ((*key).clone(), value_of(key)))
            .collect();
        pairs.push((lone.clone(), 900));
        pairs
    };

    let reference = insert_loop(&pairs_in(&[&first, &second, &third]));
    let permuted = insert_loop(&pairs_in(&[&third, &first, &second]));
    let bulk = ChampMap::build_from_iter(pairs_in(&[&second, &third, &first]));

    let expected = witnesses(&reference);
    for (label, map) in [
        ("permuted collider order", &permuted),
        ("bulk collider build", &bulk),
    ] {
        let actual = witnesses(map);
        assert_eq!(actual.len, expected.len, "{label}: len diverged");
        assert_eq!(actual.adhash, expected.adhash, "{label}: adhash diverged");
        assert_eq!(
            collider_multiset(map),
            collider_multiset(&reference),
            "{label}: entry multiset diverged"
        );
        assert_eq!(
            actual.structural, expected.structural,
            "{label}: structural bytes diverged"
        );
    }

    // The histories really produce different bucket orders, so the structural
    // equality above comes from normalization rather than identical history.
    assert_ne!(expected.entries, witnesses(&permuted).entries);
}
