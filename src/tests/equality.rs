//! Content equality and hash consistency for `ChampMap` and `ChampMapSync`.

use std::cell::Cell;
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

use crate::{ChampMap, ChampMapSync};

fn hash_of<T: Hash>(value: &T) -> u64 {
    let mut hasher = DefaultHasher::new();
    value.hash(&mut hasher);
    hasher.finish()
}

/// A value whose `Eq` and `Hash` read a `Cell`, so mutating it in place
/// through a shared reference changes what those observe without the map
/// ever being told.
#[derive(Clone, Debug)]
struct CellValue(Cell<u64>);

impl PartialEq for CellValue {
    fn eq(&self, other: &Self) -> bool {
        self.0.get() == other.0.get()
    }
}

impl Eq for CellValue {}

impl Hash for CellValue {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.get().hash(state);
    }
}

/// Mutating a stored value's `Eq`/`Hash`-observed state in place, through
/// shared mutability, while it is in the map is a logic error whose result
/// is documented as unspecified: the map adds no undefined behavior of its
/// own, and a panic raised by the value's `Eq` or `Hash` propagates to the
/// caller. The map itself stays usable, and it never breaks the one
/// guarantee `PartialEq` and `Hash` must keep together: whenever two maps
/// compare equal, they hash equally too.
#[test]
fn mutating_a_stored_value_in_place_leaves_the_map_usable() {
    let mut a: ChampMap<u64, CellValue> = ChampMap::new();
    let mut b: ChampMap<u64, CellValue> = ChampMap::new();
    a.insert(1, CellValue(Cell::new(10)));
    b.insert(1, CellValue(Cell::new(20)));

    a.get(&1).unwrap().0.set(20);

    assert_eq!(a.len(), 1);
    assert_eq!(b.len(), 1);
    assert_eq!(a.get(&1).unwrap().0.get(), 20);
    // The comparison result itself is unspecified here (the map's stored
    // fingerprint no longer matches the mutated value), so this does not
    // assert `a == b` or `a != b` — only that whichever it reports, hashing
    // agrees with it.
    if a == b {
        assert_eq!(hash_of(&a), hash_of(&b));
    }
}

#[test]
fn content_equal_across_three_histories() {
    let by_forward_build = ChampMap::build_from_iter([(1_u64, 10_u64), (2, 20), (3, 30)]);
    let by_reverse_build = ChampMap::build_from_iter([(3_u64, 30_u64), (2, 20), (1, 10)]);

    let mut by_rollback = ChampMap::new();
    by_rollback.insert(1_u64, 10_u64);
    by_rollback.insert(2, 20);
    by_rollback.insert(3, 30);
    let checkpoint = by_rollback.checkpoint();
    by_rollback.insert(4, 40);
    by_rollback.rollback(checkpoint);

    assert_eq!(by_forward_build, by_reverse_build);
    assert_eq!(by_forward_build, by_rollback);
    assert_eq!(by_reverse_build, by_rollback);

    assert_eq!(hash_of(&by_forward_build), hash_of(&by_reverse_build));
    assert_eq!(hash_of(&by_forward_build), hash_of(&by_rollback));
}

#[test]
fn one_differing_value_makes_maps_unequal() {
    let a = ChampMap::build_from_iter([(1_u64, 10_u64), (2, 20)]);
    let b = ChampMap::build_from_iter([(1_u64, 10_u64), (2, 21)]);
    assert_ne!(a, b);
}

#[test]
fn eq_is_reflexive_after_a_rollback() {
    let mut map = ChampMap::build_from_iter([(1_u64, 10_u64)]);
    let checkpoint = map.checkpoint();
    map.insert(2, 20);
    map.rollback(checkpoint);
    assert!(map.eq(&map));
}

#[test]
fn sync_facade_content_equal_across_orders() {
    let a: ChampMapSync<u64, u64> = ChampMapSync::build_from_iter([(1, 10), (2, 20)]);
    let b: ChampMapSync<u64, u64> = ChampMapSync::build_from_iter([(2, 20), (1, 10)]);
    assert_eq!(a, b);
    assert_eq!(hash_of(&a), hash_of(&b));
}

#[test]
fn sync_facade_one_differing_value_makes_maps_unequal() {
    let a: ChampMapSync<u64, u64> = ChampMapSync::build_from_iter([(1, 10)]);
    let b: ChampMapSync<u64, u64> = ChampMapSync::build_from_iter([(1, 11)]);
    assert_ne!(a, b);
}
