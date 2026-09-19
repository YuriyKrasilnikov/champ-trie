//! Content equality and hashing of a [`ChampMap`].

use std::hash::{Hash, Hasher};

use super::ChampMap;

/// Two maps are equal when they have the same length, the same content
/// fingerprint and every key of one maps to an equal value in the other.
/// Each entry's share of the fingerprint is captured when its value was last
/// inserted or replaced. Changing, while a value is in the map, anything
/// that value's own `Eq` or `Hash` observes is a logic error, exactly as the
/// standard library documents for the keys of its own maps: the result of
/// `eq` and `hash` on such a map is unspecified. The map adds no undefined
/// behavior of its own: a panic raised by the key's or value's `Eq` or
/// `Hash` propagates to the caller, and `eq` and `hash` leave the map
/// unchanged. Insertion order, checkpoints and rollbacks play no part; a
/// length or fingerprint mismatch short-circuits before any key is looked
/// up.
impl<K: Hash + Eq, V: Hash + Eq> PartialEq for ChampMap<K, V> {
    fn eq(&self, other: &Self) -> bool {
        self.len() == other.len()
            && self.adhash() == other.adhash()
            && self
                .iter()
                .all(|(key, value)| other.get(key) == Some(value))
    }
}

/// `V: Eq` makes value comparison itself an equivalence relation, so content
/// equality over `ChampMap` is reflexive, symmetric and transitive.
impl<K: Hash + Eq, V: Hash + Eq> Eq for ChampMap<K, V> {}

/// Hashes the map's content fingerprint together with its length, so two
/// maps that compare equal under [`PartialEq`] always hash equally. The
/// fingerprint is the same value [`adhash`](Self::adhash) returns, so two
/// unequal maps may still land in the same hash bucket at the rate that
/// fingerprint's own collisions occur.
impl<K: Hash + Eq, V: Hash + Eq> Hash for ChampMap<K, V> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.adhash().hash(state);
        self.len().hash(state);
    }
}
