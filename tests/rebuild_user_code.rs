//! What a whole-map rebuild asks of the keys and values already in the map.
//!
//! A stored entry carries the route hash and the `AdHash` contribution its
//! key and value were observed to have, so a rebuild reads them from the
//! entry: it hashes only the pairs handed to it, and the fingerprint it
//! publishes is the one the map already held.

use std::cell::Cell;
use std::hash::{Hash, Hasher};

use champ_trie::ChampMap;

thread_local! {
    /// How often `CountingKey::hash` has run on this thread.
    static KEY_HASHES: Cell<u64> = const { Cell::new(0) };
    /// Whether `ArmedKey::hash` panics when it runs.
    static ARMED: Cell<bool> = const { Cell::new(false) };
}

/// Key that counts every invocation of its own `Hash`.
#[derive(Clone, PartialEq, Eq, Debug)]
struct CountingKey(u64);

impl Hash for CountingKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        KEY_HASHES.with(|count| count.set(count.get() + 1));
        self.0.hash(state);
    }
}

/// Key whose `Hash` panics once armed.
#[derive(Clone, PartialEq, Eq, Debug)]
struct ArmedKey(u64);

impl Hash for ArmedKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        assert!(!ARMED.with(Cell::get), "a live key was hashed again");
        self.0.hash(state);
    }
}

/// Value observed by its `Hash` through a cell the holder can still write.
#[derive(Clone)]
struct MutableValue(Cell<u64>);

impl Hash for MutableValue {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.get().hash(state);
    }
}

#[test]
fn a_rebuild_that_adds_nothing_hashes_no_key() {
    let mut map: ChampMap<CountingKey, u64> =
        ChampMap::build_from_iter((0..64_u64).map(|key| (CountingKey(key), key)));
    let hashes_before = KEY_HASHES.with(Cell::get);

    map.extend_rebuild_whole_map([]);

    assert_eq!(KEY_HASHES.with(Cell::get), hashes_before);
    assert_eq!(map.len(), 64);
}

#[test]
fn a_rebuild_that_adds_nothing_completes_over_keys_that_refuse_to_hash() {
    let mut map: ChampMap<ArmedKey, u64> =
        ChampMap::build_from_iter((0..64_u64).map(|key| (ArmedKey(key), key)));
    ARMED.with(|armed| armed.set(true));

    map.extend_rebuild_whole_map([]);

    ARMED.with(|armed| armed.set(false));
    assert_eq!(map.len(), 64);
    assert_eq!(map.get(&ArmedKey(17)), Some(&17));
}

#[test]
fn a_rebuild_that_adds_nothing_publishes_the_fingerprint_the_map_held() {
    let mut map: ChampMap<u64, MutableValue> = ChampMap::new();
    map.insert(7, MutableValue(Cell::new(1)));
    let before = map.adhash();
    map.get(&7).expect("the inserted value").0.set(2);

    map.extend_rebuild_whole_map([]);

    assert_eq!(map.adhash(), before);
    assert_eq!(map.len(), 1);
}
