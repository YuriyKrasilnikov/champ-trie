use std::cell::Cell;
use std::hash::{Hash, Hasher};
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::adhash::{entry_adhash, key_fingerprint, value_fingerprint};
use crate::{ChampMap, ChampMapSync};

/// An empty map has the zero fingerprint.
#[test]
fn empty_adhash_is_zero() {
    let map: ChampMap<String, String> = ChampMap::new();
    assert_eq!(map.adhash(), 0);
}

/// Each insertion updates the running fingerprint.
#[test]
fn incremental_insert() {
    let mut map = ChampMap::new();
    let h0 = map.adhash();

    map.insert("a", 1);
    let h1 = map.adhash();
    let expected = h0.wrapping_add(entry_adhash(key_fingerprint(&"a"), value_fingerprint(&1)));
    assert_eq!(h1, expected);

    map.insert("b", 2);
    let h2 = map.adhash();
    let expected2 = h1.wrapping_add(entry_adhash(key_fingerprint(&"b"), value_fingerprint(&2)));
    assert_eq!(h2, expected2);
}

/// Removing all inserted entries returns the fingerprint to zero.
#[test]
fn roundtrip_to_zero() {
    let mut map = ChampMap::new();
    map.insert(1, 100);
    map.insert(2, 200);
    map.insert(3, 300);
    map.remove(&1);
    map.remove(&2);
    map.remove(&3);
    assert_eq!(map.adhash(), 0);
}

/// Insertion order does not change the fingerprint.
#[test]
fn insertion_order_independent() {
    let mut m1 = ChampMap::new();
    m1.insert("x", 10);
    m1.insert("y", 20);

    let mut m2 = ChampMap::new();
    m2.insert("y", 20);
    m2.insert("x", 10);

    assert_eq!(m1.adhash(), m2.adhash());
}

/// A zero in one input position still produces a useful contribution.
#[test]
fn one_input_zero_still_mixes() {
    let fingerprint = key_fingerprint(&42_u64);
    assert_ne!(entry_adhash(fingerprint, 0), 0);
    assert_ne!(entry_adhash(0, fingerprint), 0);
}

/// Exact vectors keep both fixed mixing constants and the XOR combiner from
/// changing silently during maintenance.
#[test]
fn contribution_vectors_are_stable() {
    assert_eq!(entry_adhash(1, 0), 0x9E37_79B9_7F4A_7C15);
    assert_eq!(entry_adhash(0, 1), 0x517C_C1B7_2722_0A95);
    assert_eq!(entry_adhash(1, 1), 0xCF4B_B80E_5868_7680);
}

/// Swapping the key and value positions normally changes the contribution.
#[test]
fn mixing_not_symmetric() {
    let a = entry_adhash(key_fingerprint(&1_i32), value_fingerprint(&2_i32));
    let b = entry_adhash(key_fingerprint(&2_i32), value_fingerprint(&1_i32));
    // Very unlikely to be equal with different seeds.
    assert_ne!(a, b);
}

/// Key hashing is one user-code observation fanned out into two independent
/// domains. Calling `finish` from the user implementation also exercises the
/// neutral control stream.
#[derive(Clone)]
struct FinishAwareKey {
    id: u64,
    calls: Rc<Cell<u64>>,
}

impl PartialEq for FinishAwareKey {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}

impl Eq for FinishAwareKey {}

impl Hash for FinishAwareKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.calls.set(self.calls.get() + 1);
        self.id.hash(state);
        state.finish().hash(state);
    }
}

#[test]
fn key_route_and_content_are_observed_in_one_user_hash_invocation() {
    let calls = Rc::new(Cell::new(0));
    let key = FinishAwareKey {
        id: 17,
        calls: Rc::clone(&calls),
    };

    let observed = crate::adhash::observe_key(&key);
    assert_eq!(calls.get(), 1);
    assert_ne!(observed.route_hash, observed.fingerprint);

    assert_eq!(crate::adhash::route_hash(&key), observed.route_hash);
    assert_eq!(calls.get(), 2);
    assert_eq!(key_fingerprint(&key), observed.fingerprint);
    assert_eq!(calls.get(), 3);

    calls.set(0);
    let mut map = ChampMap::new();
    map.insert(key, 99_u64);
    assert_eq!(calls.get(), 1, "insert must invoke user key Hash once");
    #[cfg(test)]
    assert_eq!(map.tracer().hash_key, 1);
}

/// All key observations must expose the same concrete `Hasher` type to user
/// code. A legal (if unusual) `Hash` implementation may describe `H`'s type or
/// size; using separate paired and route-only adapter types would then make a
/// key's insertion route differ from its lookup route.
#[derive(Clone, PartialEq, Eq)]
struct HasherTypeSensitiveKey(u64);

impl Hash for HasherTypeSensitiveKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.hash(state);
        std::any::type_name::<H>().hash(state);
        std::mem::size_of::<H>().hash(state);
        state.finish().hash(state);
    }
}

#[test]
fn paired_and_single_key_observations_use_one_hasher_type() {
    let key = HasherTypeSensitiveKey(23);
    let observed = crate::adhash::observe_key(&key);
    assert_eq!(crate::adhash::route_hash(&key), observed.route_hash);
    assert_eq!(key_fingerprint(&key), observed.fingerprint);

    let mut map = ChampMap::new();
    map.insert(key.clone(), 101_u64);
    assert_eq!(map.get(&key), Some(&101));
    assert_eq!(map.remove(&key), Some(101));
    assert!(map.is_empty());
}

/// Bulk and batch preparation must index the route observation instead of
/// placing `K` in a second hash table. Otherwise every input invokes user
/// `Hash` more than once while `TraceCounters::hash_key` claims exactly one.
#[derive(Clone)]
struct CountedHashKey {
    id: u64,
    calls: Rc<Cell<u64>>,
}

impl PartialEq for CountedHashKey {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}

impl Eq for CountedHashKey {}

impl Hash for CountedHashKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.calls.set(self.calls.get() + 1);
        self.id.hash(state);
    }
}

#[test]
fn bulk_and_batch_hash_each_input_key_exactly_once() {
    let calls = Rc::new(Cell::new(0));
    let key = |id| CountedHashKey {
        id,
        calls: Rc::clone(&calls),
    };

    let bulk = ChampMap::build_from_iter([(key(1), 10_u64), (key(2), 20), (key(1), 11)]);
    assert_eq!(calls.get(), 3, "bulk must hash once per input item");
    assert_eq!(bulk.len(), 2);

    let mut batch = ChampMap::new();
    batch.insert(key(0), 0_u64);
    calls.set(0);
    batch.batch_extend([(key(1), 10), (key(2), 20), (key(1), 11)]);
    assert_eq!(calls.get(), 3, "batch must hash once per input item");
    assert_eq!(batch.len(), 3);
    #[cfg(test)]
    assert_eq!(batch.tracer().hash_key, 4);
}

/// Replacing a value changes the fingerprint.
#[test]
fn overwrite_changes_adhash() {
    let mut map = ChampMap::new();
    map.insert("key", 1);
    let h1 = map.adhash();
    map.insert("key", 2);
    let h2 = map.adhash();
    assert_ne!(h1, h2);
}

// ---------------------------------------------------------------------------
// Interior-mutable values — the contribution is snapshotted at store time
// ---------------------------------------------------------------------------

/// A value whose hash tracks a `Cell` mutated in place through a shared `Rc`.
#[derive(Clone)]
struct CellValue(Rc<Cell<u64>>);

impl CellValue {
    fn new(initial: u64) -> Self {
        Self(Rc::new(Cell::new(initial)))
    }

    fn set(&self, value: u64) {
        self.0.set(value);
    }
}

impl Hash for CellValue {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.get().hash(state);
    }
}

/// A value whose hash tracks an `AtomicU64` mutated through a shared `Arc`.
#[derive(Clone)]
struct AtomicValue(Arc<AtomicU64>);

impl AtomicValue {
    fn new(initial: u64) -> Self {
        Self(Arc::new(AtomicU64::new(initial)))
    }

    fn set(&self, value: u64) {
        self.0.store(value, Ordering::Relaxed);
    }
}

impl Hash for AtomicValue {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.load(Ordering::Relaxed).hash(state);
    }
}

/// Mutating a value in place after insertion leaves the map's `AdHash` on the
/// contribution captured at insert time, so removing the key returns zero.
///
/// Re-deriving the removed contribution from the mutated value instead would
/// subtract a different amount and strand a nonzero `AdHash` on an empty map.
#[test]
fn interior_value_mutation_does_not_desync_adhash() {
    let mut map = ChampMap::new();
    let value = CellValue::new(20);
    let handle = value.clone(); // shares the Rc with the stored value
    map.insert(10_u64, value);
    handle.set(999); // mutate the value now held inside the map
    assert_eq!(map.remove(&10).map(|v| v.0.get()), Some(999));
    assert!(map.is_empty());
    assert_eq!(map.adhash(), 0, "empty map must have adhash 0");
}

/// Same guarantee for the compatibility facade with an atomic-backed value.
#[test]
fn interior_value_mutation_does_not_desync_adhash_sync() {
    let mut map = ChampMapSync::new();
    let value = AtomicValue::new(20);
    let handle = value.clone();
    map.insert(10_u64, value);
    handle.set(999);
    assert_eq!(
        map.remove(&10).map(|v| v.0.load(Ordering::Relaxed)),
        Some(999)
    );
    assert!(map.is_empty());
    assert_eq!(map.adhash(), 0, "empty map must have adhash 0");
}

/// Mutate in place, replace the key with a fresh value, then remove: the
/// replacement subtracts the stored old contribution and the removal subtracts
/// the stored new one, so the fingerprint still returns exactly to zero.
#[test]
fn interior_value_mutation_then_replace_then_remove_zeroes_adhash() {
    let mut map = ChampMap::new();
    let first = CellValue::new(20);
    let handle = first.clone();
    map.insert(10_u64, first);
    handle.set(999); // mutate the value before it is replaced
    map.insert(10_u64, CellValue::new(50)); // replace
    map.remove(&10);
    assert!(map.is_empty());
    assert_eq!(map.adhash(), 0, "empty map must have adhash 0");
}

/// Replace-then-remove zeroing for the compatibility facade.
#[test]
fn interior_value_mutation_then_replace_then_remove_zeroes_adhash_sync() {
    let mut map = ChampMapSync::new();
    let first = AtomicValue::new(20);
    let handle = first.clone();
    map.insert(10_u64, first);
    handle.set(999);
    map.insert(10_u64, AtomicValue::new(50));
    map.remove(&10);
    assert!(map.is_empty());
    assert_eq!(map.adhash(), 0, "empty map must have adhash 0");
}

/// The structural fingerprint reads the live value, independent of the stored
/// contribution: a value mutated after insertion fingerprints to its current
/// content, matching a map built directly with that content.
#[test]
fn fingerprint_follows_live_value_not_stored_contribution() {
    let mut mutated = ChampMap::new();
    let value = CellValue::new(20);
    let handle = value.clone();
    mutated.insert(7_u64, value);
    handle.set(50);

    let mut direct = ChampMap::new();
    direct.insert(7_u64, CellValue::new(50));

    assert_eq!(mutated.structural_bytes(), direct.structural_bytes());
    assert_eq!(mutated.structural_digest(), direct.structural_digest());
    // The stored contributions differ, though, so the AdHash does not match.
    assert_ne!(mutated.adhash(), direct.adhash());
}
