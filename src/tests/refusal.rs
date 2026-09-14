//! Whether every entry point a map exposes refuses once its storage has been
//! left unusable by an internal failure — checked once for the map and once
//! for its compatibility facade, so a fault in either one's own trait
//! implementations cannot go unnoticed.

use std::cell::Cell;
use std::collections::hash_map::DefaultHasher;
use std::fmt;
use std::hash::Hash;
use std::marker::PhantomData;
use std::ops;
use std::panic::{AssertUnwindSafe, catch_unwind};

use crate::{ChampCheckpoint, ChampMap, ChampMapSync};

/// A stable fragment of the message a map's storage panics with once an
/// internal failure has left it unusable, from `Storage::assert_usable`.
const REFUSAL_FRAGMENT: &str = "storage is unusable";

/// Runs `operation` and reports whether it panicked, regardless of payload.
///
/// For a panic that must specifically be a refusal, use [`refused`] instead.
pub fn panicked<T>(operation: impl FnOnce() -> T) -> bool {
    catch_unwind(AssertUnwindSafe(operation)).is_err()
}

/// Runs `operation` and reports whether it panicked with the message a map's
/// storage panics with once it has been left unusable, rather than with any
/// other panic.
pub fn refused<T>(operation: impl FnOnce() -> T) -> bool {
    match catch_unwind(AssertUnwindSafe(operation)) {
        Ok(_) => false,
        Err(payload) => {
            let text: Option<&str> = payload
                .downcast_ref::<&str>()
                .copied()
                .or_else(|| payload.downcast_ref::<String>().map(String::as_str));
            text.is_some_and(|text| text.contains(REFUSAL_FRAGMENT))
        }
    }
}

/// An iterable that records whether it was ever asked for its iterator, and
/// whether that iterator was ever asked for its next item.
///
/// Used to show a refused `extend` reaches neither: a caller's iterator must
/// stay untouched once the storage has already refused.
struct ExtendProbe<'a, K, V> {
    into_iter_called: &'a Cell<bool>,
    next_called: &'a Cell<bool>,
    items: PhantomData<(K, V)>,
}

impl<'a, K, V> IntoIterator for ExtendProbe<'a, K, V> {
    type Item = (K, V);
    type IntoIter = ExtendProbeIter<'a, K, V>;

    fn into_iter(self) -> Self::IntoIter {
        self.into_iter_called.set(true);
        ExtendProbeIter {
            next_called: self.next_called,
            items: PhantomData,
        }
    }
}

struct ExtendProbeIter<'a, K, V> {
    next_called: &'a Cell<bool>,
    items: PhantomData<(K, V)>,
}

impl<K, V> Iterator for ExtendProbeIter<'_, K, V> {
    type Item = (K, V);

    fn next(&mut self) -> Option<Self::Item> {
        self.next_called.set(true);
        None
    }
}

/// Exposes the [`ChampMap`] underneath a facade, so one assertion can drive
/// every operation the facade only delegates through the same map calls,
/// while the facade's own trait implementations stay reachable directly on
/// `Self` for the caller to exercise separately.
pub(in crate::tests) trait AsChampMap<K, V> {
    fn as_champ_map(&self) -> &ChampMap<K, V>;
    fn as_champ_map_mut(&mut self) -> &mut ChampMap<K, V>;
}

impl<K, V> AsChampMap<K, V> for ChampMap<K, V> {
    fn as_champ_map(&self) -> &Self {
        self
    }

    fn as_champ_map_mut(&mut self) -> &mut Self {
        self
    }
}

impl<K, V> AsChampMap<K, V> for ChampMapSync<K, V> {
    fn as_champ_map(&self) -> &ChampMap<K, V> {
        self
    }

    fn as_champ_map_mut(&mut self) -> &mut ChampMap<K, V> {
        self
    }
}

/// Every read and write a map exposes, plus the checkpoint operations that
/// only apply when a checkpoint of it exists, must refuse once its storage
/// has been left unusable. Two diagnostics are the deliberate exception:
/// `arena_len` and `has_live_checkpoints` keep answering on an unusable map,
/// since a caller needs them to inspect one that refuses everything else;
/// this asserts they do.
///
/// Generic over [`ChampMap`] and its compatibility facade [`ChampMapSync`]
/// alike: every call goes through `map` itself, so a facade's own `Debug`,
/// `Index`, `IntoIterator` and `Extend` implementations are exercised
/// directly rather than through the map underneath.
///
/// `probe` names an argument for calls that only need some key; `fresh` is
/// cloned into the writes, which build their value from `make_value`.
/// `checkpoint`, when given, is consumed by the checkpoint operations this
/// also asserts refuse.
pub fn assert_every_operation_is_refused<'k, M, K, V>(
    map: &mut M,
    probe: &'k K,
    fresh: &'k K,
    mut make_value: impl FnMut() -> V,
    checkpoint: Option<ChampCheckpoint<K, V>>,
) where
    M: AsChampMap<K, V> + fmt::Debug + Extend<(K, V)> + ops::Index<&'k K, Output = V>,
    for<'a> &'a M: IntoIterator<Item = (&'a K, &'a V)>,
    K: Hash + Eq + Clone,
    V: Hash + Clone,
{
    assert!(refused(|| map.as_champ_map().len()), "len must be refused");
    assert!(
        refused(|| map.as_champ_map().is_empty()),
        "is_empty must be refused"
    );
    assert!(
        refused(|| map.as_champ_map().adhash()),
        "adhash must be refused"
    );
    assert!(refused(|| format!("{map:?}")), "Debug must be refused");
    assert!(
        refused(|| map.as_champ_map().get(probe)),
        "get must be refused"
    );
    assert!(
        refused(|| map.as_champ_map().contains_key(probe)),
        "contains_key must be refused"
    );
    assert!(
        refused(|| map.as_champ_map().iter().count()),
        "iter must be refused"
    );
    assert!(
        refused(|| (&*map).into_iter().count()),
        "IntoIterator for a shared reference must be refused"
    );
    assert!(refused(|| &map[probe]), "Index must be refused");
    assert!(
        refused(|| map.as_champ_map().memory_report()),
        "memory_report must be refused"
    );
    assert!(
        refused(|| map.as_champ_map().checkpoint()),
        "checkpoint must be refused"
    );
    assert!(
        refused(|| map.as_champ_map_mut().insert(fresh.clone(), make_value())),
        "insert must be refused"
    );
    assert!(
        refused(|| map.as_champ_map_mut().remove(probe)),
        "remove must be refused"
    );
    assert!(
        refused(|| map
            .as_champ_map_mut()
            .batch_extend([(fresh.clone(), make_value())])),
        "batch_extend must be refused"
    );
    assert!(
        refused(|| map
            .as_champ_map_mut()
            .extend_rebuild_whole_map([(fresh.clone(), make_value())])),
        "rebuild must be refused"
    );
    assert!(
        refused(|| map.extend(std::iter::empty())),
        "extend of an empty iterator must be refused"
    );
    let into_iter_called = Cell::new(false);
    let next_called = Cell::new(false);
    let iter_probe = ExtendProbe {
        into_iter_called: &into_iter_called,
        next_called: &next_called,
        items: PhantomData,
    };
    assert!(
        refused(|| map.extend(iter_probe)),
        "extend of a nonempty iterator must be refused"
    );
    assert!(
        !into_iter_called.get(),
        "a refused extend must not call the caller's into_iter"
    );
    assert!(
        !next_called.get(),
        "a refused extend must not call the caller's next"
    );
    if let Some(cp) = checkpoint {
        assert!(
            refused(|| map.as_champ_map().validate_checkpoint(&cp)),
            "validation must be refused"
        );
        assert!(
            refused(|| map.as_champ_map_mut().rollback(cp.clone())),
            "rollback must be refused"
        );
        assert!(
            refused(|| map.as_champ_map_mut().try_rollback(cp)),
            "try_rollback must be refused"
        );
    }
    assert!(
        !panicked(|| map.as_champ_map().arena_len()),
        "arena_len must keep answering on an unusable map"
    );
    assert!(
        !panicked(|| map.as_champ_map().has_live_checkpoints()),
        "has_live_checkpoints must keep answering on an unusable map"
    );
}

/// `==`, like every other read, refuses once storage is unusable. `PartialEq`
/// needs `V: Eq`, narrower than the `V: Hash + Clone` bound shared by every
/// map [`assert_every_operation_is_refused`] exercises, so this checks the
/// property on its own rather than widening that bound onto every caller.
pub fn assert_eq_is_refused<M: PartialEq>(map: &M, other: &M) {
    assert!(refused(|| map == other), "== must be refused");
}

/// `Hash::hash`, like every other read, refuses once storage is unusable.
pub fn assert_hash_is_refused<M: Hash>(map: &M) {
    let mut hasher = DefaultHasher::new();
    assert!(refused(|| map.hash(&mut hasher)), "hash must be refused");
}
