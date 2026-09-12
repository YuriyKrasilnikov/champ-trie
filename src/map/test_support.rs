//! Test-only accessors into a [`ChampMap`]'s internals: counters, structural
//! encodings and plan bookkeeping no production caller needs.

use std::hash::Hash;

use crate::arena::CommandKind;
use crate::ops::get::{LookupWork, contains_collision_node, get_recursive_with_work};
use crate::ops::trace::TraceCounters;
use crate::store::ChampStore;
use crate::{adhash, ops};

use super::ChampMap;

impl<K, V> ChampMap<K, V> {
    /// Returns test-only operation counters.
    #[must_use]
    pub(crate) fn tracer(&self) -> &TraceCounters {
        self.store.tracer()
    }

    /// Returns mutable test-only operation counters.
    pub(crate) fn tracer_mut(&mut self) -> &mut TraceCounters {
        self.store.tracer_mut()
    }

    /// Returns the number of displaced entries not yet dropped.
    pub(crate) const fn displaced_len(&self) -> usize {
        self.store.displaced_len()
    }

    /// Returns the kinds of commands applied so far in the write window this
    /// map's storage currently has open, in application order.
    pub(crate) fn applied(&self) -> &[CommandKind] {
        self.store.applied()
    }

    /// Returns the bytes retained by the plan's four typed buffers.
    pub(crate) const fn plan_capacity_bytes(&self) -> usize {
        self.store.plan_capacity_bytes()
    }

    /// Returns the bytes retained by every scratch buffer the memory policy
    /// governs.
    pub(crate) fn scratch_capacity_bytes(&self) -> usize {
        self.store.scratch_capacity_bytes()
    }
}

impl<K: Hash + Eq, V> ChampMap<K, V> {
    /// Returns the lookup result together with the exact structural work from
    /// the same traversal used by [`get`](ChampMap::get).
    pub(crate) fn get_with_lookup_work(&self, key: &K) -> (Option<&V>, LookupWork) {
        let Some(root) = self.root else {
            return (None, LookupWork::default());
        };
        get_recursive_with_work(&self.store, root, adhash::route_hash(key), key, 0)
    }

    #[must_use]
    pub(crate) fn has_full_hash_collision(&self) -> bool {
        self.root
            .is_some_and(|root| contains_collision_node(&self.store, root))
    }
}

impl<K: Hash, V: Hash> ChampMap<K, V> {
    /// Encodes the live tree for exact comparisons inside the test suite.
    #[must_use]
    pub(crate) fn structural_bytes(&self) -> Vec<u8> {
        ops::fingerprint::structural_bytes(&self.store, self.root)
    }

    /// Hashes the test-only structural encoding.
    pub(crate) fn structural_digest(&self) -> u64 {
        ops::fingerprint::structural_digest(&self.store, self.root)
    }
}
