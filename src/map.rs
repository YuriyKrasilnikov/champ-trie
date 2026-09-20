//! Primary CHAMP map implementation.

use crate::adhash;
use crate::arena::ChampArena;
use crate::iter::Iter;
use crate::ops::get::get_recursive;
use crate::ops::insert::{insert_root, prepare_entry};
use crate::ops::remove::{RemoveOutcome, promote_root, remove_recursive};
use crate::store::{ChampStore, rollback_allocations_on_unwind};
use std::fmt;
use std::hash::Hash;
use std::ops;

mod bulk;
mod checkpoint;
mod equality;
mod memory;
#[cfg(test)]
mod test_support;

/// Rewindable hash map based on a CHAMP trie.
///
/// "Rewindable" — one live version with checkpoint/rollback. A mutation
/// rewrites the nodes on its route in place when no live checkpoint covers
/// their arena slots, and copies them into fresh slots when one does. Not
/// multi-version persistence: there is no cheap `Clone` of a map snapshot.
///
/// Same set of key-value pairs produces the same CHAMP shape modulo
/// full-hash collision-entry order, enabling O(1) content fingerprinting via
/// [`adhash`](Self::adhash).
///
/// # Panic safety
///
/// A mutation first prepares everything it needs — hashing, comparing and
/// cloning user values, allocating fresh nodes and blocks, and planning its
/// in-place writes — and only then applies the plan and publishes the new
/// root. If user `Hash`/`Eq`/`Clone` code or an internal invariant unwinds
/// during preparation, the plan is discarded and the allocations are rolled
/// back before the panic is resumed; the published root, length, fingerprint
/// and arena lengths remain unchanged. Applying the plan and publishing the
/// new root, length and fingerprint run no user code; an internal panic in
/// there leaves the storage half written, and every later operation of the
/// map's own contract panics instead of touching it — `len`, `is_empty`,
/// `adhash`, `Debug`, equality comparison, hashing, lookups, iteration, the
/// memory report, checkpoints, rollbacks, rebuilds and mutations alike; only
/// the diagnostic accessors `arena_len` and `has_live_checkpoints` keep
/// answering. The same holds
/// for a rollback interrupted before the entries arena's boundary is
/// committed. `insert` and `remove` drop displaced keys and values after
/// the new state is published, at the end of the same call: an entry an
/// in-place overwrite displaced, and any entries an earlier interrupted
/// cleanup left buffered. A `Drop` implementation that panics there leaves
/// the map in its new state, and the value the call returns to the caller
/// (the clone of the old value for `insert`, the removed value for
/// `remove`) is dropped while that panic unwinds — a destructor that
/// panics there as well aborts the process, as any panic during unwinding
/// does. What the drain destroys is a whole key-value pair at a time: a
/// key whose destructor panics leaves its own value to be destroyed as
/// that panic unwinds, since the two go together.
/// [`batch_extend`](Self::batch_extend) instead drains any entry an
/// earlier call's interrupted cleanup left behind as its first step, before
/// hashing, comparing or cloning a single key or value of its own batch, so
/// that leftover's destructor can never run alongside this call's own
/// prepared values on the same unwind. [`rollback`](Self::rollback) drains
/// the same buffer at the end, after its own arena truncation publishes the
/// restored state. On no path — single-key, batch or rollback — is a value
/// still waiting in the buffer destroyed while a panic unwinds: it is drained
/// one value at a time, and a destructor that panics leaves the rest in
/// place for a later call, never swept away together in bulk to keep the
/// buffer's own reserved capacity down. Before that panic resumes, the map
/// releases every other plan buffer over its retention ceiling while keeping
/// the occupied entry buffer intact.
/// [`extend_rebuild_whole_map`](Self::extend_rebuild_whole_map) hands what
/// the storage it retires still owes to the storage that takes over, so
/// the same drain owns it afterwards. That promise holds for as long as
/// the map is alive: dropping the map destroys everything it holds,
/// whatever it still owes included, in one pass.
///
/// Values an operation's own preparation still owns are not part of it.
/// Entries a batch merge holds in its own scratch, a value it has already
/// cloned, the pairs the caller's iterator argument has yet to hand over:
/// each of those is an ordinary Rust value on the stack, destroyed as the
/// panic unwinds like any other local, all of them together, and a
/// destructor that panics among them aborts the process the same way any
/// panic during unwinding does. What the map owes destructors to is what
/// it has taken into its own storage.
///
/// A user `Drop` implementation that
/// panics during a rollback is the boundary documented by
/// [`rollback`](Self::rollback): logical state remains valid, but an
/// unreachable arena suffix may remain retained.
pub struct ChampMap<K, V> {
    store: ChampArena<K, V>,
    root: Option<safe_bump::Idx<crate::node::Node<K, V>>>,
    size: usize,
    adhash: u64,
}

// ---------------------------------------------------------------------------
// Construction & accessors — no trait bounds
// ---------------------------------------------------------------------------

impl<K, V> ChampMap<K, V> {
    fn drop_displaced_protected(&mut self) {
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            self.store.drop_displaced();
        }));
        if let Err(payload) = result {
            self.store.enforce_scratch_retention();
            std::panic::resume_unwind(payload);
        }
    }

    fn finish_successful_mutation(&mut self) {
        self.drop_displaced_protected();
        self.store.enforce_scratch_retention();
    }

    /// Creates an empty map.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            store: ChampArena::new(),
            root: None,
            size: 0,
            adhash: 0,
        }
    }

    /// Returns the number of key-value pairs.
    #[must_use]
    pub fn len(&self) -> usize {
        self.store.assert_usable();
        self.size
    }

    /// Returns `true` if the map contains no entries.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.store.assert_usable();
        self.size == 0
    }

    /// Returns the current `AdHash` value.
    ///
    /// Matching `AdHash` and length is a fast probabilistic precheck for equal
    /// contents; callers that need certainty must compare entries.
    ///
    /// Each entry contributes the amount captured when its value was last
    /// stored, so the `AdHash` reflects the key-value multiset as of each
    /// insert or replace. Mutating a value in place afterwards — through a
    /// shared-mutability wrapper — is not tracked and does not update it.
    /// Compaction leaves it alone as well: a whole-map rebuild takes each
    /// entry's captured amount from the entry itself, so it publishes the
    /// fingerprint the map already held.
    #[must_use]
    pub fn adhash(&self) -> u64 {
        self.store.assert_usable();
        self.adhash
    }
}

// ---------------------------------------------------------------------------
// Read operations — K: Hash + Eq
// ---------------------------------------------------------------------------

impl<K: Hash + Eq, V> ChampMap<K, V> {
    /// Returns a reference to the value associated with `key`.
    #[must_use]
    pub fn get(&self, key: &K) -> Option<&V> {
        self.store.assert_usable();
        let root = self.root?;
        get_recursive(&self.store, root, adhash::route_hash(key), key, 0)
    }

    /// Returns `true` if the map contains the given key.
    #[must_use]
    pub fn contains_key(&self, key: &K) -> bool {
        self.store.assert_usable();
        self.get(key).is_some()
    }
}

// ---------------------------------------------------------------------------
// Write operations — K: Hash + Eq + Clone, V: Hash + Clone
// ---------------------------------------------------------------------------

impl<K: Hash + Eq + Clone, V: Hash + Clone> ChampMap<K, V> {
    /// Inserts a key-value pair into the map.
    ///
    /// Returns `None` if the key was new, or `Some(old_value)` if an existing
    /// value was replaced.
    ///
    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        let root = self.root;
        // Hashing the key and value touches no arena state, so a panic from
        // user `Hash` here has nothing to roll back; only grafting the
        // entry into the tree below can leave orphaned allocations behind.
        self.store.assert_usable();
        self.store.reserve_plan(1);
        let entry = prepare_entry(&mut self.store, key, value);
        self.store.begin_operation();
        let outcome = rollback_allocations_on_unwind(&mut self.store, |store| {
            insert_root(store, root, entry)
        });
        let replaced = outcome.old_value.is_some();
        // The clone prepared for the caller waits in the adapter: an
        // internal failure inside the window must not drop it.
        self.store.park(outcome.old_value);
        self.store.commit();
        self.root = Some(outcome.node);
        self.adhash = self.adhash.wrapping_add(outcome.adhash_delta);
        {
            let t = self.store.tracer_mut();
            t.update_root();
            t.update_adhash();
        }
        if !replaced {
            self.size += 1;
        }
        self.store.end_write();
        let old_value = self.store.unpark();
        self.finish_successful_mutation();
        old_value
    }

    /// Removes a key from the map. Returns the removed value, or `None` if
    /// the key was not present.
    pub fn remove(&mut self, key: &K) -> Option<V> {
        self.store.assert_usable();
        let Some(root) = self.root else {
            self.finish_successful_mutation();
            return None;
        };
        self.store.reserve_plan(1);
        self.store.tracer_mut().hash_key();
        let route_hash = adhash::route_hash(key);
        self.store.begin_operation();
        let removed = rollback_allocations_on_unwind(&mut self.store, |store| {
            match remove_recursive(store, root, route_hash, key, 0) {
                RemoveOutcome::NotFound => None,
                RemoveOutcome::Removed {
                    adhash_delta,
                    removed_value,
                } => {
                    // The old root never reached `patch_node`: every node
                    // and block below it is unreachable now.
                    store.mark_dead_subtree(root);
                    Some((None, adhash_delta, removed_value))
                }
                RemoveOutcome::Promoted {
                    entry_idx,
                    contribution,
                    adhash_delta,
                    removed_value,
                } => {
                    // The whole tree collapsed to one survivor; only the
                    // root may hold a single-entry node, so it is
                    // materialized here. The old root, survivor included,
                    // never reached `patch_node` either.
                    store.mark_dead_subtree(root);
                    let node = promote_root(store, entry_idx, contribution);
                    Some((Some(node), adhash_delta, removed_value))
                }
                RemoveOutcome::Replaced {
                    node,
                    adhash_delta,
                    removed_value,
                } => Some((Some(node), adhash_delta, removed_value)),
            }
        });
        let published = removed.map(|(new_root, adhash_delta, removed_value)| {
            self.store.park(Some(removed_value));
            (new_root, adhash_delta)
        });
        self.store.commit();
        if let Some((new_root, adhash_delta)) = published {
            self.root = new_root;
            self.size -= 1;
            self.adhash = self.adhash.wrapping_sub(adhash_delta);
            let t = self.store.tracer_mut();
            t.update_root();
            t.update_adhash();
        }
        self.store.end_write();
        let removed_value = self.store.unpark();
        self.finish_successful_mutation();
        removed_value
    }
}

// ---------------------------------------------------------------------------
// Iteration
// ---------------------------------------------------------------------------

impl<K, V> ChampMap<K, V> {
    /// Returns an iterator over `(&K, &V)` pairs.
    #[must_use]
    pub fn iter(&self) -> Iter<'_, K, V> {
        self.store.assert_usable();
        Iter::new(&self.store, self.root)
    }
}

// ---------------------------------------------------------------------------
// Trait impls
// ---------------------------------------------------------------------------

impl<K, V> Default for ChampMap<K, V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K, V> fmt::Debug for ChampMap<K, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.store.assert_usable();
        f.debug_struct("ChampMap")
            .field("len", &self.size)
            .field("adhash", &format_args!("{:#018x}", self.adhash))
            .finish_non_exhaustive()
    }
}

impl<K: Hash + Eq + Clone, V: Hash + Clone> Extend<(K, V)> for ChampMap<K, V> {
    /// Extends the map through [`insert`](ChampMap::insert) for one pair and
    /// [`batch_extend`](ChampMap::batch_extend) for two or more pairs.
    ///
    /// # Panics
    ///
    /// Panics where `batch_extend` does: on more than `u32::MAX` keys
    /// sharing one 64-bit hash.
    fn extend<I: IntoIterator<Item = (K, V)>>(&mut self, iter: I) {
        self.store.assert_usable();
        let mut iter = iter.into_iter();
        let Some(first) = iter.next() else {
            self.finish_successful_mutation();
            return;
        };
        let Some(second) = iter.next() else {
            self.insert(first.0, first.1);
            return;
        };
        self.batch_extend(
            std::iter::once(first)
                .chain(std::iter::once(second))
                .chain(iter),
        );
    }
}

impl<K: Hash + Eq + Clone, V: Hash + Clone> FromIterator<(K, V)> for ChampMap<K, V> {
    /// Builds a map through [`build_from_iter`](ChampMap::build_from_iter).
    ///
    /// # Panics
    ///
    /// Panics where `build_from_iter` does: on more than `u32::MAX` of the
    /// keys it is given sharing one 64-bit hash.
    fn from_iter<I: IntoIterator<Item = (K, V)>>(iter: I) -> Self {
        Self::build_from_iter(iter)
    }
}

impl<K: Hash + Eq, V> ops::Index<&K> for ChampMap<K, V> {
    type Output = V;

    fn index(&self, key: &K) -> &V {
        self.get(key).expect("key not found")
    }
}

impl<'a, K, V> IntoIterator for &'a ChampMap<K, V> {
    type Item = (&'a K, &'a V);
    type IntoIter = Iter<'a, K, V>;

    fn into_iter(self) -> Iter<'a, K, V> {
        self.iter()
    }
}
