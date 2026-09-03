//! Primary CHAMP map implementation.

use std::fmt;
use std::hash::Hash;
use std::ops;
use std::sync::{Arc, OnceLock};

use crate::ChampCheckpoint;
use crate::adhash;
use crate::arena::ChampArena;
use crate::iter::Iter;
use crate::ops::batch;
use crate::ops::bulk;
use crate::ops::get::get_recursive;
#[cfg(test)]
use crate::ops::get::{LookupWork, contains_collision_node, get_recursive_with_work};
use crate::ops::insert::{insert_root, prepare_entry};
use crate::ops::rebuild;
use crate::ops::remove::{RemoveOutcome, promote_root, remove_recursive};
#[cfg(test)]
use crate::ops::trace::TraceCounters;
use crate::store::{ChampStore, rollback_allocations_on_unwind};

/// Rewindable hash map based on a CHAMP trie.
///
/// "Rewindable" — one live version with checkpoint/rollback; interior
/// mutation uses COW path-copy into the arena. Not multi-version
/// persistence: there is no cheap `Clone` of a map snapshot.
///
/// Same set of key-value pairs produces the same CHAMP shape modulo
/// full-hash collision-entry order, enabling O(1) content fingerprinting via
/// [`adhash`](Self::adhash).
///
/// # Panic safety
///
/// Every unpublished COW mutation checkpoints the three arenas. If user
/// `Hash`/`Eq`/`Clone` code or an internal invariant unwinds, allocations from
/// that operation are rolled back before the panic is resumed; the published
/// root, length, fingerprint and arena lengths remain unchanged. A user `Drop`
/// implementation that itself panics during cleanup is the unavoidable weaker
/// boundary documented by [`rollback`](Self::rollback): logical state remains
/// valid, but an unreachable arena suffix may remain retained.
pub struct ChampMap<K, V> {
    store: ChampArena<K, V>,
    root: Option<safe_bump::Idx<crate::node::Node<K, V>>>,
    size: usize,
    adhash: u64,
    // Lazily materialized: a map that never calls `checkpoint` never pays
    // for the epoch token's heap allocation. `OnceLock` keeps the shared,
    // `&self`-taking `checkpoint` safe under concurrent callers (see
    // `sync_checkpoint_coexists_with_shared_readers`): the first caller
    // performs the one allocation and every racing caller observes the same
    // `Arc`.
    checkpoint_epoch: OnceLock<Arc<crate::CheckpointEpoch>>,
}

// ---------------------------------------------------------------------------
// Construction & accessors — no trait bounds
// ---------------------------------------------------------------------------

impl<K, V> ChampMap<K, V> {
    /// Creates an empty map.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            store: ChampArena::new(),
            root: None,
            size: 0,
            adhash: 0,
            checkpoint_epoch: OnceLock::new(),
        }
    }

    /// Returns the number of key-value pairs.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.size
    }

    /// Returns `true` if the map contains no entries.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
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
    #[must_use]
    pub const fn adhash(&self) -> u64 {
        self.adhash
    }

    /// Saves the current map state for later rollback.
    #[must_use]
    pub fn checkpoint(&self) -> ChampCheckpoint<K, V> {
        self.checkpoint_raw()
    }

    /// Saves state while recording the operation in test counters.
    #[cfg(test)]
    #[must_use]
    pub(crate) fn checkpoint_traced(&mut self) -> ChampCheckpoint<K, V> {
        self.store.tracer_mut().checkpoint_create();
        self.checkpoint_raw()
    }

    fn checkpoint_raw(&self) -> ChampCheckpoint<K, V> {
        let epoch = self
            .checkpoint_epoch
            .get_or_init(crate::new_checkpoint_epoch);
        ChampCheckpoint {
            store: self.store.checkpoint(),
            root: self.root,
            size: self.size,
            adhash: self.adhash,
            epoch: Arc::clone(epoch),
        }
    }

    /// Returns the total number of allocated items in each arena:
    /// `(nodes, entries, children)`.
    ///
    /// Includes dead COW copies — reflects true memory footprint.
    #[must_use]
    pub fn arena_len(&self) -> (usize, usize, usize) {
        self.store.arena_len()
    }

    /// Returns test-only operation counters.
    #[cfg(test)]
    #[must_use]
    pub(crate) fn tracer(&self) -> &TraceCounters {
        self.store.tracer()
    }

    /// Returns mutable test-only operation counters.
    #[cfg(test)]
    pub(crate) fn tracer_mut(&mut self) -> &mut TraceCounters {
        self.store.tracer_mut()
    }

    /// Returns whether at least one [`ChampCheckpoint`] handle taken since
    /// this map was constructed (or since its last whole-map rebuild) is
    /// still alive outside the map.
    ///
    /// A handle stops counting once it is consumed — applied via
    /// [`rollback`](Self::rollback) or dropped — regardless of whether its
    /// saved prefix would still validate. This reports outstanding handles,
    /// not whether a specific checkpoint would currently roll back
    /// successfully.
    #[must_use]
    pub fn has_live_checkpoints(&self) -> bool {
        self.checkpoint_epoch
            .get()
            .is_some_and(|epoch| Arc::strong_count(epoch) > 1)
    }

    /// Restores the map to a previously saved checkpoint.
    ///
    /// All changes made after the checkpoint are discarded. A checkpoint
    /// stays valid for as long as the arena prefix it names is untouched:
    /// rolling back to an inner checkpoint does not by itself invalidate an
    /// earlier, outer checkpoint whose shorter prefix was never overwritten,
    /// so rolling back further to that outer checkpoint afterward is
    /// supported — checkpoint/rollback is undo along the map's one arena
    /// history, not branching persistence. A checkpoint taken on a branch
    /// that a later rollback discarded, or whose prefix a whole-map rebuild
    /// replaced, is rejected — even once unrelated later work has regrown
    /// the arenas to a coincidentally equal length, since each arena stamps
    /// its own allocation tail and an equal-length replacement is
    /// distinguished from the original. Replaying a clone of an
    /// already-applied checkpoint remains valid as long as its prefix is
    /// still untouched.
    ///
    /// Rollback restores the map's structural state (entries, layout, length,
    /// fingerprint). It cannot rewind interior mutability inside stored keys or
    /// values (`Cell`/`RefCell`/atomics payloads keep their current contents)
    /// nor any state outside the map.
    ///
    /// # Examples
    ///
    /// Structural state is rewound while an interior-mutable payload keeps its
    /// mutated contents:
    ///
    /// ```
    /// use champ_trie::ChampMap;
    /// use std::cell::Cell;
    /// use std::hash::{Hash, Hasher};
    ///
    /// // A value whose `Hash` is stable (keyed on `tag`) around an
    /// // interior-mutable `Cell` that is deliberately excluded from the hash.
    /// #[derive(Clone)]
    /// struct Payload {
    ///     tag: u64,
    ///     counter: Cell<u64>,
    /// }
    ///
    /// impl Hash for Payload {
    ///     fn hash<H: Hasher>(&self, state: &mut H) {
    ///         self.tag.hash(state);
    ///     }
    /// }
    ///
    /// let mut map = ChampMap::new();
    /// map.insert(1u64, Payload { tag: 7, counter: Cell::new(100) });
    ///
    /// let checkpoint = map.checkpoint();
    /// let len_before = map.len();
    /// let adhash_before = map.adhash();
    ///
    /// // Mutate the stored value's interior in place — `AdHash` never sees it.
    /// map.get(&1u64).unwrap().counter.set(999);
    /// // Grow the map structurally; this moves both `len` and the fingerprint.
    /// map.insert(2u64, Payload { tag: 8, counter: Cell::new(200) });
    ///
    /// assert_eq!(map.len(), len_before + 1);
    /// assert_ne!(map.adhash(), adhash_before);
    ///
    /// map.rollback(checkpoint);
    ///
    /// // Structural state is back: the second entry, `len`, and `AdHash`.
    /// assert_eq!(map.len(), len_before);
    /// assert_eq!(map.adhash(), adhash_before);
    /// assert!(map.get(&2u64).is_none());
    ///
    /// // The interior mutation survived — rollback cannot rewind a `Cell`.
    /// assert_eq!(map.get(&1u64).unwrap().counter.get(), 999);
    /// ```
    ///
    /// Rolling back to an inner checkpoint leaves an earlier, outer one
    /// valid — its shorter prefix was never overwritten — so undo can
    /// continue further back along the same history:
    ///
    /// ```
    /// use champ_trie::ChampMap;
    ///
    /// let mut map = ChampMap::new();
    /// map.insert(1u64, 10u64);
    /// let outer = map.checkpoint();
    /// map.insert(2, 20);
    /// let inner = map.checkpoint();
    /// map.insert(3, 30);
    ///
    /// map.rollback(inner);
    /// assert_eq!(map.len(), 2);
    ///
    /// // `outer` predates `inner`; its prefix was never touched by the
    /// // rollback above, so it is still valid.
    /// map.rollback(outer);
    /// assert_eq!(map.len(), 1);
    /// assert_eq!(map.get(&1u64), Some(&10));
    /// ```
    ///
    /// # Panics
    ///
    /// Panics if the checkpoint belongs to another map, if a whole-map
    /// rebuild has replaced the arena it names, or if any part of its saved
    /// prefix — in any of the three internal arenas — has since been
    /// discarded and overwritten, whether by a rollback that ran past it or
    /// by unrelated work that regrew the arena to a coincidentally equal
    /// length. All three arenas are validated before any state changes, so a
    /// checkpoint that fails this validation is rejected atomically: no
    /// arena is touched and the map is left exactly as it was. A successful
    /// validation only guarantees the following rollback cannot fail *that*
    /// check again — it does not guarantee the rollback returns normally. A
    /// destructor of a discarded key or value may still panic. In that case
    /// the checkpoint state has already been published and remains usable
    /// after the panic is caught; storage may retain an unreachable suffix
    /// that cleanup did not finish dropping.
    pub fn rollback(&mut self, cp: ChampCheckpoint<K, V>) {
        let ChampCheckpoint {
            store,
            root,
            size,
            adhash,
            epoch,
        } = cp;
        if let Err(error) = self.store.validate_checkpoint(store) {
            panic!("foreign or stale checkpoint: {error}");
        }
        // `rollback` takes `cp` by value so that applying it also consumes
        // this handle: `epoch` is not read for validation anymore, but
        // dropping it here still stops it from counting toward
        // `has_live_checkpoints`.
        drop(epoch);

        // Publish a complete logical state before running user destructors
        // in arena rollback. Validation above guarantees no arena can reject
        // its checkpoint; the only remaining failure is a panicking
        // destructor in a discarded value, in which case every live index
        // still lies in the checkpoint prefix, and only unreachable
        // post-checkpoint storage can remain partially retained.
        self.root = root;
        self.size = size;
        self.adhash = adhash;
        self.store.tracer_mut().rollback_arena();
        self.store.rollback(store);
    }
}

// ---------------------------------------------------------------------------
// Read operations — K: Hash + Eq
// ---------------------------------------------------------------------------

impl<K: Hash + Eq, V> ChampMap<K, V> {
    /// Returns a reference to the value associated with `key`.
    #[must_use]
    pub fn get(&self, key: &K) -> Option<&V> {
        let root = self.root?;
        get_recursive(&self.store, root, adhash::route_hash(key), key, 0)
    }

    /// Returns the lookup result together with the exact structural work from
    /// the same traversal used by [`get`](Self::get).
    #[cfg(test)]
    pub(crate) fn get_with_lookup_work(&self, key: &K) -> (Option<&V>, LookupWork) {
        let Some(root) = self.root else {
            return (None, LookupWork::default());
        };
        get_recursive_with_work(&self.store, root, adhash::route_hash(key), key, 0)
    }

    /// Returns `true` if the map contains the given key.
    #[must_use]
    pub fn contains_key(&self, key: &K) -> bool {
        self.get(key).is_some()
    }

    #[cfg(test)]
    #[must_use]
    pub(crate) fn has_full_hash_collision(&self) -> bool {
        self.root
            .is_some_and(|root| contains_collision_node(&self.store, root))
    }
}

// ---------------------------------------------------------------------------
// Write operations — K: Hash + Eq + Clone, V: Hash + Clone
// ---------------------------------------------------------------------------

impl<K: Hash + Eq + Clone, V: Hash + Clone> ChampMap<K, V> {
    /// Builds a map directly from an iterator without repeated COW inserts.
    ///
    /// Duplicate keys keep their first structural position and the last key-value representation wins.
    #[must_use]
    pub fn build_from_iter<I>(iter: I) -> Self
    where
        I: IntoIterator<Item = (K, V)>,
    {
        let mut map = Self::new();
        let outcome = bulk::build_root(&mut map.store, iter);
        map.root = outcome.root;
        map.size = outcome.size;
        map.adhash = outcome.adhash;
        if map.root.is_some() {
            let t = map.store.tracer_mut();
            t.update_root();
            t.update_adhash();
        }
        map
    }

    /// Extends the map with a batch-aware COW merge.
    ///
    /// Duplicate keys in the batch keep their first structural position and
    /// the last key-value representation wins.
    pub fn batch_extend<I>(&mut self, iter: I)
    where
        I: IntoIterator<Item = (K, V)>,
    {
        // Hashing and duplicate-key collapsing (`bulk::prepare_entries` /
        // `batch::collect_batch`) touch only the input iterator and plain
        // `Vec`/`HashMap` scratch space, never the arena, so a panic there
        // has nothing to unwind. Only the construction/merge step that
        // follows allocates and needs `rollback_allocations_on_unwind`.
        let Some(old_root) = self.root else {
            let prepared = bulk::prepare_entries(&mut self.store, iter);
            if prepared.entries.is_empty() {
                return;
            }
            let outcome = rollback_allocations_on_unwind(&mut self.store, |store| {
                bulk::build_prepared_root(store, prepared)
            });
            let Some(new_root) = outcome.root else {
                return;
            };
            self.root = Some(new_root);
            self.size += outcome.size;
            self.adhash = self.adhash.wrapping_add(outcome.adhash);
            let t = self.store.tracer_mut();
            t.update_root();
            t.update_adhash();
            return;
        };

        let entries = batch::collect_batch(&mut self.store, iter);
        if entries.is_empty() {
            return;
        }
        let outcome = rollback_allocations_on_unwind(&mut self.store, |store| {
            batch::merge_node(store, old_root, entries, 0)
        });

        self.root = Some(outcome.node);
        self.size += outcome.added;
        self.adhash = self.adhash.wrapping_add(outcome.adhash_delta);
        {
            let t = self.store.tracer_mut();
            t.update_root();
            t.update_adhash();
        }
    }

    /// Extends the map by rebuilding all live entries into compact storage.
    ///
    /// This is an explicit whole-map rebuild for reclaiming storage retained by
    /// earlier COW updates. It is not the default `Extend` behavior and
    /// invalidates checkpoints taken before a rebuild that actually runs.
    ///
    /// # Panics
    ///
    /// Panics if a single 64-bit hash would gather more than `u32::MAX`
    /// colliding entries.
    pub fn extend_rebuild_whole_map<I>(&mut self, iter: I)
    where
        I: IntoIterator<Item = (K, V)>,
    {
        let entries: Vec<(K, V)> = iter.into_iter().collect();
        let Some(prepared) = rebuild::prepare_rebuild_input(&mut self.store, self.root, entries)
        else {
            return;
        };

        // Build into independent storage. If user code or allocation panics,
        // the currently published map remains untouched.
        let mut replacement = ChampArena::new();
        *replacement.tracer_mut() = *self.store.tracer();
        replacement.tracer_mut().rebuild_subtree();
        let outcome = bulk::build_prepared_root(&mut replacement, prepared);
        if outcome.root.is_some() {
            let t = replacement.tracer_mut();
            t.update_root();
            t.update_adhash();
        }

        // Publish the complete replacement before dropping old user values.
        let retired = std::mem::replace(&mut self.store, replacement);
        self.root = outcome.root;
        self.size = outcome.size;
        self.adhash = outcome.adhash;
        self.checkpoint_epoch = OnceLock::new();
        drop(retired);
    }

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
        let entry = prepare_entry(&mut self.store, key, value);
        let outcome = rollback_allocations_on_unwind(&mut self.store, |store| {
            insert_root(store, root, entry)
        });
        self.root = Some(outcome.node);
        self.adhash = self.adhash.wrapping_add(outcome.adhash_delta);
        {
            let t = self.store.tracer_mut();
            t.update_root();
            t.update_adhash();
        }
        if outcome.old_value.is_none() {
            self.size += 1;
        }
        outcome.old_value
    }

    /// Removes a key from the map. Returns the removed value, or `None` if
    /// the key was not present.
    pub fn remove(&mut self, key: &K) -> Option<V> {
        let root = self.root?;
        let route_hash = adhash::route_hash(key);
        self.store.tracer_mut().hash_key();
        let removed = rollback_allocations_on_unwind(&mut self.store, |store| {
            match remove_recursive(store, root, route_hash, key, 0) {
                RemoveOutcome::NotFound => None,
                RemoveOutcome::Removed {
                    adhash_delta,
                    removed_value,
                } => Some((None, adhash_delta, removed_value)),
                RemoveOutcome::Promoted {
                    entry_idx,
                    contribution,
                    adhash_delta,
                    removed_value,
                } => {
                    // The whole tree collapsed to one survivor; only the
                    // root may hold a single-entry node, so it is
                    // materialized here.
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
        let (new_root, adhash_delta, removed_value) = removed?;
        self.root = new_root;
        self.size -= 1;
        self.adhash = self.adhash.wrapping_sub(adhash_delta);
        {
            let t = self.store.tracer_mut();
            t.update_root();
            t.update_adhash();
        }
        Some(removed_value)
    }
}

// ---------------------------------------------------------------------------
// Iteration
// ---------------------------------------------------------------------------

impl<K, V> ChampMap<K, V> {
    /// Returns an iterator over `(&K, &V)` pairs.
    #[must_use]
    pub fn iter(&self) -> Iter<'_, K, V> {
        Iter::new(&self.store, self.root)
    }
}

// ---------------------------------------------------------------------------
// Test-only structural representation
// ---------------------------------------------------------------------------

#[cfg(test)]
impl<K: Hash, V: Hash> ChampMap<K, V> {
    /// Encodes the live tree for exact comparisons inside the test suite.
    #[must_use]
    pub(crate) fn structural_bytes(&self) -> Vec<u8> {
        crate::ops::fingerprint::structural_bytes(&self.store, self.root)
    }

    #[cfg(test)]
    /// Hashes the test-only structural encoding.
    pub(crate) fn structural_digest(&self) -> u64 {
        crate::ops::fingerprint::structural_digest(&self.store, self.root)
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
        f.debug_struct("ChampMap")
            .field("len", &self.size)
            .field("adhash", &format_args!("{:#018x}", self.adhash))
            .finish_non_exhaustive()
    }
}

impl<K: Hash + Eq + Clone, V: Hash + Clone> Extend<(K, V)> for ChampMap<K, V> {
    fn extend<I: IntoIterator<Item = (K, V)>>(&mut self, iter: I) {
        let mut iter = iter.into_iter();
        let Some(first) = iter.next() else {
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
