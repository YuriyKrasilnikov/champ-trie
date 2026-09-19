//! Checkpoint, validation and rollback of a [`ChampMap`].

use crate::registry::Registration;
use crate::store::ChampStore;
use crate::{ChampCheckpoint, ChampCheckpointError};

use super::ChampMap;

impl<K, V> ChampMap<K, V> {
    /// Saves the current map state for later rollback.
    #[must_use]
    pub fn checkpoint(&self) -> ChampCheckpoint<K, V> {
        self.store.assert_usable();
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
        let store = self.store.checkpoint();
        ChampCheckpoint {
            store,
            root: self.root,
            size: self.size,
            adhash: self.adhash,
            registration: Registration::new(self.store.registry(), store.lengths()),
        }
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
    ///
    /// Answers even after an interrupted write leaves the map refusing every
    /// other operation, so a caller can still tell whether a handle to it
    /// remains outstanding.
    #[must_use]
    pub fn has_live_checkpoints(&self) -> bool {
        self.store
            .live_registry()
            .is_some_and(|registry| registry.has_live())
    }

    /// Per-arena length below which some live checkpoint still names the
    /// storage; zero in every arena when none does.
    #[cfg(test)]
    pub(crate) fn checkpoint_front(&self) -> crate::ArenaCounts {
        self.store
            .live_registry()
            .map_or_else(crate::ArenaCounts::default, |registry| registry.front())
    }

    /// Whether the checkpoint registry of this map still holds `cp`, judged
    /// by the registry alone, without consulting the arenas.
    #[cfg(test)]
    pub(crate) fn registry_holds(&self, cp: &ChampCheckpoint<K, V>) -> bool {
        self.store
            .live_registry()
            .is_some_and(|registry| cp.registration.is_held_by(registry))
    }

    /// Whether the three arenas alone still hold the prefixes `cp` saved,
    /// without consulting the registry.
    #[cfg(test)]
    pub(crate) fn arena_validates(
        &self,
        cp: &ChampCheckpoint<K, V>,
    ) -> Result<(), ChampCheckpointError> {
        self.store.validate_checkpoint(cp.store)
    }

    /// Record slots the registry can hold without growing.
    #[cfg(test)]
    pub(crate) fn registry_capacity(&self) -> usize {
        self.store
            .live_registry()
            .map_or(0, |registry| registry.slot_capacity())
    }

    /// Records the registry touched so far in releases and rollbacks.
    #[cfg(test)]
    pub(crate) fn registry_visits(&self) -> u64 {
        self.store
            .live_registry()
            .map_or(0, |registry| registry.visited())
    }

    /// Calls the registry's `protection_at` or `protection_at_or_after` has
    /// answered so far.
    #[cfg(test)]
    pub(crate) fn registry_protection_probes(&self) -> u64 {
        self.store
            .live_registry()
            .map_or(0, |registry| registry.probes())
    }

    /// Number of checkpoint records this map's registry holds storage for,
    /// free ones included; zero before the first checkpoint and again once
    /// the last handle is gone.
    #[cfg(test)]
    pub(crate) fn registry_slots(&self) -> usize {
        self.store
            .live_registry()
            .map_or(0, |registry| registry.slot_count())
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
        if let Err(error) = self.try_rollback(cp) {
            panic!("foreign or stale checkpoint: {error}");
        }
    }

    /// Restores the map to a previously saved checkpoint, reporting a
    /// rejected checkpoint instead of panicking.
    ///
    /// Every arena is validated before anything changes, so a rejected
    /// checkpoint leaves the map exactly as it was. The handle is consumed
    /// either way: a rejected checkpoint names a prefix that has been
    /// discarded and cannot come back, and once consumed it stops counting
    /// toward [`has_live_checkpoints`](Self::has_live_checkpoints). What a
    /// successful rollback restores, and what it cannot rewind, is described
    /// under [`rollback`](Self::rollback).
    ///
    /// # Errors
    ///
    /// Returns [`ChampCheckpointError`] naming the first arena, in nodes,
    /// entries, children order, whose saved prefix belongs to another map or
    /// to storage a rebuild replaced, has already been discarded by an
    /// earlier rollback, or was discarded and replaced by unrelated work.
    ///
    /// # Panics
    ///
    /// An internal failure before the entries arena's boundary is committed
    /// leaves the storage unusable: every later read or write refuses
    /// instead of touching it, the same outcome as an interrupted write.
    /// After that boundary is committed, only a destructor of a discarded
    /// key or value can panic; see [`rollback`](Self::rollback).
    pub fn try_rollback(&mut self, cp: ChampCheckpoint<K, V>) -> Result<(), ChampCheckpointError> {
        // On the error path `cp` is dropped here, which releases its
        // registration: a rejected handle stops counting as live.
        self.admit(&cp)?;

        // The write window covers the registry, the published fields, the
        // truncation of nodes and children and the entries arena's boundary
        // commit: an internal failure in there leaves the storage unusable.
        // The discarded entries are dropped after the window closes,
        // because only their destructors run user code, and a panic there
        // is the documented boundary, not a broken storage.
        self.store.begin_write();
        let target_seq = cp.registration.seq();
        // Discard the checkpoints the truncation below will cut and lower
        // the front before any arena changes: from here on nothing names
        // the storage beyond the target, whatever the truncation gets to.
        cp.registration.prune_beyond();
        // A block that died after this checkpoint but was never reused is
        // live again in the version it restores. `cp.store`'s own saved
        // lengths are the target's, from before the truncation below ever
        // touches the arenas.
        self.store
            .discard_dead_after_rollback(target_seq, cp.store.lengths());
        let (store, root, size, adhash) = (cp.store, cp.root, cp.size, cp.adhash);
        drop(cp);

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
        self.store.rollback_structure(store);
        self.store.rollback_entries(store);
        self.store.drop_displaced();
        self.store.enforce_scratch_retention();
        Ok(())
    }

    /// Every check that can reject `cp`; none of them changes the map.
    ///
    /// The arenas judge the saved prefixes and name the arena and reason
    /// when they reject. The registry then has to agree: a checkpoint whose
    /// three prefixes are intact is one no rollback has discarded, because a
    /// rollback discards exactly the checkpoints that saved a longer prefix
    /// in some arena, and truncates that arena in the same step. A
    /// disagreement is a broken invariant of the map, not a state a caller
    /// can bring about.
    fn admit(&self, cp: &ChampCheckpoint<K, V>) -> Result<(), ChampCheckpointError> {
        self.store.assert_usable();
        self.store.validate_checkpoint(cp.store)?;
        let held = self
            .store
            .live_registry()
            .is_some_and(|registry| cp.registration.is_held_by(registry));
        assert!(held, "checkpoint registry disagrees with arena validation");
        Ok(())
    }

    /// Checks whether `cp` would be accepted by a rollback right now, without
    /// changing the map.
    ///
    /// `Ok(())` means all three arenas still hold the prefix the checkpoint
    /// saved, so [`try_rollback`](Self::try_rollback) with this checkpoint
    /// cannot fail validation. It does not promise that rollback returns
    /// normally: a destructor of a discarded key or value may still panic
    /// (see [`rollback`](Self::rollback)).
    ///
    /// # Errors
    ///
    /// Returns [`ChampCheckpointError`] naming the first arena, in nodes,
    /// entries, children order, whose saved prefix is foreign, already
    /// discarded, or discarded and replaced.
    pub fn validate_checkpoint(
        &self,
        cp: &ChampCheckpoint<K, V>,
    ) -> Result<(), ChampCheckpointError> {
        self.admit(cp)
    }
}
