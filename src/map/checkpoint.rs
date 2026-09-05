//! Checkpoint, validation and rollback of a [`ChampMap`].

use std::sync::Arc;

use crate::store::ChampStore;
use crate::{ChampCheckpoint, ChampCheckpointError};

use super::ChampMap;

impl<K, V> ChampMap<K, V> {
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
    /// Only a destructor of a discarded key or value can panic, after
    /// validation succeeded and the checkpoint state was published; see
    /// [`rollback`](Self::rollback).
    pub fn try_rollback(&mut self, cp: ChampCheckpoint<K, V>) -> Result<(), ChampCheckpointError> {
        let ChampCheckpoint {
            store,
            root,
            size,
            adhash,
            epoch,
        } = cp;
        self.store.validate_checkpoint(store)?;
        // The handle is taken by value so that applying it also consumes
        // it: `epoch` is not read for validation, but dropping it here stops
        // it from counting toward `has_live_checkpoints`. On the error path
        // above it is dropped with the rest of `cp` for the same reason.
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
        self.store.validate_checkpoint(cp.store)
    }
}
