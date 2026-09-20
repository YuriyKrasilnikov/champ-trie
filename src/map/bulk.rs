//! Bulk writes of a [`ChampMap`]: building one from an iterator, extending
//! one with a whole batch, and rebuilding one into compact storage.

use std::hash::Hash;

use crate::arena::ChampArena;
use crate::ops::tree_builder::PreparedEntries;
use crate::ops::{batch, bulk, rebuild};
use crate::store::{ChampStore, rollback_allocations_on_unwind};

use super::ChampMap;

impl<K: Hash + Eq + Clone, V: Hash + Clone> ChampMap<K, V> {
    /// Builds a map directly from an iterator without repeated COW inserts.
    ///
    /// Duplicate keys keep their first structural position and the last key-value representation wins.
    ///
    /// # Panics
    ///
    /// Panics if more than `u32::MAX` of the keys it is given share one
    /// 64-bit hash, which is past what a full-hash collision bucket can
    /// hold. Preparation sees every one of those keys and raises it before
    /// any storage is written.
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
        map.finish_successful_mutation();
        map
    }

    /// Extends the map with a batch-aware merge that rewrites each touched
    /// node in place when no live checkpoint covers it and copies it once
    /// when one does.
    ///
    /// Entries the batch overwrites in place are dropped at the end of this
    /// call; a panic in the iterator or in `Clone` before the first write
    /// leaves the map unchanged.
    ///
    /// Duplicate keys in the batch keep their first structural position and
    /// the last key-value representation wins.
    ///
    /// # Panics
    ///
    /// Panics if more than `u32::MAX` of the batch's own keys share one
    /// 64-bit hash, which is past what a full-hash collision bucket can
    /// hold: preparation sees those keys and raises it before any storage
    /// is written. A batch that stays under the bound by itself but carries
    /// a bucket the map already holds past it is refused later, by the
    /// merge that rebuilds that bucket — the plan is discarded and every
    /// allocation it made is rewound, so the map keeps the contents, the
    /// length and the fingerprint it had, and the batch's own prepared
    /// entries are destroyed as the panic unwinds, as they are for any
    /// panic raised inside a merge.
    pub fn batch_extend<I>(&mut self, iter: I)
    where
        I: IntoIterator<Item = (K, V)>,
    {
        self.store.assert_usable();
        // Drains any entry an earlier commit displaced and left undropped
        // before anything below builds this call's own batch: preparation
        // runs arbitrary `Hash`/`Eq`/`Clone` user code, and adopting the
        // fresh batch afterward must never put it behind a leftover
        // destructor on the unwind path.
        self.drop_displaced_protected();
        // Hashing and duplicate-key collapsing (`bulk::prepare_entries` /
        // `batch::collect_batch`) touch only the input iterator and plain
        // scratch space (a `Vec`, plus a `HashMap` for a first build), never
        // the arena, so a panic there has nothing to unwind. Only the
        // construction/merge step that follows allocates and needs
        // `rollback_allocations_on_unwind`.
        let Some(old_root) = self.root else {
            let prepared = bulk::prepare_entries(&mut self.store, PreparedEntries::new(), iter);
            if prepared.entries.is_empty() {
                self.finish_successful_mutation();
                return;
            }
            self.store.begin_operation();
            let outcome = rollback_allocations_on_unwind(&mut self.store, |store| {
                bulk::build_prepared_root(store, prepared)
            });
            self.store.commit();
            if let Some(new_root) = outcome.root {
                self.root = Some(new_root);
                self.size += outcome.size;
                self.adhash = self.adhash.wrapping_add(outcome.adhash);
                let t = self.store.tracer_mut();
                t.update_root();
                t.update_adhash();
            }
            self.store.end_write();
            self.finish_successful_mutation();
            return;
        };

        let entries = batch::collect_batch(&mut self.store, iter);
        if entries.is_empty() {
            self.finish_successful_mutation();
            return;
        }
        let count = entries.len();
        self.store.reserve_plan(count);
        self.store.begin_operation();
        let base = self.store.adopt_entries(entries);
        let mut ctx = batch::MergeCtx::new(&mut self.store, base, count);
        let outcome = rollback_allocations_on_unwind(&mut self.store, |store| {
            batch::merge_node(store, old_root, &mut ctx, 0, count)
        });
        ctx.finish(&mut self.store);
        self.store.commit();

        self.root = Some(outcome.node);
        self.size += outcome.added;
        self.adhash = self.adhash.wrapping_add(outcome.adhash_delta);
        {
            let t = self.store.tracer_mut();
            t.update_root();
            t.update_adhash();
        }
        self.store.end_write();
        self.finish_successful_mutation();
    }

    /// Extends the map by rebuilding all live entries into compact storage.
    ///
    /// This is an explicit whole-map rebuild for reclaiming storage that
    /// earlier updates left behind. It is not the default `Extend` behavior and
    /// invalidates checkpoints taken before a rebuild that actually runs.
    ///
    /// Every live entry keeps the route hash and the `AdHash` contribution it
    /// was stored with, so the keys and values this call hashes are the ones
    /// it is given and no others: a rebuild that adds nothing publishes the
    /// fingerprint the map already held, and asks nothing of a live key
    /// beyond comparing it against an incoming key that shares its route
    /// hash.
    ///
    /// # Panics
    ///
    /// Panics if more than `u32::MAX` keys share one 64-bit hash once the
    /// live entries and the given pairs are counted together, which is past
    /// what a full-hash collision bucket can hold. Preparation sees both
    /// halves and raises it before any storage is written, so the map keeps
    /// the contents, the length and the fingerprint it had.
    pub fn extend_rebuild_whole_map<I>(&mut self, iter: I)
    where
        I: IntoIterator<Item = (K, V)>,
    {
        self.store.assert_usable();
        let entries: Vec<(K, V)> = iter.into_iter().collect();
        let Some(prepared) = rebuild::prepare_rebuild_input(&mut self.store, self.root, entries)
        else {
            self.finish_successful_mutation();
            return;
        };

        // Build into independent storage. If user code or allocation panics,
        // the currently published map remains untouched.
        let mut replacement = ChampArena::new();
        replacement.set_memory_policy(self.store.memory_policy());
        *replacement.tracer_mut() = *self.store.tracer();
        replacement.tracer_mut().rebuild_subtree();
        let outcome = bulk::build_prepared_root(&mut replacement, prepared);
        if outcome.root.is_some() {
            let t = replacement.tracer_mut();
            t.update_root();
            t.update_adhash();
        }

        // Publish the complete replacement before dropping old user values.
        let mut retired = std::mem::replace(&mut self.store, replacement);
        self.root = outcome.root;
        self.size = outcome.size;
        self.adhash = outcome.adhash;
        // Whatever the retired storage still owed a destructor to is now the
        // live map's own cleanup debt, handed over as a move of the values
        // themselves: one drain of the live map takes them one at a time,
        // where retiring them with the storage would destroy every one of
        // them in the same call and let the first destructor that panics
        // there take the rest with it.
        let debt = retired.take_cleanup_debt();
        self.store.adopt_cleanup_debt(debt);
        self.store.enforce_scratch_retention();
        drop(retired);
        self.finish_successful_mutation();
    }
}
