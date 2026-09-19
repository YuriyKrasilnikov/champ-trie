//! Storage footprint of a [`ChampMap`].

use std::mem::size_of;

use safe_bump::Idx;

use crate::arena::ChampArena;
use crate::memory::{ArenaCounts, CheckpointCounts, MemoryReport};
use crate::node::{Entry, Node};
use crate::ops::memory::live_counts;
use crate::policy::MemoryPolicy;
use crate::registry::Registry;
use crate::store::ChampStore;

use super::ChampMap;

/// Node, entry and child arena slot positions, one collection per arena.
#[cfg(test)]
type PerArenaPositions = (Vec<usize>, Vec<usize>, Vec<usize>);
/// Node, entry and child arena slot positions reachable from some root, one
/// set per arena.
#[cfg(test)]
type PerArenaReachable = (
    std::collections::HashSet<usize>,
    std::collections::HashSet<usize>,
    std::collections::HashSet<usize>,
);

impl<K, V> ChampMap<K, V> {
    /// Creates an empty map governed by `policy` instead of the default.
    #[must_use]
    pub const fn with_policy(policy: MemoryPolicy) -> Self {
        Self {
            store: ChampArena::with_policy(policy),
            root: None,
            size: 0,
            adhash: 0,
        }
    }

    /// Returns the map's current memory policy.
    #[must_use]
    pub fn memory_policy(&self) -> MemoryPolicy {
        self.store.assert_usable();
        self.store.memory_policy()
    }

    /// Sets the map's memory policy.
    pub fn set_memory_policy(&mut self, policy: MemoryPolicy) {
        self.store.assert_usable();
        self.store.set_memory_policy(policy);
    }

    /// Returns the total number of allocated items in each arena:
    /// `(nodes, entries, children)`.
    ///
    /// Includes dead COW copies — reflects true memory footprint. The same
    /// counts, together with live and capacity counts, are available from
    /// [`memory_report`](Self::memory_report).
    ///
    /// Answers even after an interrupted write leaves the map refusing every
    /// other operation, so a caller can still measure the storage it holds.
    #[must_use]
    pub fn arena_len(&self) -> (usize, usize, usize) {
        self.store.arena_len()
    }

    /// Reports allocated, live and reserved slots of the three arenas,
    /// with the byte size of one slot in each.
    ///
    /// Allocated, capacity and checkpoint counts are read in O(1); live
    /// counts walk the trie, O(n) in the number of entries, and the reusable
    /// count validates each tracked dead or free handle against its arena,
    /// O(T) in their number. Every count is
    /// exact at the moment of the call. Bytes are the slot sizes of this
    /// map's key and value types times the counts, without the arenas' fixed
    /// headers and without heap memory the keys and values own themselves.
    #[must_use]
    pub fn memory_report(&self) -> MemoryReport {
        self.store.assert_usable();
        let (nodes, entries, children) = self.store.arena_len();
        let (nodes_cap, entries_cap, children_cap) = self.store.arena_capacity();
        MemoryReport {
            allocated: ArenaCounts {
                nodes,
                entries,
                children,
            },
            capacity: ArenaCounts {
                nodes: nodes_cap,
                entries: entries_cap,
                children: children_cap,
            },
            live: live_counts(&self.store, self.root),
            reusable: self.store.reusable(),
            slot_bytes: ArenaCounts {
                nodes: size_of::<Node<K, V>>(),
                entries: size_of::<Entry<K, V>>(),
                children: size_of::<Idx<Node<K, V>>>(),
            },
            checkpoints: self.store.live_registry().map_or_else(
                CheckpointCounts::default,
                |registry| {
                    let (held, records) = registry.counts();
                    CheckpointCounts {
                        held,
                        records,
                        record_bytes: Registry::record_bytes(),
                    }
                },
            ),
            scratch: self.store.scratch_counts(),
            dead_tracking_bytes: self.store.dead_tracking_bytes(),
        }
    }

    /// Arena slot positions currently tracked dead, and currently tracked
    /// free, per arena.
    #[cfg(test)]
    pub(crate) fn reusable_positions(&self) -> (PerArenaPositions, PerArenaPositions) {
        self.store.reusable_positions()
    }

    /// Node, entry and child slot positions reachable from `root`.
    #[cfg(test)]
    pub(crate) fn reachable_positions(&self, root: Option<Idx<Node<K, V>>>) -> PerArenaReachable {
        crate::ops::memory::live_positions(&self.store, root)
    }

    /// Node, entry and child slot positions reachable from the map's
    /// current root.
    #[cfg(test)]
    pub(crate) fn reachable_from_current(&self) -> PerArenaReachable {
        self.reachable_positions(self.root)
    }

    /// Dead entries discarded by a rollback so far, per arena, summed over
    /// every rollback since construction.
    #[cfg(test)]
    pub(crate) fn dead_discard_visited(&self) -> (u64, u64, u64) {
        self.store.dead_discard_visited()
    }

    /// Each arena's dead deque and deferred deque own reserved capacity, in
    /// entries, nodes then entries then children.
    #[cfg(test)]
    pub(crate) fn dead_and_deferred_capacity(&self) -> [(usize, usize); 3] {
        self.store.dead_and_deferred_capacity()
    }

    /// Additions each arena's dead tracking has turned away for exceeding
    /// its byte budget, per arena, summed over every call since
    /// construction.
    #[cfg(test)]
    pub(crate) fn budget_evictions(&self) -> (u64, u64, u64) {
        self.store.budget_evictions()
    }

    /// Asserts, in every arena, that a record of the live-history table and
    /// the index entry naming it are one and the same record.
    #[cfg(test)]
    pub(crate) fn assert_reuse_index_matches_tables(&self) {
        self.store.assert_reuse_index_matches_tables();
    }

    /// Positions each arena currently records in `live_history`, nodes then
    /// entries then children.
    #[cfg(test)]
    pub(crate) fn live_history_len(&self) -> (usize, usize, usize) {
        self.store.live_history_len()
    }

    /// `live_history` entries a rollback reconcile has examined as
    /// candidates for demotion, per arena, summed over every rollback since
    /// construction.
    #[cfg(test)]
    pub(crate) fn reconcile_visited(&self) -> (u64, u64, u64) {
        self.store.reconcile_visited()
    }

    /// Records a sweep step has examined, per arena, summed over every
    /// call since construction.
    #[cfg(test)]
    pub(crate) fn sweep_visits(&self) -> (u64, u64, u64) {
        self.store.sweep_visits()
    }

    /// Each arena's dead-block and reuse bookkeeping, recomputed from
    /// scratch: the oracle `memory_report().dead_tracking_bytes` is
    /// checked against.
    #[cfg(test)]
    pub(crate) fn recomputed_dead_tracking_bytes(&self) -> (usize, usize, usize) {
        self.store.recomputed_dead_tracking_bytes()
    }

    /// Each distinctness bitmap's `(capacity, length)` in words, nodes then
    /// entries then children.
    #[cfg(test)]
    pub(crate) fn distinctness_bitmap_words(&self) -> [(usize, usize); 3] {
        self.store.distinctness_bitmap_words()
    }

    /// Regime visit counts summed over the three arenas, index by index.
    #[cfg(test)]
    pub(crate) fn regime_counts(&self) -> [u64; crate::arena::REGIME_COUNT] {
        self.store.regime_counts()
    }
}
