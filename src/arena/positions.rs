//! Arena slot positions each arena currently holds dead or free, test
//! builds only: exposed so a test can confirm that no such position is
//! reachable from the live trie or from any held checkpoint's own root.

use super::ChampArena;

/// Node, entry and child arena slot positions, one `Vec` per arena.
type PerArenaPositions = (Vec<usize>, Vec<usize>, Vec<usize>);

impl<K, V> ChampArena<K, V> {
    /// Arena slot positions each arena currently holds dead, and every one
    /// it currently holds free, each handle expanded across its own width.
    pub(crate) fn reusable_positions(&self) -> (PerArenaPositions, PerArenaPositions) {
        let (dead_nodes, free_nodes) = self.reuse_nodes.dead_and_free_positions(&self.nodes);
        let (dead_entries, free_entries) =
            self.reuse_entries.dead_and_free_positions(&self.entries);
        let (dead_children, free_children) =
            self.reuse_children.dead_and_free_positions(&self.children);
        (
            (dead_nodes, dead_entries, dead_children),
            (free_nodes, free_entries, free_children),
        )
    }

    /// Dead entries `discard_deaths_after` has popped so far, per arena,
    /// summed over every rollback since construction.
    pub(crate) fn dead_discard_visited(&self) -> (u64, u64, u64) {
        (
            self.reuse_nodes.discard_visited(),
            self.reuse_entries.discard_visited(),
            self.reuse_children.discard_visited(),
        )
    }

    /// Additions each arena's dead tracking has turned away for exceeding
    /// its byte budget, per arena, summed over every call since
    /// construction: once nonzero for an arena, some position in it is
    /// left allocated but untracked forever, and no later step can restore
    /// an exact count of tracked plus live against what that arena has
    /// allocated.
    pub(crate) fn budget_evictions(&self) -> (u64, u64, u64) {
        (
            self.reuse_nodes.budget_evictions(),
            self.reuse_entries.budget_evictions(),
            self.reuse_children.budget_evictions(),
        )
    }

    /// Each arena's dead deque and deferred deque own reserved capacity, in
    /// entries, nodes then entries then children.
    pub(crate) fn dead_and_deferred_capacity(&self) -> [(usize, usize); 3] {
        [
            self.reuse_nodes.dead_and_deferred_capacity(),
            self.reuse_entries.dead_and_deferred_capacity(),
            self.reuse_children.dead_and_deferred_capacity(),
        ]
    }

    /// Asserts, in every arena, that a record of the live-history table and
    /// the index entry naming it are one and the same record.
    pub(crate) fn assert_reuse_index_matches_tables(&self) {
        self.reuse_nodes.assert_index_matches_table();
        self.reuse_entries.assert_index_matches_table();
        self.reuse_children.assert_index_matches_table();
    }

    /// Positions each arena currently records in `live_history`, nodes then
    /// entries then children.
    pub(crate) fn live_history_len(&self) -> (usize, usize, usize) {
        (
            self.reuse_nodes.live_history_len(),
            self.reuse_entries.live_history_len(),
            self.reuse_children.live_history_len(),
        )
    }

    /// `live_history` entries a rollback reconcile has examined as
    /// candidates for demotion, per arena, summed over every rollback since
    /// construction.
    pub(crate) fn reconcile_visited(&self) -> (u64, u64, u64) {
        (
            self.reuse_nodes.reconcile_visited(),
            self.reuse_entries.reconcile_visited(),
            self.reuse_children.reconcile_visited(),
        )
    }

    /// Records a sweep step has examined, per arena, summed over every
    /// call since construction.
    pub(crate) fn sweep_visits(&self) -> (u64, u64, u64) {
        (
            self.reuse_nodes.sweep_visits(),
            self.reuse_entries.sweep_visits(),
            self.reuse_children.sweep_visits(),
        )
    }

    /// Each arena's dead-block and reuse bookkeeping, recomputed from
    /// scratch by summing the dead deque, the deferred deque, the free
    /// lists, the stretch tables and `live_history`: the oracle
    /// [`dead_tracking_bytes`](Self::dead_tracking_bytes) is checked
    /// against, so a running total that drifts from a full recount — a
    /// stretch pruned in place without crediting its own bytes back, in
    /// particular — cannot go unnoticed.
    pub(crate) fn recomputed_dead_tracking_bytes(&self) -> (usize, usize, usize) {
        (
            self.reuse_nodes.recomputed_tracking_bytes(),
            self.reuse_entries.recomputed_tracking_bytes(),
            self.reuse_children.recomputed_tracking_bytes(),
        )
    }

    /// Regime visit counts summed over the three arenas: each arena's own
    /// count for a named branch of the reuse bookkeeping, added together
    /// index by index.
    pub(crate) fn regime_counts(&self) -> [u64; super::REGIME_COUNT] {
        let n = self.reuse_nodes.regime_counts();
        let e = self.reuse_entries.regime_counts();
        let c = self.reuse_children.regime_counts();
        std::array::from_fn(|i| n[i] + e[i] + c[i])
    }

    /// Each distinctness bitmap's `(capacity, length)` in words, nodes then
    /// entries then children: the oracle a test checks the documented
    /// minimum `⌈reserved / 64⌉`-plus-minimum reservation target against.
    pub(crate) fn distinctness_bitmap_words(&self) -> [(usize, usize); 3] {
        [
            (self.node_patch_bits.capacity(), self.node_patch_bits.len()),
            (
                self.entry_target_bits.capacity(),
                self.entry_target_bits.len(),
            ),
            (
                self.child_patch_bits.capacity(),
                self.child_patch_bits.len(),
            ),
        ]
    }
}
