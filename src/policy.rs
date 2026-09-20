//! Memory policy controlling how much scratch storage a map keeps warm.

/// Controls how much of a map's scratch storage stays warm between
/// mutations.
///
/// `#[non_exhaustive]` and built through [`new`](Self::new) plus a `with_*`
/// setter per field, so more fields can join `retained_scratch_bytes` later
/// without breaking existing construction.
#[non_exhaustive]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MemoryPolicy {
    /// Ceiling, in bytes, on the combined capacity of a map's
    /// plan-proportional scratch buffers: the entry buffer, the write
    /// plan's four typed buffers (entry targets, node fingerprint patches,
    /// node record patches, child patches), the two allocation staging
    /// buffers, the per-depth merge and build pools, the dying-block
    /// trackers (nodes, entry blocks, child blocks), and the claimed-handle
    /// buffers (the same three kinds, on loan from the persistent reuse
    /// state). A mutation or a rollback that leaves them over this bound
    /// drops every one of those buffers instead of keeping it warm for the
    /// next call. An entry buffer holding cleanup debt stays allocated until
    /// its one-at-a-time drain reaches every entry; the other plan buffers
    /// still drop before that destructor panic resumes. The three per-arena
    /// distinctness bitmaps are not governed
    /// by this ceiling: their size follows the arena's own reserved slots —
    /// one bit per slot. Their minimum reservation target is eight times
    /// the larger of `⌈reserved / 64⌉` words and four words. The allocator
    /// may retain more capacity than that request, which `MemoryReport`
    /// reports exactly. They are not tied to any one plan, so they stay
    /// warm regardless of how this field is set.
    pub retained_scratch_bytes: usize,
    /// Ceiling, in bytes, on each arena's own dead-block and reuse
    /// bookkeeping — the dead deque, the deferred deque, the free lists,
    /// the stretch tables and the live-history table — applied
    /// independently to the nodes, entries and children arenas. This
    /// bounds the logical payload of the entries those five hold, not
    /// their containers' own reserved capacity, which can exceed it.
    /// Adding a dead block, a free block, or a live-history record past
    /// this bound is skipped: the block stays allocated but untracked,
    /// exactly as it would with no bookkeeping at all, which only ever
    /// costs memory, never correctness. Lowering this value trims every
    /// arena's existing bookkeeping down to the new ceiling at once.
    pub dead_tracking_bytes: usize,
}

impl MemoryPolicy {
    const DEFAULT_RETAINED_SCRATCH_BYTES: usize = 1024 * 1024;
    const DEFAULT_DEAD_TRACKING_BYTES: usize = 8 * 1024 * 1024;

    /// Creates the default policy: a one mebibyte retained-scratch ceiling
    /// and an eight mebibyte dead-tracking ceiling per arena.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            retained_scratch_bytes: Self::DEFAULT_RETAINED_SCRATCH_BYTES,
            dead_tracking_bytes: Self::DEFAULT_DEAD_TRACKING_BYTES,
        }
    }

    /// Returns a copy with the retained-scratch ceiling replaced.
    #[must_use]
    pub const fn with_retained_scratch_bytes(mut self, retained_scratch_bytes: usize) -> Self {
        self.retained_scratch_bytes = retained_scratch_bytes;
        self
    }

    /// Returns a copy with the dead-tracking ceiling replaced.
    #[must_use]
    pub const fn with_dead_tracking_bytes(mut self, dead_tracking_bytes: usize) -> Self {
        self.dead_tracking_bytes = dead_tracking_bytes;
        self
    }
}

impl Default for MemoryPolicy {
    fn default() -> Self {
        Self::new()
    }
}
