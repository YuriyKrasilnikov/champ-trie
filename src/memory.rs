//! Storage footprint of a map: allocated, live and dead arena slots.

/// Slot counts for the three internal arenas of a map.
///
/// Exhaustive: the three fields mirror the map's fixed nodes/entries/children
/// arena split, a closed set the map's own architecture does not grow.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct ArenaCounts {
    /// Trie nodes.
    pub nodes: usize,
    /// Inline key-value entries.
    pub entries: usize,
    /// Child pointers.
    pub children: usize,
}

impl ArenaCounts {
    /// Multiplies each count by the matching per-slot byte size and sums.
    #[must_use]
    pub const fn bytes(self, slot_bytes: Self) -> usize {
        self.nodes * slot_bytes.nodes
            + self.entries * slot_bytes.entries
            + self.children * slot_bytes.children
    }

    const fn saturating_sub(self, other: Self) -> Self {
        Self {
            nodes: self.nodes.saturating_sub(other.nodes),
            entries: self.entries.saturating_sub(other.entries),
            children: self.children.saturating_sub(other.children),
        }
    }
}

/// Capacity and per-item byte size of one retained scratch buffer.
#[non_exhaustive]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct BufferCounts {
    /// Items the buffer can hold before its backing storage grows.
    pub capacity: usize,
    /// Bytes one item occupies.
    pub item_bytes: usize,
}

impl BufferCounts {
    /// Bytes reserved by this buffer's backing storage.
    #[must_use]
    pub const fn bytes(self) -> usize {
        self.capacity * self.item_bytes
    }
}

/// Capacity of every scratch buffer a map keeps between calls.
///
/// Two groups: the plan-proportional buffers
/// `MemoryPolicy::retained_scratch_bytes` governs — the entry buffer, the
/// four typed plan buffers, the two allocation staging buffers, the
/// per-depth merge and build pools, the dying-block trackers, and the
/// claimed-handle buffers — and the three per-arena distinctness bitmaps,
/// which follow the arena's own size instead and are not governed by that
/// ceiling.
#[non_exhaustive]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct ScratchCounts {
    /// Entries a running operation's entry commands will place, or that an
    /// earlier commit displaced and no drop has reached yet.
    pub entry_buffer: BufferCounts,
    /// Targets of planned entry writes.
    pub entry_targets: BufferCounts,
    /// Planned node writes that change only the `AdHash` field.
    pub fingerprint_patches: BufferCounts,
    /// Planned node writes that replace the whole record.
    pub node_patches: BufferCounts,
    /// Planned child-pointer writes.
    pub child_patches: BufferCounts,
    /// One bit per entries-arena slot the plan's entry-target distinctness
    /// check has ever named, packed into `u64` words: `capacity` counts
    /// words, and `item_bytes` is the eight bytes each word occupies.
    pub entry_target_bits: BufferCounts,
    /// One bit per nodes-arena slot the plan's node-write distinctness
    /// check has ever named, packed the same way as `entry_target_bits`.
    pub node_patch_bits: BufferCounts,
    /// One bit per children-arena slot the plan's child-write distinctness
    /// check has ever named, packed the same way as `entry_target_bits`.
    pub child_patch_bits: BufferCounts,
    /// Scratch holding a fresh entry block's values between reading them
    /// from the caller's iterator and writing them into a reused block or a
    /// freshly allocated one.
    pub entry_alloc_scratch: BufferCounts,
    /// Scratch holding a fresh child block's values, the same role as
    /// `entry_alloc_scratch` for child pointers.
    pub child_alloc_scratch: BufferCounts,
    /// Node records the running operation's plan has found unreachable,
    /// pending the arena's dead-block tracking at commit.
    pub dying_nodes: BufferCounts,
    /// Entry blocks the running operation's plan has found unreachable,
    /// grouped by width: `capacity` sums every width bucket's own reserved
    /// capacity, plus one per bucket standing in for the grouping map's own
    /// per-key node; `item_bytes` is one entry-block handle's own size.
    pub dying_entries: BufferCounts,
    /// Child blocks the running operation's plan has found unreachable, the
    /// same shape as `dying_entries` for child-block handles.
    pub dying_children: BufferCounts,
    /// Node handles the running operation's plan has claimed from the
    /// persistent reuse state, on loan until the operation commits.
    pub claimed_nodes: BufferCounts,
    /// Entry-block handles the running operation's plan has claimed from
    /// the persistent reuse state, the same role as `claimed_nodes`.
    pub claimed_entries: BufferCounts,
    /// Child-block handles the running operation's plan has claimed from
    /// the persistent reuse state, the same role as `claimed_nodes`.
    pub claimed_children: BufferCounts,
    /// Bytes reserved by a batch merge's per-depth buffers and by the array
    /// of per-depth descriptors that holds them. A depth no merge has
    /// reached reserves nothing; a depth one has reached holds room for the
    /// widest node rebuilt there. Zero until the first batch that ever needs
    /// a buffer of its own.
    pub merge_scratch_bytes: usize,
    /// Bytes reserved by a freshly built subtree's per-depth buffers and by
    /// the array of per-depth descriptors that holds them, on the same terms
    /// as `merge_scratch_bytes`. Zero until the first build that ever needs
    /// a buffer of its own.
    pub build_scratch_bytes: usize,
}

impl ScratchCounts {
    /// Bytes reserved by every scratch buffer's backing storage: the
    /// plan-proportional buffers and the distinctness bitmaps together.
    #[must_use]
    pub const fn scratch_bytes(self) -> usize {
        self.plan_scratch_bytes() + self.distinctness_bitmap_bytes()
    }

    /// Bytes reserved by the buffers whose size follows the write plan
    /// rather than the arena: the entry buffer, the four typed plan
    /// buffers, the two allocation staging buffers, the per-depth merge and
    /// build pools, the dying-block trackers, and the claimed-handle
    /// buffers. This is the sum `MemoryPolicy::retained_scratch_bytes`
    /// bounds.
    #[must_use]
    pub const fn plan_scratch_bytes(self) -> usize {
        self.entry_buffer.bytes()
            + self.entry_targets.bytes()
            + self.fingerprint_patches.bytes()
            + self.node_patches.bytes()
            + self.child_patches.bytes()
            + self.entry_alloc_scratch.bytes()
            + self.child_alloc_scratch.bytes()
            + self.dying_nodes.bytes()
            + self.dying_entries.bytes()
            + self.dying_children.bytes()
            + self.claimed_nodes.bytes()
            + self.claimed_entries.bytes()
            + self.claimed_children.bytes()
            + self.merge_scratch_bytes
            + self.build_scratch_bytes
    }

    /// Bytes reserved by the three per-arena distinctness bitmaps: one bit
    /// per slot up to the highest slot a plan has ever named there, its own
    /// word capacity exactly that many words, or four if that comes to
    /// fewer, so at most the larger of `⌈reserved / 8⌉` bytes and 32 bytes
    /// per arena, where `reserved` is that arena's reserved slot count.
    /// Their size follows the arena, not any one plan, so
    /// `MemoryPolicy::retained_scratch_bytes` does not bound this sum.
    #[must_use]
    pub const fn distinctness_bitmap_bytes(self) -> usize {
        self.entry_target_bits.bytes()
            + self.node_patch_bits.bytes()
            + self.child_patch_bits.bytes()
    }

    /// Every `BufferCounts` field, named explicitly rather than derived from
    /// [`plan_scratch_bytes`](Self::plan_scratch_bytes) or
    /// [`distinctness_bitmap_bytes`](Self::distinctness_bitmap_bytes): the
    /// oracle a test sums independently and compares against
    /// [`scratch_bytes`](Self::scratch_bytes).
    #[cfg(test)]
    pub(crate) const fn all_buffer_counts(&self) -> [BufferCounts; 16] {
        [
            self.entry_buffer,
            self.entry_targets,
            self.fingerprint_patches,
            self.node_patches,
            self.child_patches,
            self.entry_target_bits,
            self.node_patch_bits,
            self.child_patch_bits,
            self.entry_alloc_scratch,
            self.child_alloc_scratch,
            self.dying_nodes,
            self.dying_entries,
            self.dying_children,
            self.claimed_nodes,
            self.claimed_entries,
            self.claimed_children,
        ]
    }
}

/// Checkpoint records a map keeps for the handles it has issued.
#[non_exhaustive]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct CheckpointCounts {
    /// Checkpoints with at least one live handle.
    pub held: usize,
    /// Record slots held in storage, free ones included; zero once the last
    /// handle is gone.
    pub records: usize,
    /// Bytes one record occupies.
    pub record_bytes: usize,
}

/// Storage footprint of a [`ChampMap`](crate::ChampMap) at one moment.
///
/// Arena slots are allocated at the end and reclaimed by a rollback, a
/// whole-map rebuild, or reuse by a later allocation of matching width.
/// `allocated` counts every slot ever handed out this way, `live` counts the
/// slots the trie still references, and `reusable` counts the rest: every
/// slot no longer referenced is tracked as available for the next
/// allocation of its width the moment it stops being live, and stays
/// tracked across a rollback that undoes a later reuse of it — unless
/// tracking it would push an arena's own bookkeeping past
/// `MemoryPolicy::dead_tracking_bytes`, in which case it is left allocated
/// but untracked instead, and `reusable` undercounts `dead` by exactly
/// those slots. `checkpoints` counts the records the map keeps for its
/// checkpoint handles.
#[non_exhaustive]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MemoryReport {
    /// Slots allocated in each arena since construction or the last
    /// whole-map rebuild, referenced or not.
    pub allocated: ArenaCounts,
    /// Slots each arena can hold before its backing storage grows.
    pub capacity: ArenaCounts,
    /// Slots the live trie references.
    pub live: ArenaCounts,
    /// Slots no longer referenced by the live trie, tracked as available
    /// for the next allocation of their width, in each arena: equal to
    /// `allocated` minus `live` except where the dead-tracking ceiling was
    /// reached, where it is less.
    pub reusable: ArenaCounts,
    /// Bytes one slot of each arena occupies.
    pub slot_bytes: ArenaCounts,
    /// Records kept for checkpoint handles.
    pub checkpoints: CheckpointCounts,
    /// Capacity of the map's scratch buffers: the plan-proportional ones
    /// the memory policy governs and the per-arena distinctness bitmaps it
    /// does not; see [`ScratchCounts`].
    pub scratch: ScratchCounts,
    /// Logical bookkeeping payload each arena's own dead-block and reuse
    /// tracking holds — the dead deque, the deferred deque, the free lists,
    /// the stretch tables and the live-history table, each entry counted at
    /// its own in-memory size — capped independently per arena by
    /// `MemoryPolicy::dead_tracking_bytes`. Not the containers' own
    /// reserved capacity, which can exceed this.
    pub dead_tracking_bytes: ArenaCounts,
}

impl MemoryReport {
    /// Allocated slots the live trie no longer references, per arena: equal
    /// to `reusable` in every arena, unless some arena's dead-tracking
    /// ceiling was reached, in which case `reusable` is less there.
    #[must_use]
    pub const fn dead(self) -> ArenaCounts {
        self.allocated.saturating_sub(self.live)
    }

    /// Bytes held by allocated slots.
    #[must_use]
    pub const fn allocated_bytes(self) -> usize {
        self.allocated.bytes(self.slot_bytes)
    }

    /// Bytes held by the slots the live trie references.
    #[must_use]
    pub const fn live_bytes(self) -> usize {
        self.live.bytes(self.slot_bytes)
    }

    /// Bytes reserved by the arenas' and the scratch buffers' backing
    /// storage, plus `dead_tracking_bytes`'s logical bookkeeping payload —
    /// not that payload's own containers' reserved capacity, which this
    /// total does not otherwise account for.
    #[must_use]
    pub const fn capacity_bytes(self) -> usize {
        self.capacity.bytes(self.slot_bytes)
            + self.scratch.scratch_bytes()
            + self.dead_tracking_bytes.nodes
            + self.dead_tracking_bytes.entries
            + self.dead_tracking_bytes.children
    }
}
