//! Storage footprint of a map: allocated, live and dead arena slots.

/// Slot counts for the three internal arenas of a map.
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

/// Checkpoint records a map keeps for the handles it has issued.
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
/// Arena slots are allocated at the end and released only by a rollback or a
/// whole-map rebuild, so a slot that an entry block's reallocation left
/// unreferenced stays allocated until then. `allocated` counts every such
/// slot, `live` counts the slots the trie still references, and their
/// difference is the storage a rebuild would reclaim. `checkpoints` counts
/// the records the map keeps for its checkpoint handles.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MemoryReport {
    /// Slots allocated in each arena since construction or the last
    /// whole-map rebuild, referenced or not.
    pub allocated: ArenaCounts,
    /// Slots each arena can hold before its backing storage grows.
    pub capacity: ArenaCounts,
    /// Slots the live trie references.
    pub live: ArenaCounts,
    /// Bytes one slot of each arena occupies.
    pub slot_bytes: ArenaCounts,
    /// Records kept for checkpoint handles.
    pub checkpoints: CheckpointCounts,
}

impl MemoryReport {
    /// Allocated slots the live trie no longer references, per arena.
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

    /// Bytes reserved by the arenas' backing storage.
    #[must_use]
    pub const fn capacity_bytes(self) -> usize {
        self.capacity.bytes(self.slot_bytes)
    }
}
