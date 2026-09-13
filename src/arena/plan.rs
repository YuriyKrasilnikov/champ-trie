//! Checking and applying the write plan.
//!
//! A plan is typed by what each write actually carries: entry writes name
//! only a slot, since the value to place already waits in [`ChampArena`]'s
//! entry buffer; node writes that would only change the `AdHash` field
//! carry that field alone; every other node write carries the whole record;
//! child writes carry one pointer. [`commit`](ChampArena::commit) applies
//! the four kinds in this fixed order — entries, `AdHash`-only node
//! patches, full node patches, child pointers — recording which kind
//! produced each write in [`CommandKind`] for the test suite alone.

use std::collections::VecDeque;
use std::mem;

use safe_bump::Idx;

use crate::memory::{BufferCounts, ScratchCounts};
use crate::node::{Entry, Node};

#[cfg(test)]
use super::CommandKind;
use super::{ChampArena, ChildPatch, FingerprintPatch, NodePatch, assert_distinct_scratch};

/// Bits per word of [`ChampArena::entry_target_bitmap`], one per `u64`.
const BITMAP_WORD_BITS: usize = 64;

/// Word index and single-bit mask for `slot` within a bitmap of
/// [`BITMAP_WORD_BITS`]-bit words.
const fn bitmap_position(slot: usize) -> (usize, u64) {
    (slot / BITMAP_WORD_BITS, 1_u64 << (slot % BITMAP_WORD_BITS))
}

impl<K, V> ChampArena<K, V> {
    /// Checks everything about the plan that can be checked before a write:
    /// every index is live, every node record is well formed, and every
    /// entry command has its prepared entry. A failure here is an internal
    /// error found before the window opens, so it leaves the storage intact.
    ///
    /// Node and child distinctness are each checked by one reused buffer,
    /// sorted and scanned for adjacent duplicates: the node arena's scan
    /// covers the `AdHash`-only and full-record patches together, since both
    /// write into it, then the child arena gets its own scan. Entry targets
    /// are checked by [`entry_target_bitmap`](super::ChampArena::entry_target_bitmap)
    /// instead: one bit per slot lets a repeat be caught wherever it sits in
    /// the plan, not only between adjacent targets, without sorting a copy
    /// of up to one entry per planned write.
    pub(super) fn check_plan(&mut self) {
        for &idx in &self.entry_targets {
            assert!(
                self.entries.is_valid(idx),
                "a planned entry write names a stale slot"
            );
        }
        assert!(
            self.entry_targets.len() <= self.entry_buffer.len(),
            "every entry command has a prepared entry"
        );
        for &idx in &self.entry_targets {
            let (word, bit) = bitmap_position(idx.slot());
            if word >= self.entry_target_bitmap.len() {
                self.entry_target_bitmap.resize(word + 1, 0);
            }
            assert!(
                self.entry_target_bitmap[word] & bit == 0,
                "planned entry writes must name distinct slots"
            );
            self.entry_target_bitmap[word] |= bit;
        }
        for &idx in &self.entry_targets {
            let (word, bit) = bitmap_position(idx.slot());
            self.entry_target_bitmap[word] &= !bit;
        }

        for &(idx, _) in &self.fingerprint_patches {
            assert!(
                self.nodes.is_valid(idx),
                "a planned node write names a stale slot"
            );
        }
        for &(idx, node) in &self.node_patches {
            assert!(
                self.nodes.is_valid(idx),
                "a planned node write names a stale slot"
            );
            assert!(
                node.layout_is_valid(),
                "CHAMP node bitmaps and allocation blocks disagree"
            );
        }
        for &(idx, _) in &self.child_patches {
            assert!(
                self.children.is_valid(idx),
                "a planned child write names a stale slot"
            );
        }

        for &(idx, _) in &self.fingerprint_patches {
            self.distinct_scratch.push(idx.slot());
        }
        for &(idx, _) in &self.node_patches {
            self.distinct_scratch.push(idx.slot());
        }
        assert_distinct_scratch(
            &mut self.distinct_scratch,
            "planned node writes must name distinct slots",
        );

        for &(idx, _) in &self.child_patches {
            self.distinct_scratch.push(idx.slot());
        }
        assert_distinct_scratch(
            &mut self.distinct_scratch,
            "planned child writes must name distinct slots",
        );
    }

    /// Opens the write window and applies every planned write, entries
    /// first, then `AdHash`-only node patches, then full node patches, then
    /// child pointers. Runs no user code: the only values it moves are the
    /// ones the plan already owns. Everything that can be checked about the
    /// plan is checked before the window opens.
    pub fn commit(&mut self) {
        self.check_plan();
        self.begin_write();

        // The entry buffer's tail, one per target in the same order, holds
        // this operation's prepared entries; swapping each into its target
        // slot is infallible and leaves no user value in a local while the
        // window is open, turning that same tail into the displaced values
        // `drop_displaced` will later find.
        let entry_targets = mem::take(&mut self.entry_targets);
        let base = self.entry_buffer.len() - entry_targets.len();
        for (i, &idx) in entry_targets.iter().enumerate() {
            let slot = self.entries.get_mut(idx);
            #[cfg(test)]
            self.applied.push(CommandKind::Entry);
            self.tracer.write_entry();
            mem::swap(slot, &mut self.entry_buffer[base + i]);
        }
        self.entry_targets = entry_targets;
        self.entry_targets.clear();

        let fingerprint_patches = mem::take(&mut self.fingerprint_patches);
        for &(idx, fingerprint) in &fingerprint_patches {
            #[cfg(test)]
            self.applied.push(CommandKind::Fingerprint);
            self.tracer.write_node();
            match self.nodes.get_mut(idx) {
                Node::Inner { adhash, .. } | Node::Collision { adhash, .. } => {
                    *adhash = fingerprint;
                }
            }
        }
        self.fingerprint_patches = fingerprint_patches;
        self.fingerprint_patches.clear();

        let node_patches = mem::take(&mut self.node_patches);
        for &(idx, node) in &node_patches {
            #[cfg(test)]
            self.applied.push(CommandKind::Node);
            self.tracer.write_node();
            *self.nodes.get_mut(idx) = node;
        }
        self.node_patches = node_patches;
        self.node_patches.clear();

        let child_patches = mem::take(&mut self.child_patches);
        for &(idx, child) in &child_patches {
            #[cfg(test)]
            self.applied.push(CommandKind::Child);
            self.tracer.write_child();
            *self.children.get_mut(idx) = child;
        }
        self.child_patches = child_patches;
        self.child_patches.clear();

        self.commit_dying();
    }

    /// Capacity and per-item byte size of the plan's four typed buffers,
    /// the entry buffer and the distinctness scratch.
    pub(crate) fn scratch_counts(&self) -> ScratchCounts {
        ScratchCounts {
            entry_buffer: BufferCounts {
                capacity: self.entry_buffer.capacity(),
                item_bytes: mem::size_of::<Entry<K, V>>(),
            },
            entry_targets: BufferCounts {
                capacity: self.entry_targets.capacity(),
                item_bytes: mem::size_of::<Idx<Entry<K, V>>>(),
            },
            fingerprint_patches: BufferCounts {
                capacity: self.fingerprint_patches.capacity(),
                item_bytes: mem::size_of::<FingerprintPatch<K, V>>(),
            },
            node_patches: BufferCounts {
                capacity: self.node_patches.capacity(),
                item_bytes: mem::size_of::<NodePatch<K, V>>(),
            },
            child_patches: BufferCounts {
                capacity: self.child_patches.capacity(),
                item_bytes: mem::size_of::<ChildPatch<K, V>>(),
            },
            distinct_scratch: BufferCounts {
                capacity: self.distinct_scratch.capacity(),
                item_bytes: mem::size_of::<usize>(),
            },
            entry_target_bitmap: BufferCounts {
                capacity: self.entry_target_bitmap.capacity(),
                item_bytes: mem::size_of::<u64>(),
            },
            entry_alloc_scratch: BufferCounts {
                capacity: self.entry_alloc_scratch.capacity(),
                item_bytes: mem::size_of::<Entry<K, V>>(),
            },
            child_alloc_scratch: BufferCounts {
                capacity: self.child_alloc_scratch.capacity(),
                item_bytes: mem::size_of::<Idx<Node<K, V>>>(),
            },
            merge_scratch_bytes: self
                .merge_scratch
                .as_ref()
                .map_or(0, super::MergeScratch::capacity_bytes),
            build_scratch_bytes: self
                .build_scratch
                .as_ref()
                .map_or(0, super::BuildScratch::capacity_bytes),
        }
    }

    /// Drops every scratch buffer's allocation when their combined capacity
    /// exceeds the memory policy's retained-scratch ceiling, one full reset
    /// rather than a partial shrink of each.
    pub fn enforce_scratch_retention(&mut self) {
        if self.scratch_counts().scratch_bytes() > self.policy.retained_scratch_bytes {
            self.entry_targets = Vec::new();
            self.fingerprint_patches = Vec::new();
            self.node_patches = Vec::new();
            self.child_patches = Vec::new();
            self.entry_buffer = VecDeque::new();
            self.distinct_scratch = Vec::new();
            self.entry_target_bitmap = Vec::new();
            self.entry_alloc_scratch = Vec::new();
            self.child_alloc_scratch = Vec::new();
            self.merge_scratch = None;
            self.build_scratch = None;
        }
    }
}
