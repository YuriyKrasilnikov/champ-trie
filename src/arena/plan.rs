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
use super::{ChampArena, ChildPatch, FingerprintPatch, NodePatch};

/// Marks `slot` of `marks` with `generation`, growing `marks` one slot at a
/// time if `slot` is past its current length, and reports whether `slot`
/// already carried that exact generation — a repeat within the plan
/// currently being checked. A mark left by an earlier generation, rejected,
/// applied or not, reads as unmarked: nothing here ever clears `marks`, so
/// distinctness holds by construction rather than by a cleanup pass that a
/// panic could skip.
fn mark_distinct(marks: &mut Vec<u32>, slot: usize, generation: u32) -> bool {
    if slot >= marks.len() {
        marks.resize(slot + 1, 0);
    }
    let repeat = marks[slot] == generation;
    marks[slot] = generation;
    repeat
}

impl<K, V> ChampArena<K, V> {
    /// Checks everything about the plan that can be checked before a write:
    /// every index is live, every node record is well formed, and every
    /// entry command has its prepared entry. A failure here is an internal
    /// error found before the window opens, so it leaves the storage intact
    /// — including every mark this call sets before the failing assertion:
    /// they carry this call's generation and nothing but a later call with
    /// the same generation, which never happens, would read them as a
    /// repeat.
    ///
    /// Distinctness is checked by one mark per arena slot, stamped with a
    /// generation that advances once per call (see
    /// [`ChampArena::next_plan_generation`]): the node arena's marks cover
    /// the `AdHash`-only and full-record patches together, since both write
    /// into it, the child arena gets its own marks, and entry targets get
    /// their own — a mark this call sets lets a repeat be caught wherever it
    /// sits in the plan, not only between adjacent targets, without sorting a
    /// copy of the plan's own indices.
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

        let generation = self.next_plan_generation();

        for &idx in &self.entry_targets {
            assert!(
                !mark_distinct(&mut self.entry_target_marks, idx.slot(), generation),
                "planned entry writes must name distinct slots"
            );
        }

        for &(idx, _) in &self.fingerprint_patches {
            assert!(
                !mark_distinct(&mut self.node_patch_marks, idx.slot(), generation),
                "planned node writes must name distinct slots"
            );
        }
        for &(idx, _) in &self.node_patches {
            assert!(
                !mark_distinct(&mut self.node_patch_marks, idx.slot(), generation),
                "planned node writes must name distinct slots"
            );
        }

        for &(idx, _) in &self.child_patches {
            assert!(
                !mark_distinct(&mut self.child_patch_marks, idx.slot(), generation),
                "planned child writes must name distinct slots"
            );
        }
    }

    /// Advances the generation [`check_plan`](Self::check_plan) stamps this
    /// call's marks with, resetting every mark vector when the counter would
    /// wrap so a stale mark can never be read back as a match: generation 0
    /// never occurs otherwise, since this always returns a value starting at
    /// 1, so a freshly grown, zero-filled slot in a mark vector never reads
    /// as already marked by the generation right after a reset.
    fn next_plan_generation(&mut self) -> u32 {
        if let Some(next) = self.plan_generation.checked_add(1) {
            self.plan_generation = next;
        } else {
            self.entry_target_marks.clear();
            self.node_patch_marks.clear();
            self.child_patch_marks.clear();
            self.plan_generation = 1;
        }
        self.plan_generation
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
    /// the entry buffer and the distinctness marks.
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
            entry_target_marks: BufferCounts {
                capacity: self.entry_target_marks.capacity(),
                item_bytes: mem::size_of::<u32>(),
            },
            node_patch_marks: BufferCounts {
                capacity: self.node_patch_marks.capacity(),
                item_bytes: mem::size_of::<u32>(),
            },
            child_patch_marks: BufferCounts {
                capacity: self.child_patch_marks.capacity(),
                item_bytes: mem::size_of::<u32>(),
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
            self.entry_target_marks = Vec::new();
            self.node_patch_marks = Vec::new();
            self.child_patch_marks = Vec::new();
            self.entry_alloc_scratch = Vec::new();
            self.child_alloc_scratch = Vec::new();
            self.merge_scratch = None;
            self.build_scratch = None;
        }
    }
}
