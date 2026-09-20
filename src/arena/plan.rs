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

use std::collections::{BTreeMap, VecDeque};
use std::mem;

use safe_bump::{Block, Idx};

use crate::memory::{BufferCounts, ScratchCounts};
use crate::node::{Entry, Node};

#[cfg(test)]
use super::CommandKind;
use super::{
    ChampArena, ChildClaim, ChildPatch, EntryClaim, FingerprintPatch, NodeClaim, NodePatch,
};

/// Reserved capacity of every width bucket in a dying-block grouping map,
/// plus one per bucket standing in for the map's own per-key node.
fn width_map_capacity<T>(map: &BTreeMap<usize, Vec<T>>) -> usize {
    map.values().map(Vec::capacity).sum::<usize>() + map.len()
}

/// One bit per arena slot, tracking which slots the plan currently being
/// checked has already named. [`assert_distinct`] always clears every bit
/// it sets before returning, so this holds no state between calls: its only
/// cost is the word vector's capacity, one bit per slot any plan has ever
/// touched.
#[derive(Default)]
pub(super) struct SlotBits {
    words: Vec<u64>,
    #[cfg(test)]
    last_reserve_exact_request: Option<usize>,
}

/// Bits held by one word of a [`SlotBits`].
const BITS_PER_WORD: usize = 64;

/// Words a [`SlotBits`] reserves even for a handful of slots: below this,
/// growing one word at a time under `Vec`'s own amortized doubling would
/// already reserve more than the bits in use call for.
const MIN_WORDS: usize = 4;

/// The minimum word request for an active bitmap whose arena has this
/// reserved slot capacity. The allocator may return more words.
fn reservation_words(arena_capacity: usize) -> usize {
    arena_capacity.div_ceil(BITS_PER_WORD).max(MIN_WORDS)
}

impl SlotBits {
    pub(super) const fn new() -> Self {
        Self {
            words: Vec::new(),
            #[cfg(test)]
            last_reserve_exact_request: None,
        }
    }

    /// Words reserved by the backing storage.
    pub(super) const fn capacity(&self) -> usize {
        self.words.capacity()
    }

    /// Words the backing storage's current length spans, test builds only:
    /// the oracle [`capacity`](Self::capacity) is checked against.
    #[cfg(test)]
    pub(super) const fn len(&self) -> usize {
        self.words.len()
    }

    /// The most recent logical request passed to `Vec::reserve_exact`.
    #[cfg(test)]
    pub(super) const fn last_reserve_exact_request(&self) -> Option<usize> {
        self.last_reserve_exact_request
    }

    /// Requests enough capacity to name any slot below
    /// `arena_capacity` without a further reallocation, or the `MIN_WORDS`
    /// floor if that comes to fewer. Called once per plan, before its own
    /// distinctness scan below names anything: a plan naming many slots a
    /// prior one never reached then costs this one reservation instead of
    /// one for every word [`set`](Self::set)'s own bit-setting loop
    /// crosses into as it goes. The request follows observed arena capacity
    /// growth, so it does not grow one word at a time across small plans.
    pub(super) fn reserve_for(&mut self, arena_capacity: usize) {
        let target = reservation_words(arena_capacity);
        if target > self.words.capacity() {
            let additional = target - self.words.len();
            #[cfg(test)]
            {
                self.last_reserve_exact_request = Some(additional);
            }
            self.words.reserve_exact(additional);
        }
    }

    /// Sets the bit for `slot`, growing the backing storage if `slot`
    /// falls past it — [`reserve_for`](Self::reserve_for) already covers
    /// every slot an arena's current reserved capacity allows, so this only ever
    /// reallocates for a slot named past that, which never happens through
    /// [`assert_distinct`] — and reports whether the bit was already set.
    fn set(&mut self, slot: usize) -> bool {
        let word = slot / BITS_PER_WORD;
        if word >= self.words.len() {
            let needed = word + 1;
            if needed > self.words.capacity() {
                let target = needed.max(MIN_WORDS);
                self.words.reserve_exact(target - self.words.len());
            }
            self.words.resize(needed, 0);
        }
        let bit = 1_u64 << (slot % BITS_PER_WORD);
        let already = self.words[word] & bit != 0;
        self.words[word] |= bit;
        already
    }

    /// Clears the bit for `slot`. A no-op past the current length: no call
    /// that could reach this one ever set a bit there.
    fn clear(&mut self, slot: usize) {
        let word = slot / BITS_PER_WORD;
        if let Some(w) = self.words.get_mut(word) {
            *w &= !(1_u64 << (slot % BITS_PER_WORD));
        }
    }
}

/// Checks that every position in `0..len`, projected to an arena slot by
/// `slot_at`, names a slot distinct from every other one in this call,
/// setting each one's bit in `bits` as it goes. A guard clears every bit
/// this call set — the prefix of positions already checked — when this
/// function returns, whether normally or by unwinding through the
/// `assert!` below, so a rejected plan leaves `bits` exactly as it found
/// it, and a later, legitimate plan naming the same slot is never
/// spuriously rejected by a bit this call left set.
fn assert_distinct(
    bits: &mut SlotBits,
    len: usize,
    slot_at: impl Fn(usize) -> usize,
    message: &str,
) {
    struct ClearOnReturn<'a, F: Fn(usize) -> usize> {
        bits: &'a mut SlotBits,
        slot_at: F,
        processed: usize,
    }

    impl<F: Fn(usize) -> usize> Drop for ClearOnReturn<'_, F> {
        fn drop(&mut self) {
            for position in 0..self.processed {
                self.bits.clear((self.slot_at)(position));
            }
        }
    }

    let mut guard = ClearOnReturn {
        bits,
        slot_at,
        processed: 0,
    };
    for position in 0..len {
        let slot = (guard.slot_at)(position);
        let repeat = guard.bits.set(slot);
        guard.processed += 1;
        assert!(!repeat, "{message}");
    }
}

impl<K, V> ChampArena<K, V> {
    /// Checks everything about the plan that can be checked before a write:
    /// every index is live, every node record is well formed, and every
    /// entry command has its prepared entry. A failure here is an internal
    /// error found before the window opens, so it leaves the storage intact
    /// — [`assert_distinct`] undoes every bit this call's distinctness scan
    /// set before the failing assertion propagates, so nothing here leaves a
    /// trace a later plan could trip over.
    ///
    /// Distinctness is checked by one bit per arena slot: the node arena's
    /// bits cover the `AdHash`-only and full-record patches together, since
    /// both write into it, the child arena gets its own bits, and entry
    /// targets get their own — a bit this call sets lets a repeat be caught
    /// wherever it sits in the plan, not only between adjacent targets,
    /// without sorting a copy of the plan's own indices.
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

        if !self.entry_targets.is_empty() {
            self.entry_target_bits.reserve_for(self.entries.capacity());
        }
        let entry_targets = &self.entry_targets;
        assert_distinct(
            &mut self.entry_target_bits,
            entry_targets.len(),
            |i| entry_targets[i].slot(),
            "planned entry writes must name distinct slots",
        );

        let fingerprint_patches = &self.fingerprint_patches;
        let node_patches = &self.node_patches;
        let fingerprint_len = fingerprint_patches.len();
        if fingerprint_len + node_patches.len() > 0 {
            self.node_patch_bits.reserve_for(self.nodes.capacity());
        }
        assert_distinct(
            &mut self.node_patch_bits,
            fingerprint_len + node_patches.len(),
            |i| {
                if i < fingerprint_len {
                    fingerprint_patches[i].0.slot()
                } else {
                    node_patches[i - fingerprint_len].0.slot()
                }
            },
            "planned node writes must name distinct slots",
        );

        if !self.child_patches.is_empty() {
            self.child_patch_bits.reserve_for(self.children.capacity());
        }
        let child_patches = &self.child_patches;
        assert_distinct(
            &mut self.child_patch_bits,
            child_patches.len(),
            |i| child_patches[i].0.slot(),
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
    /// the entry buffer, the distinctness bitmaps, the dying-block
    /// trackers and the claimed-handle buffers.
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
            entry_target_bits: BufferCounts {
                capacity: self.entry_target_bits.capacity(),
                item_bytes: mem::size_of::<u64>(),
            },
            node_patch_bits: BufferCounts {
                capacity: self.node_patch_bits.capacity(),
                item_bytes: mem::size_of::<u64>(),
            },
            child_patch_bits: BufferCounts {
                capacity: self.child_patch_bits.capacity(),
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
            dying_nodes: BufferCounts {
                capacity: self.dying_nodes.capacity(),
                item_bytes: mem::size_of::<Idx<Node<K, V>>>(),
            },
            dying_entries: BufferCounts {
                capacity: width_map_capacity(&self.dying_entries),
                item_bytes: mem::size_of::<Block<Entry<K, V>>>(),
            },
            dying_children: BufferCounts {
                capacity: width_map_capacity(&self.dying_children),
                item_bytes: mem::size_of::<Block<Idx<Node<K, V>>>>(),
            },
            claimed_nodes: BufferCounts {
                capacity: self.claimed_nodes.capacity(),
                item_bytes: mem::size_of::<NodeClaim<K, V>>(),
            },
            claimed_entries: BufferCounts {
                capacity: self.claimed_entries.capacity(),
                item_bytes: mem::size_of::<EntryClaim<K, V>>(),
            },
            claimed_children: BufferCounts {
                capacity: self.claimed_children.capacity(),
                item_bytes: mem::size_of::<ChildClaim<K, V>>(),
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

    /// Drops every plan-proportional scratch buffer's allocation when their
    /// combined capacity exceeds the memory policy's retained-scratch
    /// ceiling, one full reset rather than a partial shrink of each. The
    /// three per-arena distinctness bitmaps are never reset here: their
    /// size follows the arena, not this plan, so counting them toward the
    /// ceiling would drop every warm buffer on a large arena regardless of
    /// how small the plan itself was.
    ///
    /// A non-empty entry buffer is cleanup debt: an earlier interrupted
    /// cleanup left values still waiting there for
    /// [`drop_displaced`](super::ChampArena::drop_displaced), which destroys
    /// them one at a time and leaves the rest in place when a destructor
    /// panics. Resetting a non-empty buffer here would destroy every value
    /// it still holds in the same drop call instead, so this only ever
    /// releases its capacity once it is already empty.
    pub fn enforce_scratch_retention(&mut self) {
        if self.scratch_counts().plan_scratch_bytes() > self.policy.retained_scratch_bytes {
            self.entry_targets = Vec::new();
            self.fingerprint_patches = Vec::new();
            self.node_patches = Vec::new();
            self.child_patches = Vec::new();
            if self.entry_buffer.is_empty() {
                self.entry_buffer = VecDeque::new();
            }
            self.entry_alloc_scratch = Vec::new();
            self.child_alloc_scratch = Vec::new();
            self.dying_nodes = Vec::new();
            self.dying_entries = BTreeMap::new();
            self.dying_children = BTreeMap::new();
            self.claimed_nodes = Vec::new();
            self.claimed_entries = Vec::new();
            self.claimed_children = Vec::new();
            self.merge_scratch = None;
            self.build_scratch = None;
        }
    }
}

#[cfg(test)]
mod slot_bits_tests {
    use super::{MIN_WORDS, SlotBits, reservation_words};

    #[test]
    fn reservation_request_rounds_reserved_slots_to_words() {
        assert_eq!(reservation_words(0), MIN_WORDS);
        assert_eq!(reservation_words(256), MIN_WORDS);
        assert_eq!(reservation_words(257), 5);
        let mut bits = SlotBits::new();
        bits.reserve_for(257);
        assert_eq!(bits.last_reserve_exact_request(), Some(5));
        assert!(bits.capacity() >= 5);
        assert_eq!(bits.len(), 0);
        let retained_capacity = bits.capacity();
        bits.words.resize(4, 0);
        bits.reserve_for((retained_capacity + 1) * 64);
        assert_eq!(
            bits.last_reserve_exact_request(),
            Some(retained_capacity + 1 - bits.len())
        );
    }
}
