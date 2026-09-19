//! Contiguous arena-backed storage.
//!
//! The adapter owns the three arenas, the registry of checkpoints issued on
//! them, and the state of one mutating operation: the front snapshot the
//! operation plans against, the writes it has planned, the entries those
//! writes will place, the entries they displaced, which are dropped only
//! after the operation has published, and the write window.
//!
//! The write window is open from the first structural write of an operation
//! until the map has published its new root, length and fingerprint. No user
//! code runs inside it. A panic inside it is an internal failure that leaves
//! the storage half written, so the window stays open and every later
//! operation on this storage is refused.

use std::collections::{BTreeMap, VecDeque};
use std::sync::{Arc, OnceLock};

use safe_bump::{Arena, Block, Idx};

use crate::ArenaCounts;
use crate::node::{Entry, Node};
use crate::ops::batch::MergeScratch;
use crate::ops::trace::TraceCounters;
use crate::ops::tree_builder::BuildScratch;
use crate::policy::MemoryPolicy;
use crate::registry::Registry;
use crate::store::StoreCheckpoint;

use plan::SlotBits;
use reuse::{Claim, ReuseState};

mod champ_store;
mod dying;
mod plan;
mod reuse;

/// One planned `AdHash`-only node patch: target slot and new fingerprint.
type FingerprintPatch<K, V> = (Idx<Node<K, V>>, u64);
/// One planned full node-record write: target slot and replacement record.
type NodePatch<K, V> = (Idx<Node<K, V>>, Node<K, V>);
/// One planned child-pointer write: target slot and replacement pointer.
type ChildPatch<K, V> = (Idx<Idx<Node<K, V>>>, Idx<Node<K, V>>);
/// Blocks a running plan has marked dying, grouped by width.
type DyingBlocks<T> = BTreeMap<usize, Vec<Block<T>>>;
/// Bound on how many empty width buckets a plan's dying maps or an arena's
/// free lists keep allocated, mapped to an empty `Vec`, rather than dropping.
/// An inner node's data and children counts are both in `1..=32`, so
/// retaining one empty bucket per width up to this count keeps the ordinary
/// working set of widths warm across operations; a width visited beyond it —
/// a collision entry or child block can be any width — pays for its own
/// bucket once past the bound, and every empty bucket is swept out together
/// the moment a new one would exceed it.
///
/// Each retained empty bucket costs its width key's `BTreeMap` node plus its
/// `Vec`'s own reserved capacity, on top of whatever
/// `MemoryPolicy::dead_tracking_bytes` already tracks: that ceiling bounds
/// the dead deque's, the deferred deque's, the free lists', the stretch
/// tables' and the live-history table's own entries, not the containers
/// holding them.
const EMPTY_BUCKET_RETENTION: usize = 32;
/// A node handle a running plan has claimed from the persistent reuse state.
type NodeClaim<K, V> = Claim<Idx<Node<K, V>>>;
/// An entry-block handle a running plan has claimed from the persistent
/// reuse state.
type EntryClaim<K, V> = Claim<Block<Entry<K, V>>>;
/// A child-block handle a running plan has claimed from the persistent
/// reuse state.
type ChildClaim<K, V> = Claim<Block<Idx<Node<K, V>>>>;

/// Storage backend using three [`Arena`]s.
pub struct ChampArena<K, V> {
    nodes: Arena<Node<K, V>>,
    entries: Arena<Entry<K, V>>,
    children: Arena<Idx<Node<K, V>>>,
    tracer: TraceCounters,
    // Lazily materialized: a map that never calls `checkpoint` never pays
    // for the registry's heap allocation. `OnceLock` keeps the shared,
    // `&self`-taking `checkpoint` safe under concurrent callers: the first
    // caller performs the one allocation and every racing caller observes
    // the same `Arc`.
    registry: OnceLock<Arc<Registry>>,
    /// Front the running operation plans against: slots at or beyond it in
    /// each arena belong to no live checkpoint and may be written in place.
    front: ArenaCounts,
    /// Targets of planned entry writes, in the order of the prepared
    /// entries: applying entry command `i` replaces the entry named here
    /// with the prepared entry at position `i`.
    entry_targets: Vec<Idx<Entry<K, V>>>,
    /// Planned node writes whose record would differ from the one already
    /// stored only in the `AdHash` field.
    fingerprint_patches: Vec<FingerprintPatch<K, V>>,
    /// Planned node writes that replace the whole record.
    node_patches: Vec<NodePatch<K, V>>,
    /// Planned child-pointer writes.
    child_patches: Vec<ChildPatch<K, V>>,
    /// Per-entries-arena-slot bit for [`check_plan`](ChampArena::check_plan)'s
    /// entry-target distinctness scan: set while a slot is checked against
    /// this call's own targets, and always cleared again before the call
    /// returns, so between calls every bit reads unset.
    entry_target_bits: SlotBits,
    /// Per-nodes-arena-slot bit, the same role as `entry_target_bits` for
    /// [`check_plan`](ChampArena::check_plan)'s node-write distinctness scan,
    /// covering `fingerprint_patches` and `node_patches` together since both
    /// write into the nodes arena.
    node_patch_bits: SlotBits,
    /// Per-children-arena-slot bit, the same role as `entry_target_bits`
    /// for [`check_plan`](ChampArena::check_plan)'s child-write distinctness
    /// scan.
    child_patch_bits: SlotBits,
    /// The entry buffer, front to back: entries an earlier commit displaced
    /// that [`drop_displaced`](Self::drop_displaced) has not yet reached;
    /// the running operation's own adopted batch, the entries still waiting
    /// to be read and taken as a merge decides where each belongs, if any;
    /// then one entry per `entry_targets` slot for the running operation.
    /// Before its commit, that last segment holds the entries the operation
    /// will place; the commit swaps each into its target slot, turning the
    /// same segment into the entries that slot held before, awaiting their
    /// own drop. Consuming an adopted entry removes it, so the buffer never
    /// holds an adopted batch and its planned writes at their full combined
    /// size at once.
    entry_buffer: VecDeque<Entry<K, V>>,
    /// Length of `entry_buffer` when the running operation began:
    /// [`discard_plan`](crate::store::ChampStore::discard_plan) truncates
    /// back to this, dropping both the operation's own unconsumed adopted
    /// entries, if any, and its planned writes.
    entry_buffer_floor: usize,
    /// Node records the running operation's plan has found unreachable,
    /// pending the arenas' dead lists at commit; also the source of a later
    /// allocation's own within-plan reuse (LIFO, by `Vec::pop`), since every
    /// node handle has the same width.
    dying_nodes: Vec<Idx<Node<K, V>>>,
    /// Entry blocks the running operation's plan has found unreachable,
    /// grouped by width so a later allocation's within-plan reuse can find
    /// one of matching width without scanning the others. An emptied width
    /// key can stay mapped to an empty `Vec` until the commit drain sweeps
    /// it out; see [`EMPTY_BUCKET_RETENTION`].
    dying_entries: DyingBlocks<Entry<K, V>>,
    /// Child blocks the running operation's plan has found unreachable,
    /// grouped the same way as `dying_entries`.
    dying_children: DyingBlocks<Idx<Node<K, V>>>,
    /// Node slots available for reuse below the front.
    reuse_nodes: ReuseState<Idx<Node<K, V>>>,
    /// Entry blocks available for reuse below the front.
    reuse_entries: ReuseState<Block<Entry<K, V>>>,
    /// Child blocks available for reuse below the front.
    reuse_children: ReuseState<Block<Idx<Node<K, V>>>>,
    /// Node handles the running operation's plan has claimed from
    /// `reuse_nodes`, on loan until the operation commits, settling each
    /// claim as live content, or discards, returning every one to exactly
    /// where it came from.
    claimed_nodes: Vec<NodeClaim<K, V>>,
    /// Entry-block handles the running operation's plan has claimed from
    /// `reuse_entries`, the same role as `claimed_nodes`.
    claimed_entries: Vec<EntryClaim<K, V>>,
    /// Child-block handles the running operation's plan has claimed from
    /// `reuse_children`, the same role as `claimed_nodes`.
    claimed_children: Vec<ChildClaim<K, V>>,
    /// Reused scratch buffer for [`alloc_entries`](crate::store::ChampStore::alloc_entries):
    /// the caller's iterator is collected here first so its length is known
    /// before choosing a reused block or a fresh one, then drained straight
    /// into the target — a reused block's slots or the entries arena's own
    /// [`alloc_block`](safe_bump::Arena::alloc_block) — leaving this empty
    /// but still warm for the next call. Capacity is never shrunk here; see
    /// [`enforce_scratch_retention`](Self::enforce_scratch_retention).
    entry_alloc_scratch: Vec<Entry<K, V>>,
    /// Reused scratch buffer for
    /// [`alloc_children`](crate::store::ChampStore::alloc_children), the
    /// same role as `entry_alloc_scratch` for child pointers.
    child_alloc_scratch: Vec<Idx<Node<K, V>>>,
    /// Per-depth batch-merge scratch, on loan to at most one running merge
    /// at a time; absent until the first merge that ever needs one, and
    /// warm across every later call once allocated.
    merge_scratch: Option<MergeScratch<K, V>>,
    /// Per-depth subtree-build scratch, on loan to at most one running build
    /// at a time; absent until the first caller that ever needs one — a
    /// batch whose plan never builds a fresh subtree leaves this `None` for
    /// its whole run — and warm across every later call once allocated.
    build_scratch: Option<BuildScratch<K, V>>,
    /// A value prepared for the caller, kept here across the write window so
    /// that an internal failure inside it cannot drop the value while
    /// unwinding.
    parked: Option<V>,
    /// Whether the write window is open.
    window: WriteWindow,
    /// Ceiling on how much scratch this storage keeps warm between
    /// mutations.
    policy: MemoryPolicy,
    /// Kinds of the commands applied so far in the write window currently
    /// open, in application order; cleared when the window opens.
    #[cfg(test)]
    applied: Vec<CommandKind>,
    /// Nodes the running operation's plan has reused from `dying_nodes`,
    /// audited so the read path can catch a later step of the same plan
    /// reading one of them; cleared when a new operation begins.
    #[cfg(test)]
    reused_in_plan_nodes: Vec<Idx<Node<K, V>>>,
    /// Entry blocks the running operation's plan has reused from
    /// `dying_entries`, audited the same way as `reused_in_plan_nodes`.
    #[cfg(test)]
    reused_in_plan_entries: Vec<Block<Entry<K, V>>>,
    /// Child blocks the running operation's plan has reused from
    /// `dying_children`, audited the same way as `reused_in_plan_nodes`.
    #[cfg(test)]
    reused_in_plan_children: Vec<Block<Idx<Node<K, V>>>>,
    /// Length `entry_buffer` held at the start of the most recent
    /// `adopt_entries` call, before it replaced the buffer's contents;
    /// `adopt_entries` requires this to always be zero.
    #[cfg(test)]
    entry_buffer_len_at_adopt: Option<usize>,
    /// Elements `take_prepared_entry` has shifted so far, summed over every
    /// call: the smaller of the removed slot's distance to either end of
    /// the buffer, the cost `VecDeque::remove` pays internally.
    #[cfg(test)]
    entry_take_shift_total: u64,
}

#[cfg(test)]
mod applied;
#[cfg(test)]
pub use applied::CommandKind;
#[cfg(test)]
mod audit;
#[cfg(test)]
mod positions;
#[cfg(test)]
pub use reuse::regimes::{ALL_REGIMES, REGIME_COUNT};

/// State of the write window.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum WriteWindow {
    /// No write is in progress; the storage is consistent.
    Closed,
    /// A write started and has not published; found at the start of an
    /// operation, it means an earlier write was interrupted.
    Open,
}

const NO_FRONT: ArenaCounts = ArenaCounts {
    nodes: 0,
    entries: 0,
    children: 0,
};

impl<K, V> ChampArena<K, V> {
    /// Creates an empty store.
    pub const fn new() -> Self {
        Self::with_policy(MemoryPolicy::new())
    }

    /// Creates an empty store governed by `policy` instead of the default.
    /// Every reuse state starts empty, so there is nothing for `policy`'s
    /// ceiling to trim yet — unlike [`set_memory_policy`](Self::set_memory_policy),
    /// this never needs to.
    pub const fn with_policy(policy: MemoryPolicy) -> Self {
        Self {
            nodes: Arena::new(),
            entries: Arena::new(),
            children: Arena::new(),
            tracer: TraceCounters::new(),
            registry: OnceLock::new(),
            front: NO_FRONT,
            entry_targets: Vec::new(),
            fingerprint_patches: Vec::new(),
            node_patches: Vec::new(),
            child_patches: Vec::new(),
            entry_target_bits: SlotBits::new(),
            node_patch_bits: SlotBits::new(),
            child_patch_bits: SlotBits::new(),
            entry_buffer: VecDeque::new(),
            entry_buffer_floor: 0,
            dying_nodes: Vec::new(),
            dying_entries: BTreeMap::new(),
            dying_children: BTreeMap::new(),
            reuse_nodes: ReuseState::new(),
            reuse_entries: ReuseState::new(),
            reuse_children: ReuseState::new(),
            claimed_nodes: Vec::new(),
            claimed_entries: Vec::new(),
            claimed_children: Vec::new(),
            entry_alloc_scratch: Vec::new(),
            child_alloc_scratch: Vec::new(),
            merge_scratch: None,
            build_scratch: None,
            parked: None,
            window: WriteWindow::Closed,
            policy,
            #[cfg(test)]
            applied: Vec::new(),
            #[cfg(test)]
            reused_in_plan_nodes: Vec::new(),
            #[cfg(test)]
            reused_in_plan_entries: Vec::new(),
            #[cfg(test)]
            reused_in_plan_children: Vec::new(),
            #[cfg(test)]
            entry_buffer_len_at_adopt: None,
            #[cfg(test)]
            entry_take_shift_total: 0,
        }
    }

    /// Returns the current memory policy.
    #[must_use]
    pub const fn memory_policy(&self) -> MemoryPolicy {
        self.policy
    }

    /// Sets the memory policy, trimming every arena's dead-tracking
    /// bookkeeping down to the new `dead_tracking_bytes` ceiling at once —
    /// so [`dead_tracking_bytes`](Self::dead_tracking_bytes) never reports
    /// more than a newly lowered ceiling allows, even before the next
    /// mutation. A raised or unchanged ceiling leaves every arena's
    /// bookkeeping exactly as it was.
    pub fn set_memory_policy(&mut self, policy: MemoryPolicy) {
        self.policy = policy;
        self.reuse_nodes.trim_to_budget(policy.dead_tracking_bytes);
        self.reuse_entries
            .trim_to_budget(policy.dead_tracking_bytes);
        self.reuse_children
            .trim_to_budget(policy.dead_tracking_bytes);
    }

    /// Registry of the checkpoints issued on this storage, created on first
    /// use.
    pub fn registry(&self) -> &Arc<Registry> {
        self.registry.get_or_init(|| Arc::new(Registry::new()))
    }

    /// The registry, if a checkpoint has ever been issued on this storage.
    pub fn live_registry(&self) -> Option<&Arc<Registry>> {
        self.registry.get()
    }

    /// Refuses to go on when an earlier write of this storage never
    /// published: the storage is half written and nothing may read or
    /// change it.
    ///
    /// # Panics
    ///
    /// Panics when the write window is open.
    pub fn assert_usable(&self) {
        assert!(
            self.window == WriteWindow::Closed,
            "a write of this map was interrupted and its storage is unusable"
        );
    }

    /// Starts a mutating operation: takes the front snapshot the operation
    /// plans against. The front can only fall while the operation runs, and
    /// a fallen front only permits more in-place writes than the snapshot
    /// plans, so the snapshot is safe.
    ///
    /// # Panics
    ///
    /// Panics if an earlier write of this storage did not publish.
    pub fn begin_operation(&mut self) {
        self.assert_usable();
        assert!(
            self.entry_targets.is_empty()
                && self.fingerprint_patches.is_empty()
                && self.node_patches.is_empty()
                && self.child_patches.is_empty(),
            "an operation left planned writes behind"
        );
        self.entry_buffer_floor = self.entry_buffer.len();
        self.front = self
            .registry
            .get()
            .map_or(NO_FRONT, |registry| registry.front());
        #[cfg(test)]
        {
            self.reused_in_plan_nodes.clear();
            self.reused_in_plan_entries.clear();
            self.reused_in_plan_children.clear();
        }
    }

    /// Opens the write window.
    pub fn begin_write(&mut self) {
        self.assert_usable();
        #[cfg(test)]
        self.applied.clear();
        self.window = WriteWindow::Open;
        self.tracer.enter_write();
    }

    /// Closes the write window once the map has published.
    pub const fn end_write(&mut self) {
        self.window = WriteWindow::Closed;
        self.tracer.leave_write();
    }

    /// Truncates the nodes and children arenas to `cp`. Neither holds a key
    /// or value, so no user code runs.
    pub fn rollback_structure(&mut self, cp: StoreCheckpoint<K, V>) {
        self.nodes.rollback(cp.nodes);
        self.children.rollback(cp.children);
    }

    /// Truncates the entries arena to `cp`: commits the arena's boundary
    /// while the write window is still open, closes the window, and only
    /// then runs the destructors of the discarded keys and values. A panic
    /// before the boundary is committed is the arena's own and leaves the
    /// window open; a panic after it is a destructor's and leaves the map
    /// usable.
    ///
    /// # Panics
    ///
    /// Panics if `cp` does not validate, which the caller has ruled out
    /// before opening the window, or if a discarded destructor panics.
    pub fn rollback_entries(&mut self, cp: StoreCheckpoint<K, V>) {
        let pending = self
            .entries
            .begin_rollback(cp.entries)
            .expect("the checkpoint validated before the window opened");
        self.window = WriteWindow::Closed;
        self.tracer.leave_write();
        pending.finish();
    }

    /// Keeps a value prepared for the caller until the write window has
    /// closed.
    pub fn park(&mut self, value: Option<V>) {
        debug_assert!(self.parked.is_none(), "one parked value per operation");
        self.parked = value;
    }

    /// Hands back the value parked for the caller.
    pub const fn unpark(&mut self) -> Option<V> {
        self.parked.take()
    }

    /// Drops the entries displaced by committed writes, one at a time. A
    /// destructor that panics leaves the rest in place for the next call.
    pub fn drop_displaced(&mut self) {
        while let Some(entry) = self.entry_buffer.pop_back() {
            drop(entry);
        }
    }

    /// Number of displaced entries not yet dropped.
    #[cfg(test)]
    pub fn displaced_len(&self) -> usize {
        self.entry_buffer.len()
    }

    /// Length `entry_buffer` held at the start of the most recent
    /// `adopt_entries` call, or `None` if it was never called.
    #[cfg(test)]
    pub const fn entry_buffer_len_at_adopt(&self) -> Option<usize> {
        self.entry_buffer_len_at_adopt
    }

    /// Elements `take_prepared_entry` has shifted so far, summed over every
    /// call since construction.
    #[cfg(test)]
    pub const fn entry_take_shift_total(&self) -> u64 {
        self.entry_take_shift_total
    }

    /// Front snapshot of the running or last operation.
    #[cfg(test)]
    pub const fn front(&self) -> ArenaCounts {
        self.front
    }

    /// Slots each arena holds dead or free: allocated, but no longer
    /// reachable from the live trie, and offered to the next allocation of
    /// their width before the arena is asked to grow.
    pub(crate) fn reusable(&self) -> ArenaCounts {
        ArenaCounts {
            nodes: self.reuse_nodes.reusable_slots(&self.nodes),
            entries: self.reuse_entries.reusable_slots(&self.entries),
            children: self.reuse_children.reusable_slots(&self.children),
        }
    }

    /// Bytes each arena's own dead-block and reuse bookkeeping occupies:
    /// the dead deque, the deferred deque, the free lists, the stretch
    /// tables and the live-history table. Not slot counts — these are the
    /// fields' own stack sizes times how many entries each arena holds,
    /// capped independently by [`MemoryPolicy::dead_tracking_bytes`].
    pub(crate) const fn dead_tracking_bytes(&self) -> ArenaCounts {
        ArenaCounts {
            nodes: self.reuse_nodes.tracking_bytes(),
            entries: self.reuse_entries.tracking_bytes(),
            children: self.reuse_children.tracking_bytes(),
        }
    }
}

impl<K, V> Default for ChampArena<K, V> {
    fn default() -> Self {
        Self::new()
    }
}
