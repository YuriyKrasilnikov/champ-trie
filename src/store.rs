//! Storage abstraction for CHAMP trie operations.

use safe_bump::{Block, Checkpoint, Idx};
use std::any::Any;
use std::collections::VecDeque;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};

use crate::node::{Entry, Node};
use crate::ops::batch::MergeScratch;
use crate::ops::trace::TraceCounters;
use crate::ops::tree_builder::BuildScratch;
use crate::{ArenaCounts, ChampCheckpointError};

/// Saved state of the three storage arenas.
pub struct StoreCheckpoint<K, V> {
    /// Nodes arena checkpoint.
    pub nodes: Checkpoint<Node<K, V>>,
    /// Entries arena checkpoint.
    pub entries: Checkpoint<Entry<K, V>>,
    /// Children arena checkpoint.
    pub children: Checkpoint<Idx<Node<K, V>>>,
}

// StoreCheckpoint contains only Checkpoint<T> values (Copy) — no K/V data.

impl<K, V> Clone for StoreCheckpoint<K, V> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<K, V> Copy for StoreCheckpoint<K, V> {}

impl<K, V> StoreCheckpoint<K, V> {
    /// Length of the prefix saved in each arena.
    pub const fn lengths(self) -> ArenaCounts {
        ArenaCounts {
            nodes: self.nodes.len(),
            entries: self.entries.len(),
            children: self.children.len(),
        }
    }
}

/// Storage backend for CHAMP operations.
///
/// The storage contract exposes bounded allocation blocks instead of raw base
/// indices. Every offset used by CHAMP operations must lie inside the
/// allocation that produced it.
pub trait ChampStore<K, V> {
    /// Allocates a single node, returning its index.
    fn alloc_node(&mut self, node: Node<K, V>) -> Idx<Node<K, V>>;

    /// Returns a reference to the node at `idx`.
    fn get_node(&self, idx: Idx<Node<K, V>>) -> &Node<K, V>;

    /// Allocates a contiguous block of entries.
    fn alloc_entries(&mut self, iter: impl IntoIterator<Item = Entry<K, V>>) -> Block<Entry<K, V>>;

    /// Stages `entry` into the entry allocation scratch buffer that
    /// [`alloc_entries_staged`](Self::alloc_entries_staged) later allocates
    /// from, for a caller that builds a fresh block's contents one entry at
    /// a time — some read from the store, some already owned — instead of
    /// handing [`alloc_entries`](Self::alloc_entries) a ready iterator up
    /// front. The buffer is empty before the first stage of a sequence and
    /// after the matching `alloc_entries_staged` call.
    fn stage_entry(&mut self, entry: Entry<K, V>);

    /// Allocates a contiguous block of entries from the entry allocation
    /// scratch buffer's current contents, staged there by
    /// [`stage_entry`](Self::stage_entry): the same outcome as
    /// [`alloc_entries`](Self::alloc_entries) once its argument has already
    /// been collected there.
    fn alloc_entries_staged(&mut self) -> Block<Entry<K, V>>;

    /// Returns a reference to the entry at `idx`.
    fn get_entry(&self, idx: Idx<Entry<K, V>>) -> &Entry<K, V>;

    /// Allocates a contiguous block of child node indices.
    fn alloc_children(
        &mut self,
        iter: impl IntoIterator<Item = Idx<Node<K, V>>>,
    ) -> Block<Idx<Node<K, V>>>;

    /// Stages `child` into the child allocation scratch buffer, the same
    /// role as [`stage_entry`](Self::stage_entry) for child pointers.
    fn stage_child(&mut self, child: Idx<Node<K, V>>);

    /// Allocates a contiguous block of child pointers from the child
    /// allocation scratch buffer's current contents, the same role as
    /// [`alloc_entries_staged`](Self::alloc_entries_staged) for child
    /// pointers.
    fn alloc_children_staged(&mut self) -> Block<Idx<Node<K, V>>>;

    /// Returns a reference to the child index at `idx`.
    fn get_child(&self, idx: Idx<Idx<Node<K, V>>>) -> &Idx<Node<K, V>>;

    /// Plans to hold `node` where `idx` points: in the same slot when no
    /// live checkpoint names it, otherwise in a fresh slot. Returns the slot
    /// that holds `node` once the plan is committed.
    fn patch_node(&mut self, idx: Idx<Node<K, V>>, node: Node<K, V>) -> Idx<Node<K, V>>;

    /// Plans to overwrite the child pointer at `idx` with `child`.
    ///
    /// # Errors
    ///
    /// Returns `child` when the slot belongs to a live checkpoint, so the
    /// caller has to place it in a copy of the block instead.
    fn patch_child(
        &mut self,
        idx: Idx<Idx<Node<K, V>>>,
        child: Idx<Node<K, V>>,
    ) -> Result<(), Idx<Node<K, V>>>;

    /// Plans to replace the entry at `idx` with `entry`; the displaced entry
    /// is dropped after the operation publishes.
    ///
    /// # Errors
    ///
    /// Returns `entry` when the slot belongs to a live checkpoint, so the
    /// caller has to place it in a copy of the block instead.
    fn patch_entry(&mut self, idx: Idx<Entry<K, V>>, entry: Entry<K, V>)
    -> Result<(), Entry<K, V>>;

    /// Adopts an already sorted and deduplicated batch of entries as the
    /// running operation's own share of the entry buffer, without copying
    /// them into a second buffer first. Returns the index of the first
    /// adopted entry; the batch occupies the `entries.len()` indices from
    /// there. Always `0`: the caller drains any entry an earlier commit
    /// displaced and left undropped before calling this, so the adopted
    /// batch always starts at the front of an empty buffer (checked by a
    /// debug assertion), and every later
    /// [`take_prepared_entry`](Self::take_prepared_entry) call this batch
    /// makes stays O(1) regardless of how large that leftover was.
    ///
    /// A batch merge reads an adopted entry through
    /// [`prepared_entry`](Self::prepared_entry) while it is still deciding
    /// where the entry belongs, and takes ownership of it through
    /// [`take_prepared_entry`](Self::take_prepared_entry) once decided.
    fn adopt_entries(&mut self, entries: Vec<Entry<K, V>>) -> usize;

    /// Returns a reference to the adopted entry at `index`.
    fn prepared_entry(&self, index: usize) -> &Entry<K, V>;

    /// Takes ownership of the adopted entry at `index`, removing it from the
    /// buffer. Callers consume one adopted batch strictly from the front of
    /// its own range, one index at a time.
    fn take_prepared_entry(&mut self, index: usize) -> Entry<K, V>;

    /// Reserves room for `entries` more planned entry writes in the target
    /// list, so preparing them cannot reallocate its backing storage one
    /// growth step at a time.
    fn reserve_plan(&mut self, entries: usize);

    /// Drops every planned write of an operation that will not commit.
    fn discard_plan(&mut self);

    /// Takes every value this store still owes a destructor to — what an
    /// interrupted drain left waiting — out of it, leaving it owing none.
    /// Moves the values; runs none of their own code.
    fn take_cleanup_debt(&mut self) -> VecDeque<Entry<K, V>>;

    /// Adds `debt` to what this store already owes, for the ordinary drain
    /// to destroy one value at a time. Moves the values; runs none of their
    /// own code.
    fn adopt_cleanup_debt(&mut self, debt: VecDeque<Entry<K, V>>);

    /// Marks every node and block of the subtree rooted at `root`
    /// unreachable from the live trie. For a removal whose whole path
    /// collapses or empties without ever calling [`patch_node`](Self::patch_node)
    /// on the old root.
    fn mark_dead_subtree(&mut self, root: Idx<Node<K, V>>);

    /// Saves the current state of all three arenas.
    fn checkpoint(&self) -> StoreCheckpoint<K, V>;

    /// Validates `cp` against the current state of all three arenas without
    /// mutating anything.
    ///
    /// `Ok(())` means every arena's saved prefix is still the one that
    /// produced it, so a following [`rollback`](Self::rollback) with this
    /// exact checkpoint cannot fail *validation* — turning an otherwise
    /// independent three-arena rollback into an all-or-nothing operation by
    /// validating before mutating any of them. It does not guarantee that
    /// call returns normally: a destructor of a value in the discarded
    /// suffix can still panic partway through, leaving that arena's own
    /// truncation only partially applied (see [`crate::ChampMap::rollback`]'s
    /// `# Panics` section for the boundary this crate documents publicly).
    ///
    /// # Errors
    ///
    /// Returns [`ChampCheckpointError`] naming the first arena (nodes,
    /// entries, then children) whose saved prefix is foreign, beyond the
    /// current length, or was discarded and replaced.
    fn validate_checkpoint(&self, cp: StoreCheckpoint<K, V>) -> Result<(), ChampCheckpointError>;

    /// Rolls back all three arenas to a previous checkpoint, truncating
    /// nodes, then children, then entries.
    ///
    /// Only entries hold keys and values, so only their truncation can run a
    /// destructor that panics. Truncating them last means such a panic finds
    /// nodes and children already at the checkpoint's lengths: every
    /// checkpoint that saved a longer prefix in any arena is then rejected
    /// by that arena, and none is left validating against a prefix the
    /// interrupted rollback was about to discard.
    fn rollback(&mut self, cp: StoreCheckpoint<K, V>);

    /// Returns the total number of allocated items in each arena:
    /// `(nodes, entries, children)`.
    ///
    /// Includes dead COW copies — reflects true memory footprint.
    fn arena_len(&self) -> (usize, usize, usize);

    /// Returns how many items each arena can hold before its backing storage
    /// grows: `(nodes, entries, children)`.
    fn arena_capacity(&self) -> (usize, usize, usize);

    /// Returns a shared reference to the operation counters.
    fn tracer(&self) -> &TraceCounters;

    /// Returns an exclusive reference to the operation counters.
    fn tracer_mut(&mut self) -> &mut TraceCounters;

    /// Takes the store's per-depth batch-merge scratch on loan, allocating
    /// it only the first time any caller ever needs one. Pair with
    /// [`return_merge_scratch`](Self::return_merge_scratch) so its buffers
    /// stay warm for the next call instead of being dropped with the loan.
    fn take_merge_scratch(&mut self) -> MergeScratch<K, V>;

    /// Returns a batch-merge scratch pool taken via
    /// [`take_merge_scratch`](Self::take_merge_scratch) once its merge is
    /// done, for a later caller to reuse.
    fn return_merge_scratch(&mut self, scratch: MergeScratch<K, V>);

    /// Takes the store's subtree-build scratch on loan, allocating it only
    /// the first time any caller ever needs one — a caller that never builds
    /// a fresh subtree never calls this, and so never pays for it. Pair with
    /// [`return_build_scratch`](Self::return_build_scratch) so its buffers
    /// stay warm for the next call instead of being dropped with the loan.
    fn take_build_scratch(&mut self) -> BuildScratch<K, V>;

    /// Returns a subtree-build scratch pool taken via
    /// [`take_build_scratch`](Self::take_build_scratch) once its build is
    /// done, for a later caller to reuse.
    fn return_build_scratch(&mut self, scratch: BuildScratch<K, V>);
}

/// Runs the preparation of one mutation — every read, allocation and planned
/// write, and all the user code the operation involves — and, if it panics,
/// discards the plan and rewinds every arena allocation before the panic
/// continues. Nothing the preparation did is visible afterwards: planned
/// writes were never applied, and fresh allocations are truncated away —
/// even when discarding the plan destroys one of its own buffered entries
/// and that destructor panics: the arena rewind still runs, so this
/// second panic replaces the first as the one that continues, rather than
/// skip the rewind and leave a claim or a fresh allocation stranded.
///
/// Trace counters intentionally remain an audit of attempted work. If a user
/// destructor itself panics during rollback, the logical map still points
/// only into the pre-operation prefix, but cleanup may retain an unreachable
/// suffix; that is the same explicitly documented boundary as public
/// checkpoint rollback.
///
/// Exactly one panic continues: the cleanup's own, when discarding the plan
/// raises one, otherwise the one that interrupted the operation. The other
/// carries a payload of its own, whose destructor is user code like any
/// other, so it is destroyed here — before anything resumes, never while
/// another panic unwinds, since a destructor panicking during an unwind
/// aborts the process. A payload whose own destructor panics even then has
/// what is left of it forgotten rather than destroyed a second time: the
/// memory it holds is lost, which is the one outcome left that a caller can
/// still observe from.
pub fn rollback_allocations_on_unwind<K, V, S, R>(
    store: &mut S,
    operation: impl FnOnce(&mut S) -> R,
) -> R
where
    S: ChampStore<K, V>,
{
    let checkpoint = store.checkpoint();
    match catch_unwind(AssertUnwindSafe(|| operation(store))) {
        Ok(result) => result,
        Err(payload) => {
            let mut pending = Pending::new(payload);
            if let Err(discard_payload) = catch_unwind(AssertUnwindSafe(|| store.discard_plan())) {
                pending.supersede(discard_payload);
            }
            // A panic from here on finds `pending` holding the only payload
            // left, which its own drop keeps rather than destroys.
            store.rollback(checkpoint);
            resume_unwind(pending.into_payload())
        }
    }
}

/// The panic payload waiting to be resumed while cleanup that can panic
/// itself is still running.
struct Pending(Option<Box<dyn Any + Send>>);

impl Pending {
    const fn new(payload: Box<dyn Any + Send>) -> Self {
        Self(Some(payload))
    }

    /// Takes `payload` as the one that will resume, and destroys the one it
    /// replaces here and now, where nothing is unwinding yet.
    fn supersede(&mut self, payload: Box<dyn Any + Send>) {
        dispose(self.0.replace(payload));
    }

    /// Hands over the payload to resume with, leaving nothing behind to
    /// destroy.
    fn into_payload(mut self) -> Box<dyn Any + Send> {
        self.0.take().expect("a pending payload is taken once")
    }
}

impl Drop for Pending {
    fn drop(&mut self) {
        dispose(self.0.take());
    }
}

/// Destroys a panic payload, unless doing so would run its destructor while
/// another panic is already unwinding, in which case it is kept instead: a
/// destructor that panics during an unwind aborts. A destructor that panics
/// with nothing else unwinding leaves whatever it was carrying to be
/// forgotten, for the same reason.
fn dispose(payload: Option<Box<dyn Any + Send>>) {
    let Some(payload) = payload else { return };
    if std::thread::panicking() {
        std::mem::forget(payload);
        return;
    }
    if let Err(second) = catch_unwind(AssertUnwindSafe(move || drop(payload))) {
        std::mem::forget(second);
    }
}
