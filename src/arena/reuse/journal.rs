//! The journal of completed reuses: recording one so a later rollback to a
//! checkpoint created before it can undo it, and discarding the prefix no
//! rollback could ever target again.

use std::mem::size_of;

use crate::registry::{Registry, Seq};

use super::{DeathWindow, Handle, ReuseState};

/// One handle this state already handed back to an allocation, in the order
/// the reuse happened.
pub(super) struct ReuseRecord<H> {
    pub(super) handle: H,
    /// This reuse's place in the registry's sequence: a rollback to a
    /// checkpoint created strictly before this value undoes the reuse — the
    /// restored version was taken before the reuse happened.
    pub(super) reuse_seq: Seq,
    /// The window that protected `handle` at its original death, when it
    /// came from the dead deque; `None` when it came from the free list,
    /// having died with no held checkpoint reaching its position — safe to
    /// free again unconditionally once its reuse is undone.
    pub(super) window: Option<DeathWindow>,
}

impl<H: Handle> ReuseState<H> {
    /// Journals a completed reuse of `handle`, so a rollback to a checkpoint
    /// created before it can undo it. No registry means no checkpoint has
    /// ever been issued on this storage, so none ever could ask for this
    /// reuse to be undone, and nothing is recorded. Recording is also
    /// skipped, the same safe direction as [`die`](Self::die), when it would
    /// push this state's tracking bytes past `budget`: a rollback that would
    /// have undone this one reuse instead leaves the handle allocated and
    /// untracked.
    pub(super) fn record_reuse(
        &mut self,
        handle: H,
        registry: Option<&Registry>,
        window: Option<DeathWindow>,
        budget: usize,
    ) {
        let Some(registry) = registry else { return };
        self.prune_reused(registry);
        if self.tracking_bytes() + size_of::<ReuseRecord<H>>() > budget {
            return;
        }
        self.reused.push_back(ReuseRecord {
            handle,
            reuse_seq: registry.next_seq(),
            window,
        });
        self.tracked_bytes += size_of::<ReuseRecord<H>>();
    }

    /// Discards every journal entry no rollback could ever need again: one
    /// with `reuse_seq` at or below the oldest checkpoint `registry` still
    /// holds, or every entry when `registry` holds none. A rollback only
    /// ever targets a currently held checkpoint, so nothing below that
    /// bound is a reachable target from here on, and
    /// [`undo_reuses_after`](Self::undo_reuses_after) would leave such an
    /// entry untouched anyway — pruning it early only reclaims its bytes
    /// sooner.
    ///
    /// The journal is pushed in nondecreasing `reuse_seq` order and never
    /// reordered, so the discarded entries are exactly a prefix: O(entries
    /// pruned), and each entry is pruned at most once over its lifetime.
    fn prune_reused(&mut self, registry: &Registry) {
        let oldest_held = registry.oldest_held_seq();
        while let Some(front) = self.reused.front() {
            let prune = oldest_held.is_none_or(|oldest| front.reuse_seq <= oldest);
            if !prune {
                break;
            }
            self.reused.pop_front();
            self.tracked_bytes -= size_of::<ReuseRecord<H>>();
        }
    }
}
