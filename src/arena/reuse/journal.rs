//! The journal of completed reuses: recording one so a later rollback to a
//! checkpoint created before it can undo it, tracking an undone one so a
//! later rollback forward past it can redo it, and discarding the prefix no
//! rollback could ever target again.

use std::mem::size_of;

use crate::registry::{Registry, Seq};

use super::{DeadGaps, DeathWindow, Handle, ReuseState};

/// One handle this state already handed back to an allocation, in the order
/// the reuse happened.
pub(super) struct ReuseRecord<H> {
    pub(super) handle: H,
    /// This reuse's place in the registry's sequence: a rollback to a
    /// checkpoint created strictly before this value undoes the reuse — the
    /// restored version was taken before the reuse happened.
    pub(super) reuse_seq: Seq,
    /// The window that protected `handle` at its original death, paired
    /// with that death's own `live_from` and [`DeadGaps`] (see
    /// [`DeadBlock`](super::DeadBlock)), when it came from the dead deque;
    /// `None` when it came from the free list, having died with no held
    /// checkpoint reaching its position — safe to free again
    /// unconditionally once its reuse is undone.
    pub(super) window: Option<(DeathWindow, Seq, DeadGaps)>,
    /// Whether a rollback has undone this reuse: the record itself stays in
    /// the journal either way, so a later rollback forward past `reuse_seq`
    /// again can find it and redo it, instead of the journal's only memory
    /// of the reuse being a window rebuilt to stand in for it.
    pub(super) undone: bool,
}

/// A handle a rollback to before its reuse found still needed by some
/// surviving checkpoint, tracked apart from the journal record so that
/// record survives to be redone later. `first` and `last` bracket the
/// checkpoints, among those the registry held right after that rollback's
/// own prune, created on the reuse's own branch continuously enough that
/// their own root still reaches the handle's position — rebuilt fresh each
/// time a rollback undoes the reuse again, since which checkpoints survive
/// can differ from the reuse's own original claim. A rollback to a
/// checkpoint in `[first, last]` redoes the reuse; one outside that range
/// leaves this entry untouched, even when its own saved length also
/// reaches the position — every checkpoint younger than one that does, by
/// the arena's own nondecreasing-length invariant, does too, without its
/// root necessarily using the position at all, the same conservative
/// protection an ordinary dead entry carries apart from ever being live.
/// `first` is never below `reuse_seq`: every checkpoint the window brackets
/// was created no earlier than the reuse itself, so a rollback to a target
/// older than the reuse can never name a sequence number in `[first,
/// last]`, and `held_in` never mistakes such a target for one of the
/// checkpoints still protecting this handle.
pub(super) struct UndoneReuse<H> {
    pub(super) handle: H,
    pub(super) reuse_seq: Seq,
    pub(super) first: Seq,
    pub(super) last: Seq,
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
        window: Option<(DeathWindow, Seq, DeadGaps)>,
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
            undone: false,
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
    /// sooner. A record already undone is pruned the same way as one still
    /// applied: the corresponding entry in the undone list, tracked
    /// separately, stays a valid reuse candidate regardless of whether its
    /// journal record survives.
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
