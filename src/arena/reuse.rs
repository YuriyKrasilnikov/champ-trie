//! Free lists, the dead-block deque, and the journal of blocks already
//! reused: which arena slots a mutation left unreferenced, when one becomes
//! safe to write again, and how a rollback undoes a reuse that happened
//! after the checkpoint it restores.
//!
//! A block below its arena's checkpoint front cannot be reclaimed by
//! truncation the way a rollback reclaims the suffix above the front: some
//! held checkpoint's saved length may still include the block's position.
//! Whether it actually does depends on when that checkpoint was created
//! relative to the block's own lifetime, not on the checkpoint's saved
//! length alone — a checkpoint created before the block existed restores a
//! prefix a rollback truncates the block away from; one created after the
//! block died can never reach it, however long a prefix it saved. [`die`]
//! and [`try_reuse`](ReuseState::try_reuse) implement exactly that rule.
//!
//! A handle at or above its arena's front when it dies needs none of this:
//! no held checkpoint's saved length reaches that far, so it is free the
//! moment it dies.
//!
//! Reusing a dead or free handle writes new content into a slot some older,
//! still-held checkpoint's saved length may reach. Rolling back to a
//! checkpoint created before that reuse must undo it — the restored version
//! never asked for the new content — so every reuse is journaled in the
//! order it happened, and [`undo_reuses_after`](ReuseState::undo_reuses_after)
//! replays that journal backward: a handle that was free before its reuse
//! goes back to the free list unconditionally, since nothing ever protected
//! it; one that came from the dead deque returns there with the window it
//! had at its original death, unless that death itself postdates the
//! rollback target — in which case the target's own version already held
//! the handle live, and the ordinary live-trie count already reports it.
//!
//! Tracking a protected death or a reuse costs bytes of its own — the dead
//! deque, the free lists and the journal are all bookkeeping, not live data
//! — so each is capped by a byte budget (see [`die`] and
//! [`try_reuse`](ReuseState::try_reuse)): past the cap, a protected death is
//! not recorded and stays allocated but untracked, exactly as it would
//! without this bookkeeping at all, and a reuse is not journaled, so a
//! rollback that would have undone it instead leaves it allocated and
//! untracked. Both are the same safe direction the model already allows for
//! a truncated-away entry: `reusable` only ever undercounts `dead`, never
//! overcounts it.

use std::collections::{BTreeMap, VecDeque};
use std::mem::size_of;

use safe_bump::{Arena, Block, Idx};

use crate::registry::{Registry, Seq};

/// A capability naming one already-allocated slot ([`Idx`]) or a contiguous
/// run of them (a [`Block`]).
pub(super) trait Handle: Copy {
    /// The arena element type the handle names.
    type Item;

    /// Number of slots the handle covers.
    fn width(self) -> usize;

    /// One slot of the handle, valid exactly when the whole handle is:
    /// every slot of a block was allocated together under one stamp, so
    /// checking the first stands for checking them all.
    fn probe(self) -> Idx<Self::Item>;
}

impl<T> Handle for Idx<T> {
    type Item = T;

    fn width(self) -> usize {
        1
    }

    fn probe(self) -> Self {
        self
    }
}

impl<T> Handle for Block<T> {
    type Item = T;

    fn width(self) -> usize {
        self.len()
    }

    fn probe(self) -> Idx<T> {
        self.first()
            .expect("a dead or free block handle is never empty")
    }
}

/// Sequence numbers naming the checkpoints held around a block's death: the
/// oldest and newest one whose saved length reached its position, and the
/// registry's next sequence number at that moment (see [`DeadBlock`]).
type DeathWindow = (Seq, Seq, Seq);

/// A dead handle still possibly reachable from a held checkpoint's version.
struct DeadBlock<H> {
    handle: H,
    /// Sequence number of the oldest held checkpoint, at the moment this
    /// block died, whose saved length exceeded the block's position.
    first: Seq,
    /// Sequence number of the newest held checkpoint at the same moment.
    last: Seq,
    /// The registry's next sequence number at the moment this block died:
    /// every checkpoint created afterward has a sequence number at or
    /// beyond this value, and every one held at the time of death has a
    /// smaller one.
    death_seq: Seq,
}

/// A handle [`try_reuse`](ReuseState::try_reuse) removed from the free list
/// or the dead deque, on loan to the plan that claimed it until that plan
/// either commits, settling the claim into the persistent reuse journal with
/// [`ReuseState::settle_claim`], or discards, returning the handle to
/// exactly where it came from with [`ReuseState::restore_claim`]. Neither
/// the free list, the dead deque, nor the journal reflects a claim in
/// between: an operation that never reaches either call leaves this state
/// exactly as it read it.
#[derive(Clone, Copy)]
pub(super) struct Claim<H> {
    handle: H,
    /// `None` when claimed from the free list, having died with no held
    /// checkpoint reaching its position; `Some` with the window that
    /// protected it at its original death when claimed from the dead deque.
    window: Option<DeathWindow>,
}

impl<H: Handle> Claim<H> {
    /// The claimed handle, for the caller's own plan to write into.
    pub(super) const fn handle(&self) -> H {
        self.handle
    }
}

/// One handle this state already handed back to an allocation, in the order
/// the reuse happened.
struct ReuseRecord<H> {
    handle: H,
    /// This reuse's place in the registry's sequence: a rollback to a
    /// checkpoint created strictly before this value undoes the reuse — the
    /// restored version was taken before the reuse happened.
    reuse_seq: Seq,
    /// The window that protected `handle` at its original death, when it
    /// came from the dead deque; `None` when it came from the free list,
    /// having died with no held checkpoint reaching its position — safe to
    /// free again unconditionally once its reuse is undone.
    window: Option<DeathWindow>,
}

/// Per-arena bookkeeping of handles no longer reachable from the live trie.
pub(super) struct ReuseState<H> {
    /// Handles possibly still protected by a held checkpoint, oldest death
    /// first.
    dead: VecDeque<DeadBlock<H>>,
    /// Handles free for immediate reuse, grouped by width, most recently
    /// freed last.
    free: BTreeMap<usize, Vec<H>>,
    /// Handles this state has already handed back to an allocation, oldest
    /// first: [`try_reuse`] always appends, so a rollback undoes the newest
    /// ones first by popping from the back.
    reused: VecDeque<ReuseRecord<H>>,
}

/// Candidates [`try_reuse`](ReuseState::try_reuse) inspects at the head of
/// the dead deque before giving up and asking the caller to allocate fresh.
///
/// A checkpoint held only briefly, then released once a new one takes its
/// place, leaves recent deaths dominating the head of the deque, still
/// protected by whichever checkpoint is current; a budget of one or two
/// candidates keeps finding those and rotating them to the back without ever
/// reaching an older, already free one behind them. Widening the budget
/// costs a few more `held_in` probes per allocation that would otherwise
/// have gone unsatisfied anyway; past this width the improvement flattens,
/// so a further increase would only spend more work for less.
const DEAD_INSPECTION_BUDGET: usize = 8;

impl<H: Handle> ReuseState<H> {
    pub(super) const fn new() -> Self {
        Self {
            dead: VecDeque::new(),
            free: BTreeMap::new(),
            reused: VecDeque::new(),
        }
    }

    /// Bytes this state's own bookkeeping occupies: the dead deque, the free
    /// lists and the reuse journal, each counted at one entry's stack size
    /// times how many are held (heap payloads inside `H` itself, if any,
    /// belong to the arena, not to this count).
    pub(super) fn tracking_bytes(&self) -> usize {
        self.dead.len() * size_of::<DeadBlock<H>>()
            + self.free.values().map(Vec::len).sum::<usize>() * size_of::<H>()
            + self.reused.len() * size_of::<ReuseRecord<H>>()
    }

    /// Records `handle` as dead, protected by the checkpoints in `window =
    /// (first, last, death_seq)` (see [`DeadBlock`]), or, when `window` is
    /// `None`, free at once: the handle's position was already at or beyond
    /// its arena's front, so no held checkpoint's saved length reaches it.
    ///
    /// A protected death is dropped instead — untracked, exactly as if
    /// reuse did not exist for it — when recording it would push this
    /// state's tracking bytes past `budget`; an unprotected one always goes
    /// to the free list, uncapped, since free entries are cheap to hold and
    /// self-limiting as allocations consume them.
    pub(super) fn die(&mut self, handle: H, window: Option<DeathWindow>, budget: usize) {
        match window {
            None => self.push_free(handle),
            Some((first, last, death_seq)) => {
                if self.tracking_bytes() + size_of::<DeadBlock<H>>() > budget {
                    return;
                }
                self.dead.push_back(DeadBlock {
                    handle,
                    first,
                    last,
                    death_seq,
                });
            }
        }
    }

    fn push_free(&mut self, handle: H) {
        self.free.entry(handle.width()).or_default().push(handle);
    }

    /// Looks for a handle of exactly `width` to reuse: the free list first,
    /// each candidate validated against `arena` since a rollback may have
    /// truncated it away since it was freed (a stale one is discarded and
    /// the next tried); then up to [`DEAD_INSPECTION_BUDGET`] candidates at
    /// the head of the dead deque, each validated the same way and checked
    /// against `registry` — one no longer protected becomes free and, if its
    /// width matches, is returned directly instead of round-tripping through
    /// the free list; one still protected is rotated to the back for a later
    /// attempt. The returned [`Claim`] is on loan: neither the free list, the
    /// dead deque, nor the reuse journal changes again until the caller
    /// settles or restores it. Returns `None` when neither source has a
    /// usable candidate, leaving the caller to allocate fresh.
    pub(super) fn try_reuse(
        &mut self,
        width: usize,
        arena: &Arena<H::Item>,
        registry: Option<&Registry>,
    ) -> Option<Claim<H>> {
        if let Some(bucket) = self.free.get_mut(&width) {
            while let Some(handle) = bucket.pop() {
                if arena.is_valid(handle.probe()) {
                    return Some(Claim {
                        handle,
                        window: None,
                    });
                }
            }
        }

        let mut found = None;
        for _ in 0..self.dead.len().min(DEAD_INSPECTION_BUDGET) {
            let Some(candidate) = self.dead.pop_front() else {
                break;
            };
            if !arena.is_valid(candidate.handle.probe()) {
                // A rollback truncated this slot away; it is gone for good.
                continue;
            }
            let held = registry.is_some_and(|r| r.held_in(candidate.first, candidate.last));
            if held {
                self.dead.push_back(candidate);
                continue;
            }
            if found.is_none() && candidate.handle.width() == width {
                let window = (candidate.first, candidate.last, candidate.death_seq);
                found = Some(Claim {
                    handle: candidate.handle,
                    window: Some(window),
                });
            } else {
                self.push_free(candidate.handle);
            }
        }
        found
    }

    /// Settles a claim [`try_reuse`] handed out once the plan that claimed it
    /// has published: the reuse is journaled, within `budget`, exactly as
    /// [`record_reuse`](Self::record_reuse) always journaled it before a
    /// claim was on loan, so a later rollback to a checkpoint created before
    /// this moment can undo it.
    pub(super) fn settle_claim(
        &mut self,
        claim: Claim<H>,
        registry: Option<&Registry>,
        budget: usize,
    ) {
        self.record_reuse(claim.handle, registry, claim.window, budget);
    }

    /// Returns a claim [`try_reuse`] handed out to exactly the structure it
    /// came from, unclaimed: the free list when it carried no window, the
    /// dead deque with its original window otherwise. Used when the plan
    /// that claimed it discards instead of committing, so an operation that
    /// claims a candidate and then fails leaves this state exactly as if the
    /// claim had never happened.
    pub(super) fn restore_claim(&mut self, claim: Claim<H>) {
        match claim.window {
            None => self.push_free(claim.handle),
            Some((first, last, death_seq)) => self.dead.push_back(DeadBlock {
                handle: claim.handle,
                first,
                last,
                death_seq,
            }),
        }
    }

    /// Journals a completed reuse of `handle`, so a rollback to a checkpoint
    /// created before it can undo it. No registry means no checkpoint has
    /// ever been issued on this storage, so none ever could ask for this
    /// reuse to be undone, and nothing is recorded. Recording is also
    /// skipped, the same safe direction as [`die`](Self::die), when it would
    /// push this state's tracking bytes past `budget`: a rollback that would
    /// have undone this one reuse instead leaves the handle allocated and
    /// untracked.
    fn record_reuse(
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
    }

    /// Discards every journal entry no rollback could ever need again: one
    /// with `reuse_seq` at or below the oldest checkpoint `registry` still
    /// holds, or every entry when `registry` holds none. A rollback only
    /// ever targets a currently held checkpoint, so nothing below that
    /// bound is a reachable target from here on, and [`undo_reuses_after`]
    /// would leave such an entry untouched anyway — pruning it early only
    /// reclaims its bytes sooner.
    ///
    /// The journal is pushed in nondecreasing `reuse_seq` order and never
    /// reordered, so the discarded entries are exactly a prefix: O(entries
    /// pruned), and each entry is pruned at most once over its lifetime.
    ///
    /// [`undo_reuses_after`]: Self::undo_reuses_after
    fn prune_reused(&mut self, registry: &Registry) {
        let oldest_held = registry.oldest_held_seq();
        while let Some(front) = self.reused.front() {
            let prune = oldest_held.is_none_or(|oldest| front.reuse_seq <= oldest);
            if !prune {
                break;
            }
            self.reused.pop_front();
        }
    }

    /// Discards every dead entry whose death postdates `target_seq`: it
    /// belongs to a version a rollback to `target_seq` discards, so the
    /// handle it names is live again (if its slot survives the rollback's
    /// truncation) or gone with the suffix (if it does not) — either way,
    /// no longer a candidate for reuse.
    ///
    /// Deaths are pushed in nondecreasing `death_seq` order, but
    /// [`try_reuse`](Self::try_reuse) can rotate a still-protected entry
    /// from the front to the back out of that order, so a discarded entry
    /// is not necessarily a suffix of the deque: this scans all of it
    /// rather than assuming one is.
    pub(super) fn discard_deaths_after(&mut self, target_seq: Seq) {
        self.dead.retain(|dead| dead.death_seq <= target_seq);
    }

    /// Undoes every reuse this state journaled after `target_seq`: a
    /// rollback to that checkpoint discards every mutation made since, and a
    /// reuse is exactly that — a slot's new content, once part of the live
    /// trie, is no longer reachable from the restored root.
    ///
    /// Popped from the back, newest first, and [`try_reuse`] only ever
    /// appends with a nondecreasing `reuse_seq`, so the walk stops at the
    /// first entry this rollback does not need to undo: O(reuses since
    /// `target_seq`), not the journal's full length.
    ///
    /// A handle that was free before its reuse (no window) goes back to the
    /// free list unconditionally — nothing ever protected it, so nothing
    /// protects it now either. One that came from the dead deque returns
    /// there with its original window when its original death predates
    /// `target_seq` — the restored version never held it live, so the
    /// checkpoints that protected it then may still need it now. When that
    /// original death postdates `target_seq` instead, the restored version's
    /// own root already reaches the handle, the ordinary live-trie count
    /// already reports it, and the entry is simply dropped.
    pub(super) fn undo_reuses_after(&mut self, target_seq: Seq) {
        while let Some(record) = self.reused.back() {
            if record.reuse_seq <= target_seq {
                break;
            }
            let record = self.reused.pop_back().expect("the peek above found one");
            match record.window {
                None => self.push_free(record.handle),
                Some((first, last, death_seq)) if death_seq <= target_seq => {
                    self.dead.push_back(DeadBlock {
                        handle: record.handle,
                        first,
                        last,
                        death_seq,
                    });
                }
                Some(_) => {}
            }
        }
    }

    /// Total slots held dead or free that are still part of `arena`: a
    /// rollback can truncate away a slot this state has not yet visited to
    /// notice, and such a stale entry is no longer allocated at all, so it
    /// does not belong in the count. What remains is exactly the slack
    /// [`MemoryReport::reusable`](crate::MemoryReport::reusable) reports for
    /// this arena.
    pub(super) fn reusable_slots(&self, arena: &Arena<H::Item>) -> usize {
        let dead: usize = self
            .dead
            .iter()
            .filter(|d| arena.is_valid(d.handle.probe()))
            .map(|d| d.handle.width())
            .sum();
        let free: usize = self
            .free
            .values()
            .flatten()
            .filter(|h| arena.is_valid(h.probe()))
            .map(|h| h.width())
            .sum();
        dead + free
    }
}

#[cfg(test)]
mod size_tests {
    use std::mem::size_of;

    use super::{DeadBlock, ReuseRecord};
    use safe_bump::{Block, Idx};

    /// Narrowing the protection window and the reuse sequence to `u32`
    /// shrinks each `u64` field to `u32`, without adding padding beyond the
    /// handle's own 8-byte alignment: `DeadBlock<Idx<_>>` is 40 bytes with
    /// `u64` fields and 32 with `u32`; `DeadBlock<Block<_>>` is 48 and 40.
    #[test]
    fn narrowing_to_u32_compacts_dead_block_and_reuse_record() {
        assert_eq!(size_of::<DeadBlock<Idx<()>>>(), 32);
        assert_eq!(size_of::<DeadBlock<Block<()>>>(), 40);
        assert_eq!(size_of::<ReuseRecord<Idx<()>>>(), 40);
        assert_eq!(size_of::<ReuseRecord<Block<()>>>(), 48);
    }
}
