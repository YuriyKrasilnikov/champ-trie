//! The live-history table: which currently-live positions carry a
//! nontrivial `live_from` or stretches of their own, the index that groups
//! them by `live_from`, and the sweep that keeps both bounded by how much a
//! held checkpoint could still ask about rather than by how many positions
//! have ever revived.
//!
//! A record about a position at `p` matters only to a held checkpoint whose
//! own saved length in the same arena exceeds `p` — one that cannot even
//! name `p` reads it exactly as the trivial default would, recorded or not.
//! Among those, one predates `live_from` (its own sequence number is
//! smaller) reads `p` as dead where the default would wrongly call it live,
//! and one whose sequence number falls inside a stretch does the same for
//! that stretch. [`needed`] is this test, given the newest held checkpoint
//! already found at or before the sequence number in question: nondecreasing
//! saved lengths (see the registry's own module doc) make that single
//! checkpoint the tightest one available, so no wider search ever changes
//! the answer.
//!
//! [`ReuseState::sweep`] applies the same test to whole buckets: every
//! position sharing one `live_from` splits, by that length alone, into a
//! prefix no held checkpoint can be missing anything about and a suffix
//! whose own stretches — the rare position that has any — still need
//! checking individually.

use std::collections::BTreeMap;
use std::mem::size_of;
use std::ops::Bound;

use safe_bump::Idx;

use crate::CheckpointArena;
use crate::registry::{Registry, Seq};

#[cfg(test)]
use super::regimes::Regime;
use super::{DeadGaps, Handle, ReuseState, live_entry_bytes};

/// Whether some checkpoint reflected by `bound` — the newest held,
/// undiscarded checkpoint at or before some reference sequence number,
/// together with its own saved length in one arena — both names a sequence
/// number at or after `floor` and reaches `position` with that saved
/// length. `Seq(0)` as `floor` reduces this to a plain reach test: every
/// sequence number is at or after it.
pub(super) fn needed(bound: Option<(Seq, usize)>, floor: Seq, position: usize) -> bool {
    bound.is_some_and(|(seq, len)| seq >= floor && len > position)
}

/// One position [`ReuseState::live_history`] currently reads as live.
#[derive(Clone)]
pub(super) struct LiveEntry<H> {
    pub(super) handle: H,
    pub(super) live_from: Seq,
    pub(super) gaps: DeadGaps,
}

impl<H: Handle> ReuseState<H> {
    /// Replaces `handle`'s own `live_history` entry outright, unless doing
    /// so would push this state's tracking bytes past `budget`: a position
    /// dropped here simply reads as live since before any checkpoint
    /// existed at its next death, the same safe direction as every other
    /// addition.
    pub(super) fn live_history_insert(
        &mut self,
        handle: H,
        live_from: Seq,
        gaps: DeadGaps,
        budget: usize,
    ) {
        let probe = handle.probe();
        self.live_history_remove(probe);
        let cost = live_entry_bytes::<H>(gaps.len());
        if self.tracked_bytes + cost > budget {
            #[cfg(test)]
            {
                self.budget_evictions += 1;
                self.note(Regime::RefusedLiveHistory);
            }
            return;
        }
        if !gaps.is_empty() {
            self.gapped.insert(probe);
        }
        self.live_from_index
            .entry(live_from)
            .or_default()
            .insert(probe.slot(), probe);
        self.live_history.insert(
            probe,
            LiveEntry {
                handle,
                live_from,
                gaps,
            },
        );
        self.tracked_bytes += cost;
    }

    /// Removes `probe`'s own `live_history` entry, if any, crediting its
    /// bytes back and returning its handle, `live_from` and stretch table.
    /// O(log n): the index bucket it leaves is found by `live_from` and the
    /// position removed from it directly, never scanned.
    pub(super) fn live_history_remove(
        &mut self,
        probe: Idx<H::Item>,
    ) -> Option<(H, Seq, DeadGaps)> {
        let entry = self.live_history.remove(&probe)?;
        self.tracked_bytes -= live_entry_bytes::<H>(entry.gaps.len());
        if let Some(group) = self.live_from_index.get_mut(&entry.live_from) {
            group.remove(&probe.slot());
            if group.is_empty() {
                self.live_from_index.remove(&entry.live_from);
            }
        }
        self.gapped.remove(&probe);
        Some((entry.handle, entry.live_from, entry.gaps))
    }

    /// Prunes `probe`'s own stretch table in place and credits back the
    /// bytes the stretches it drops no longer cost — the one place both
    /// [`sweep`](Self::sweep) and a rollback reconcile shrink a live
    /// entry's own stretches, so `tracked_bytes` is adjusted exactly once
    /// per shrink instead of drifting from a second copy of this
    /// bookkeeping. Also keeps `gapped` in step: inserted while `probe`
    /// still carries a stretch, removed once it carries none. Returns
    /// `None` when `probe` names no `live_history` entry, otherwise
    /// whether it still carries any stretch.
    pub(super) fn prune_live_gaps(
        &mut self,
        probe: Idx<H::Item>,
        registry: &Registry,
        arena: CheckpointArena,
    ) -> Option<bool> {
        let entry = self.live_history.get_mut(&probe)?;
        let before = entry.gaps.len();
        entry.gaps.prune(Some(registry), arena, probe.slot());
        let after = entry.gaps.len();
        if after < before {
            self.tracked_bytes -= (before - after) * size_of::<(Seq, Seq)>();
        }
        if after > 0 {
            self.gapped.insert(probe);
        } else {
            self.gapped.remove(&probe);
        }
        Some(after > 0)
    }

    /// The next `live_from` bucket a sweep step should visit: the smallest
    /// one still recorded strictly after the cursor's own last visit, or,
    /// once the cursor has passed every bucket currently recorded, the
    /// smallest one overall — a ring that revisits every bucket in turn
    /// however long any one of them stays legitimately kept, so a bucket an
    /// old checkpoint still needs can never hide a droppable one behind it.
    /// The second field is whether reaching it wrapped the cursor back to
    /// the smallest bucket rather than continuing past the one last
    /// visited.
    fn next_sweep_bucket(&self) -> (Option<Seq>, bool) {
        let after_cursor = self.sweep_cursor.and_then(|cursor| {
            self.live_from_index
                .range((Bound::Excluded(cursor), Bound::Unbounded))
                .next()
                .map(|(&seq, _)| seq)
        });
        after_cursor.map_or_else(
            || {
                (
                    self.live_from_index.keys().next().copied(),
                    self.sweep_cursor.is_some(),
                )
            },
            |seq| (Some(seq), false),
        )
    }

    /// Visits one `live_from` bucket, advancing the cursor
    /// [`next_sweep_bucket`](Self::next_sweep_bucket) reads: every position
    /// in it below `L`, the saved length of the newest held checkpoint
    /// strictly before that bucket's own `live_from` (zero when none),
    /// stays untouched — some held checkpoint predating `live_from` still
    /// reaches it, so the record is needed regardless of its stretches.
    /// Every position at or past `L` is split off in one step and, for
    /// each, kept only if some stretch of its own is still needed (checked
    /// individually — this is the rare position that carries any at all) or
    /// dropped otherwise. Called from [`settle_claim`](Self::settle_claim),
    /// [`die`](Self::die) and a rollback reconcile; one registry lock when
    /// there is a bucket to visit, none otherwise. Amortized O(log n +
    /// dropped) in the size of `live_history`, plus one query per stretch
    /// among whatever this call actually finds at or past `L`.
    pub(super) fn sweep(&mut self, arena: CheckpointArena, registry: Option<&Registry>) {
        let Some(registry) = registry else { return };
        let (next, wrapped) = self.next_sweep_bucket();
        let Some(r) = next else {
            self.sweep_cursor = None;
            return;
        };
        if wrapped {
            #[cfg(test)]
            self.note(Regime::SweepCursorWrapped);
        }
        self.sweep_cursor = Some(r);
        let split_at = registry.newest_before(arena, r).map_or(0, |(_, len)| len);
        let candidates: BTreeMap<usize, Idx<H::Item>> = {
            let Some(bucket) = self.live_from_index.get_mut(&r) else {
                return;
            };
            bucket.split_off(&split_at)
        };
        #[cfg(test)]
        {
            self.sweep_visits += u64::try_from(candidates.len()).expect("a step count fits u64");
        }
        if candidates.is_empty() {
            #[cfg(test)]
            self.note(Regime::SweepKeptWholeBucket);
        }
        for (slot, probe) in candidates {
            let still_needed = self
                .prune_live_gaps(probe, registry, arena)
                .unwrap_or(false);
            if still_needed {
                self.live_from_index
                    .entry(r)
                    .or_default()
                    .insert(slot, probe);
                #[cfg(test)]
                self.note(Regime::SweepKeptForStretch);
            } else {
                self.live_history_remove(probe);
                #[cfg(test)]
                self.note(Regime::SweepDroppedEntries);
            }
        }
        if self.live_from_index.get(&r).is_some_and(BTreeMap::is_empty) {
            self.live_from_index.remove(&r);
        }
    }
}
