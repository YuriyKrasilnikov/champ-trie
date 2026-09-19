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
//! [`ReuseState::sweep`] applies the same test record by record, a bounded
//! [`SWEEP_STEP`] of them per call, walking the table as a ring: a record
//! below that length is one no held checkpoint can be missing anything
//! about, and one at or past it survives only on its own stretches — the
//! rare position that has any.
//!
//! A record stops being needed only when a held checkpoint goes away, so
//! the walk can leave any record unexamined for as long as it likes without
//! ever reading one wrongly: the only effect of not examining a record is
//! that a record nothing needs is kept a while longer. What that costs is
//! bytes, which the table's own byte ceiling still bounds; what it cannot
//! cost is an answer. A kept record still answers every later question
//! about its position exactly as it did, the dead and free slots it does
//! not take part in still add up to what an arena has allocated, and the
//! bytes it holds are still counted one for one.

use std::mem::size_of;
use std::ops::Bound;

use safe_bump::Idx;

use crate::CheckpointArena;
use crate::registry::{Registry, Seq};

#[cfg(test)]
use super::regimes::Regime;
use super::{DeadGaps, Handle, ReuseState, live_entry_bytes};

/// Records one [`ReuseState::sweep`] call examines, whatever the table's
/// own size: the cursor resumes at the record the call before it stopped
/// at, so the whole table is still covered, a step at a time, and no single
/// call carries more of it than this.
pub(super) const SWEEP_STEP: usize = 8;

/// Whether some checkpoint reflected by `bound` — the newest held,
/// undiscarded checkpoint at or before some reference sequence number,
/// together with its own saved length in one arena — both names a sequence
/// number at or after `floor` and reaches `position` with that saved
/// length. `Seq(0)` as `floor` reduces this to a plain reach test: every
/// sequence number is at or after it.
pub(super) fn needed(bound: Option<(Seq, usize)>, floor: Seq, position: usize) -> bool {
    bound.is_some_and(|(seq, len)| seq >= floor && len > position)
}

/// One record of the live-history table as a walk of it meets one: its
/// `live_from` and the stamped index it is keyed by, which names both the
/// arena slot and the generation holding it.
type SweptRecord<H> = (Seq, Idx<<H as Handle>::Item>);

/// Where [`ReuseState::sweep`] stands in its walk of the live-history
/// table: the record it last examined, where the lap it is on began, and
/// the release epoch that lap began under.
///
/// A record, a stretch, or a candidate's protection stops being needed only
/// when a held checkpoint goes away, which is exactly what the release
/// epoch counts; a record filed while the epoch stood still was tested as
/// needed when it was filed. So a lap that comes back to its own start
/// under the epoch it began at has proved that nothing in the table is
/// droppable, and every further call can return without reading the
/// registry at all until the epoch moves.
pub(super) struct SweepLap<T> {
    /// The `(live_from, handle)` pair of the record last examined, the
    /// handle stamped so that a slot a truncation and a later regrowth hand
    /// out again resumes the walk at its own record rather than at the one
    /// the generation before it left.
    cursor: Option<(Seq, Idx<T>)>,
    /// The cursor as the current lap began.
    anchor: Option<(Seq, Idx<T>)>,
    /// Times this lap has passed the end of the order and come back to the
    /// smallest record, counted up to the two that complete a lap on their
    /// own (see [`closed_at_wrap`](Self::closed_at_wrap)).
    wraps: u8,
    /// The release epoch this lap began under.
    epoch: u64,
    /// Whether the current lap closed without the epoch moving, so nothing
    /// in the table can be droppable.
    idle: bool,
    /// Whether closing a lap is allowed to idle at all: a test compares the
    /// table this walk leaves against the one the same schedule leaves
    /// without it.
    #[cfg(test)]
    idling: bool,
}

impl<T> SweepLap<T> {
    pub(super) const fn new() -> Self {
        Self {
            cursor: None,
            anchor: None,
            wraps: 0,
            epoch: 0,
            idle: false,
            #[cfg(test)]
            idling: true,
        }
    }

    /// Starts a lap here, at the cursor, under `epoch`: whatever the
    /// previous lap proved is no longer known, since a checkpoint has gone
    /// away since.
    const fn restart(&mut self, epoch: u64) {
        self.anchor = self.cursor;
        self.wraps = 0;
        self.epoch = epoch;
        self.idle = false;
    }

    /// Counts one pass over the end of the order, back to the smallest
    /// record.
    const fn wrap(&mut self) {
        self.wraps = self.wraps.saturating_add(1);
    }

    /// Closes the current lap: every record was examined under one epoch,
    /// so none of them is droppable until the epoch moves.
    const fn close(&mut self) {
        #[cfg(test)]
        if !self.idling {
            self.anchor = self.cursor;
            self.wraps = 0;
            return;
        }
        self.idle = true;
    }

    /// Whether the walk has come round to where the lap began without
    /// examining a record it has already examined this lap.
    ///
    /// A lap that began before the first record of the order is back at its
    /// start the moment the walk first passes the end. A lap that began at
    /// a record is back at its start the moment the walk passes the end a
    /// second time, whether or not that record is still there to be met on
    /// the way: everything above it was examined before the first pass and
    /// everything below it between the two, so a record the lap has not
    /// examined is one filed since it began — and a record filed under this
    /// epoch was tested as needed when it was filed.
    const fn closed_at_wrap(&self) -> bool {
        self.wraps >= 2 || (self.wraps >= 1 && self.anchor.is_none())
    }

    /// Whether the record just examined, at `at`, was the start of a lap
    /// that began at one — or the first record past that start, once it is
    /// gone — so the lap closes with it.
    fn closed_at(&self, at: (Seq, Idx<T>)) -> bool {
        self.wraps >= 1 && self.anchor.is_some_and(|anchor| at >= anchor)
    }
}

/// The most recent `(live_from, newest_before(arena, live_from))` pair read
/// from the registry: records sharing a `live_from` — the common case,
/// since every reuse settled between the same two checkpoint registrations
/// carries the same one — share this answer too, so consecutive records
/// with the one just read need no query of their own.
pub(super) type LiveFromBoundMemo = Option<(Seq, Option<(Seq, usize)>)>;

/// The newest held checkpoint strictly before `live_from`, together with
/// its own saved length in `arena` — the [`needed`] input for whether a
/// record's `live_from` alone still puts a checkpoint old enough in its
/// audience. `Seq(0)` names nothing: no sequence number is smaller, so no
/// query can ever find a checkpoint that old, and `memo` is read or written
/// only for a nonzero `live_from`.
pub(super) fn live_from_bound(
    memo: &mut LiveFromBoundMemo,
    registry: &Registry,
    arena: CheckpointArena,
    live_from: Seq,
) -> Option<(Seq, usize)> {
    if live_from == Seq(0) {
        return None;
    }
    if let Some((cached_from, cached_bound)) = *memo
        && cached_from == live_from
    {
        return cached_bound;
    }
    let bound = registry.newest_before(arena, live_from);
    *memo = Some((live_from, bound));
    bound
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
    /// addition. A refusal drops the record it would have replaced as well:
    /// the record already filed under `handle` is removed before the
    /// budget test runs, so the position then reads as live since before
    /// any checkpoint existed, the same safe direction as every other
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
            .insert(probe);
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
            group.remove(&probe);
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

    /// Stops the sweep from ever idling on a closed lap, so a test can
    /// compare the table one schedule leaves against the table the same
    /// schedule leaves with the idle rule in force.
    #[cfg(test)]
    pub(super) const fn disable_sweep_idling(&mut self) {
        self.sweep.idling = false;
    }

    /// The first record at or after `start` in the order the index holds.
    fn first_record_from(&self, start: Bound<Seq>) -> Option<SweptRecord<H>> {
        self.live_from_index
            .range((start, Bound::Unbounded))
            .find_map(|(&live_from, group)| group.first().map(|&probe| (live_from, probe)))
    }

    /// The next record a sweep step should examine: the smallest
    /// `(live_from, handle)` still recorded strictly after the cursor's own
    /// last visit, or, once the cursor has passed every record currently
    /// recorded, the smallest one overall — a ring that revisits every
    /// record in turn however long any one of them stays legitimately kept,
    /// so a record an old checkpoint still needs can never hide a droppable
    /// one behind it. The second field is whether reaching it wrapped the
    /// cursor back to the smallest record rather than continuing past the
    /// one last visited.
    fn next_sweep_record(&self) -> (Option<SweptRecord<H>>, bool) {
        let after_cursor = self.sweep.cursor.and_then(|(live_from, probe)| {
            let within_group = self.live_from_index.get(&live_from).and_then(|group| {
                group
                    .range((Bound::Excluded(probe), Bound::Unbounded))
                    .next()
                    .map(|&next| (live_from, next))
            });
            within_group.or_else(|| self.first_record_from(Bound::Excluded(live_from)))
        });
        after_cursor.map_or_else(
            || {
                (
                    self.first_record_from(Bound::Unbounded),
                    self.sweep.cursor.is_some(),
                )
            },
            |record| (Some(record), false),
        )
    }

    /// Examines up to [`SWEEP_STEP`] records, in the index's own order —
    /// `live_from`, then slot, then generation — from wherever the cursor
    /// [`next_sweep_record`](Self::next_sweep_record)
    /// reads left off, so one call costs the same bounded amount of work
    /// however large the table it walks.
    ///
    /// A record at a position below `L`, the saved length of the newest
    /// held checkpoint strictly before its own `live_from` (zero when none
    /// is that old), stays untouched: that checkpoint predates `live_from`
    /// and still reaches the position, so the record is needed regardless
    /// of its stretches. `L` is read once per run of consecutive records
    /// sharing a `live_from`, not once per record. A record at or past `L`
    /// is kept only if some stretch of its own is still needed — checked
    /// individually, this being the rare position that carries any at all —
    /// and dropped otherwise.
    ///
    /// `epoch` is the registry's release epoch, read by whichever query the
    /// caller was already making. Once a whole lap of the ring has closed
    /// under one epoch, every record in the table has been examined and
    /// kept under that epoch, and nothing filed since could have been
    /// droppable when it was filed, so further calls return in O(1)
    /// without reading the registry at all until the epoch moves; a moved
    /// epoch starts a fresh lap from wherever the cursor stands.
    ///
    /// Called from [`settle_claim`](Self::settle_claim), [`die`](Self::die)
    /// and a rollback reconcile. O(log n) in the size of `live_history` per
    /// record examined, plus one registry query per distinct `live_from`
    /// among them and one per stretch they carry.
    pub(super) fn sweep(
        &mut self,
        arena: CheckpointArena,
        registry: Option<&Registry>,
        epoch: u64,
    ) {
        let Some(registry) = registry else { return };
        if self.sweep.epoch != epoch {
            self.sweep.restart(epoch);
        }
        if self.sweep.idle {
            #[cfg(test)]
            self.note(Regime::SweepIdleUntilRelease);
            return;
        }
        let mut memo: LiveFromBoundMemo = None;
        for _ in 0..SWEEP_STEP {
            let (next, wrapped) = self.next_sweep_record();
            if wrapped {
                self.sweep.wrap();
                #[cfg(test)]
                self.note(Regime::SweepCursorWrapped);
            }
            let Some((live_from, probe)) = next else {
                self.sweep.cursor = None;
                self.sweep.close();
                return;
            };
            if self.sweep.closed_at_wrap() {
                self.sweep.close();
                return;
            }
            self.sweep.cursor = Some((live_from, probe));
            #[cfg(test)]
            {
                self.sweep_visits += 1;
            }
            let bound = live_from_bound(&mut memo, registry, arena, live_from);
            if needed(bound, Seq(0), probe.slot()) {
                #[cfg(test)]
                self.note(Regime::SweepKeptForLiveFrom);
            } else if self
                .prune_live_gaps(probe, registry, arena)
                .unwrap_or(false)
            {
                #[cfg(test)]
                self.note(Regime::SweepKeptForStretch);
            } else {
                self.live_history_remove(probe);
                #[cfg(test)]
                self.note(Regime::SweepDroppedEntries);
            }
            if self.sweep.closed_at((live_from, probe)) {
                self.sweep.close();
                return;
            }
        }
    }
}
