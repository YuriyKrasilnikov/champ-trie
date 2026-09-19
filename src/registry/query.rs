//! Read-only queries against a registry's held, undiscarded checkpoints:
//! whether one falls in a sequence range, which one protects a position in
//! some arena, and which one is the newest still held before a given
//! sequence number.

use crate::ArenaCounts;
use crate::checkpoint_error::CheckpointArena;

use super::{NONE, Registry, Seq};

/// What one look at a position under the registry's lock answers: whether
/// some held, undiscarded checkpoint still reaches it, and the release
/// epoch that answer was read at. Both come from one consistent snapshot of
/// the held records, so a consumer that keeps the epoch knows exactly how
/// long the rest of the answer stays the answer.
#[derive(Clone, Copy)]
pub struct Protection {
    /// Sequence numbers of the oldest and newest held, undiscarded
    /// checkpoint whose saved length in the arena asked about exceeds the
    /// position, together with the registry's next sequence number; `None`
    /// when the newest held checkpoint's saved length does not reach the
    /// position at all.
    pub window: Option<(Seq, Seq, Seq)>,
    /// The registry's release epoch at the same moment.
    pub epoch: u64,
}

/// Projects `lens` onto the one field naming `arena`.
pub(super) const fn arena_lens(lens: ArenaCounts, arena: CheckpointArena) -> usize {
    match arena {
        CheckpointArena::Nodes => lens.nodes,
        CheckpointArena::Entries => lens.entries,
        CheckpointArena::Children => lens.children,
    }
}

impl Registry {
    /// Whether any held, undiscarded checkpoint has a sequence number in
    /// `[first, last]`. O(log H): one range probe of the ordered map of
    /// held sequence numbers.
    pub fn held_in(&self, first: Seq, last: Seq) -> bool {
        self.locked(|slots| slots.held_seqs.range(first..=last).next().is_some())
    }

    /// Sequence number of the oldest held, undiscarded checkpoint whose
    /// saved length in `arena` exceeds `idx`, or `None` when none does.
    ///
    /// Held checkpoints' saved lengths are nondecreasing in sequence order
    /// (see the module doc), so the first match walking from the oldest
    /// member is the answer. Cost is proportional to how many held
    /// checkpoints already have a saved length at or below `idx`: O(1) when
    /// the oldest one already exceeds it, O(H) when none does.
    ///
    /// Exercised directly by the schedule model in the test suite;
    /// production code answers the same question through
    /// [`protection_at`](Self::protection_at), under one lock acquisition.
    #[cfg(test)]
    pub fn oldest_held_with_lens_above(&self, arena: CheckpointArena, idx: usize) -> Option<Seq> {
        self.locked(|slots| {
            let mut cursor = slots.head;
            while cursor != NONE {
                let record = &slots.records[cursor];
                if arena_lens(record.lens, arena) > idx {
                    return Some(record.seq);
                }
                cursor = record.next;
            }
            None
        })
    }

    /// Whether a position `idx` in `arena` is currently protected by some
    /// held, undiscarded checkpoint, computed under one lock acquisition:
    /// no window when the newest held checkpoint's saved length in `arena`
    /// — read here from the same locked records as the rest of the answer,
    /// never from the lock-free front — does not reach `idx` ("not
    /// protected", a legal answer, not a violated invariant), otherwise the
    /// sequence numbers of the oldest and newest held checkpoint whose saved
    /// length in `arena` exceeds `idx`, together with the registry's next
    /// sequence number. The release epoch of the same snapshot comes with
    /// it, at no lock acquisition of its own.
    ///
    /// Every value in the result reflects one consistent snapshot of the
    /// held set: a release on another thread either happens entirely before
    /// or entirely after this call observes it, never halfway through.
    /// O(log H): one range probe of the by-length index, the same
    /// nondecreasing-length invariant [`held_in`](Self::held_in) already
    /// relies on for its own range probe, applied per arena instead of to
    /// the sequence numbers alone.
    pub fn protection_at(&self, arena: CheckpointArena, idx: usize) -> Protection {
        self.locked(|slots| {
            #[cfg(test)]
            {
                slots.probes += 1;
            }
            let epoch = slots.release_epoch;
            if idx >= arena_lens(slots.tail_lens(), arena) {
                return Protection {
                    window: None,
                    epoch,
                };
            }
            let first = slots
                .by_len
                .oldest_above(arena, idx)
                .expect("the tail's saved length covers idx, so some held record's does too");
            let last = slots.records[slots.tail].seq;
            Protection {
                window: Some((first, last, slots.next_seq)),
                epoch,
            }
        })
    }

    /// Like [`protection_at`](Self::protection_at), but the oldest sequence
    /// number the result names is never below `seq`: `None` under the same
    /// condition `protection_at` returns `None` under, or when no held,
    /// undiscarded checkpoint has a sequence number at or after `seq`
    /// either. One lock acquisition answers both conditions together,
    /// where a caller that needs this floor would otherwise take the lock
    /// twice — once for a range probe of the held sequence numbers, once
    /// for `protection_at` itself — and could read two different, if each
    /// individually consistent, snapshots of the held set across the two.
    pub fn protection_at_or_after(
        &self,
        arena: CheckpointArena,
        idx: usize,
        seq: Seq,
    ) -> Option<(Seq, Seq, Seq)> {
        self.locked(|slots| {
            #[cfg(test)]
            {
                slots.probes += 1;
            }
            if idx >= arena_lens(slots.tail_lens(), arena) {
                return None;
            }
            let floor = slots.held_seqs.range(seq..).next().map(|(&seq, _)| seq)?;
            let first = slots
                .by_len
                .oldest_above(arena, idx)
                .expect("the tail's saved length covers idx, so some held record's does too");
            let last = slots.records[slots.tail].seq;
            Some((first.max(floor), last, slots.next_seq))
        })
    }

    /// The newest held, undiscarded checkpoint with a sequence number
    /// strictly before `s`, together with its own saved length in `arena`;
    /// `None` when no held checkpoint is that old.
    ///
    /// Held checkpoints' saved lengths are nondecreasing in sequence order
    /// (see the module doc), so this is also the held checkpoint with the
    /// largest saved length in `arena` among every one older than `s`: the
    /// tightest bound available on what a checkpoint that old could still
    /// reach. One lock acquisition, O(log H): one descending probe of the
    /// ordered map of held sequence numbers.
    pub fn newest_before(&self, arena: CheckpointArena, s: Seq) -> Option<(Seq, usize)> {
        self.locked(|slots| {
            let (&seq, &slot) = slots.held_seqs.range(..s).next_back()?;
            Some((seq, arena_lens(slots.records[slot].lens, arena)))
        })
    }

    /// Sequence number of the newest held, undiscarded checkpoint, or
    /// `None` when none is held. O(1).
    ///
    /// Exercised directly by the schedule model in the test suite; see
    /// [`protection_at`](Self::protection_at) for the production path.
    #[cfg(test)]
    pub fn newest_held_seq(&self) -> Option<Seq> {
        self.locked(|slots| (slots.tail != NONE).then(|| slots.records[slots.tail].seq))
    }

    /// The registry's next sequence number, the newest held, undiscarded
    /// checkpoint's own saved length in `arena` — `None` when nothing is
    /// held — and the release epoch all three were read at. One lock
    /// acquisition serves them, where a caller that needs them together
    /// would otherwise take the lock three times.
    pub fn next_seq_and_newest_held(
        &self,
        arena: CheckpointArena,
    ) -> (Seq, Option<(Seq, usize)>, u64) {
        self.locked(|slots| {
            let newest = (slots.tail != NONE).then(|| {
                (
                    slots.records[slots.tail].seq,
                    arena_lens(slots.tail_lens(), arena),
                )
            });
            (slots.next_seq, newest, slots.release_epoch)
        })
    }
}
