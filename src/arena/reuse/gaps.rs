//! Stretches of sequence numbers a rollback target must not read as
//! reaching a position: the out-of-line table [`super::ReuseState`] keeps
//! for the rare dead or live entry that needs one.

use std::mem::size_of;

use safe_bump::Idx;

use crate::registry::{Registry, Seq};

use super::Handle;

/// Logical byte cost of one dead entry's own out-of-line stretch table
/// entry, holding `count` stretches.
pub(super) const fn dead_gaps_bytes<H: Handle>(count: usize) -> usize {
    size_of::<Idx<H::Item>>() + count * size_of::<(Seq, Seq)>()
}

/// Logical byte cost of one entry in a state's `live_history`, holding
/// `count` stretches of its own.
pub(super) const fn live_entry_bytes<H: Handle>(count: usize) -> usize {
    size_of::<Idx<H::Item>>() + size_of::<H>() + size_of::<Seq>() + count * size_of::<(Seq, Seq)>()
}

/// Disjoint stretches of sequence numbers a rollback target must not read
/// as reaching a position, sorted, oldest first. Grows to whatever size a
/// position's own history of revivals needs.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct DeadGaps(pub(super) Vec<(Seq, Seq)>);

impl DeadGaps {
    pub(super) const fn none() -> Self {
        Self(Vec::new())
    }

    pub(super) const fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub(super) const fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether `target` falls inside any stretch.
    pub(super) fn contains(&self, target: Seq) -> bool {
        self.0
            .iter()
            .any(|&(start, end)| start <= target && target < end)
    }

    /// Folds a newly closed `[start, end)` stretch in. One with `start >=
    /// end` — a revival with no checkpoint registered since the death it
    /// closes — excludes no sequence number at all and is dropped outright
    /// rather than taking room a real stretch might later need. Merges
    /// with, rather than sitting beside, any stretch it now touches or
    /// overlaps.
    pub(super) fn push(&mut self, gap: (Seq, Seq)) {
        if gap.0 >= gap.1 {
            return;
        }
        self.0.push(gap);
        self.coalesce();
    }

    /// Drops every stretch no held checkpoint's own sequence number falls
    /// inside: lossless, since a rollback only ever targets a sequence
    /// number some currently held checkpoint already carries, and a
    /// checkpoint registered after this call gets a sequence number no
    /// stretch already recorded here can name.
    pub(super) fn prune(&mut self, registry: Option<&Registry>) {
        let Some(registry) = registry else { return };
        self.0
            .retain(|&(start, end)| registry.held_in(start, Seq(end.0 - 1)));
    }

    /// Whether every stretch here ends at or before `oldest_held`, trivially
    /// true when nothing is held at all: paired with the entry's own
    /// `live_from` at or before `oldest_held` too, this means no checkpoint
    /// currently held or created hereafter can ever land inside one.
    pub(super) fn all_end_by(&self, oldest_held: Option<Seq>) -> bool {
        oldest_held.is_none_or(|oldest| self.0.iter().all(|&(_, end)| end <= oldest))
    }

    fn coalesce(&mut self) {
        self.0.sort_unstable();
        let mut merged: Vec<(Seq, Seq)> = Vec::with_capacity(self.0.len());
        for &(start, end) in &self.0 {
            if let Some(last) = merged.last_mut()
                && start <= last.1
            {
                last.1 = last.1.max(end);
                continue;
            }
            merged.push((start, end));
        }
        self.0 = merged;
    }
}
