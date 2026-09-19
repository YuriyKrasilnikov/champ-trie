//! Test-only companion to [`Registry::protection_at_or_after`], split into
//! the two lock acquisitions that method folds into one, to demonstrate why
//! the fold is load-bearing rather than an optimization of an equivalent
//! naive shape.

use crate::checkpoint_error::CheckpointArena;

use super::{Registry, Seq};

impl Registry {
    /// [`protection_at_or_after`](Self::protection_at_or_after)'s own
    /// answer, but as two lock acquisitions instead of one, `between` them:
    /// a release landing there can put this method's own `first` above its
    /// own `last`, which one lock acquisition never can.
    pub fn protection_at_or_after_two_step(
        &self,
        arena: CheckpointArena,
        idx: usize,
        seq: Seq,
        between: impl FnOnce(),
    ) -> Option<(Seq, Seq, Seq)> {
        let floor = self.locked(|slots| slots.held_seqs.range(seq..).next().map(|(&s, _)| s))?;
        between();
        let (first, last, next) = self.protection_at(arena, idx).window?;
        Some((first.max(floor), last, next))
    }
}
