//! Named regimes the reuse bookkeeping's own branches enter, counted so a
//! randomized workload can be checked for actually reaching every one of
//! them rather than merely never crashing.

use super::{Handle, ReuseState};

/// One branch of the reuse bookkeeping's own state machine reaches at
/// runtime: a death, a claim, a settle, a claim restore, a rollback
/// reconcile step or a sweep step, or a ceiling refusal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Regime {
    /// A death at or beyond the arena's front, with no prior live-history
    /// record for this position, joins the free list at once.
    DiesFreeNoRecord,
    /// The same, but this position carried a live-history record (a
    /// nontrivial `live_from` or stretches) folded into the free entry's own
    /// history before the death.
    DiesFreeWithRecord,
    /// A death still reachable from some held checkpoint, with no prior
    /// live-history record, joins the dead deque.
    DiesProtectedNoRecord,
    /// The same, but this position carried a live-history record folded
    /// into the new dead entry's own `live_from` and stretches.
    DiesProtectedWithRecord,
    /// `try_reuse` returns a handle popped from the free list.
    ClaimFromFreeList,
    /// `try_reuse` returns a handle popped from the head of the dead deque,
    /// no longer protected by any held checkpoint.
    ClaimFromDeadDeque,
    /// A candidate at the head of the dead deque is still protected and
    /// moves to the back of the deferred deque instead of being claimed.
    CandidateDeferredStillProtected,
    /// The dead deque emptied during one `try_reuse` call and swapped with
    /// the deferred deque to start the next round.
    DequesSwapped,
    /// A candidate at the head of the free list or the dead deque names a
    /// slot a rollback already truncated away and is discarded outright.
    StaleHandleDiscarded,
    /// A settled claim's position is still reachable by some held
    /// checkpoint's saved length, so it joins `live_history`.
    SettleRecorded,
    /// A settled claim's position is beyond every held checkpoint's saved
    /// length, so nothing is recorded for it.
    SettleSkippedNoAudience,
    /// A claim settles while no checkpoint is held at all, so nothing is
    /// recorded for it.
    SettleNoCheckpointHeld,
    /// A discarded claim that came from the free list returns to it.
    RestoreToFreeList,
    /// A discarded claim that came from the dead deque returns to it,
    /// `death_seq`-ordered.
    RestoreToDeadDeque,
    /// A dead or deferred suffix entry past the rollback target is at or
    /// beyond the truncated length and is dropped with the suffix outright.
    SuffixEntryTruncatedAway,
    /// A suffix entry revives live under the rollback target, is still
    /// needed, and closes with a stretch some held checkpoint's audience
    /// still reaches.
    RevivedWithRecordAndStretch,
    /// The same revival, but with no stretch to close (nothing held between
    /// this death and the rollback that revives it).
    RevivedWithRecordNoStretch,
    /// A suffix entry revives live under the rollback target, but no held
    /// checkpoint's audience reaches its `live_from` or any closing stretch,
    /// so nothing is recorded for it.
    RevivedWithoutRecord,
    /// A suffix entry stays dead or deferred because its own `live_from` is
    /// later than the rollback target.
    KeptBornAfterTarget,
    /// A suffix entry stays dead or deferred because the rollback target
    /// falls inside one of its own stretches.
    KeptTargetInsideStretch,
    /// A `live_history` entry demoted because its `live_from` is later than
    /// the rollback target is rebuilt with no held checkpoint reaching its
    /// position, so it joins the free list.
    DemotedToFreeByLiveFrom,
    /// The same demotion, but some held checkpoint still reaches this
    /// position, so it joins the dead deque with a rebuilt protection
    /// window.
    DemotedToDeadByLiveFrom,
    /// A `live_history` entry demoted because the rollback target falls
    /// inside one of its own stretches is rebuilt as dead or free.
    DemotedByStretch,
    /// A `live_history` entry singled out for demotion is at or beyond the
    /// truncated length and is dropped with the suffix outright.
    LiveEntryTruncatedAway,
    /// A sweep step drops a `live_history` entry at or past the visited
    /// bucket's own split point because none of its stretches are needed
    /// any more.
    SweepDroppedEntries,
    /// A sweep step keeps an examined record untouched because some held
    /// checkpoint older than its own `live_from` still reaches its
    /// position, whatever stretches it carries.
    SweepKeptForLiveFrom,
    /// A sweep step keeps a split-off entry because some stretch of its own
    /// is still needed.
    SweepKeptForStretch,
    /// A sweep step's cursor has passed every record currently recorded and
    /// wraps back to the smallest one.
    SweepCursorWrapped,
    /// A sweep call returns at once: a whole lap of the table closed under
    /// the release epoch still in force, so nothing in it can be droppable
    /// and the registry is not read at all.
    SweepIdleUntilRelease,
    /// An addition to the free list is skipped for exceeding the byte
    /// budget.
    RefusedPushFree,
    /// An addition to the back of the dead deque is skipped for exceeding
    /// the byte budget.
    RefusedPushDead,
    /// An ordered reinsertion into the dead deque is skipped for exceeding
    /// the byte budget.
    RefusedPushDeadOrdered,
    /// Recording a stretch table is skipped for exceeding the byte budget.
    RefusedDeadGaps,
    /// Recording a `live_history` entry is skipped for exceeding the byte
    /// budget.
    RefusedLiveHistory,
    /// A lowered ceiling actually trimmed some of this state's existing
    /// bookkeeping down to the new budget.
    TrimmedOnLoweredCeiling,
}

/// Number of [`Regime`] variants: the length of the count array every
/// [`ReuseState`] carries in a test build.
pub const REGIME_COUNT: usize = 35;

/// Every [`Regime`], in declaration order, matching [`Regime::index`].
pub const ALL_REGIMES: [Regime; REGIME_COUNT] = [
    Regime::DiesFreeNoRecord,
    Regime::DiesFreeWithRecord,
    Regime::DiesProtectedNoRecord,
    Regime::DiesProtectedWithRecord,
    Regime::ClaimFromFreeList,
    Regime::ClaimFromDeadDeque,
    Regime::CandidateDeferredStillProtected,
    Regime::DequesSwapped,
    Regime::StaleHandleDiscarded,
    Regime::SettleRecorded,
    Regime::SettleSkippedNoAudience,
    Regime::SettleNoCheckpointHeld,
    Regime::RestoreToFreeList,
    Regime::RestoreToDeadDeque,
    Regime::SuffixEntryTruncatedAway,
    Regime::RevivedWithRecordAndStretch,
    Regime::RevivedWithRecordNoStretch,
    Regime::RevivedWithoutRecord,
    Regime::KeptBornAfterTarget,
    Regime::KeptTargetInsideStretch,
    Regime::DemotedToFreeByLiveFrom,
    Regime::DemotedToDeadByLiveFrom,
    Regime::DemotedByStretch,
    Regime::LiveEntryTruncatedAway,
    Regime::SweepDroppedEntries,
    Regime::SweepKeptForLiveFrom,
    Regime::SweepKeptForStretch,
    Regime::SweepCursorWrapped,
    Regime::SweepIdleUntilRelease,
    Regime::RefusedPushFree,
    Regime::RefusedPushDead,
    Regime::RefusedPushDeadOrdered,
    Regime::RefusedDeadGaps,
    Regime::RefusedLiveHistory,
    Regime::TrimmedOnLoweredCeiling,
];

impl Regime {
    /// This variant's own slot in a count array, matching [`ALL_REGIMES`].
    #[allow(clippy::as_conversions)]
    pub(super) const fn index(self) -> usize {
        self as usize
    }

    /// The name a report prints for this variant, identical to its own
    /// identifier.
    pub const fn name(self) -> &'static str {
        match self {
            Self::DiesFreeNoRecord => "DiesFreeNoRecord",
            Self::DiesFreeWithRecord => "DiesFreeWithRecord",
            Self::DiesProtectedNoRecord => "DiesProtectedNoRecord",
            Self::DiesProtectedWithRecord => "DiesProtectedWithRecord",
            Self::ClaimFromFreeList => "ClaimFromFreeList",
            Self::ClaimFromDeadDeque => "ClaimFromDeadDeque",
            Self::CandidateDeferredStillProtected => "CandidateDeferredStillProtected",
            Self::DequesSwapped => "DequesSwapped",
            Self::StaleHandleDiscarded => "StaleHandleDiscarded",
            Self::SettleRecorded => "SettleRecorded",
            Self::SettleSkippedNoAudience => "SettleSkippedNoAudience",
            Self::SettleNoCheckpointHeld => "SettleNoCheckpointHeld",
            Self::RestoreToFreeList => "RestoreToFreeList",
            Self::RestoreToDeadDeque => "RestoreToDeadDeque",
            Self::SuffixEntryTruncatedAway => "SuffixEntryTruncatedAway",
            Self::RevivedWithRecordAndStretch => "RevivedWithRecordAndStretch",
            Self::RevivedWithRecordNoStretch => "RevivedWithRecordNoStretch",
            Self::RevivedWithoutRecord => "RevivedWithoutRecord",
            Self::KeptBornAfterTarget => "KeptBornAfterTarget",
            Self::KeptTargetInsideStretch => "KeptTargetInsideStretch",
            Self::DemotedToFreeByLiveFrom => "DemotedToFreeByLiveFrom",
            Self::DemotedToDeadByLiveFrom => "DemotedToDeadByLiveFrom",
            Self::DemotedByStretch => "DemotedByStretch",
            Self::LiveEntryTruncatedAway => "LiveEntryTruncatedAway",
            Self::SweepDroppedEntries => "SweepDroppedEntries",
            Self::SweepKeptForLiveFrom => "SweepKeptForLiveFrom",
            Self::SweepKeptForStretch => "SweepKeptForStretch",
            Self::SweepCursorWrapped => "SweepCursorWrapped",
            Self::SweepIdleUntilRelease => "SweepIdleUntilRelease",
            Self::RefusedPushFree => "RefusedPushFree",
            Self::RefusedPushDead => "RefusedPushDead",
            Self::RefusedPushDeadOrdered => "RefusedPushDeadOrdered",
            Self::RefusedDeadGaps => "RefusedDeadGaps",
            Self::RefusedLiveHistory => "RefusedLiveHistory",
            Self::TrimmedOnLoweredCeiling => "TrimmedOnLoweredCeiling",
        }
    }
}

impl<H: Handle> ReuseState<H> {
    /// Counts one visit to `regime`.
    pub(super) fn note(&mut self, regime: Regime) {
        self.regime_counts[regime.index()] += 1;
    }

    /// This state's own regime counts, summed over every call since
    /// construction.
    pub const fn regime_counts(&self) -> [u64; REGIME_COUNT] {
        self.regime_counts
    }
}
