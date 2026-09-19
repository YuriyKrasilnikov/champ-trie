//! Facts about a randomized driver's own schedule, distinct from the reuse
//! bookkeeping regimes in `crate::arena`: which held checkpoint a rollback
//! or a release targeted, relative to how long each currently held one has
//! been held, and whether a whole-map rebuild or a panicking plan actually
//! ran.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DriverRegime {
    /// A rollback targets the most recently created checkpoint still held.
    RollbackToNewestHeld,
    /// A rollback targets a checkpoint neither the oldest nor the newest
    /// currently held.
    RollbackToMiddleHeld,
    /// A rollback targets the least recently created checkpoint still held.
    RollbackToOldestHeld,
    /// A rollback's target shares its own saved arena lengths, exactly,
    /// with another checkpoint created later and still held afterward.
    RollbackWithNewerEqualLengthSiblingHeld,
    /// A release drops the least recently created checkpoint currently
    /// held.
    ReleaseOldest,
    /// A release drops a checkpoint neither the oldest nor the newest
    /// currently held.
    ReleaseMiddle,
    /// A release drops the most recently created checkpoint currently
    /// held.
    ReleaseNewest,
    /// A whole-map rebuild actually runs (the map was not already empty
    /// with nothing ever allocated).
    RebuildThatRuns,
    /// A plan unwinds from an injected panic partway through preparation.
    PlanDiscardedByPanic,
}

pub const DRIVER_REGIME_COUNT: usize = 9;

pub const ALL_DRIVER_REGIMES: [DriverRegime; DRIVER_REGIME_COUNT] = [
    DriverRegime::RollbackToNewestHeld,
    DriverRegime::RollbackToMiddleHeld,
    DriverRegime::RollbackToOldestHeld,
    DriverRegime::RollbackWithNewerEqualLengthSiblingHeld,
    DriverRegime::ReleaseOldest,
    DriverRegime::ReleaseMiddle,
    DriverRegime::ReleaseNewest,
    DriverRegime::RebuildThatRuns,
    DriverRegime::PlanDiscardedByPanic,
];

impl DriverRegime {
    #[allow(clippy::as_conversions)]
    const fn index(self) -> usize {
        self as usize
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::RollbackToNewestHeld => "RollbackToNewestHeld",
            Self::RollbackToMiddleHeld => "RollbackToMiddleHeld",
            Self::RollbackToOldestHeld => "RollbackToOldestHeld",
            Self::RollbackWithNewerEqualLengthSiblingHeld => {
                "RollbackWithNewerEqualLengthSiblingHeld"
            }
            Self::ReleaseOldest => "ReleaseOldest",
            Self::ReleaseMiddle => "ReleaseMiddle",
            Self::ReleaseNewest => "ReleaseNewest",
            Self::RebuildThatRuns => "RebuildThatRuns",
            Self::PlanDiscardedByPanic => "PlanDiscardedByPanic",
        }
    }
}

/// Counts of each [`DriverRegime`] visited so far.
#[derive(Clone, Copy, Default)]
pub struct DriverRegimeCounts([u64; DRIVER_REGIME_COUNT]);

impl DriverRegimeCounts {
    pub fn note(&mut self, regime: DriverRegime) {
        self.0[regime.index()] += 1;
    }

    pub const fn counts(self) -> [u64; DRIVER_REGIME_COUNT] {
        self.0
    }
}

/// Where a rollback or release target sits, by creation order, among the
/// checkpoints held alongside it (which does not itself include the
/// target).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CreationRank {
    /// Nothing held alongside it is newer.
    Newest,
    /// Something held alongside it is older, and something is newer.
    Middle,
    /// Nothing held alongside it is older.
    Oldest,
}

/// Ranks `target_created` against every `others_created` value: held-alone
/// counts as both newest and oldest, so it ranks `Newest`.
pub fn rank_by_creation(
    target_created: u64,
    others_created: impl Iterator<Item = u64>,
) -> CreationRank {
    let mut newer_exists = false;
    let mut older_exists = false;
    for created in others_created {
        if created > target_created {
            newer_exists = true;
        } else if created < target_created {
            older_exists = true;
        }
    }
    match (newer_exists, older_exists) {
        (false, _) => CreationRank::Newest,
        (true, false) => CreationRank::Oldest,
        (true, true) => CreationRank::Middle,
    }
}
