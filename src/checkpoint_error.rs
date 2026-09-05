//! Why a [`ChampCheckpoint`](crate::ChampCheckpoint) is rejected.

use std::error::Error;
use std::fmt;

use safe_bump::CheckpointError;

/// One of the three internal arenas a map stores its trie in.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CheckpointArena {
    /// Trie nodes.
    Nodes,
    /// Inline key-value entries.
    Entries,
    /// Child pointers.
    Children,
}

impl fmt::Display for CheckpointArena {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Nodes => "nodes",
            Self::Entries => "entries",
            Self::Children => "children",
        })
    }
}

/// Why a checkpoint cannot be applied to the map's current state.
///
/// Validation checks the nodes, entries and children arenas in that order
/// and reports the first one that rejects its saved prefix. A checkpoint that
/// is rejected once stays rejected: the prefix it names has been discarded
/// and no later work brings it back.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ChampCheckpointError {
    /// The checkpoint was taken on another map, or on storage that a
    /// whole-map rebuild of this map has since replaced.
    ForeignMap {
        /// The arena that rejected the checkpoint.
        arena: CheckpointArena,
    },
    /// The checkpoint names a longer prefix than the arena currently holds: a
    /// rollback to an earlier checkpoint has already discarded it.
    BeyondCurrent {
        /// The arena that rejected the checkpoint.
        arena: CheckpointArena,
        /// Prefix length the checkpoint saved.
        checkpoint_len: usize,
        /// Current length of that arena.
        current_len: usize,
    },
    /// The slot at the saved prefix boundary was discarded by a rollback and
    /// later replaced by unrelated allocations, so the arena holds a
    /// different prefix of at least the saved length.
    DivergedPrefix {
        /// The arena that rejected the checkpoint.
        arena: CheckpointArena,
        /// Prefix length the checkpoint saved.
        checkpoint_len: usize,
    },
}

impl ChampCheckpointError {
    /// The arena that rejected the checkpoint.
    #[must_use]
    pub const fn arena(self) -> CheckpointArena {
        match self {
            Self::ForeignMap { arena }
            | Self::BeyondCurrent { arena, .. }
            | Self::DivergedPrefix { arena, .. } => arena,
        }
    }

    pub(crate) const fn from_arena(arena: CheckpointArena, error: CheckpointError) -> Self {
        match error {
            CheckpointError::ForeignArena => Self::ForeignMap { arena },
            CheckpointError::BeyondCurrent {
                checkpoint_len,
                current_len,
            } => Self::BeyondCurrent {
                arena,
                checkpoint_len,
                current_len,
            },
            CheckpointError::DivergedPrefix { checkpoint_len } => Self::DivergedPrefix {
                arena,
                checkpoint_len,
            },
        }
    }
}

impl fmt::Display for ChampCheckpointError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ForeignMap { arena } => write!(
                f,
                "{arena} arena: checkpoint belongs to another map or to storage a rebuild replaced"
            ),
            Self::BeyondCurrent {
                arena,
                checkpoint_len,
                current_len,
            } => write!(
                f,
                "{arena} arena: checkpoint length {checkpoint_len} exceeds current length {current_len}"
            ),
            Self::DivergedPrefix {
                arena,
                checkpoint_len,
            } => write!(
                f,
                "{arena} arena: prefix of length {checkpoint_len} was discarded and replaced"
            ),
        }
    }
}

impl Error for ChampCheckpointError {}
