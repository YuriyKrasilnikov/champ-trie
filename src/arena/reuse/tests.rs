use std::mem::size_of;

use safe_bump::{Arena, Block, Idx};

use super::journal::ReuseRecord;
use super::{DeadBlock, ReuseState};

/// Narrowing the protection window and the reuse sequence to `u32` shrinks
/// each `u64` field to `u32`, without adding padding beyond the handle's own
/// 8-byte alignment: `DeadBlock<Idx<_>>` is 40 bytes with `u64` fields and 32
/// with `u32`; `DeadBlock<Block<_>>` is 48 and 40.
#[test]
fn narrowing_to_u32_compacts_dead_block_and_reuse_record() {
    assert_eq!(size_of::<DeadBlock<Idx<()>>>(), 32);
    assert_eq!(size_of::<DeadBlock<Block<()>>>(), 40);
    assert_eq!(size_of::<ReuseRecord<Idx<()>>>(), 40);
    assert_eq!(size_of::<ReuseRecord<Block<()>>>(), 48);
}

/// A collision entries block growing one key at a time from width 2 to 64
/// dies, and is freed, at every one of those widths in turn — the same shape
/// as a full-hash collision bucket that never shrinks back: one handle per
/// width, none of them ever reused.
#[test]
fn a_block_freed_once_per_width_leaves_one_bucket_per_live_width() {
    let mut arena: Arena<u64> = Arena::new();
    let mut state: ReuseState<Block<u64>> = ReuseState::new();

    for width in 2..=64_usize {
        let block = arena.alloc_block(std::iter::repeat_n(0_u64, width));
        state.die(block, None, usize::MAX);
    }

    assert_eq!(
        state.free_width_bucket_count(),
        63,
        "one bucket per distinct width freed, none reused yet"
    );
}

/// Reclaiming every one of those widths — as shrinking the same collision
/// node back down would, one claim per width — must remove each bucket the
/// moment its one handle is claimed, not just pop the handle and leave an
/// empty key behind.
#[test]
fn reclaiming_every_live_width_leaves_no_bucket_behind() {
    let mut arena: Arena<u64> = Arena::new();
    let mut state: ReuseState<Block<u64>> = ReuseState::new();

    for width in 2..=64_usize {
        let block = arena.alloc_block(std::iter::repeat_n(0_u64, width));
        state.die(block, None, usize::MAX);
    }

    for width in (2..=64_usize).rev() {
        let claim = state
            .try_reuse(width, &arena, None, usize::MAX)
            .unwrap_or_else(|| panic!("width {width} must still be free"));
        state.settle_claim(claim, None, usize::MAX);
    }

    assert_eq!(
        state.free_width_bucket_count(),
        0,
        "every claimed width must remove its now-empty bucket"
    );
}
