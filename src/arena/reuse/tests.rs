use std::mem::size_of;

use safe_bump::{Arena, Block, Idx};

use super::journal::ReuseRecord;
use super::{DeadBlock, ReuseState};

/// `DeadBlock` holds a protection window of three `Seq`, `ReuseRecord` one
/// `Seq` plus an `Option` of the same three-`Seq` window: at `Seq`'s `u64`
/// width, neither leaves padding beyond the handle's own 8-byte alignment.
#[test]
fn dead_block_and_reuse_record_carry_the_u64_seq_width() {
    assert_eq!(size_of::<DeadBlock<Idx<()>>>(), 40);
    assert_eq!(size_of::<DeadBlock<Block<()>>>(), 48);
    assert_eq!(size_of::<ReuseRecord<Idx<()>>>(), 56);
    assert_eq!(size_of::<ReuseRecord<Block<()>>>(), 64);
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
