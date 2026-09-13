use std::mem::size_of;

use safe_bump::{Arena, Block, Idx};

use crate::arena::EMPTY_BUCKET_RETENTION;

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
/// node back down would, one claim per width — leaves the bucket count no
/// higher than the retention bound above the number of widths still live:
/// each claim can leave its now-empty bucket behind, warm for a later block
/// of the same width, but never more than `EMPTY_BUCKET_RETENTION` of them
/// at once.
#[test]
fn reclaiming_every_live_width_stays_within_the_retention_bound() {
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

    assert!(
        state.free_width_bucket_count() <= EMPTY_BUCKET_RETENTION,
        "no widths are live, so the bucket count {} must not exceed the \
         retention bound {EMPTY_BUCKET_RETENTION}",
        state.free_width_bucket_count()
    );
}

/// A collision entries block growing one key at a time from width 2 to 300 —
/// well past `EMPTY_BUCKET_RETENTION` — then shrinking back down to width 2
/// one key at a time: at every step of the shrink, reclaiming a width can
/// leave its bucket behind empty, but the total bucket count never exceeds
/// the retention bound above however many widths are still live, even as
/// reclaiming crosses that bound several times over.
#[test]
fn a_growing_then_shrinking_bucket_stays_within_the_retention_bound() {
    const MAX_WIDTH: usize = 300;

    let mut arena: Arena<u64> = Arena::new();
    let mut state: ReuseState<Block<u64>> = ReuseState::new();

    for width in 2..=MAX_WIDTH {
        let block = arena.alloc_block(std::iter::repeat_n(0_u64, width));
        state.die(block, None, usize::MAX);
    }

    let mut live_widths = MAX_WIDTH - 1;
    for width in (2..=MAX_WIDTH).rev() {
        let claim = state
            .try_reuse(width, &arena, None, usize::MAX)
            .unwrap_or_else(|| panic!("width {width} must still be free"));
        state.settle_claim(claim, None, usize::MAX);
        live_widths -= 1;

        let bucket_count = state.free_width_bucket_count();
        assert!(
            bucket_count <= live_widths + EMPTY_BUCKET_RETENTION,
            "after reclaiming width {width}, {live_widths} widths remain live \
             but the bucket count is {bucket_count}, more than \
             {live_widths} + {EMPTY_BUCKET_RETENTION}"
        );
    }
}
