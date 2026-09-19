use std::mem::size_of;

use safe_bump::{Arena, Block, Idx};

use crate::arena::EMPTY_BUCKET_RETENTION;
use crate::registry::{Protection, Registry, Seq};
use crate::{ArenaCounts, CheckpointArena};

use super::{Claim, DeadBlock, DeadGaps, DeathWindow, ReuseState};

/// What a death carries when no checkpoint reaches its position.
const fn unprotected() -> Protection {
    Protection {
        window: None,
        epoch: 0,
    }
}

/// What a death carries when `window` still reaches it.
const fn protected(window: DeathWindow) -> Protection {
    Protection {
        window: Some(window),
        epoch: 0,
    }
}

/// `DeadBlock` holds a protection window of three `Seq` plus its own
/// `live_from`, four `Seq` total: at `Seq`'s `u64` width, neither the
/// `Idx`- nor the `Block`-handled version leaves padding beyond the
/// handle's own 8-byte alignment. A `DeadBlock` carries no stretch table of
/// its own — that lives out of line, in `ReuseState::dead_gaps`, only for
/// the rare entry that needs one.
#[test]
fn dead_block_carries_the_u64_seq_width_with_no_inline_gaps() {
    assert_eq!(size_of::<DeadBlock<Idx<()>>>(), 48);
    assert_eq!(size_of::<DeadBlock<Block<()>>>(), 56);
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
        state.die(
            block,
            unprotected(),
            CheckpointArena::Nodes,
            None,
            usize::MAX,
        );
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
        state.die(
            block,
            unprotected(),
            CheckpointArena::Nodes,
            None,
            usize::MAX,
        );
    }

    for width in (2..=64_usize).rev() {
        let claim = state
            .try_reuse(width, &arena, None, usize::MAX)
            .unwrap_or_else(|| panic!("width {width} must still be free"));
        state.settle_claim(&claim, CheckpointArena::Nodes, None, usize::MAX);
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
        state.die(
            block,
            unprotected(),
            CheckpointArena::Nodes,
            None,
            usize::MAX,
        );
    }

    let mut live_widths = MAX_WIDTH - 1;
    for width in (2..=MAX_WIDTH).rev() {
        let claim = state
            .try_reuse(width, &arena, None, usize::MAX)
            .unwrap_or_else(|| panic!("width {width} must still be free"));
        state.settle_claim(&claim, CheckpointArena::Nodes, None, usize::MAX);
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

/// Deterministic xorshift64*: fast and seedable, without pulling in an
/// external crate for a bounded amount of pseudo-randomness.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    fn below_u64(&mut self, bound: u64) -> u64 {
        self.next() % bound
    }

    fn below(&mut self, bound: usize) -> usize {
        let bound = u64::try_from(bound).expect("bound fits u64");
        usize::try_from(self.below_u64(bound)).expect("a value below a usize bound fits usize")
    }
}

/// Two of `ReuseState`'s running counters must stay exact after every
/// mutation: `empty_free_buckets` equal to the number of `free` keys mapped
/// to an empty `Vec`, and `tracking_bytes` equal to a full recount of the
/// dead deque, the free lists, the stretch tables and `live_history`. A
/// randomized schedule of deaths, claims, restores, settlements, discards
/// and budget-driven trims checks both after each of 40 000 steps, at five
/// budgets (including one that forces `trim_to_budget` on almost every
/// step) and widths 1..=48.
#[test]
fn reuse_state_counters_match_a_recount_after_every_step() {
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    let mut arena: Arena<u64> = Arena::new();
    let mut state: ReuseState<Block<u64>> = ReuseState::new();
    let budgets = [0_usize, 48, 240, 2400, usize::MAX];
    let mut pending: Vec<Claim<Block<u64>>> = Vec::new();
    let mut next_seq = 1_u64;

    for step in 0..40_000_u32 {
        let budget = budgets[rng.below(budgets.len())];
        match rng.below(7) {
            0 => {
                let width = 1 + rng.below(48);
                let block = arena.alloc_block(std::iter::repeat_n(0_u64, width));
                state.die(block, unprotected(), CheckpointArena::Nodes, None, budget);
            }
            1 => {
                let width = 1 + rng.below(48);
                let block = arena.alloc_block(std::iter::repeat_n(0_u64, width));
                let seq = Seq(next_seq);
                next_seq += 1;
                state.die(
                    block,
                    protected((seq, seq, seq)),
                    CheckpointArena::Nodes,
                    None,
                    budget,
                );
            }
            2 => {
                let width = 1 + rng.below(48);
                if let Some(claim) = state.try_reuse(width, &arena, None, budget) {
                    pending.push(claim);
                }
            }
            3 if !pending.is_empty() => {
                let claim = pending.remove(rng.below(pending.len()));
                state.restore_claim(claim, budget);
            }
            4 if !pending.is_empty() => {
                let claim = pending.remove(rng.below(pending.len()));
                state.settle_claim(&claim, CheckpointArena::Nodes, None, budget);
            }
            5 => {
                state.discard_deaths_after(
                    Seq(rng.below_u64(next_seq)),
                    arena.len(),
                    CheckpointArena::Nodes,
                    None,
                    budget,
                );
            }
            _ => {
                state.trim_to_budget(budget);
            }
        }

        let truth = state
            .free
            .values()
            .filter(|bucket| bucket.is_empty())
            .count();
        assert_eq!(
            state.empty_free_buckets,
            truth,
            "step {step}: counter {} but {truth} buckets are empty (free has {} keys)",
            state.empty_free_buckets,
            state.free.len()
        );
        assert_eq!(
            state.tracking_bytes(),
            state.recomputed_tracking_bytes(),
            "step {step}: running total {} but recount is {}",
            state.tracking_bytes(),
            state.recomputed_tracking_bytes()
        );
    }
}

/// A candidate `try_reuse` hands out from the dead deque always comes from
/// the head: `DEAD_INSPECTION_BUDGET` only ever inspects candidates there,
/// so a plan that claims one and then discards must return it to the head
/// again for it to stay reachable. This exercises `restore_claim` directly
/// against the exact handle and window `try_reuse` would have popped,
/// against a deque of 33 protected dead blocks — large enough that a claim
/// returned to the wrong end is not simply the only entry there.
#[test]
fn a_restored_dead_claim_returns_to_the_head_of_the_queue() {
    let mut arena: Arena<u64> = Arena::new();
    let mut state: ReuseState<Idx<u64>> = ReuseState::new();
    let window = (Seq(0), Seq(0), Seq(1));

    for _ in 0..33 {
        let handle = arena.alloc(0);
        state.die(
            handle,
            protected(window),
            CheckpointArena::Nodes,
            None,
            usize::MAX,
        );
    }

    let before = state.dead_order();

    let head = state.dead.pop_front().expect("33 entries were just pushed");
    let claim = Claim {
        handle: head.handle,
        window: Some((
            (head.first, head.last, head.death_seq),
            head.live_from,
            DeadGaps::none(),
        )),
    };
    state.restore_claim(claim, usize::MAX);

    assert_eq!(
        state.dead_order(),
        before,
        "restoring a claim taken from the head must return it there"
    );
}

/// Mirrors `DEAD_INSPECTION_BUDGET`.
const INSPECTION_BUDGET: usize = 8;

/// A dead deque of 32 unprotected entries — one of width 1, chronologically
/// first, then 31 of width 2 — repeatedly asked for width 1: the match sits
/// at the front every time, so restoring it after each simulated failure
/// puts it back exactly where the next call's budget reaches first, leaving
/// only `INSPECTION_BUDGET - 1` fresh width-2 candidates examined (and
/// moved to the free list) per repetition. The deque falls 32, 25, 18, 11,
/// 4, then holds at 1 from the sixth repetition on, not the fourth a naive
/// `⌈32 / INSPECTION_BUDGET⌉` bound would predict.
#[test]
fn a_repeatedly_restored_matching_claim_settles_by_the_documented_bound() {
    let mut arena: Arena<u64> = Arena::new();
    let mut state: ReuseState<Block<u64>> = ReuseState::new();
    let window = (Seq(0), Seq(0), Seq(1));

    let one = arena.alloc_block(std::iter::repeat_n(0_u64, 1));
    state.die(
        one,
        protected(window),
        CheckpointArena::Nodes,
        None,
        usize::MAX,
    );
    for _ in 0..31 {
        let two = arena.alloc_block(std::iter::repeat_n(0_u64, 2));
        state.die(
            two,
            protected(window),
            CheckpointArena::Nodes,
            None,
            usize::MAX,
        );
    }
    assert_eq!(state.dead_order().len(), 32);

    let mut sequence = Vec::new();
    for _ in 0..6 {
        let claim = state
            .try_reuse(1, &arena, None, usize::MAX)
            .expect("the width-1 entry must still be found at the front");
        // The operation that claimed it fails before committing.
        state.restore_claim(claim, usize::MAX);
        sequence.push(state.dead_order().len());
    }

    assert_eq!(
        sequence,
        vec![25, 18, 11, 4, 1, 1],
        "each repetition must lose {} fresh width-2 candidates to the \
         free list, one fewer than the {INSPECTION_BUDGET}-wide budget \
         itself, since the restored width-1 claim reoccupies one \
         inspection slot every time",
        INSPECTION_BUDGET - 1
    );
}

/// A rollback demoting many live records at once files every one of them
/// with the same `death_seq` — the rollback's own moment, at or past every
/// death the deque already holds — so each belongs behind everything
/// already there. Searching for that place instead of appending shifts the
/// demotions already filed, once per demotion, behind however many older
/// deaths sit in front of them.
#[test]
fn a_mass_demotion_appends_every_record_without_shifting() {
    const OLDER: usize = 512;
    const DEMOTED: usize = 512;

    let registry = Registry::new();
    let lens = ArenaCounts {
        nodes: OLDER + DEMOTED,
        entries: 0,
        children: 0,
    };
    let target = registry.register(lens);
    let _middle = registry.register(lens);
    let newest = registry.register(lens);

    let mut arena: Arena<u64> = Arena::new();
    let mut state: ReuseState<Idx<u64>> = ReuseState::new();

    let mut older = Vec::with_capacity(OLDER);
    for _ in 0..OLDER {
        let handle = arena.alloc(0);
        older.push(handle.slot());
        state.push_dead(
            handle,
            (target.seq(), target.seq(), target.seq()),
            Seq(0),
            DeadGaps::none(),
            usize::MAX,
        );
    }
    let mut demoted = Vec::with_capacity(DEMOTED);
    for _ in 0..DEMOTED {
        let handle = arena.alloc(0);
        demoted.push(handle.slot());
        state.live_history_insert(handle, newest.seq(), DeadGaps::none(), usize::MAX);
    }

    state.discard_deaths_after(
        target.seq(),
        arena.len(),
        CheckpointArena::Nodes,
        Some(&registry),
        usize::MAX,
    );

    assert_eq!(
        state.ordered_insert_moves, 0,
        "every demotion belongs at the back, where nothing has to move"
    );
    let expected: Vec<usize> = older.into_iter().chain(demoted).collect();
    assert_eq!(
        state.dead_order(),
        expected,
        "the demotions must follow the older deaths, in slot order"
    );
}

/// Two dead entries, older one protected: `try_reuse` defers the
/// protected one and matches the newer, unprotected one, emptying the
/// dead deque and swapping the deferred one back in — the same swap
/// [`a_repeatedly_restored_matching_claim_settles_by_the_documented_bound`]
/// exercises at a larger scale. Restoring the claim, as an operation that
/// fails before committing would, must not put its newer `death_seq`
/// ahead of the deferred entry's older one: `discard_deaths_after` trusts
/// nondecreasing order to stop at the first entry it must keep, and a
/// newer entry left ahead of an older one it should have discarded would
/// never be visited at all.
#[test]
fn a_restored_claim_keeps_the_dead_deque_in_death_seq_order() {
    let mut arena: Arena<u64> = Arena::new();
    let mut state: ReuseState<Idx<u64>> = ReuseState::new();
    let registry = Registry::new();
    let ticket = registry.register(ArenaCounts {
        nodes: 1,
        entries: 0,
        children: 0,
    });

    let older = arena.alloc(0);
    state.die(
        older,
        protected((ticket.seq(), ticket.seq(), Seq(1))),
        CheckpointArena::Nodes,
        Some(&registry),
        usize::MAX,
    );
    let newer = arena.alloc(0);
    state.die(
        newer,
        protected((Seq(5), Seq(5), Seq(2))),
        CheckpointArena::Nodes,
        Some(&registry),
        usize::MAX,
    );
    assert_eq!(
        state.dead_order(),
        vec![older.slot(), newer.slot()],
        "the two deaths start in the order they happened"
    );

    let claim = state
        .try_reuse(1, &arena, Some(&registry), usize::MAX)
        .expect("the newer, unprotected death matches width 1");
    assert_eq!(
        claim.handle().slot(),
        newer.slot(),
        "the older death is still protected and must not be the match"
    );
    assert_eq!(
        state.dead_order(),
        vec![older.slot()],
        "the protected death survives, swapped back in from deferred"
    );

    state.restore_claim(claim, usize::MAX);
    assert_eq!(
        state.dead_order(),
        vec![older.slot(), newer.slot()],
        "restoring must reinsert by death_seq, not always at the front"
    );

    state.discard_deaths_after(
        Seq(1),
        arena.len(),
        CheckpointArena::Nodes,
        None,
        usize::MAX,
    );
    assert_eq!(
        state.dead_order(),
        vec![older.slot()],
        "a target between the two death_seq values must discard the newer \
         one even though it was restored after the older one already sat \
         at the front"
    );
}
