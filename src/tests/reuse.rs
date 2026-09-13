//! Reusing a dead block's slot writes through the same displaced-value path
//! as an in-place overwrite: the block's old content is swapped out of the
//! slot during the write that claims it, and dropped only once that write's
//! window closes — normally, once the operation publishes, or, on an
//! internal failure, only when the map itself is later dropped.

use std::hash::{Hash, Hasher};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::ChampMap;
use crate::adhash::route_hash;
use crate::node;
use crate::tests::refusal::{panicked, refused};

#[derive(Clone, Eq, PartialEq)]
struct ForcedKey(u64);

impl Hash for ForcedKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

/// Value whose drops are counted.
struct Spy(Arc<AtomicUsize>);

impl Clone for Spy {
    fn clone(&self) -> Self {
        Self(Arc::clone(&self.0))
    }
}

impl Hash for Spy {
    fn hash<H: Hasher>(&self, _: &mut H) {}
}

impl Drop for Spy {
    fn drop(&mut self) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }
}

/// Two keys sharing the root's top-level fragment, so the second forks the
/// first's inline entry into a child subtree, and a third on a fragment of
/// its own, so it lands back on the root as a brand new inline entry.
fn keys_for_reuse_scenario() -> (ForcedKey, ForcedKey, ForcedKey) {
    let mut same_fragment: Vec<ForcedKey> = Vec::new();
    let mut target_fragment: Option<u32> = None;
    let mut other: Option<ForcedKey> = None;
    for forced in 0_u64..10_000 {
        let key = ForcedKey(forced);
        let fragment = node::fragment(route_hash(&key), 0);
        match target_fragment {
            None => {
                target_fragment = Some(fragment);
                same_fragment.push(key);
            }
            Some(target) if fragment == target && same_fragment.len() < 2 => {
                same_fragment.push(key);
            }
            Some(target) if fragment != target && other.is_none() => {
                other = Some(key);
            }
            _ => {}
        }
        if same_fragment.len() == 2 && other.is_some() {
            break;
        }
    }
    let mut colliding = same_fragment.into_iter();
    let key1 = colliding
        .next()
        .expect("a colliding key exists below forced 10000");
    let key2 = colliding
        .next()
        .expect("a second colliding key exists below forced 10000");
    let key3 = other.expect("a key on a different top fragment exists below forced 10000");
    (key1, key2, key3)
}

/// Builds a map whose root holds one dead, freed one-entry data block:
/// `key1` alone, then `key2` on the same top fragment forks it into a child,
/// leaving the root without inline entries and `key1`'s old one-entry block
/// free. No checkpoint exists anywhere in this map's history, so the block
/// is free the instant it dies rather than merely dead and protected.
fn map_with_a_free_one_entry_block(drops: &Arc<AtomicUsize>) -> ChampMap<ForcedKey, Spy> {
    let (key1, key2, _) = keys_for_reuse_scenario();
    let mut map = ChampMap::new();
    map.insert(key1, Spy(Arc::clone(drops)));
    map.insert(key2, Spy(Arc::clone(drops)));
    assert!(
        map.reusable().entries >= 1,
        "key1's one-entry data block is free once key2 forks it into a child"
    );
    map
}

#[test]
fn a_reused_block_s_old_content_is_dropped_once_the_reusing_write_publishes() {
    let drops = Arc::new(AtomicUsize::new(0));
    let (_, _, key3) = keys_for_reuse_scenario();
    let mut map = map_with_a_free_one_entry_block(&drops);
    let before = map.arena_len();
    assert_eq!(drops.load(Ordering::SeqCst), 0);

    map.insert(key3, Spy(Arc::clone(&drops)));

    assert_eq!(
        map.arena_len().1,
        before.1,
        "the new inline entry reuses the freed block instead of growing the arena"
    );
    assert_eq!(
        drops.load(Ordering::SeqCst),
        1,
        "key1's displaced entry is dropped once the reusing write publishes"
    );
}

#[test]
fn a_reused_block_s_old_content_is_not_dropped_while_its_write_window_is_open() {
    let drops = Arc::new(AtomicUsize::new(0));
    let (_, _, key3) = keys_for_reuse_scenario();
    let mut map = map_with_a_free_one_entry_block(&drops);

    // The reusing write's own commit already swapped key1's entry out of the
    // slot it claims before this counter's event fires, so the failure
    // injected here leaves that displaced value sitting, undropped, in a
    // storage the map now refuses to use.
    map.tracer_mut().update_root = u64::MAX;
    assert!(panicked(|| map.insert(key3, Spy(Arc::clone(&drops)))));
    map.tracer_mut().update_root = 0;

    assert_eq!(
        drops.load(Ordering::SeqCst),
        0,
        "no destructor runs while the write window that displaced the entry is open"
    );
    assert!(
        refused(|| map.len()),
        "an internal failure during publication leaves the map refusing reads"
    );

    // Four values share the counter by now: key1's original entry (the one
    // displaced by this insert), the clone of it folded into the child
    // alongside key2's own entry, and key3's own entry, parked in the slot
    // the displaced original vacated.
    drop(map);
    assert_eq!(
        drops.load(Ordering::SeqCst),
        4,
        "dropping the unusable map runs every destructor it was still holding"
    );
}

/// Asserts `allocated - reusable == live` in every arena of `map`: every
/// slot the live trie no longer reaches is tracked, none is both counted as
/// live and offered back for reuse.
fn assert_strict_identity<K, V>(map: &ChampMap<K, V>) {
    let report = map.memory_report();
    let (nodes, entries, children) = map.arena_len();
    assert_eq!(nodes - report.reusable.nodes, report.live.nodes, "nodes");
    assert_eq!(
        entries - report.reusable.entries,
        report.live.entries,
        "entries"
    );
    assert_eq!(
        children - report.reusable.children,
        report.live.children,
        "children"
    );
}

/// A block that died while a checkpoint held its position is protected: no
/// held checkpoint's saved length reaching that far means it cannot be a
/// live checkpoint's own state, so a rollback to exactly that checkpoint
/// resurrects it — the checkpoint's restored version never held the block
/// dead in the first place.
#[test]
fn rolling_back_to_the_checkpoint_that_protected_a_death_resurrects_it() {
    let mut map: ChampMap<u64, u64> = ChampMap::new();
    map.insert(1, 10);
    let target = map.checkpoint();
    map.insert(1, 20);
    assert!(
        map.reusable().nodes > 0,
        "the overwritten root is dead, protected by the held checkpoint"
    );
    assert_strict_identity(&map);

    map.rollback(target);

    assert_eq!(
        map.reusable(),
        crate::ArenaCounts::default(),
        "the death postdates the checkpoint it restores, so it is live again"
    );
    assert_eq!(map.get(&1), Some(&10));
    assert_strict_identity(&map);
}

/// A block that died before a checkpoint existed is not part of what that
/// checkpoint restores either way: rolling back to it leaves the death
/// exactly as reusable as it already was.
#[test]
fn rolling_back_to_a_checkpoint_taken_after_a_death_leaves_it_reusable() {
    let mut map: ChampMap<u64, u64> = ChampMap::new();
    map.insert(1, 10);
    let outer = map.checkpoint();
    map.insert(1, 20);
    let target = map.checkpoint();
    assert!(
        map.reusable().nodes > 0,
        "the root overwritten between the two checkpoints is dead"
    );
    assert_strict_identity(&map);

    map.rollback(target);

    assert!(
        map.reusable().nodes > 0,
        "the death predates the checkpoint just restored, so it stays reusable"
    );
    assert_eq!(map.get(&1), Some(&20));
    assert_strict_identity(&map);
    drop(outer);
}

/// A block that died free, before any checkpoint existed, is safe to reuse
/// regardless of any checkpoint created afterward — no checkpoint taken
/// after its death ever held it live. When such a reuse is then undone by a
/// rollback to a checkpoint taken before the reuse, the block must return to
/// `reusable`: the checkpoint's own version predates both the reuse and,
/// with it in place, the block's original death would otherwise sit
/// allocated and untracked.
#[test]
fn a_reuse_of_a_pre_checkpoint_free_block_is_undone_by_a_rollback_past_it() {
    let (key1, key2, key3) = keys_for_reuse_scenario();
    let mut map: ChampMap<ForcedKey, u64> = ChampMap::new();
    map.insert(key1.clone(), 1);
    map.insert(key2, 2);
    assert!(
        map.reusable().entries >= 1,
        "key1's one-entry data block is free once key2 forks it into a child"
    );

    let target = map.checkpoint();
    map.insert(key3, 3);
    assert_eq!(
        map.get(&key1),
        Some(&1),
        "key1 is still reachable through the child the fork created"
    );

    map.rollback(target);

    assert!(
        map.reusable().entries >= 1,
        "the block reused after the checkpoint is reusable again once that reuse is undone"
    );
    assert_strict_identity(&map);
}

/// A map and batch shaped so the batch's own plan forks at least one
/// existing one-entry inline block into a subtree, freeing it, and then
/// claims that exact block for one of its own new inline entries before the
/// operation ever commits — a within-plan reuse rather than the free-list
/// path the tests above exercise. No checkpoint exists anywhere in this
/// map's history, so every freed block is reusable the instant it dies.
fn map_and_batch_with_a_within_plan_entry_block_reuse(
    drops: &Arc<AtomicUsize>,
) -> (ChampMap<u64, Spy>, Vec<(u64, Spy)>) {
    let initial = 1000_u64;
    let mut map = ChampMap::new();
    for key in 0..initial {
        map.insert(key, Spy(Arc::clone(drops)));
    }
    let batch: Vec<(u64, Spy)> = (initial..initial + 32)
        .map(|key| (key, Spy(Arc::clone(drops))))
        .collect();
    (map, batch)
}

#[test]
fn a_within_plan_entry_block_reuse_is_dropped_once_the_batch_publishes() {
    let drops = Arc::new(AtomicUsize::new(0));
    let (mut map, batch) = map_and_batch_with_a_within_plan_entry_block_reuse(&drops);

    let before = *map.tracer();
    map.batch_extend(batch);
    let after = *map.tracer();

    assert!(
        after.reuse_plan_entry_block > before.reuse_plan_entry_block,
        "this batch shape must exercise a within-plan entry-block reuse"
    );
    assert!(
        drops.load(Ordering::SeqCst) > 0,
        "the blocks a within-plan reuse displaced are dropped once the batch publishes"
    );
}

/// Unlike a plain `insert`, this batch's own preparation legitimately
/// clones and drops temporary values of its own — building a fresh subtree
/// for a fragment several keys collide on carries the survivor entries
/// through an intermediate representation before they land in their final
/// block — and none of that is governed by the write-window contract, since
/// it all happens before the window opens. Comparing a run stopped right
/// after `commit` (before publication) against an otherwise identical run
/// that completes isolates exactly the values that commit's own writes
/// displaced: those, and only those, must still be waiting, undropped, when
/// the window is still open.
#[test]
fn a_within_plan_entry_block_reuse_is_not_dropped_while_its_write_window_is_open() {
    let total_drops = Arc::new(AtomicUsize::new(0));
    let (mut total_map, total_batch) =
        map_and_batch_with_a_within_plan_entry_block_reuse(&total_drops);
    total_map.batch_extend(total_batch);
    let total = total_drops.load(Ordering::SeqCst);

    let drops = Arc::new(AtomicUsize::new(0));
    let (mut map, batch) = map_and_batch_with_a_within_plan_entry_block_reuse(&drops);
    map.tracer_mut().update_root = u64::MAX;
    assert!(panicked(|| map.batch_extend(batch)));

    assert!(
        map.tracer().reuse_plan_entry_block > 0,
        "this batch shape must exercise a within-plan entry-block reuse"
    );
    let prepared = drops.load(Ordering::SeqCst);
    assert!(
        prepared < total,
        "the values commit's writes displaced must still be undropped: \
         {prepared} of {total} total drops already ran before publication"
    );
    assert_eq!(
        map.displaced_len(),
        total - prepared,
        "every value commit displaced, and none dropped during preparation, \
         waits in the buffer while the window stays open"
    );
    assert!(
        refused(|| map.len()),
        "an internal failure during publication leaves the map refusing reads"
    );
}

/// A checkpoint taken after a reuse, at the same lengths as an older
/// checkpoint later rolled back to, is not pruned by that rollback — a
/// rollback only discards checkpoints whose saved lengths exceed the
/// target's. Rolling further back and forward across the reuse must still
/// restore what each checkpoint actually saw: undoing the reuse on the way
/// to the older checkpoint must not hand the reused slot back for the next
/// allocation to overwrite while the newer, equal-length checkpoint still
/// needs it. This exercises the free-list origin: the slot was free, with no
/// held checkpoint reaching it, at the moment it was first reused.
#[test]
fn a_free_origin_reuse_undone_past_a_surviving_equal_length_checkpoint_keeps_its_content() {
    let mut map: ChampMap<u64, u64> = ChampMap::new();
    map.insert(7, 10);
    map.remove(&7);
    let empty = map.checkpoint();
    map.insert(7, 20);
    let occupied = map.checkpoint();

    map.rollback(empty);
    assert!(
        map.validate_checkpoint(&occupied).is_ok(),
        "an equal-length checkpoint is not pruned by a rollback to an older one"
    );

    map.insert(7, 30);
    map.rollback(occupied);
    assert_eq!(
        map.get(&7),
        Some(&20),
        "the checkpoint taken after the reuse must restore its own content, \
         not a later write into the slot the undone reuse released"
    );
}

/// The same hazard as
/// [`a_free_origin_reuse_undone_past_a_surviving_equal_length_checkpoint_keeps_its_content`],
/// exercising the dead-deque origin instead: the slot was dead, protected by
/// an outer checkpoint, at the moment it was first reused, so undoing that
/// reuse must return it to the dead deque rather than the free list once a
/// surviving, later checkpoint still needs it.
#[test]
fn a_dead_origin_reuse_undone_past_a_surviving_equal_length_checkpoint_keeps_its_content() {
    let mut map: ChampMap<u64, u64> = ChampMap::new();
    map.insert(7, 10);
    let outer = map.checkpoint();
    map.remove(&7);
    let empty = map.checkpoint();
    drop(outer);
    map.insert(7, 20);
    let occupied = map.checkpoint();

    map.rollback(empty);
    assert!(
        map.validate_checkpoint(&occupied).is_ok(),
        "an equal-length checkpoint is not pruned by a rollback to an older one"
    );

    map.insert(7, 30);
    map.rollback(occupied);
    assert_eq!(
        map.get(&7),
        Some(&20),
        "the checkpoint taken after the reuse must restore its own content, \
         not a later write into the slot the undone reuse released"
    );
}

/// However a reuse is undone, the slot it releases must never be double
/// counted: a slot the live trie still references through the checkpoint
/// just restored can never also sit in `reusable`, offered to the next
/// allocation.
#[test]
fn a_repeated_rollback_across_a_reuse_never_counts_a_live_slot_reusable() {
    let mut map: ChampMap<u64, u64> = ChampMap::new();
    map.insert(7, 10);
    map.remove(&7);
    let empty = map.checkpoint();
    map.insert(7, 20);
    let occupied = map.checkpoint();

    map.rollback(empty);
    map.rollback(occupied);
    assert_eq!(map.get(&7), Some(&20));

    let report = map.memory_report();
    assert!(
        report.reusable.nodes + report.live.nodes <= report.allocated.nodes,
        "a live node must not also be counted reusable"
    );
    assert!(
        report.reusable.entries + report.live.entries <= report.allocated.entries,
        "a live entry must not also be counted reusable"
    );
    assert!(
        report.reusable.children + report.live.children <= report.allocated.children,
        "a live child block must not also be counted reusable"
    );
}
