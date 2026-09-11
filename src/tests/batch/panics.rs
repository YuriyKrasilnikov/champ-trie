//! Panics injected before and during a batch merge: preparation failures
//! leave the map exactly as it was, and an internal failure inside the
//! write window leaves the map refusing every further operation without
//! running a single user destructor.

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use super::*;
use crate::ArenaCounts;
use crate::adhash;

fn refused<T>(operation: impl FnOnce() -> T) -> bool {
    catch_unwind(AssertUnwindSafe(operation)).is_err()
}

/// Everything that must stay exactly as it was after a preparation failure.
type Snapshot = (
    usize,
    u64,
    Vec<u8>,
    (usize, usize, usize),
    ArenaCounts,
    usize,
);

fn snapshot<K: std::hash::Hash, V: std::hash::Hash>(map: &ChampMap<K, V>) -> Snapshot {
    (
        map.len(),
        map.adhash(),
        map.structural_bytes(),
        map.arena_len(),
        map.checkpoint_front(),
        map.displaced_len(),
    )
}

/// An iterator that panics on its `n`-th call to `next`, having already
/// yielded the items before it.
struct PanicsOnNth<I> {
    inner: I,
    remaining: usize,
}

impl<I: Iterator> Iterator for PanicsOnNth<I> {
    type Item = I::Item;

    fn next(&mut self) -> Option<Self::Item> {
        assert_ne!(self.remaining, 0, "injected iterator panic");
        self.remaining -= 1;
        self.inner.next()
    }
}

#[test]
fn panic_in_batch_iterator_leaves_the_map_untouched() {
    let mut map = ChampMap::build_from_iter([(1_u64, 10_u32), (2, 20)]);
    let before = snapshot(&map);

    let iter = PanicsOnNth {
        inner: vec![(3_u64, 30_u32), (4, 40)].into_iter(),
        remaining: 1,
    };
    assert!(refused(|| map.batch_extend(iter)));

    assert_eq!(snapshot(&map), before);
    assert_eq!(map.get(&1), Some(&10));
    map.insert(5, 50);
    assert_eq!(map.len(), 3);
}

/// Value whose drop panics while armed; a clone is always born disarmed.
struct DropBomb {
    id: u32,
    panic_on_drop: bool,
}

impl Clone for DropBomb {
    fn clone(&self) -> Self {
        Self {
            id: self.id,
            panic_on_drop: false,
        }
    }
}

impl std::hash::Hash for DropBomb {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.id.hash(state);
    }
}

impl Drop for DropBomb {
    fn drop(&mut self) {
        assert!(!self.panic_on_drop, "injected duplicate-drop panic");
    }
}

#[test]
fn panic_in_batch_duplicate_drop_leaves_the_map_untouched() {
    let mut map = ChampMap::build_from_iter([(
        1_u64,
        DropBomb {
            id: 1,
            panic_on_drop: false,
        },
    )]);
    let before = snapshot(&map);

    let armed = DropBomb {
        id: 10,
        panic_on_drop: true,
    };
    let replacement = DropBomb {
        id: 11,
        panic_on_drop: false,
    };
    assert!(refused(
        || map.batch_extend([(2_u64, armed), (2, replacement)])
    ));

    assert_eq!(snapshot(&map), before);
    assert_eq!(map.get(&1).map(|v| v.id), Some(1));
    map.insert(
        3,
        DropBomb {
            id: 3,
            panic_on_drop: false,
        },
    );
    assert_eq!(map.len(), 2);
}

/// A key whose root fragment differs from `reference`'s.
fn key_with_fresh_root_fragment(reference: &ControlledHashKey) -> ControlledHashKey {
    let reference_fragment = adhash::route_hash(reference) & 0x1F;
    for forced in 300_000_u64..400_000 {
        let key = ControlledHashKey::new(u32::try_from(forced).expect("fits u32"), forced);
        if adhash::route_hash(&key) & 0x1F != reference_fragment {
            return key;
        }
    }
    panic!("failed to find a key with a fresh root fragment");
}

#[test]
fn panic_in_clone_during_batch_merge_rolls_back_the_map() {
    let (child_a, child_b) = find_same_prefix_pair();
    let parent_inline = key_with_other_root_fragment(&child_a);
    let fresh = key_with_fresh_root_fragment(&parent_inline);
    let bomb = CloneProbeValue::disarmed(10);
    let mut map = ChampMap::build_from_iter([
        (parent_inline.clone(), bomb),
        (child_a, CloneProbeValue::disarmed(20)),
        (child_b, CloneProbeValue::disarmed(30)),
    ]);
    let before = snapshot(&map);

    map.get(&parent_inline)
        .expect("protected entry exists")
        .arm();
    assert!(refused(
        || map.batch_extend([(fresh, CloneProbeValue::disarmed(40))])
    ));

    assert_eq!(snapshot(&map), before);
    assert!(!map.has_live_checkpoints());
    assert_eq!(map.get(&parent_inline).map(|v| v.id), Some(10));
}

/// `count` keys sharing one root fragment different from `avoid`.
fn keys_for_another_root_fragment(count: usize, avoid: u64) -> Vec<ControlledHashKey> {
    let mut target = None;
    let mut out = Vec::new();
    for forced in 500_000_u64..700_000 {
        let key = ControlledHashKey::new(u32::try_from(forced).expect("fits u32"), forced);
        let frag = adhash::route_hash(&key) & 0x1F;
        match target {
            None if frag != avoid => {
                target = Some(frag);
                out.push(key);
            }
            Some(t) if frag == t => out.push(key),
            _ => {}
        }
        if out.len() == count {
            return out;
        }
    }
    panic!("failed to find keys for another root fragment");
}

/// A key that recurses into the root's child at fragment `target`.
fn key_for_root_fragment(target: u64, range: std::ops::Range<u64>) -> ControlledHashKey {
    for forced in range {
        let key = ControlledHashKey::new(u32::try_from(forced).expect("fits u32"), forced);
        if adhash::route_hash(&key) & 0x1F == target {
            return key;
        }
    }
    panic!("failed to find a key for the requested root fragment");
}

/// Value whose drops are counted; never panics itself.
struct Spy(Arc<AtomicUsize>);

impl Clone for Spy {
    fn clone(&self) -> Self {
        Self(Arc::clone(&self.0))
    }
}

impl std::hash::Hash for Spy {
    fn hash<H: std::hash::Hasher>(&self, _: &mut H) {}
}

impl Drop for Spy {
    fn drop(&mut self) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }
}

/// Every read and write the map exposes must refuse once a write window was
/// left open by an internal failure. `probe` and `fresh` are two keys never
/// used for anything but naming an argument to a refused call.
fn assert_batch_every_operation_is_refused<K>(map: &mut ChampMap<K, Spy>, probe: &K, fresh: &K)
where
    K: std::hash::Hash + Eq + Clone,
{
    assert!(refused(|| map.len()), "len must be refused");
    assert!(refused(|| map.is_empty()), "is_empty must be refused");
    assert!(refused(|| map.adhash()), "adhash must be refused");
    assert!(refused(|| format!("{map:?}")), "Debug must be refused");
    assert!(refused(|| map.get(probe)), "get must be refused");
    assert!(refused(|| map.iter().count()), "iter must be refused");
    assert!(refused(|| map.checkpoint()), "checkpoint must be refused");
    assert!(
        refused(|| map.insert(fresh.clone(), Spy(Arc::new(AtomicUsize::new(0))))),
        "insert must be refused"
    );
    assert!(refused(|| map.remove(probe)), "remove must be refused");
    assert!(
        refused(|| map.batch_extend([(fresh.clone(), Spy(Arc::new(AtomicUsize::new(0))))])),
        "batch_extend must be refused"
    );
}

#[test]
fn panic_in_commit_entry_write_refuses_the_map_at_the_first_command() {
    let drops = Arc::new(AtomicUsize::new(0));
    let mut map = ChampMap::build_from_iter([
        (1_u64, Spy(Arc::clone(&drops))),
        (2, Spy(Arc::clone(&drops))),
    ]);

    // Overwriting one of two inline keys plans exactly an entry command
    // (the overwrite) followed by a node command (this node's own record);
    // the entry counter panics on the very first command.
    map.tracer_mut().write_entry = u64::MAX;
    assert!(refused(
        || map.batch_extend([(1_u64, Spy(Arc::clone(&drops)))])
    ));
    map.tracer_mut().write_entry = 0;

    assert_eq!(
        drops.load(Ordering::SeqCst),
        0,
        "no user destructor ran while the write window was open"
    );
    assert_batch_every_operation_is_refused(&mut map, &1, &9);
}

#[test]
fn panic_in_commit_node_write_refuses_the_map_at_the_last_command() {
    let drops = Arc::new(AtomicUsize::new(0));
    let mut map = ChampMap::build_from_iter([
        (1_u64, Spy(Arc::clone(&drops))),
        (2, Spy(Arc::clone(&drops))),
    ]);

    // The same two-command plan; the node counter panics on the second and
    // last command, after the entry has already been rewritten in place.
    map.tracer_mut().write_node = u64::MAX;
    assert!(refused(
        || map.batch_extend([(1_u64, Spy(Arc::clone(&drops)))])
    ));
    map.tracer_mut().write_node = 0;

    assert_eq!(
        drops.load(Ordering::SeqCst),
        0,
        "no user destructor ran while the write window was open"
    );
    assert_batch_every_operation_is_refused(&mut map, &1, &9);
}

#[test]
fn panic_in_commit_child_write_refuses_the_map_at_a_middle_command() {
    let child_c1 = keys_for_root_fragment(2);
    let f1 = adhash::route_hash(&child_c1[0]) & 0x1F;
    let child_c2 = keys_for_another_root_fragment(2, f1);
    let f2 = adhash::route_hash(&child_c2[0]) & 0x1F;

    let drops = Arc::new(AtomicUsize::new(0));
    let mut map = ChampMap::build_from_iter([
        (child_c1[0].clone(), Spy(Arc::clone(&drops))),
        (child_c1[1].clone(), Spy(Arc::clone(&drops))),
        (child_c2[0].clone(), Spy(Arc::clone(&drops))),
        (child_c2[1].clone(), Spy(Arc::clone(&drops))),
    ]);
    let held = map.checkpoint();

    // Touching a key inside the first child relocates it, the root and the
    // root's child block above the checkpoint's front; the second child is
    // left exactly where it was.
    let child_c1_extra = key_for_root_fragment(f1, 900_000..1_000_000);
    map.insert(child_c1_extra, Spy(Arc::clone(&drops)));

    // Overwriting a key inside the first (now unprotected) child plans an
    // entry command and that child's own node command; adding a key inside
    // the second (still protected) child copies it immediately and plans a
    // child command repointing the root at its new slot, followed by the
    // root's own node command. The plan is exactly
    // [entry, node, child, node]: the child counter panics on the third,
    // middle command.
    let child_c2_extra = key_for_root_fragment(f2, 1_000_000..1_100_000);
    map.tracer_mut().write_child = u64::MAX;
    assert!(refused(|| map.batch_extend([
        (child_c1[0].clone(), Spy(Arc::clone(&drops))),
        (child_c2_extra, Spy(Arc::clone(&drops))),
    ])));
    map.tracer_mut().write_child = 0;

    assert_eq!(
        drops.load(Ordering::SeqCst),
        0,
        "no user destructor ran while the write window was open"
    );
    let fresh = key_for_root_fragment(f2, 1_100_000..1_200_000);
    assert_batch_every_operation_is_refused(&mut map, &child_c1[0], &fresh);
    drop(held);
}

/// Value whose drop counts itself and panics on the call numbered
/// `panic_at`, shared across every instance of one scenario.
struct CountedDrop {
    drops: Arc<AtomicUsize>,
    panic_at: Arc<AtomicUsize>,
}

impl Clone for CountedDrop {
    fn clone(&self) -> Self {
        Self {
            drops: Arc::clone(&self.drops),
            panic_at: Arc::clone(&self.panic_at),
        }
    }
}

impl std::hash::Hash for CountedDrop {
    fn hash<H: std::hash::Hasher>(&self, _: &mut H) {}
}

impl Drop for CountedDrop {
    fn drop(&mut self) {
        let call = self.drops.fetch_add(1, Ordering::SeqCst) + 1;
        assert_ne!(
            call,
            self.panic_at.load(Ordering::SeqCst),
            "injected displaced-entry drop panic"
        );
    }
}

/// Overwrites four keys in one batch, displacing their four old values; the
/// second value dropped from the buffer panics.
fn displace_four_and_panic_on_the_second_drop() -> (ChampMap<u32, CountedDrop>, Arc<AtomicUsize>) {
    let drops = Arc::new(AtomicUsize::new(0));
    let panic_at = Arc::new(AtomicUsize::new(usize::MAX));
    // Built directly rather than through sequential inserts, so the map
    // starts with exactly four live values and no COW copies left behind by
    // growing blocks — every later drop is accounted for.
    let mut map = ChampMap::build_from_iter((0_u32..4).map(|id| {
        (
            id,
            CountedDrop {
                drops: Arc::clone(&drops),
                panic_at: Arc::clone(&panic_at),
            },
        )
    }));

    panic_at.store(2, Ordering::SeqCst);
    let overwrite = (0_u32..4).map(|id| {
        (
            id,
            CountedDrop {
                drops: Arc::clone(&drops),
                panic_at: Arc::clone(&panic_at),
            },
        )
    });
    assert!(refused(|| map.batch_extend(overwrite)));
    (map, drops)
}

#[test]
fn a_panic_among_n_displaced_entries_leaves_the_rest_buffered() {
    let (mut map, drops) = displace_four_and_panic_on_the_second_drop();

    assert_eq!(
        drops.load(Ordering::SeqCst),
        2,
        "the first two displaced values were dropped before the panic"
    );
    assert_eq!(
        map.displaced_len(),
        2,
        "the two not yet reached stay in the buffer"
    );
    assert_eq!(map.len(), 4, "the map already shows its new state");
    for id in 0_u32..4 {
        assert!(map.get(&id).is_some(), "every overwritten key is present");
    }

    // The next operation's cleanup pops the rest of the old buffer before
    // dropping what it displaces itself.
    map.insert(
        4,
        CountedDrop {
            drops: Arc::clone(&drops),
            panic_at: Arc::new(AtomicUsize::new(usize::MAX)),
        },
    );
    assert_eq!(
        drops.load(Ordering::SeqCst),
        4,
        "the next publication continued the interrupted cleanup"
    );
    assert_eq!(map.displaced_len(), 0);
}

#[test]
fn dropping_the_map_drops_the_rest_of_an_interrupted_cleanup() {
    let (map, drops) = displace_four_and_panic_on_the_second_drop();
    assert_eq!(map.displaced_len(), 2);

    drop(map);
    assert_eq!(
        drops.load(Ordering::SeqCst),
        8,
        "dropping the map drops what an interrupted cleanup left behind, \
         plus the four values it published"
    );
}
