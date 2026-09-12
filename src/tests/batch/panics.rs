//! Panics injected while a batch merge writes: an internal failure inside
//! the write window leaves the map refusing every further operation
//! without running a single user destructor.

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use super::*;
use crate::adhash;
use crate::arena::CommandKind;
use crate::tests::refusal::{assert_every_operation_is_refused, panicked};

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

/// A spy whose atomic is unrelated to any drop count already being tracked,
/// for calls this suite expects never to run to completion.
fn disposable_spy() -> Spy {
    Spy(Arc::new(AtomicUsize::new(0)))
}

#[test]
fn panic_in_commit_entry_write_refuses_the_map_at_the_first_command() {
    let drops = Arc::new(AtomicUsize::new(0));
    let mut map = ChampMap::build_from_iter([
        (1_u64, Spy(Arc::clone(&drops))),
        (2, Spy(Arc::clone(&drops))),
    ]);

    // Overwriting one of two inline keys plans exactly an entry command
    // (the overwrite) followed by a fingerprint patch for this node's own
    // record, unchanged but for its `AdHash`; the entry counter panics on
    // the very first command.
    map.tracer_mut().write_entry = u64::MAX;
    assert!(panicked(
        || map.batch_extend([(1_u64, Spy(Arc::clone(&drops)))])
    ));
    map.tracer_mut().write_entry = 0;

    // An identical, uninjected twin runs the same batch to completion, so
    // its record is the full shape of the plan this batch builds.
    let twin_drops = Arc::new(AtomicUsize::new(0));
    let mut twin = ChampMap::build_from_iter([
        (1_u64, Spy(Arc::clone(&twin_drops))),
        (2, Spy(Arc::clone(&twin_drops))),
    ]);
    twin.batch_extend([(1_u64, Spy(Arc::clone(&twin_drops)))]);
    let full_plan = twin.applied().to_vec();

    assert_eq!(
        map.applied(),
        &full_plan[..1],
        "the panic on the plan's first command left the record at that command"
    );
    assert_eq!(
        drops.load(Ordering::SeqCst),
        0,
        "no user destructor ran while the write window was open"
    );
    assert_every_operation_is_refused(&mut map, &1, &9, disposable_spy, None);
}

#[test]
fn panic_in_commit_node_write_refuses_the_map_at_the_last_command() {
    let drops = Arc::new(AtomicUsize::new(0));
    let mut map = ChampMap::build_from_iter([
        (1_u64, Spy(Arc::clone(&drops))),
        (2, Spy(Arc::clone(&drops))),
    ]);

    // The same two-command plan; the node counter panics on the fingerprint
    // patch, the second and last command, after the entry has already been
    // rewritten in place.
    map.tracer_mut().write_node = u64::MAX;
    assert!(panicked(
        || map.batch_extend([(1_u64, Spy(Arc::clone(&drops)))])
    ));
    map.tracer_mut().write_node = 0;

    // An identical, uninjected twin runs the same batch to completion, so
    // its record is the full shape of the plan this batch builds.
    let twin_drops = Arc::new(AtomicUsize::new(0));
    let mut twin = ChampMap::build_from_iter([
        (1_u64, Spy(Arc::clone(&twin_drops))),
        (2, Spy(Arc::clone(&twin_drops))),
    ]);
    twin.batch_extend([(1_u64, Spy(Arc::clone(&twin_drops)))]);
    let full_plan = twin.applied().to_vec();

    assert_eq!(
        map.applied(),
        &full_plan[..],
        "the panic on the plan's last command still let the whole plan apply"
    );
    assert_eq!(
        drops.load(Ordering::SeqCst),
        0,
        "no user destructor ran while the write window was open"
    );
    assert_every_operation_is_refused(&mut map, &1, &9, disposable_spy, None);
}

#[test]
fn panic_in_commit_node_write_refuses_the_map_at_a_middle_command() {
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
    map.insert(child_c1_extra.clone(), Spy(Arc::clone(&drops)));

    // Overwriting a key inside the first (now unprotected) child plans an
    // entry command and a fingerprint patch for that child's own record,
    // unchanged but for its `AdHash`; adding a key inside the second (still
    // protected) child copies it immediately and plans a child command
    // repointing the root's (now unprotected) child slot, leaving the
    // root's own record changed only in its `AdHash` too. The plan is
    // exactly [entry, fingerprint, fingerprint, child]: the node counter
    // panics on the first of the two fingerprint patches, neither the
    // plan's first command nor its last.
    let child_c2_extra = key_for_root_fragment(f2, 1_000_000..1_100_000);
    map.tracer_mut().write_node = u64::MAX;
    assert!(panicked(|| map.batch_extend([
        (child_c1[0].clone(), Spy(Arc::clone(&drops))),
        (child_c2_extra.clone(), Spy(Arc::clone(&drops))),
    ])));
    map.tracer_mut().write_node = 0;

    // An identical, uninjected twin holds the same checkpoint and runs the
    // same batch to completion, so its record is the full shape of the plan
    // this batch builds.
    let twin_drops = Arc::new(AtomicUsize::new(0));
    let mut twin = ChampMap::build_from_iter([
        (child_c1[0].clone(), Spy(Arc::clone(&twin_drops))),
        (child_c1[1].clone(), Spy(Arc::clone(&twin_drops))),
        (child_c2[0].clone(), Spy(Arc::clone(&twin_drops))),
        (child_c2[1].clone(), Spy(Arc::clone(&twin_drops))),
    ]);
    let _twin_checkpoint = twin.checkpoint();
    twin.insert(child_c1_extra, Spy(Arc::clone(&twin_drops)));
    twin.batch_extend([
        (child_c1[0].clone(), Spy(Arc::clone(&twin_drops))),
        (child_c2_extra, Spy(Arc::clone(&twin_drops))),
    ]);
    let full_plan = twin.applied().to_vec();

    assert_eq!(
        map.applied(),
        &full_plan[..2],
        "the panic on the first fingerprint patch left the record at that command"
    );
    assert!(
        full_plan.len() > 2,
        "the injected command is neither the plan's first nor its last"
    );
    assert_eq!(
        drops.load(Ordering::SeqCst),
        0,
        "no user destructor ran while the write window was open"
    );
    let fresh = key_for_root_fragment(f2, 1_100_000..1_200_000);
    assert_every_operation_is_refused(&mut map, &child_c1[0], &fresh, disposable_spy, Some(held));
}

#[test]
fn applied_commands_are_cleared_between_write_windows() {
    let mut map = ChampMap::build_from_iter([(1_u64, 10_u32), (2, 20)]);

    // An uninjected in-place overwrite runs its window to completion and
    // leaves the record of that window's commands behind.
    map.batch_extend([(1_u64, 11_u32)]);
    assert_eq!(
        map.applied(),
        &[CommandKind::Entry, CommandKind::Fingerprint][..],
        "the first window's commands are recorded"
    );

    // An identical, uninjected twin runs the second overwrite to completion,
    // so its record is the full shape of the plan that overwrite builds.
    let mut twin = ChampMap::build_from_iter([(1_u64, 10_u32), (2, 20)]);
    twin.batch_extend([(1_u64, 11_u32)]);
    twin.batch_extend([(2_u64, 21_u32)]);
    let full_plan = twin.applied().to_vec();

    // A second window opens for another overwrite; injecting a panic on its
    // entry write shows the record was cleared rather than extended with
    // the first window's commands.
    map.tracer_mut().write_entry = u64::MAX;
    assert!(panicked(|| map.batch_extend([(2_u64, 21_u32)])));
    map.tracer_mut().write_entry = 0;

    assert_eq!(
        map.applied(),
        &full_plan[..1],
        "the record holds only the current window's commands"
    );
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
    assert!(panicked(|| map.batch_extend(overwrite)));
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

/// Value whose drop panics on the call numbered `drop_panic_at` (shared,
/// counting every instance) and whose clone panics while `clone_panics` is
/// armed.
struct PreparationBomb {
    drops: Arc<AtomicUsize>,
    drop_panic_at: Arc<AtomicUsize>,
    clone_panics: Arc<AtomicBool>,
}

impl Clone for PreparationBomb {
    fn clone(&self) -> Self {
        assert!(
            !self.clone_panics.load(Ordering::SeqCst),
            "injected preparation clone panic"
        );
        Self {
            drops: Arc::clone(&self.drops),
            drop_panic_at: Arc::clone(&self.drop_panic_at),
            clone_panics: Arc::clone(&self.clone_panics),
        }
    }
}

impl std::hash::Hash for PreparationBomb {
    fn hash<H: std::hash::Hasher>(&self, _: &mut H) {}
}

impl Drop for PreparationBomb {
    fn drop(&mut self) {
        let call = self.drops.fetch_add(1, Ordering::SeqCst) + 1;
        assert_ne!(
            call,
            self.drop_panic_at.load(Ordering::SeqCst),
            "injected displaced-entry drop panic"
        );
    }
}

#[test]
fn a_preparation_panic_leaves_an_interrupted_cleanup_untouched() {
    let (key_a, key_b) = find_same_prefix_pair();
    let key_c = key_with_other_root_fragment(&key_a);

    // `drops` counts only the values ever stored at `key_a` and `key_c`, so
    // the buffer this test interrupts is the only thing it tracks; a value
    // freshly built for the failing `insert` below, never handed to the
    // arena, is expected to drop normally when that call unwinds and is
    // tracked separately so it cannot be mistaken for the buffer surviving.
    let drops = Arc::new(AtomicUsize::new(0));
    let drop_panic_at = Arc::new(AtomicUsize::new(usize::MAX));
    let clone_panics = Arc::new(AtomicBool::new(false));
    let value = || PreparationBomb {
        drops: Arc::clone(&drops),
        drop_panic_at: Arc::clone(&drop_panic_at),
        clone_panics: Arc::clone(&clone_panics),
    };
    let fresh_drops = Arc::new(AtomicUsize::new(0));
    let fresh_value = || PreparationBomb {
        drops: Arc::clone(&fresh_drops),
        drop_panic_at: Arc::new(AtomicUsize::new(usize::MAX)),
        clone_panics: Arc::new(AtomicBool::new(false)),
    };

    let mut map = ChampMap::build_from_iter([(key_a.clone(), value()), (key_c.clone(), value())]);

    // Overwriting both keys in one batch displaces both old values; the
    // first one popped from the buffer panics, leaving the second stuck —
    // the interrupted cleanup this test's later panic must leave untouched.
    drop_panic_at.store(1, Ordering::SeqCst);
    assert!(panicked(|| map.batch_extend([
        (key_a.clone(), value()),
        (key_c.clone(), value())
    ])));
    drop_panic_at.store(usize::MAX, Ordering::SeqCst);
    assert_eq!(
        map.displaced_len(),
        1,
        "the second displaced value stays buffered"
    );
    let stuck_drops = drops.load(Ordering::SeqCst);

    // Inserting a key sharing key_a's root fragment but not its full hash
    // splits key_a's inline entry into a subtree, cloning key_a's current
    // value before any write — well before the buffer above is touched.
    clone_panics.store(true, Ordering::SeqCst);
    assert!(panicked(|| map.insert(key_b.clone(), fresh_value())));
    clone_panics.store(false, Ordering::SeqCst);

    assert_eq!(
        drops.load(Ordering::SeqCst),
        stuck_drops,
        "no destructor ran on the interrupted cleanup's own values while \
         the failed preparation unwound"
    );
    assert_eq!(
        fresh_drops.load(Ordering::SeqCst),
        1,
        "the value never handed to the arena drops normally on unwind"
    );
    assert_eq!(
        map.displaced_len(),
        1,
        "the interrupted cleanup's buffer is untouched by the failed preparation"
    );

    // A following successful operation drains the leftover buffer before
    // dropping what it displaces itself.
    map.insert(key_b, fresh_value());
    assert!(
        drops.load(Ordering::SeqCst) > stuck_drops,
        "the successful insert continued the interrupted cleanup"
    );
    assert_eq!(map.displaced_len(), 0);
}
