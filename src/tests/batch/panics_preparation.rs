//! Panics injected before a batch merge takes effect: preparation failures
//! leave the map exactly as it was.

use super::*;
use crate::ArenaCounts;
use crate::ChampCheckpoint;
use crate::adhash;
use crate::tests::refusal::panicked;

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

/// Whether a preparation-phase panic test also holds a checkpoint across
/// the panic that follows, so the front it pins is exercised too.
#[derive(Clone, Copy)]
enum PreparationMode {
    NoCheckpoint,
    WithCheckpoint,
}

impl PreparationMode {
    const ALL: [Self; 2] = [Self::NoCheckpoint, Self::WithCheckpoint];
}

/// In [`PreparationMode::WithCheckpoint`], holds a checkpoint and then
/// inserts `extra` while it stays live, so the front it pins is not the
/// default one and sits strictly below the arena tip — the shape a
/// preparation failure must leave untouched.
fn checkpoint_for_mode<K, V>(
    map: &mut ChampMap<K, V>,
    mode: PreparationMode,
    extra: [(K, V); 2],
) -> Option<ChampCheckpoint<K, V>>
where
    K: std::hash::Hash + Eq + Clone,
    V: std::hash::Hash + Clone,
{
    match mode {
        PreparationMode::NoCheckpoint => None,
        PreparationMode::WithCheckpoint => {
            let held = map.checkpoint();
            for (key, value) in extra {
                map.insert(key, value);
            }
            assert_ne!(
                map.checkpoint_front(),
                ArenaCounts::default(),
                "a checkpoint held over two inserts names a non-default front"
            );
            let front = map.checkpoint_front();
            let (nodes, entries, children) = map.arena_len();
            assert!(
                front.nodes < nodes || front.entries < entries || front.children < children,
                "the held checkpoint's front ({front:?}) must sit strictly below \
                 the arena tip ({nodes}, {entries}, {children}) in at least one arena"
            );
            Some(held)
        }
    }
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
    for mode in PreparationMode::ALL {
        let mut map = ChampMap::build_from_iter([(1_u64, 10_u32), (2, 20)]);
        let _held = checkpoint_for_mode(&mut map, mode, [(90_u64, 900_u32), (91, 910)]);
        let before = snapshot(&map);

        let iter = PanicsOnNth {
            inner: vec![(3_u64, 30_u32), (4, 40)].into_iter(),
            remaining: 1,
        };
        assert!(panicked(|| map.batch_extend(iter)));

        assert_eq!(snapshot(&map), before);
        assert_eq!(
            map.has_live_checkpoints(),
            matches!(mode, PreparationMode::WithCheckpoint)
        );
        assert_eq!(map.get(&1), Some(&10));
        map.insert(5, 50);
        assert_eq!(map.len(), before.0 + 1);
    }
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
    for mode in PreparationMode::ALL {
        let mut map = ChampMap::build_from_iter([(
            1_u64,
            DropBomb {
                id: 1,
                panic_on_drop: false,
            },
        )]);
        let _held = checkpoint_for_mode(
            &mut map,
            mode,
            [
                (
                    90_u64,
                    DropBomb {
                        id: 90,
                        panic_on_drop: false,
                    },
                ),
                (
                    91_u64,
                    DropBomb {
                        id: 91,
                        panic_on_drop: false,
                    },
                ),
            ],
        );
        let before = snapshot(&map);

        let armed = DropBomb {
            id: 10,
            panic_on_drop: true,
        };
        let replacement = DropBomb {
            id: 11,
            panic_on_drop: false,
        };
        assert!(panicked(
            || map.batch_extend([(2_u64, armed), (2, replacement)])
        ));

        assert_eq!(snapshot(&map), before);
        assert_eq!(
            map.has_live_checkpoints(),
            matches!(mode, PreparationMode::WithCheckpoint)
        );
        assert_eq!(map.get(&1).map(|v| v.id), Some(1));
        map.insert(
            3,
            DropBomb {
                id: 3,
                panic_on_drop: false,
            },
        );
        assert_eq!(map.len(), before.0 + 1);
    }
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

/// Two keys whose root fragments are absent from `avoid` and distinct from
/// each other, for the checkpoint held across a preparation-phase panic.
fn two_keys_avoiding_root_fragments(avoid: [u64; 3]) -> [ControlledHashKey; 2] {
    let mut used = avoid.to_vec();
    let mut out = Vec::new();
    for forced in 250_000_u64..300_000 {
        let key = ControlledHashKey::new(u32::try_from(forced).expect("fits u32"), forced);
        let frag = adhash::route_hash(&key) & 0x1F;
        if !used.contains(&frag) {
            used.push(frag);
            out.push(key);
            if out.len() == 2 {
                return [out.remove(0), out.remove(0)];
            }
        }
    }
    panic!("failed to find two keys with fresh root fragments");
}

#[test]
fn panic_in_clone_during_batch_merge_rolls_back_the_map() {
    for mode in PreparationMode::ALL {
        let (child_a, child_b) = find_same_prefix_pair();
        let parent_inline = key_with_other_root_fragment(&child_a);
        let fresh = key_with_fresh_root_fragment(&parent_inline);
        let avoid = [
            adhash::route_hash(&parent_inline) & 0x1F,
            adhash::route_hash(&child_a) & 0x1F,
            adhash::route_hash(&fresh) & 0x1F,
        ];
        let [extra_a, extra_b] = two_keys_avoiding_root_fragments(avoid);
        let bomb = CloneProbeValue::disarmed(10);
        let mut map = ChampMap::build_from_iter([
            (parent_inline.clone(), bomb),
            (child_a, CloneProbeValue::disarmed(20)),
            (child_b, CloneProbeValue::disarmed(30)),
        ]);
        let _held = checkpoint_for_mode(
            &mut map,
            mode,
            [
                (extra_a, CloneProbeValue::disarmed(101)),
                (extra_b, CloneProbeValue::disarmed(102)),
            ],
        );
        let before = snapshot(&map);

        map.get(&parent_inline)
            .expect("protected entry exists")
            .arm();
        assert!(panicked(
            || map.batch_extend([(fresh, CloneProbeValue::disarmed(40))])
        ));

        assert_eq!(snapshot(&map), before);
        assert_eq!(
            map.has_live_checkpoints(),
            matches!(mode, PreparationMode::WithCheckpoint)
        );
        assert_eq!(map.get(&parent_inline).map(|v| v.id), Some(10));
    }
}
