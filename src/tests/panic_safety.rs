use std::hash::{Hash, Hasher};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use crate::adhash;
use crate::{ChampMap, ChampMapSync};

#[derive(Debug)]
struct DropBomb {
    id: u64,
    panic_on_drop: bool,
    armed: Arc<AtomicBool>,
}

impl DropBomb {
    fn inert(id: u64, armed: &Arc<AtomicBool>) -> Self {
        Self {
            id,
            panic_on_drop: false,
            armed: Arc::clone(armed),
        }
    }

    fn live(id: u64, armed: &Arc<AtomicBool>) -> Self {
        Self {
            id,
            panic_on_drop: true,
            armed: Arc::clone(armed),
        }
    }
}

impl Clone for DropBomb {
    fn clone(&self) -> Self {
        // Rebuild copies must be harmless so the injected panic comes from
        // retiring the old store, not from a temporary preparation clone.
        Self::inert(self.id, &self.armed)
    }
}

impl PartialEq for DropBomb {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}

impl Eq for DropBomb {}

impl Hash for DropBomb {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.id.hash(state);
    }
}

impl Drop for DropBomb {
    fn drop(&mut self) {
        assert!(
            !(self.panic_on_drop && self.armed.swap(false, Ordering::SeqCst)),
            "injected Drop panic for {}",
            self.id,
        );
    }
}

macro_rules! rollback_key_drop_case {
    ($new_map:expr) => {{
        let armed = Arc::new(AtomicBool::new(false));
        let mut map = $new_map;
        map.insert(DropBomb::inert(1, &armed), 10_u64);
        let checkpoint = map.checkpoint();
        let expected_len = map.len();
        let expected_adhash = map.adhash();
        let expected_shape = map.structural_bytes();
        map.insert(DropBomb::live(2, &armed), 20);

        armed.store(true, Ordering::SeqCst);
        let result = catch_unwind(AssertUnwindSafe(|| map.rollback(checkpoint)));
        armed.store(false, Ordering::SeqCst);
        assert!(result.is_err(), "rollback must expose the injected panic");

        assert_eq!(map.len(), expected_len);
        assert_eq!(map.adhash(), expected_adhash);
        assert_eq!(map.structural_bytes(), expected_shape);
        assert_eq!(map.get(&DropBomb::inert(1, &armed)), Some(&10));
        assert_eq!(map.get(&DropBomb::inert(2, &armed)), None);

        map.insert(DropBomb::inert(3, &armed), 30);
        assert_eq!(map.remove(&DropBomb::inert(3, &armed)), Some(30));
        let fresh = map.checkpoint();
        map.insert(DropBomb::inert(4, &armed), 40);
        map.rollback(fresh);
        assert_eq!(map.get(&DropBomb::inert(4, &armed)), None);
    }};
}

macro_rules! rollback_value_drop_case {
    ($new_map:expr) => {{
        let armed = Arc::new(AtomicBool::new(false));
        let mut map = $new_map;
        map.insert(1_u64, DropBomb::inert(10, &armed));
        let checkpoint = map.checkpoint();
        let expected_len = map.len();
        let expected_adhash = map.adhash();
        let expected_shape = map.structural_bytes();
        map.insert(2, DropBomb::live(20, &armed));

        armed.store(true, Ordering::SeqCst);
        let result = catch_unwind(AssertUnwindSafe(|| map.rollback(checkpoint)));
        armed.store(false, Ordering::SeqCst);
        assert!(result.is_err(), "rollback must expose the injected panic");

        assert_eq!(map.len(), expected_len);
        assert_eq!(map.adhash(), expected_adhash);
        assert_eq!(map.structural_bytes(), expected_shape);
        assert_eq!(map.get(&1).map(|value| value.id), Some(10));
        assert!(map.get(&2).is_none());

        map.insert(3, DropBomb::inert(30, &armed));
        assert_eq!(map.remove(&3).map(|value| value.id), Some(30));
        let fresh = map.checkpoint();
        map.insert(4, DropBomb::inert(40, &armed));
        map.rollback(fresh);
        assert!(map.get(&4).is_none());
    }};
}

macro_rules! rebuild_key_drop_case {
    ($new_map:expr) => {{
        let armed = Arc::new(AtomicBool::new(false));
        let mut map = $new_map;
        map.insert(DropBomb::live(1, &armed), 10_u64);
        map.insert(DropBomb::inert(2, &armed), 20);
        let expected_len = map.len();
        let expected_adhash = map.adhash();
        let expected_shape = map.structural_bytes();

        armed.store(true, Ordering::SeqCst);
        let result = catch_unwind(AssertUnwindSafe(|| {
            map.extend_rebuild_whole_map([]);
        }));
        armed.store(false, Ordering::SeqCst);
        assert!(result.is_err(), "rebuild must expose the injected panic");

        assert_eq!(map.len(), expected_len);
        assert_eq!(map.adhash(), expected_adhash);
        assert_eq!(map.structural_bytes(), expected_shape);
        assert_eq!(map.get(&DropBomb::inert(1, &armed)), Some(&10));
        assert_eq!(map.get(&DropBomb::inert(2, &armed)), Some(&20));

        map.insert(DropBomb::inert(3, &armed), 30);
        assert_eq!(map.remove(&DropBomb::inert(3, &armed)), Some(30));
        let fresh = map.checkpoint();
        map.insert(DropBomb::inert(4, &armed), 40);
        map.rollback(fresh);
        assert_eq!(map.get(&DropBomb::inert(4, &armed)), None);
    }};
}

macro_rules! rebuild_value_drop_case {
    ($new_map:expr) => {{
        let armed = Arc::new(AtomicBool::new(false));
        let mut map = $new_map;
        map.insert(1_u64, DropBomb::live(10, &armed));
        map.insert(2, DropBomb::inert(20, &armed));
        let expected_len = map.len();
        let expected_adhash = map.adhash();
        let expected_shape = map.structural_bytes();

        armed.store(true, Ordering::SeqCst);
        let result = catch_unwind(AssertUnwindSafe(|| {
            map.extend_rebuild_whole_map([]);
        }));
        armed.store(false, Ordering::SeqCst);
        assert!(result.is_err(), "rebuild must expose the injected panic");

        assert_eq!(map.len(), expected_len);
        assert_eq!(map.adhash(), expected_adhash);
        assert_eq!(map.structural_bytes(), expected_shape);
        assert_eq!(map.get(&1).map(|value| value.id), Some(10));
        assert_eq!(map.get(&2).map(|value| value.id), Some(20));

        map.insert(3, DropBomb::inert(30, &armed));
        assert_eq!(map.remove(&3).map(|value| value.id), Some(30));
        let fresh = map.checkpoint();
        map.insert(4, DropBomb::inert(40, &armed));
        map.rollback(fresh);
        assert!(map.get(&4).is_none());
    }};
}

#[test]
fn rollback_key_drop_panic_is_transactional() {
    rollback_key_drop_case!(ChampMap::new());
}

#[test]
fn rollback_value_drop_panic_is_transactional() {
    rollback_value_drop_case!(ChampMap::new());
}

#[test]
fn rollback_key_drop_panic_is_transactional_sync() {
    rollback_key_drop_case!(ChampMapSync::new());
}

#[test]
fn rollback_value_drop_panic_is_transactional_sync() {
    rollback_value_drop_case!(ChampMapSync::new());
}

#[test]
fn rebuild_key_drop_panic_is_transactional() {
    rebuild_key_drop_case!(ChampMap::new());
}

#[test]
fn rebuild_value_drop_panic_is_transactional() {
    rebuild_value_drop_case!(ChampMap::new());
}

#[test]
fn rebuild_key_drop_panic_is_transactional_sync() {
    rebuild_key_drop_case!(ChampMapSync::new());
}

#[test]
fn rebuild_value_drop_panic_is_transactional_sync() {
    rebuild_value_drop_case!(ChampMapSync::new());
}

#[derive(Debug)]
struct ArmedClone {
    id: u64,
    panic_on_clone: Arc<AtomicBool>,
}

impl ArmedClone {
    fn new(id: u64, panic_on_clone: &Arc<AtomicBool>) -> Self {
        Self {
            id,
            panic_on_clone: Arc::clone(panic_on_clone),
        }
    }
}

impl Clone for ArmedClone {
    fn clone(&self) -> Self {
        assert!(
            !self.panic_on_clone.load(Ordering::SeqCst),
            "injected rebuild Clone panic"
        );
        Self::new(self.id, &self.panic_on_clone)
    }
}

impl PartialEq for ArmedClone {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}

impl Eq for ArmedClone {}

impl Hash for ArmedClone {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.id.hash(state);
    }
}

macro_rules! rebuild_key_clone_panic_case {
    ($new_map:expr) => {{
        let armed = Arc::new(AtomicBool::new(false));
        let mut map = $new_map;
        map.insert(ArmedClone::new(1, &armed), 10_u64);
        let expected_shape = map.structural_bytes();
        let expected_adhash = map.adhash();

        armed.store(true, Ordering::SeqCst);
        let result = catch_unwind(AssertUnwindSafe(|| map.extend_rebuild_whole_map([])));
        armed.store(false, Ordering::SeqCst);

        assert!(result.is_err());
        assert_eq!(map.len(), 1);
        assert_eq!(map.adhash(), expected_adhash);
        assert_eq!(map.structural_bytes(), expected_shape);
        assert_eq!(map.get(&ArmedClone::new(1, &armed)), Some(&10));
    }};
}

macro_rules! rebuild_value_clone_panic_case {
    ($new_map:expr) => {{
        let armed = Arc::new(AtomicBool::new(false));
        let mut map = $new_map;
        map.insert(1_u64, ArmedClone::new(10, &armed));
        let expected_shape = map.structural_bytes();
        let expected_adhash = map.adhash();

        armed.store(true, Ordering::SeqCst);
        let result = catch_unwind(AssertUnwindSafe(|| map.extend_rebuild_whole_map([])));
        armed.store(false, Ordering::SeqCst);

        assert!(result.is_err());
        assert_eq!(map.len(), 1);
        assert_eq!(map.adhash(), expected_adhash);
        assert_eq!(map.structural_bytes(), expected_shape);
        assert_eq!(map.get(&1).map(|value| value.id), Some(10));
    }};
}

#[test]
fn rebuild_key_clone_panic_is_transactional() {
    rebuild_key_clone_panic_case!(ChampMap::new());
}

#[test]
fn rebuild_key_clone_panic_is_transactional_sync() {
    rebuild_key_clone_panic_case!(ChampMapSync::new());
}

#[test]
fn rebuild_value_clone_panic_is_transactional() {
    rebuild_value_clone_panic_case!(ChampMap::new());
}

#[test]
fn rebuild_value_clone_panic_is_transactional_sync() {
    rebuild_value_clone_panic_case!(ChampMapSync::new());
}

macro_rules! batch_value_clone_panic_case {
    ($new_map:expr) => {{
        let armed = Arc::new(AtomicBool::new(false));
        let incoming_armed = Arc::new(AtomicBool::new(false));
        let (old_key, child_a, child_b, single) = late_batch_clone_panic_keys();
        let mut map = $new_map;
        map.insert(old_key.clone(), ArmedClone::new(10, &armed));
        let before = (
            map.len(),
            map.adhash(),
            map.arena_len(),
            map.structural_bytes(),
        );

        armed.store(true, Ordering::SeqCst);
        let result = catch_unwind(AssertUnwindSafe(|| {
            map.batch_extend([
                (child_a, ArmedClone::new(20, &incoming_armed)),
                (child_b, ArmedClone::new(21, &incoming_armed)),
                (single.clone(), ArmedClone::new(22, &incoming_armed)),
            ]);
        }));
        armed.store(false, Ordering::SeqCst);

        assert!(
            result.is_err(),
            "batch merge must expose the injected panic"
        );
        assert_eq!(
            (
                map.len(),
                map.adhash(),
                map.arena_len(),
                map.structural_bytes()
            ),
            before,
            "a clone panic before publication must preserve the complete map state"
        );
        assert_eq!(map.get(&old_key).map(|value| value.id), Some(10));
        assert!(map.get(&single).is_none());
    }};
}

#[test]
fn batch_value_clone_panic_is_transactional() {
    batch_value_clone_panic_case!(ChampMap::new());
}

#[test]
fn batch_value_clone_panic_is_transactional_sync() {
    batch_value_clone_panic_case!(ChampMapSync::new());
}

macro_rules! promoted_survivor_clone_panic_case {
    ($new_map:expr) => {{
        let removed_armed = Arc::new(AtomicBool::new(false));
        let survivor_armed = Arc::new(AtomicBool::new(false));
        let forced = 0xc011_1510;
        let removed_key = ForcedKey::new(1, forced);
        let survivor_key = ForcedKey::new(2, forced);
        let mut map = $new_map;
        map.insert(removed_key.clone(), ArmedClone::new(10, &removed_armed));
        map.insert(survivor_key.clone(), ArmedClone::new(20, &survivor_armed));
        let before = (
            map.len(),
            map.adhash(),
            map.arena_len(),
            map.structural_bytes(),
        );

        survivor_armed.store(true, Ordering::SeqCst);
        let result = catch_unwind(AssertUnwindSafe(|| map.remove(&removed_key)));
        survivor_armed.store(false, Ordering::SeqCst);

        assert!(
            result.is_err(),
            "root promotion must expose the injected survivor-clone panic"
        );
        assert_eq!(
            (
                map.len(),
                map.adhash(),
                map.arena_len(),
                map.structural_bytes()
            ),
            before,
            "a promotion panic before publication must preserve the complete map state"
        );
        assert_eq!(map.get(&removed_key).map(|value| value.id), Some(10));
        assert_eq!(map.get(&survivor_key).map(|value| value.id), Some(20));
    }};
}

#[test]
fn promoted_survivor_clone_panic_is_transactional() {
    promoted_survivor_clone_panic_case!(ChampMap::new());
}

#[test]
fn promoted_survivor_clone_panic_is_transactional_sync() {
    promoted_survivor_clone_panic_case!(ChampMapSync::new());
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct ForcedKey {
    id: u64,
    forced: u64,
}

impl ForcedKey {
    const fn new(id: u64, forced: u64) -> Self {
        Self { id, forced }
    }
}

impl Hash for ForcedKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.forced.hash(state);
    }
}

fn late_batch_clone_panic_keys() -> (ForcedKey, ForcedKey, ForcedKey, ForcedKey) {
    let mut first: [Option<ForcedKey>; 32] = std::array::from_fn(|_| None);
    let mut second: [Option<ForcedKey>; 32] = std::array::from_fn(|_| None);
    for forced in 0_u64..100_000 {
        let key = ForcedKey::new(forced, forced);
        let hash = adhash::route_hash(&key);
        let fragment = usize::try_from(hash & 0x1f).expect("five bits fit usize");
        match &first[fragment] {
            None => first[fragment] = Some(key),
            Some(existing)
                if adhash::route_hash(existing) != hash && second[fragment].is_none() =>
            {
                second[fragment] = Some(key);
            }
            Some(_) => {}
        }

        for pair_fragment in 0..30 {
            let (Some(child_a), Some(child_b)) = (&first[pair_fragment], &second[pair_fragment])
            else {
                continue;
            };
            for single_fragment in pair_fragment + 1..31 {
                let Some(single) = &first[single_fragment] else {
                    continue;
                };
                if let Some(protected) = first
                    .iter()
                    .skip(single_fragment + 1)
                    .find_map(Option::as_ref)
                {
                    return (
                        protected.clone(),
                        child_a.clone(),
                        child_b.clone(),
                        single.clone(),
                    );
                }
            }
        }
    }
    panic!("failed to construct allocation-before-clone root-fragment order");
}

#[derive(Debug)]
struct CloneProbe {
    id: u64,
    clones: Arc<AtomicUsize>,
    max_clones: usize,
}

impl CloneProbe {
    fn new(id: u64, max_clones: usize) -> Self {
        Self {
            id,
            clones: Arc::new(AtomicUsize::new(0)),
            max_clones,
        }
    }
}

impl Clone for CloneProbe {
    fn clone(&self) -> Self {
        let count = self.clones.fetch_add(1, Ordering::SeqCst) + 1;
        assert!(
            count <= self.max_clones,
            "Clone called {count} times; limit is {}",
            self.max_clones,
        );
        Self {
            id: self.id,
            clones: Arc::clone(&self.clones),
            max_clones: self.max_clones,
        }
    }
}

impl Hash for CloneProbe {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.id.hash(state);
    }
}

fn same_root_fragment_pair() -> (ForcedKey, ForcedKey) {
    let mut seen: [Option<(u64, u64)>; 32] = [None; 32];
    for forced in 0_u64..10_000 {
        let key = ForcedKey::new(forced, forced);
        let hash = adhash::route_hash(&key);
        let fragment = usize::try_from(hash & 0x1f).expect("five bits fit usize");
        if let Some((old_id, old_forced)) = seen[fragment] {
            let old = ForcedKey::new(old_id, old_forced);
            if adhash::route_hash(&old) != hash {
                return (old, key);
            }
        } else {
            seen[fragment] = Some((key.id, key.forced));
        }
    }
    panic!("failed to find two keys sharing only the root fragment");
}

#[test]
fn inline_insert_clones_existing_value_once_not_twice() {
    let (first, second) = same_root_fragment_pair();
    let probe = CloneProbe::new(10, 1);
    let counter = Arc::clone(&probe.clones);
    let mut map = ChampMap::new();
    map.insert(first, probe);
    counter.store(0, Ordering::SeqCst);

    map.insert(second, CloneProbe::new(20, usize::MAX));
    assert_eq!(counter.load(Ordering::SeqCst), 1);
}

#[test]
fn inline_remove_miss_does_not_clone_value() {
    let (stored, missing) = same_root_fragment_pair();
    let probe = CloneProbe::new(10, 0);
    let counter = Arc::clone(&probe.clones);
    let mut map = ChampMap::new();
    map.insert(stored, probe);

    assert!(map.remove(&missing).is_none());
    assert_eq!(counter.load(Ordering::SeqCst), 0);
}

#[test]
fn collision_insert_clones_each_survivor_once() {
    let forced = 0xc011_1510;
    let first = CloneProbe::new(10, 1);
    let second = CloneProbe::new(20, 1);
    let first_count = Arc::clone(&first.clones);
    let second_count = Arc::clone(&second.clones);
    let mut map = ChampMap::new();
    map.insert(ForcedKey::new(1, forced), first);
    map.insert(ForcedKey::new(2, forced), second);
    first_count.store(0, Ordering::SeqCst);
    second_count.store(0, Ordering::SeqCst);

    map.insert(ForcedKey::new(3, forced), CloneProbe::new(30, usize::MAX));
    assert_eq!(first_count.load(Ordering::SeqCst), 1);
    assert_eq!(second_count.load(Ordering::SeqCst), 1);
}

#[test]
fn collision_remove_miss_does_not_clone_values() {
    let forced = 0xc011_1510;
    let first = CloneProbe::new(10, 1);
    let second = CloneProbe::new(20, 1);
    let first_count = Arc::clone(&first.clones);
    let second_count = Arc::clone(&second.clones);
    let mut map = ChampMapSync::new();
    map.insert(ForcedKey::new(1, forced), first);
    map.insert(ForcedKey::new(2, forced), second);
    first_count.store(0, Ordering::SeqCst);
    second_count.store(0, Ordering::SeqCst);

    assert!(map.remove(&ForcedKey::new(3, forced)).is_none());
    assert_eq!(first_count.load(Ordering::SeqCst), 0);
    assert_eq!(second_count.load(Ordering::SeqCst), 0);
}
