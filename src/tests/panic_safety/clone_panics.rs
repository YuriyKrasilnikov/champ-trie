use std::hash::{Hash, Hasher};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use crate::adhash;
use crate::{ChampMap, ChampMapSync};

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
pub(super) struct ForcedKey {
    pub(super) id: u64,
    pub(super) forced: u64,
}

impl ForcedKey {
    pub(super) const fn new(id: u64, forced: u64) -> Self {
        Self { id, forced }
    }
}

impl Hash for ForcedKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.forced.hash(state);
    }
}

/// A user `Clone` panicking while `alloc_entries`/`alloc_children` collect a
/// fresh block's values must leave every arena exactly as it was: the
/// adapter's own collection scratch sits beside the arenas, never inside
/// them, and [`rollback_allocations_on_unwind`] discards it along with the
/// rest of the interrupted plan.
mod alloc_scratch_clone_panic {
    use std::panic::{AssertUnwindSafe, catch_unwind};

    use crate::arena::ChampArena;
    use crate::node::Entry;
    use crate::store::{ChampStore, rollback_allocations_on_unwind};

    fn entry(id: u64) -> Entry<u64, u64> {
        Entry {
            route_hash: id,
            key: id,
            value: id,
            contribution: id,
        }
    }

    /// Stands in for a user `Clone` invoked while a fresh block's values are
    /// read off the caller's iterator: panics on the `panic_at`-th item
    /// instead of producing it.
    struct PanicOnNth {
        next: u64,
        panic_at: u64,
    }

    impl Iterator for PanicOnNth {
        type Item = Entry<u64, u64>;

        fn next(&mut self) -> Option<Self::Item> {
            assert!(self.next != self.panic_at, "injected clone panic");
            let item = entry(self.next);
            self.next += 1;
            Some(item)
        }
    }

    #[test]
    fn alloc_entries_clone_panic_leaves_every_arena_unchanged() {
        let mut store: ChampArena<u64, u64> = ChampArena::new();
        store.alloc_entries([entry(100)]);
        let before = store.arena_len();

        let iter = PanicOnNth {
            next: 0,
            panic_at: 3,
        };
        let result = catch_unwind(AssertUnwindSafe(|| {
            rollback_allocations_on_unwind(&mut store, |store| store.alloc_entries(iter))
        }));

        assert!(result.is_err(), "the injected panic must propagate");
        assert_eq!(
            store.arena_len(),
            before,
            "a clone panic mid-block must leave every arena unchanged"
        );

        let block = store.alloc_entries([entry(200)]);
        assert_eq!(
            block.len(),
            1,
            "the collection scratch must not corrupt a later call"
        );
        assert_eq!(store.arena_len().1, before.1 + 1);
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
