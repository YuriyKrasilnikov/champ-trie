use std::hash::{Hash, Hasher};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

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
