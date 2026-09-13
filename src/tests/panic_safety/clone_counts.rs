use std::hash::{Hash, Hasher};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::adhash;
use crate::{ChampMap, ChampMapSync};

use super::clone_panics::ForcedKey;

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
