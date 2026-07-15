use std::hash::{Hash, Hasher};
use std::panic::{AssertUnwindSafe, catch_unwind};

use champ_trie_current::{ChampMap as CurrentMap, ChampMapSync as CurrentSync};
use champ_trie_v2::ChampMap as PreviousMap;

#[derive(Clone, Debug, Eq, PartialEq)]
struct CollidingKey(u64);

impl Hash for CollidingKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        0_u64.hash(state);
    }
}

fn collision_entries(len: u64) -> impl Iterator<Item = (CollidingKey, u64)> {
    (0..len).map(|value| (CollidingKey(value), value))
}

#[test]
fn v03_expands_full_collision_bucket_beyond_v02_u8_limit() {
    let previous = catch_unwind(AssertUnwindSafe(|| {
        let mut map = PreviousMap::new();
        map.extend(collision_entries(256));
        map
    }));
    assert!(previous.is_err(), "v0.2 must witness its 255-entry limit");

    let current = CurrentMap::build_from_iter(collision_entries(256));
    assert_eq!(current.len(), 256);
    for value in 0..256 {
        assert_eq!(current.get(&CollidingKey(value)), Some(&value));
    }
}

#[test]
fn v03_sync_facade_is_storage_transparent() {
    fn assert_send_sync<T: Send + Sync>() {}

    assert_send_sync::<CurrentMap<u64, u64>>();
    assert_send_sync::<CurrentSync<u64, u64>>();
    assert_eq!(
        std::mem::size_of::<CurrentMap<u64, u64>>(),
        std::mem::size_of::<CurrentSync<u64, u64>>()
    );
    assert_eq!(
        std::mem::align_of::<CurrentMap<u64, u64>>(),
        std::mem::align_of::<CurrentSync<u64, u64>>()
    );

    let mut primary = CurrentMap::new();
    let mut facade = CurrentSync::new();
    for (key, value) in [(3_u64, 30_u64), (1, 10), (2, 20), (1, 11)] {
        assert_eq!(primary.insert(key, value), facade.insert(key, value));
    }
    let primary_checkpoint = primary.checkpoint();
    let facade_checkpoint = facade.checkpoint();
    assert_eq!(primary.remove(&2), facade.remove(&2));
    primary.rollback(primary_checkpoint);
    facade.rollback(facade_checkpoint);

    assert_eq!(primary.len(), facade.len());
    assert_eq!(primary.adhash(), facade.adhash());
    for key in [0_u64, 1, 2, 3, 4] {
        assert_eq!(primary.get(&key), facade.get(&key));
    }
}

#[test]
fn v03_rejects_a_checkpoint_from_a_discarded_branch_transactionally() {
    let mut map = CurrentMap::new();
    map.insert(1_u64, 10_u64);
    let retained = map.checkpoint();
    map.insert(2, 20);
    let discarded = map.checkpoint();
    map.rollback(retained);

    let before = (map.len(), map.adhash(), map.get(&1).copied());
    let result = catch_unwind(AssertUnwindSafe(|| map.rollback(discarded)));
    assert!(result.is_err());
    assert_eq!((map.len(), map.adhash(), map.get(&1).copied()), before);
    assert_eq!(map.get(&2), None);
}
