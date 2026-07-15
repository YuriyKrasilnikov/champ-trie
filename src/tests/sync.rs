use crate::{ChampMap, ChampMapSync};

#[test]
fn sync_facade_has_distinct_type_identity_but_one_implementation() {
    trait FacadeIdentity {}

    impl FacadeIdentity for ChampMap<u64, u64> {}
    impl FacadeIdentity for ChampMapSync<u64, u64> {}

    fn assert_identity<T: FacadeIdentity>() {}
    assert_identity::<ChampMap<u64, u64>>();
    assert_identity::<ChampMapSync<u64, u64>>();

    assert_eq!(
        std::mem::size_of::<ChampMap<u64, u64>>(),
        std::mem::size_of::<ChampMapSync<u64, u64>>(),
        "the transparent compatibility facade must add no storage"
    );
    assert_eq!(
        std::mem::align_of::<ChampMap<u64, u64>>(),
        std::mem::align_of::<ChampMapSync<u64, u64>>(),
        "the transparent compatibility facade must preserve alignment"
    );

    let single = format!("{:?}", ChampMap::<u64, u64>::new());
    let sync = format!("{:?}", ChampMapSync::<u64, u64>::new());
    assert!(single.starts_with("ChampMap "));
    assert!(sync.starts_with("ChampMapSync "));
}

#[test]
fn sync_static_and_trait_adapter_surface_matches_the_core() {
    let new = ChampMapSync::<u64, u64>::new();
    let default = ChampMapSync::<u64, u64>::default();
    assert!(new.is_empty() && default.is_empty());

    let built = ChampMapSync::build_from_iter([(1_u64, 10_u64), (2, 20)]);
    assert_eq!(built.get(&1), Some(&10));

    let empty: ChampMapSync<u64, u64> = std::iter::empty().collect();
    assert!(empty.is_empty());

    let mut collected: ChampMapSync<u64, u64> = [(3, 30), (5, 50)].into_iter().collect();
    collected.extend([(4, 40)]);
    assert_eq!(collected[&3], 30);
    assert_eq!((&collected).into_iter().count(), 3);
    assert!(format!("{collected:?}").starts_with("ChampMapSync "));
}

#[test]
fn sync_empty() {
    let map: ChampMapSync<i32, i32> = ChampMapSync::new();
    assert!(map.is_empty());
    assert_eq!(map.adhash(), 0);
}

#[test]
fn sync_insert_and_get() {
    let mut map = ChampMapSync::new();
    map.insert("key", 42);
    assert_eq!(map.get(&"key"), Some(&42));
    assert_eq!(map.len(), 1);
}

#[test]
fn sync_remove() {
    let mut map = ChampMapSync::new();
    map.insert(1, 10);
    map.insert(2, 20);
    assert_eq!(map.remove(&1), Some(10));
    assert_eq!(map.get(&1), None);
    assert_eq!(map.len(), 1);
}

#[test]
fn sync_canonical_order() {
    let mut m1 = ChampMapSync::new();
    m1.insert(1, 10);
    m1.insert(2, 20);
    m1.insert(3, 30);

    let mut m2 = ChampMapSync::new();
    m2.insert(3, 30);
    m2.insert(1, 10);
    m2.insert(2, 20);

    assert_eq!(m1.adhash(), m2.adhash());
}

#[test]
fn sync_checkpoint_rollback() {
    let mut map = ChampMapSync::new();
    map.insert(1, 10);
    let cp = map.checkpoint();

    map.insert(2, 20);
    map.rollback(cp);

    assert_eq!(map.len(), 1);
    assert_eq!(map.get(&1), Some(&10));
    assert_eq!(map.get(&2), None);
}

#[test]
fn sync_checkpoint_coexists_with_shared_readers() {
    let mut map = ChampMapSync::new();
    map.insert(1, 10);

    std::thread::scope(|scope| {
        let shared = &map;
        scope.spawn(move || {
            assert_eq!(shared.get(&1), Some(&10));
        });
        scope.spawn(move || {
            let _ = shared.checkpoint();
        });
    });
}

#[test]
fn sync_is_send() {
    fn assert_send<T: Send>() {}
    assert_send::<ChampMapSync<String, i32>>();
}

#[test]
fn sync_is_sync() {
    fn assert_sync<T: Sync>() {}
    assert_sync::<ChampMapSync<String, i32>>();
}

#[test]
fn sync_stress_100() {
    let mut map = ChampMapSync::new();
    for i in 0_u64..100 {
        map.insert(i, i * 5);
    }
    assert_eq!(map.len(), 100);
    for i in 0_u64..100 {
        assert_eq!(map.get(&i), Some(&(i * 5)));
    }
}
