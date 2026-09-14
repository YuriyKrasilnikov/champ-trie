use crate::ChampMap;

#[test]
fn default_is_empty() {
    let map: ChampMap<i32, i32> = ChampMap::default();
    assert!(map.is_empty());
    assert_eq!(map.adhash(), 0);
}

#[test]
fn debug_format() {
    let map: ChampMap<i32, i32> = ChampMap::new();
    let dbg = format!("{map:?}");
    assert!(dbg.contains("ChampMap"));
    assert!(dbg.contains("len"));
}

#[test]
fn from_iterator() {
    let map: ChampMap<i32, i32> = vec![(1, 10), (2, 20), (3, 30)].into_iter().collect();
    assert_eq!(map.len(), 3);
    assert_eq!(map.get(&1), Some(&10));
}

#[test]
fn extend_trait() {
    let mut map = ChampMap::new();
    map.insert(1, 10);
    map.extend(vec![(2, 20), (3, 30)]);
    assert_eq!(map.len(), 3);
}

#[test]
fn extend_empty_iterator_is_exact_noop() {
    let mut map = ChampMap::build_from_iter([(1_u64, 10_u64)]);
    let checkpoint = map.checkpoint();
    let arena_before = map.arena_len();
    let counters_before = *map.tracer();

    map.extend(std::iter::empty());

    assert_eq!(map.arena_len(), arena_before);
    assert_eq!(*map.tracer(), counters_before);
    map.rollback(checkpoint);
    assert_eq!(map.get(&1), Some(&10));
}

#[test]
fn extend_one_item_uses_direct_insert() {
    let mut map = ChampMap::build_from_iter([(1_u64, 10_u64)]);
    let counters_before = *map.tracer();

    map.extend([(2, 20)]);

    let delta = map.tracer().subtract(&counters_before);
    assert_eq!(delta.batch_dedup, 0);
    assert_eq!(map.get(&2), Some(&20));
}

#[test]
fn single_item_insert_and_batch_allocate_identically() {
    fn total((nodes, entries, collisions): (usize, usize, usize)) -> usize {
        nodes + entries + collisions
    }

    for base_len in [1_u64, 31, 1_024] {
        let base = || (0..base_len).map(|key| (key, key));

        let mut inserted = ChampMap::build_from_iter(base());
        let inserted_before = total(inserted.arena_len());
        inserted.insert(base_len, base_len);
        let inserted_delta = total(inserted.arena_len()) - inserted_before;

        let mut batched = ChampMap::build_from_iter(base());
        let batched_before = total(batched.arena_len());
        batched.batch_extend([(base_len, base_len)]);
        let batched_delta = total(batched.arena_len()) - batched_before;

        assert_eq!(
            inserted_delta, batched_delta,
            "base {base_len}: one item must allocate the same slots through either path"
        );
    }
}

#[test]
fn extend_two_items_uses_batch_merge() {
    let mut map = ChampMap::build_from_iter([(1_u64, 10_u64)]);
    let counters_before = *map.tracer();

    map.extend([(2, 20), (3, 30)]);

    let delta = map.tracer().subtract(&counters_before);
    assert_eq!(delta.batch_dedup, 1);
    assert_eq!(map.get(&2), Some(&20));
    assert_eq!(map.get(&3), Some(&30));
}

#[test]
fn index_existing() {
    let mut map = ChampMap::new();
    map.insert("key", 42);
    assert_eq!(map[&"key"], 42);
}

#[test]
#[should_panic(expected = "key not found")]
fn index_missing_panics() {
    let map: ChampMap<i32, i32> = ChampMap::new();
    let _ = map[&999];
}

#[test]
fn iter_debug_shows_remaining_len() {
    let map = ChampMap::build_from_iter([(1_u64, 10_u64), (2, 20), (3, 30)]);
    let mut iter = map.iter();
    iter.next();
    assert_eq!(format!("{iter:?}"), "Iter { remaining: 2 }");
}

#[test]
fn iter_debug_needs_no_key_or_value_debug_bound() {
    #[derive(Clone, Hash, PartialEq, Eq)]
    struct NoDebug(u32);

    let map = ChampMap::build_from_iter([(NoDebug(1), NoDebug(10))]);
    assert_eq!(format!("{:?}", map.iter()), "Iter { remaining: 1 }");
}
