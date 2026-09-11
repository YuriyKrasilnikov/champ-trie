use std::collections::HashMap;
use std::hash::{Hash, Hasher};

use crate::{ChampMap, ChampMapSync};

/// A key type with a controllable hash value for testing hash collisions.
#[derive(Debug, Clone, PartialEq, Eq)]
struct CollidingKey {
    id: u32,
    forced_hash: u64,
}

impl CollidingKey {
    const fn new(id: u32, hash: u64) -> Self {
        Self {
            id,
            forced_hash: hash,
        }
    }
}

impl Hash for CollidingKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.forced_hash.hash(state);
    }
}

/// Two keys with the same 64-bit hash create a collision node.
#[test]
fn two_colliding_keys() {
    let k1 = CollidingKey::new(1, 0xDEAD_BEEF);
    let k2 = CollidingKey::new(2, 0xDEAD_BEEF);

    let mut map = ChampMap::new();
    map.insert(k1.clone(), "first");
    map.insert(k2.clone(), "second");

    assert_eq!(map.len(), 2);
    assert_eq!(map.get(&k1), Some(&"first"));
    assert_eq!(map.get(&k2), Some(&"second"));
}

/// Three keys with the same hash.
#[test]
fn three_colliding_keys() {
    let keys: Vec<CollidingKey> = (0..3).map(|i| CollidingKey::new(i, 0xCAFE)).collect();

    let mut map = ChampMap::new();
    for (i, k) in keys.iter().enumerate() {
        map.insert(k.clone(), i);
    }

    assert_eq!(map.len(), 3);
    for (i, k) in keys.iter().enumerate() {
        assert_eq!(map.get(k), Some(&i));
    }
}

/// Remove from collision node.
#[test]
fn remove_from_collision() {
    let k1 = CollidingKey::new(1, 0xAAAA);
    let k2 = CollidingKey::new(2, 0xAAAA);
    let k3 = CollidingKey::new(3, 0xAAAA);

    let mut map = ChampMap::new();
    map.insert(k1.clone(), 10);
    map.insert(k2.clone(), 20);
    map.insert(k3.clone(), 30);

    assert_eq!(map.remove(&k2), Some(20));
    assert_eq!(map.len(), 2);
    assert_eq!(map.get(&k1), Some(&10));
    assert_eq!(map.get(&k2), None);
    assert_eq!(map.get(&k3), Some(&30));
}

/// Overwrite in collision node.
#[test]
fn overwrite_in_collision() {
    let k1 = CollidingKey::new(1, 0xBBBB);
    let k2 = CollidingKey::new(2, 0xBBBB);

    let mut map = ChampMap::new();
    map.insert(k1.clone(), "old");
    map.insert(k2, "val2");
    map.insert(k1.clone(), "new");

    assert_eq!(map.len(), 2);
    assert_eq!(map.get(&k1), Some(&"new"));
}

/// Collision node with remove-all returns to empty.
#[test]
fn collision_remove_all() {
    let k1 = CollidingKey::new(1, 0xCCCC);
    let k2 = CollidingKey::new(2, 0xCCCC);

    let mut map = ChampMap::new();
    map.insert(k1.clone(), 1);
    map.insert(k2.clone(), 2);

    map.remove(&k1);
    map.remove(&k2);
    assert!(map.is_empty());
    assert_eq!(map.adhash(), 0);
}

/// Mixed: some keys collide, some don't.
#[test]
fn mixed_collisions_and_normal() {
    let collide_a = CollidingKey::new(1, 0xDDDD);
    let collide_b = CollidingKey::new(2, 0xDDDD);
    let normal = CollidingKey::new(3, 0xEEEE);

    let mut map = ChampMap::new();
    map.insert(collide_a.clone(), "a");
    map.insert(collide_b.clone(), "b");
    map.insert(normal.clone(), "c");

    assert_eq!(map.len(), 3);
    assert_eq!(map.get(&collide_a), Some(&"a"));
    assert_eq!(map.get(&collide_b), Some(&"b"));
    assert_eq!(map.get(&normal), Some(&"c"));
}

// ---------------------------------------------------------------------------
// Wide collision buckets — one 64-bit hash, hundreds of distinct keys
// ---------------------------------------------------------------------------

/// Every key in a bucket shares this 64-bit hash.
const WIDE_HASH: u64 = 0x00CD_0FF1_CE00_1234;

/// Builds `n` distinct keys that all collide on [`WIDE_HASH`], paired with
/// distinct values.
fn wide_bucket(n: u32) -> Vec<(CollidingKey, u64)> {
    (0..n)
        .map(|i| {
            let value = u64::from(i).wrapping_mul(31).wrapping_add(7);
            (CollidingKey::new(i, WIDE_HASH), value)
        })
        .collect()
}

/// Asserts a CHAMP map's live contents equal a reference `HashMap` by length,
/// per-key lookup and full-iteration multiset.
macro_rules! assert_same_contents {
    ($map:expr, $reference:expr) => {{
        let map = &$map;
        let reference: &HashMap<CollidingKey, u64> = &$reference;
        assert_eq!(map.len(), reference.len(), "length mismatch");
        for (key, value) in reference {
            assert_eq!(map.get(key), Some(value), "get mismatch for id {}", key.id);
        }
        let collected: HashMap<CollidingKey, u64> = map
            .iter()
            .map(|(key, value)| (key.clone(), *value))
            .collect();
        assert_eq!(&collected, reference, "iteration multiset mismatch");
    }};
}

/// Runs the differential collision-bucket suite for one map backend across
/// every public write path and remove-half. `255`, `256` and `300` straddle
/// the boundary of a bucket sized to fit a `u8` count: one below it, one
/// exactly at it, one past it.
macro_rules! wide_collision_differential {
    ($name:ident, $map_ty:ty) => {
        #[test]
        fn $name() {
            for &n in &[255_u32, 256, 300] {
                let pairs = wide_bucket(n);
                let reference: HashMap<CollidingKey, u64> = pairs.iter().cloned().collect();
                assert_eq!(reference.len(), pairs.len(), "keys must stay distinct");

                let mut insert_loop = <$map_ty>::new();
                for (key, value) in &pairs {
                    assert_eq!(insert_loop.insert(key.clone(), *value), None);
                }
                assert_same_contents!(insert_loop, reference);

                assert_same_contents!(<$map_ty>::build_from_iter(pairs.clone()), reference);

                let mut batched = <$map_ty>::new();
                batched.batch_extend(pairs.clone());
                assert_same_contents!(batched, reference);

                let mut pruned = <$map_ty>::new();
                for (key, value) in &pairs {
                    pruned.insert(key.clone(), *value);
                }
                let mut surviving = reference.clone();
                for (key, value) in &pairs {
                    if key.id % 2 == 0 {
                        assert_eq!(pruned.remove(key), Some(*value));
                        surviving.remove(key);
                    }
                }
                assert_same_contents!(pruned, surviving);
            }
        }
    };
}

wide_collision_differential!(wide_collision_bucket_matches_hashmap, ChampMap<CollidingKey, u64>);
wide_collision_differential!(
    wide_collision_bucket_matches_hashmap_sync,
    ChampMapSync<CollidingKey, u64>
);

/// Pin the 64-bit representation size of lineage-aware arena capabilities.
///
/// The old 40-byte node relied on forgeable word-sized base indices. A stamped
/// index is two words and a bounded block is three; the resulting 72-byte node
/// makes the memory tradeoff explicit. A future compact representation must
/// update this regression together with the ABA and foreign-arena tests.
#[test]
#[cfg(target_pointer_width = "64")]
fn node_size_accounts_for_capability_descriptors() {
    assert_eq!(std::mem::size_of::<safe_bump::Idx<u8>>(), 16);
    assert_eq!(std::mem::size_of::<safe_bump::Block<u8>>(), 24);
    assert_eq!(std::mem::size_of::<crate::node::Node<u64, u64>>(), 72);
}
