//! Retention applies to the predecessor state of each successful mutation.

use std::hash::{Hash, Hasher};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use champ_trie::{ChampMap, ChampMapSync, MemoryPolicy};

const fn zero_policy() -> MemoryPolicy {
    MemoryPolicy::new().with_retained_scratch_bytes(0)
}

fn plan_scratch_bytes<K, V>(map: &ChampMap<K, V>) -> usize {
    map.memory_report().scratch.plan_scratch_bytes()
}

macro_rules! assert_warm_early_exits {
    ($name:literal, $new:expr, $build:expr) => {{
        let warm = || {
            let mut map = $build;
            map.set_memory_policy(zero_policy());
            assert!(plan_scratch_bytes(&map) > 0, "{} warm predecessor", $name);
            map
        };
        let mut batch = warm();
        assert!(
            plan_scratch_bytes(&batch) > 0,
            "{} batch predecessor",
            $name
        );
        batch.batch_extend(std::iter::empty());
        assert_eq!(plan_scratch_bytes(&batch), 0, "{} batch empty", $name);
        let mut extended = warm();
        assert!(
            plan_scratch_bytes(&extended) > 0,
            "{} extend predecessor",
            $name
        );
        extended.extend(std::iter::empty());
        assert_eq!(plan_scratch_bytes(&extended), 0, "{} extend empty", $name);
        let mut drained = $new;
        drained.batch_extend((0..64_u64).map(|key| (key, key)));
        for key in 0..64_u64 {
            drained.remove(&key);
        }
        assert!(
            plan_scratch_bytes(&drained) > 0,
            "{} rootless remove predecessor",
            $name
        );
        drained.set_memory_policy(zero_policy());
        drained.remove(&999);
        assert_eq!(plan_scratch_bytes(&drained), 0, "{} remove empty", $name);
        let mut rebuilt = warm();
        assert!(
            plan_scratch_bytes(&rebuilt) > 0,
            "{} rebuild predecessor",
            $name
        );
        rebuilt.extend_rebuild_whole_map(std::iter::empty());
        assert_eq!(plan_scratch_bytes(&rebuilt), 0, "{} rebuild empty", $name);
        let mut inserted = warm();
        inserted.insert(1_000, 1);
        assert_eq!(plan_scratch_bytes(&inserted), 0, "{} warm insert", $name);
        let mut batched = warm();
        batched.batch_extend([(1_000, 1)]);
        assert_eq!(plan_scratch_bytes(&batched), 0, "{} warm batch", $name);
        let mut overwritten = warm();
        overwritten.insert(0, 99);
        assert_eq!(
            plan_scratch_bytes(&overwritten),
            0,
            "{} warm overwrite",
            $name
        );
        let mut rooted_miss = warm();
        rooted_miss.remove(&1_000);
        assert_eq!(plan_scratch_bytes(&rooted_miss), 0, "{} rooted miss", $name);
        let mut hit = warm();
        hit.remove(&0);
        assert_eq!(plan_scratch_bytes(&hit), 0, "{} remove hit", $name);
        let mut root_build = $new;
        root_build.batch_extend((0..64_u64).map(|key| (key, key)));
        for key in 0..64_u64 {
            root_build.remove(&key);
        }
        assert!(
            plan_scratch_bytes(&root_build) > 0,
            "{} batch build predecessor",
            $name
        );
        root_build.set_memory_policy(zero_policy());
        root_build.batch_extend([(0, 0)]);
        assert_eq!(plan_scratch_bytes(&root_build), 0, "{} batch build", $name);
        let mut extended_one = warm();
        extended_one.extend([(1_001, 1)]);
        assert_eq!(
            plan_scratch_bytes(&extended_one),
            0,
            "{} extend singleton",
            $name
        );
        let mut extended_many = warm();
        extended_many.extend([(1_001, 1), (1_002, 2), (1_003, 3)]);
        assert_eq!(
            plan_scratch_bytes(&extended_many),
            0,
            "{} extend many",
            $name
        );
        let mut rebuild_full = warm();
        rebuild_full.extend_rebuild_whole_map([(1_001, 1)]);
        assert_eq!(
            plan_scratch_bytes(&rebuild_full),
            0,
            "{} rebuild full",
            $name
        );
        let mut rolled = warm();
        let checkpoint = rolled.checkpoint();
        assert!(
            plan_scratch_bytes(&rolled) > 0,
            "{} rollback predecessor",
            $name
        );
        rolled.rollback(checkpoint);
        assert_eq!(plan_scratch_bytes(&rolled), 0, "{} rollback", $name);
        let mut tried = warm();
        let checkpoint = tried.checkpoint();
        assert!(
            plan_scratch_bytes(&tried) > 0,
            "{} try rollback predecessor",
            $name
        );
        assert!(
            tried.try_rollback(checkpoint).is_ok(),
            "{} try rollback",
            $name
        );
        assert_eq!(
            plan_scratch_bytes(&tried),
            0,
            "{} try rollback scratch",
            $name
        );
        let mut rejected = warm();
        let foreign = $new;
        let checkpoint = foreign.checkpoint();
        let before = plan_scratch_bytes(&rejected);
        assert!(
            rejected.try_rollback(checkpoint).is_err(),
            "{} rejected rollback",
            $name
        );
        assert_eq!(
            plan_scratch_bytes(&rejected),
            before,
            "{} rejected rollback preserves scratch",
            $name
        );
        assert_eq!(
            rejected.get(&0),
            Some(&0),
            "{} rejected rollback preserves values",
            $name
        );
    }};
}

#[test]
fn warm_state_by_early_exit_matrix_covers_both_facades() {
    assert_warm_early_exits!(
        "ChampMap",
        ChampMap::new(),
        ChampMap::build_from_iter((0..64_u64).map(|key| (key, key)))
    );
    assert_warm_early_exits!(
        "ChampMapSync",
        ChampMapSync::new(),
        ChampMapSync::build_from_iter((0..64_u64).map(|key| (key, key)))
    );
}

#[derive(Clone)]
struct PanicHash(Arc<AtomicBool>);

impl PartialEq for PanicHash {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}
impl Eq for PanicHash {}

impl Hash for PanicHash {
    fn hash<H: Hasher>(&self, _: &mut H) {
        assert!(!self.0.swap(false, Ordering::SeqCst), "injected hash panic");
    }
}

macro_rules! assert_hash_panic_state {
    ($name:literal, $map:expr) => {{
        let state = || {
            let mut map = $map;
            let key = PanicHash(Arc::new(AtomicBool::new(true)));
            let panic = catch_unwind(AssertUnwindSafe(|| map.insert(key, 1)));
            assert!(panic.is_err(), "{} setup must panic", $name);
            assert!(map.is_empty(), "{} hash panic published storage", $name);
            assert_eq!(
                map.arena_len(),
                (0, 0, 0),
                "{} hash panic wrote an arena",
                $name
            );
            map.set_memory_policy(zero_policy());
            assert!(plan_scratch_bytes(&map) > 0, "{} hash predecessor", $name);
            map
        };
        let mut batch = state();
        batch.batch_extend(std::iter::empty());
        assert_eq!(plan_scratch_bytes(&batch), 0, "{} hash batch", $name);
        let mut extended = state();
        extended.extend(std::iter::empty());
        assert_eq!(plan_scratch_bytes(&extended), 0, "{} hash extend", $name);
        let mut removed = state();
        removed.remove(&PanicHash(Arc::new(AtomicBool::new(false))));
        assert_eq!(plan_scratch_bytes(&removed), 0, "{} hash remove", $name);
        let mut rebuilt = state();
        rebuilt.extend_rebuild_whole_map(std::iter::empty());
        assert_eq!(plan_scratch_bytes(&rebuilt), 0, "{} hash rebuild", $name);
        let mut inserted = state();
        inserted.insert(PanicHash(Arc::new(AtomicBool::new(false))), 1);
        assert_eq!(plan_scratch_bytes(&inserted), 0, "{} hash insert", $name);
        let mut built = state();
        built.batch_extend([(PanicHash(Arc::new(AtomicBool::new(false))), 1)]);
        assert_eq!(plan_scratch_bytes(&built), 0, "{} hash batch build", $name);
        let mut singleton = state();
        singleton.extend([(PanicHash(Arc::new(AtomicBool::new(false))), 1)]);
        assert_eq!(
            plan_scratch_bytes(&singleton),
            0,
            "{} hash extend singleton",
            $name
        );
        let mut many = state();
        many.extend([
            (PanicHash(Arc::new(AtomicBool::new(false))), 1),
            (PanicHash(Arc::new(AtomicBool::new(false))), 2),
            (PanicHash(Arc::new(AtomicBool::new(false))), 3),
        ]);
        assert_eq!(plan_scratch_bytes(&many), 0, "{} hash extend many", $name);
        let mut rebuild = state();
        rebuild.extend_rebuild_whole_map([(PanicHash(Arc::new(AtomicBool::new(false))), 1)]);
        assert_eq!(
            plan_scratch_bytes(&rebuild),
            0,
            "{} hash rebuild full",
            $name
        );
        let mut rolled = state();
        let checkpoint = rolled.checkpoint();
        rolled.rollback(checkpoint);
        assert_eq!(plan_scratch_bytes(&rolled), 0, "{} hash rollback", $name);
        let mut tried = state();
        let checkpoint = tried.checkpoint();
        assert!(
            tried.try_rollback(checkpoint).is_ok(),
            "{} hash try rollback",
            $name
        );
        assert_eq!(
            plan_scratch_bytes(&tried),
            0,
            "{} hash try rollback scratch",
            $name
        );
    }};
}

#[test]
fn hash_panic_state_settles_on_both_facades() {
    assert_hash_panic_state!("ChampMap", ChampMap::new());
    assert_hash_panic_state!("ChampMapSync", ChampMapSync::new());
}

// A hash panic leaves an empty root, so rooted remove, overwrite, and batch
// merge have no applicable cell. Each listed exit gets a fresh predecessor.

struct DropBomb(Arc<AtomicBool>);

impl Clone for DropBomb {
    fn clone(&self) -> Self {
        Self(Arc::clone(&self.0))
    }
}

impl Hash for DropBomb {
    fn hash<H: Hasher>(&self, _: &mut H) {}
}

impl Drop for DropBomb {
    fn drop(&mut self) {
        assert!(!self.0.swap(false, Ordering::SeqCst), "injected drop panic");
    }
}

macro_rules! assert_drop_panic_state {
    ($name:literal, $map:expr) => {{
        let state = || {
            let armed = Arc::new(AtomicBool::new(false));
            let mut map = $map;
            map.batch_extend([
                (1_u64, DropBomb(Arc::clone(&armed))),
                (2_u64, DropBomb(Arc::clone(&armed))),
            ]);
            armed.store(true, Ordering::SeqCst);
            let panic = catch_unwind(AssertUnwindSafe(|| {
                map.batch_extend([
                    (1_u64, DropBomb(Arc::clone(&armed))),
                    (2_u64, DropBomb(Arc::clone(&armed))),
                ]);
            }));
            assert!(panic.is_err(), "{} setup must panic while draining", $name);
            let scratch = map.memory_report().scratch;
            assert!(
                scratch.entry_buffer.bytes() > 0,
                "{} debt needs an entry buffer",
                $name
            );
            assert_eq!(
                scratch.plan_scratch_bytes(),
                scratch.entry_buffer.bytes(),
                "{} debt must be the only retained plan scratch",
                $name
            );
            map
        };
        let mut batch = state();
        batch.batch_extend(std::iter::empty());
        assert_eq!(plan_scratch_bytes(&batch), 0, "{} debt batch", $name);
        let mut extended = state();
        extended.extend(std::iter::empty());
        assert_eq!(plan_scratch_bytes(&extended), 0, "{} debt extend", $name);
        let mut removed = state();
        removed.remove(&99);
        assert_eq!(plan_scratch_bytes(&removed), 0, "{} debt remove", $name);
        let mut rebuilt = state();
        rebuilt.extend_rebuild_whole_map(std::iter::empty());
        assert_eq!(plan_scratch_bytes(&rebuilt), 0, "{} debt rebuild", $name);
        let mut inserted = state();
        inserted.insert(3, DropBomb(Arc::new(AtomicBool::new(false))));
        assert_eq!(
            plan_scratch_bytes(&inserted),
            0,
            "{} debt insert new",
            $name
        );
        let mut overwrite = state();
        overwrite.insert(1, DropBomb(Arc::new(AtomicBool::new(false))));
        assert_eq!(
            plan_scratch_bytes(&overwrite),
            0,
            "{} debt overwrite",
            $name
        );
        let mut hit = state();
        hit.remove(&1);
        assert_eq!(plan_scratch_bytes(&hit), 0, "{} debt remove hit", $name);
        let mut merged = state();
        merged.batch_extend([(1, DropBomb(Arc::new(AtomicBool::new(false))))]);
        assert_eq!(plan_scratch_bytes(&merged), 0, "{} debt batch merge", $name);
        let mut singleton = state();
        singleton.extend([(3, DropBomb(Arc::new(AtomicBool::new(false))))]);
        assert_eq!(
            plan_scratch_bytes(&singleton),
            0,
            "{} debt extend singleton",
            $name
        );
        let mut many = state();
        many.extend([
            (3, DropBomb(Arc::new(AtomicBool::new(false)))),
            (4, DropBomb(Arc::new(AtomicBool::new(false)))),
            (5, DropBomb(Arc::new(AtomicBool::new(false)))),
        ]);
        assert_eq!(plan_scratch_bytes(&many), 0, "{} debt extend many", $name);
        let mut rebuild_full = state();
        rebuild_full.extend_rebuild_whole_map([(3, DropBomb(Arc::new(AtomicBool::new(false))))]);
        assert_eq!(
            plan_scratch_bytes(&rebuild_full),
            0,
            "{} debt rebuild full",
            $name
        );
        let mut rolled = state();
        let checkpoint = rolled.checkpoint();
        rolled.rollback(checkpoint);
        assert_eq!(plan_scratch_bytes(&rolled), 0, "{} debt rollback", $name);
        let mut tried = state();
        let checkpoint = tried.checkpoint();
        assert!(
            tried.try_rollback(checkpoint).is_ok(),
            "{} debt try rollback",
            $name
        );
        assert_eq!(
            plan_scratch_bytes(&tried),
            0,
            "{} debt try rollback scratch",
            $name
        );
    }};
}

#[test]
fn drop_panic_state_drains_on_both_facades() {
    assert_drop_panic_state!("ChampMap", ChampMap::with_policy(zero_policy()));
    assert_drop_panic_state!("ChampMapSync", ChampMapSync::with_policy(zero_policy()));
}

// A committed batch-debt state has a root. A rootless exit can occur only
// after a successful drain, at which point it is covered by the warm state.

#[path = "scratch_ceiling_state_matrix/repeated_cleanup.rs"]
mod repeated_cleanup;
