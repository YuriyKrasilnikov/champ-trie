//! Every mutation that leaves plan-proportional scratch warm must also
//! settle it against `MemoryPolicy::retained_scratch_bytes`: `insert`,
//! `remove` and `batch_extend` already do, and a whole-map rebuild or a
//! bulk build from an iterator must reach the same ceiling, even when the
//! store a rebuild retires panics while it drops its own leftover content.

use std::hash::{Hash, Hasher};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use champ_trie::{ChampMap, ChampMapSync, MemoryPolicy};

fn plan_scratch_bytes<K, V>(map: &ChampMap<K, V>) -> usize {
    map.memory_report().scratch.plan_scratch_bytes()
}

const fn zero_ceiling_map() -> ChampMap<u64, u64> {
    ChampMap::with_policy(MemoryPolicy::new().with_retained_scratch_bytes(0))
}

/// A ceiling of zero bytes frees the plan-proportional scratch after every
/// call, so every public mutating path — each one that returns early
/// included — must leave nothing behind.
#[test]
fn every_public_mutating_path_settles_at_the_zero_ceiling() {
    let mut left_behind: Vec<String> = Vec::new();
    let mut record = |path: &str, bytes: usize| {
        if bytes != 0 {
            left_behind.push(format!("{path} left {bytes} bytes"));
        }
    };

    let mut single = zero_ceiling_map();
    single.insert(1, 10);
    record("insert of a new key", plan_scratch_bytes(&single));
    single.insert(1, 11);
    record("insert over a key it holds", plan_scratch_bytes(&single));
    single.remove(&1);
    record("remove of a key it holds", plan_scratch_bytes(&single));
    single.remove(&99);
    record(
        "remove of a key it does not hold",
        plan_scratch_bytes(&single),
    );

    let mut empty = zero_ceiling_map();
    empty.remove(&1);
    record(
        "remove from a map that holds nothing",
        plan_scratch_bytes(&empty),
    );

    let mut batched = zero_ceiling_map();
    batched.batch_extend((0..64_u64).map(|key| (key, key)));
    record(
        "batch_extend into an empty map",
        plan_scratch_bytes(&batched),
    );
    batched.batch_extend((0..64_u64).map(|key| (key, key + 1)));
    record(
        "batch_extend into a populated map",
        plan_scratch_bytes(&batched),
    );
    batched.batch_extend(std::iter::empty());
    record(
        "batch_extend of an empty iterator",
        plan_scratch_bytes(&batched),
    );

    let mut extended = zero_ceiling_map();
    extended.extend((0..64_u64).map(|key| (key, key)));
    record("Extend", plan_scratch_bytes(&extended));

    let mut rebuilt = zero_ceiling_map();
    rebuilt.extend_rebuild_whole_map((0..64_u64).map(|key| (key, key)));
    record(
        "extend_rebuild_whole_map with pairs",
        plan_scratch_bytes(&rebuilt),
    );
    rebuilt.extend_rebuild_whole_map(std::iter::empty());
    record(
        "extend_rebuild_whole_map with no pairs",
        plan_scratch_bytes(&rebuilt),
    );

    let mut rolled = zero_ceiling_map();
    rolled.batch_extend((0..64_u64).map(|key| (key, key)));
    let checkpoint = rolled.checkpoint();
    rolled.batch_extend((64..128_u64).map(|key| (key, key)));
    rolled.rollback(checkpoint);
    record("rollback", plan_scratch_bytes(&rolled));

    let mut tried = zero_ceiling_map();
    tried.batch_extend((0..64_u64).map(|key| (key, key)));
    let checkpoint = tried.checkpoint();
    tried.insert(100, 100);
    let restored = tried.try_rollback(checkpoint);
    assert!(restored.is_ok());
    record("try_rollback", plan_scratch_bytes(&tried));

    // A map an iterator builds takes the default ceiling, which can only be
    // lowered afterwards; the next mutation on it settles what the build
    // left warm.
    let mut built: ChampMap<u64, u64> =
        ChampMap::build_from_iter((0..64_u64).map(|key| (key, key)));
    built.set_memory_policy(MemoryPolicy::new().with_retained_scratch_bytes(0));
    built.insert(1_000, 1);
    record(
        "insert at a lowered ceiling after build_from_iter",
        plan_scratch_bytes(&built),
    );

    assert!(
        left_behind.is_empty(),
        "paths that left scratch over a zero ceiling: {left_behind:#?}"
    );
}

/// A value whose drop panics once while armed, then disarms itself, so a
/// caller can inject exactly one destructor panic into a call without a
/// second panicking destructor aborting the process while the first
/// unwinds.
struct DropBomb {
    panic_on_drop: bool,
    armed: Arc<AtomicBool>,
}

impl DropBomb {
    fn live(armed: &Arc<AtomicBool>) -> Self {
        Self {
            panic_on_drop: true,
            armed: Arc::clone(armed),
        }
    }
}

impl Clone for DropBomb {
    fn clone(&self) -> Self {
        // A rebuild's own clone of a live value must be harmless: the
        // injected panic comes from dropping the retired store's original,
        // not from the fresh copy the replacement store now holds.
        Self {
            panic_on_drop: false,
            armed: Arc::clone(&self.armed),
        }
    }
}

impl Hash for DropBomb {
    fn hash<H: Hasher>(&self, _state: &mut H) {}
}

impl Drop for DropBomb {
    fn drop(&mut self) {
        assert!(
            !(self.panic_on_drop && self.armed.swap(false, Ordering::SeqCst)),
            "injected drop panic"
        );
    }
}

#[test]
fn extend_rebuild_whole_map_settles_at_the_zero_ceiling() {
    let mut map: ChampMap<u64, u64> =
        ChampMap::with_policy(MemoryPolicy::new().with_retained_scratch_bytes(0));
    map.extend_rebuild_whole_map([(1_u64, 10_u64)]);
    let ceiling = map.memory_policy().retained_scratch_bytes;
    assert!(
        plan_scratch_bytes(&map) <= ceiling,
        "extend_rebuild_whole_map left {} bytes of scratch over the {} ceiling",
        plan_scratch_bytes(&map),
        ceiling
    );
}

#[test]
fn extend_rebuild_whole_map_settles_the_ceiling_before_the_retired_store_drops() {
    let armed = Arc::new(AtomicBool::new(false));
    let mut map: ChampMap<u64, DropBomb> =
        ChampMap::with_policy(MemoryPolicy::new().with_retained_scratch_bytes(0));
    map.insert(1_u64, DropBomb::live(&armed));

    armed.store(true, Ordering::SeqCst);
    let result = catch_unwind(AssertUnwindSafe(|| {
        map.extend_rebuild_whole_map(std::iter::empty());
    }));
    armed.store(false, Ordering::SeqCst);
    assert!(
        result.is_err(),
        "the retired store's injected drop panic must propagate"
    );

    let scratch = map.memory_report().scratch;
    let entry_buffer_bytes = scratch.entry_buffer.bytes();
    let other_plan_bytes = scratch.plan_scratch_bytes() - entry_buffer_bytes;
    assert_eq!(
        other_plan_bytes, 0,
        "every plan buffer besides the entry buffer must settle at the \
         zero ceiling even though the retired store's drop panicked \
         afterwards"
    );
    if entry_buffer_bytes != 0 {
        println!(
            "note: the entry buffer alone holds {entry_buffer_bytes} bytes \
             of legitimate cleanup debt after the panic"
        );
    }

    assert_eq!(map.len(), 1, "the rebuilt map is usable after the panic");
    assert!(map.get(&1_u64).is_some());
}

/// A value wide enough that the depths one build fills reserve more than
/// the default ceiling between them, so a build that leaves its pools warm
/// is over the ceiling and a build that settles them is not. Pools sized
/// for the work alone cross it only on values this wide.
type WideValue = [u64; 4096];

/// Keys enough for the build to fill two depths with nodes of the full
/// thirty-two fragment positions an inner node names.
const WIDE_KEYS: u64 = 1_024;

#[expect(
    clippy::large_stack_arrays,
    reason = "the value is deliberately wide enough for one build's pools to cross the ceiling"
)]
fn wide_pairs() -> impl Iterator<Item = (u64, WideValue)> {
    (0..WIDE_KEYS).map(|index| (index.wrapping_mul(0x9E37_79B9_7F4A_7C15), [0_u64; 4096]))
}

/// Bytes those two depths hold once reserved, counting only the values in
/// them: what the build leaves warm unless it settles the ceiling itself.
const fn wide_build_reservation() -> usize {
    const POSITIONS_PER_NODE: usize = 32;
    2 * POSITIONS_PER_NODE * size_of::<WideValue>()
}

fn assert_settles_a_crossing_build(path: &str, ceiling: usize, left_warm: usize) {
    assert!(
        wide_build_reservation() > ceiling,
        "this build must reserve more than the {ceiling}-byte ceiling for \
         the assertion below to mean anything, not {}",
        wide_build_reservation()
    );
    assert!(
        left_warm <= ceiling,
        "{path} left {left_warm} bytes of scratch over the {ceiling} ceiling"
    );
}

#[test]
fn build_from_iter_settles_at_the_default_ceiling() {
    let map: ChampMap<u64, WideValue> = ChampMap::build_from_iter(wide_pairs());
    let ceiling = map.memory_policy().retained_scratch_bytes;
    assert_settles_a_crossing_build("build_from_iter", ceiling, plan_scratch_bytes(&map));
}

#[test]
fn from_iterator_reaches_the_same_ceiling_as_build_from_iter() {
    let map: ChampMap<u64, WideValue> = wide_pairs().collect();
    let ceiling = map.memory_policy().retained_scratch_bytes;
    assert_settles_a_crossing_build("FromIterator", ceiling, plan_scratch_bytes(&map));
}

#[test]
fn champ_map_sync_build_from_iter_reaches_the_same_ceiling() {
    let map: ChampMapSync<u64, WideValue> = ChampMapSync::build_from_iter(wide_pairs());
    let ceiling = map.memory_policy().retained_scratch_bytes;
    assert_settles_a_crossing_build(
        "ChampMapSync::build_from_iter",
        ceiling,
        map.memory_report().scratch.plan_scratch_bytes(),
    );
}
