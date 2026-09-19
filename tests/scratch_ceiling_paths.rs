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

#[test]
fn build_from_iter_settles_at_the_default_ceiling() {
    let map: ChampMap<u64, [u8; 4096]> = ChampMap::build_from_iter([(1_u64, [0_u8; 4096])]);
    let ceiling = map.memory_policy().retained_scratch_bytes;
    assert!(
        plan_scratch_bytes(&map) <= ceiling,
        "build_from_iter left {} bytes of scratch over the {} ceiling",
        plan_scratch_bytes(&map),
        ceiling
    );
}

#[test]
fn from_iterator_reaches_the_same_ceiling_as_build_from_iter() {
    let map: ChampMap<u64, [u8; 4096]> = std::iter::once((1_u64, [0_u8; 4096])).collect();
    let ceiling = map.memory_policy().retained_scratch_bytes;
    assert!(
        plan_scratch_bytes(&map) <= ceiling,
        "FromIterator left {} bytes of scratch over the {} ceiling",
        plan_scratch_bytes(&map),
        ceiling
    );
}

#[test]
fn champ_map_sync_build_from_iter_reaches_the_same_ceiling() {
    let map: ChampMapSync<u64, [u8; 4096]> = ChampMapSync::build_from_iter([(1_u64, [0_u8; 4096])]);
    let ceiling = map.memory_policy().retained_scratch_bytes;
    assert!(
        plan_scratch_bytes(&map) <= ceiling,
        "ChampMapSync::build_from_iter left {} bytes of scratch over the {} ceiling",
        plan_scratch_bytes(&map),
        ceiling
    );
}
