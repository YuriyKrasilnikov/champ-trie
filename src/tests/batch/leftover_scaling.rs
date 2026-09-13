//! Wall-clock cost of a batch overwrite when an earlier commit's displaced
//! values were left undropped by a panicking destructor.

use std::hash::Hasher;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::Instant;

use crate::ChampMap;

/// A value whose drop panics on its very first call while `armed`, and is
/// silent afterward; used to strand every value but one of a batch overwrite
/// in the displaced buffer.
struct PanicOnFirstDrop {
    drops: Arc<AtomicUsize>,
    armed: Arc<AtomicBool>,
}

impl PanicOnFirstDrop {
    fn silent() -> Self {
        Self {
            drops: Arc::new(AtomicUsize::new(0)),
            armed: Arc::new(AtomicBool::new(false)),
        }
    }
}

impl Clone for PanicOnFirstDrop {
    fn clone(&self) -> Self {
        Self {
            drops: Arc::clone(&self.drops),
            armed: Arc::clone(&self.armed),
        }
    }
}

impl std::hash::Hash for PanicOnFirstDrop {
    fn hash<H: Hasher>(&self, _: &mut H) {}
}

impl Drop for PanicOnFirstDrop {
    fn drop(&mut self) {
        let call = self.drops.fetch_add(1, Ordering::SeqCst) + 1;
        assert!(
            !(call == 1 && self.armed.load(Ordering::SeqCst)),
            "injected first-drop panic"
        );
    }
}

fn key(index: usize) -> u64 {
    u64::try_from(index).expect("test size fits u64")
}

/// Builds a `len`-key map, then overwrites every key in one batch with the
/// first displaced-value drop panicking, leaving `len - 1` entries stuck in
/// the buffer `take_prepared_entry` would otherwise have to skip over one at
/// a time on every later take.
fn map_with_leftover(len: usize) -> ChampMap<u64, PanicOnFirstDrop> {
    let drops = Arc::new(AtomicUsize::new(0));
    let armed = Arc::new(AtomicBool::new(false));
    let mut map: ChampMap<u64, PanicOnFirstDrop> = ChampMap::build_from_iter((0..len).map(|i| {
        (
            key(i),
            PanicOnFirstDrop {
                drops: Arc::clone(&drops),
                armed: Arc::clone(&armed),
            },
        )
    }));

    armed.store(true, Ordering::SeqCst);
    let overwrite = (0..len).map(|i| (key(i), PanicOnFirstDrop::silent()));
    let result = catch_unwind(AssertUnwindSafe(|| map.batch_extend(overwrite)));
    armed.store(false, Ordering::SeqCst);
    assert!(result.is_err(), "the first displaced drop panics");
    assert_eq!(
        map.displaced_len(),
        len - 1,
        "every displaced value but the first stays buffered"
    );
    map
}

/// Times one more full-overlap batch overwrite of the same `len` keys and
/// returns elapsed nanoseconds.
fn timed_reoverwrite(map: &mut ChampMap<u64, PanicOnFirstDrop>, len: usize) -> u128 {
    let batch = (0..len).map(|i| (key(i), PanicOnFirstDrop::silent()));
    let start = Instant::now();
    map.batch_extend(batch);
    start.elapsed().as_nanos()
}

/// `ns` in microseconds, saturating rather than overflowing a `u32`: ample
/// range (over an hour) for the millisecond-scale durations this witness
/// measures, and exact enough that a ratio between two of them is not
/// distorted by rounding.
fn micros(ns: u128) -> u32 {
    u32::try_from(ns / 1_000).unwrap_or(u32::MAX)
}

#[test]
#[ignore = "release-only, timing-sensitive; run with --release --ignored"]
fn a_leftover_ahead_of_the_batch_does_not_make_take_prepared_entry_quadratic() {
    let sizes = [25_000_usize, 50_000, 100_000];
    let mut times = Vec::with_capacity(sizes.len());
    for len in sizes {
        let mut map = map_with_leftover(len);
        times.push(timed_reoverwrite(&mut map, len));
    }
    for pair in times.windows(2) {
        let ratio = f64::from(micros(pair[1])) / f64::from(micros(pair[0]));
        assert!(
            ratio <= 2.5,
            "doubling the batch size grew wall time {ratio:.2}x, more than the \
             2.5x bound a linear-cost take_prepared_entry allows; sizes={sizes:?} \
             times={times:?}"
        );
    }
}
