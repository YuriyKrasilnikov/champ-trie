//! A checkpoint handle released on another thread, overlapping a running
//! mutation, must never leave the map refusing every later read and write.
//!
//! This lives outside `src/` because it needs real OS threads racing a
//! checkpoint release against an in-progress mutation on the same map — a
//! hazard a single-threaded unit test cannot exercise. `ChampCheckpoint` is
//! `Send`, and its handles are documented to be cloned and dropped on any
//! thread while the map they name keeps mutating on its own.

use std::collections::HashMap;
use std::sync::mpsc;
use std::thread;
use std::time::{SystemTime, UNIX_EPOCH};

use champ_trie::ChampMap;

/// Minimal xorshift64 generator, seeded from the wall clock: no external
/// `rand` dependency, just enough spread in how long the dropper thread
/// spins before dropping a received checkpoint that, across many rounds,
/// some drops land inside the window a racy registry read could observe
/// half-updated.
struct Xorshift64(u64);

impl Xorshift64 {
    fn seeded() -> Self {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_or(0x2545_F491_4F6C_DD1D, |d| u64::from(d.subsec_nanos()));
        Self(nanos | 1)
    }

    const fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
}

const ROUNDS: usize = 2_000;
const KEYS: u64 = 64;

#[test]
fn a_checkpoint_released_on_another_thread_never_poisons_a_running_mutation() {
    let (sender, receiver) = mpsc::channel::<champ_trie::ChampCheckpoint<u64, u64>>();

    let dropper = thread::spawn(move || {
        let mut rng = Xorshift64::seeded();
        while let Ok(checkpoint) = receiver.recv() {
            let spins = rng.next() % 200;
            for _ in 0..spins {
                std::hint::spin_loop();
            }
            drop(checkpoint);
        }
    });

    let mut map: ChampMap<u64, u64> = ChampMap::new();
    let mut oracle: HashMap<u64, u64> = HashMap::new();

    // Seed every key once so later rounds mostly overwrite: an overwrite's
    // structural write lands on a node the *previous* round's checkpoint
    // just saved, which is exactly the position a released checkpoint's
    // protection has to be judged consistently for.
    for key in 0..KEYS {
        map.insert(key, key);
        oracle.insert(key, key);
    }

    for round in 0..ROUNDS {
        let round_u64 = u64::try_from(round).expect("round fits u64");

        // A checkpoint every couple of mutations, sent immediately for the
        // other thread to race dropping against the mutations that follow.
        if round % 2 == 0 {
            let checkpoint = map.checkpoint();
            sender
                .send(checkpoint)
                .expect("the dropper thread outlives every checkpoint send");
        }

        let key = round_u64 % KEYS;
        let value = round_u64;
        map.insert(key, value);
        oracle.insert(key, value);

        if round % 5 == 0 {
            let batch: Vec<(u64, u64)> = (0..4)
                .map(|i| {
                    let k = (round_u64 + i) % KEYS;
                    let v = round_u64 * 10 + i;
                    (k, v)
                })
                .collect();
            for &(k, v) in &batch {
                oracle.insert(k, v);
            }
            map.batch_extend(batch);
        }
    }

    drop(sender);
    dropper.join().expect("the dropper thread never panics");

    assert_eq!(map.len(), oracle.len(), "length must match the oracle");
    for (&key, &value) in &oracle {
        assert_eq!(
            map.get(&key),
            Some(&value),
            "key {key} must match the oracle"
        );
    }
    assert!(
        !map.has_live_checkpoints(),
        "every sent checkpoint was received and dropped before this join returned"
    );
}
