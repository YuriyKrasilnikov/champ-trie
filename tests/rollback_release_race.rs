//! A checkpoint released on another thread, racing a rollback that undoes
//! a reuse the released checkpoint's own window might still name, must
//! never leave the map corrupted or refusing later reads and writes.
//!
//! `Registry::protection_at_or_after` answers, under one lock acquisition,
//! the same question `discard_deaths_after` would otherwise need two
//! separate calls for: a release landing between those two calls could
//! make them disagree about which checkpoints still reach a reused
//! position — proven deterministically, without any thread, by
//! `a_release_between_a_two_step_querys_two_reads_can_put_first_above_last`
//! in the registry's own unit tests, which puts a release exactly between
//! the two reads and shows the one-lock answer can never do the same. This
//! lives outside `src/` because it needs a real OS thread racing a release
//! against an in-progress rollback on the same map — a hazard a
//! single-threaded unit test cannot exercise.

use std::collections::HashMap;
use std::sync::mpsc;
use std::thread;
use std::time::{SystemTime, UNIX_EPOCH};

use champ_trie::ChampMap;

/// Minimal xorshift64 generator, seeded from the wall clock: enough spread
/// in how long the dropper thread spins before releasing a received
/// checkpoint that, across many rounds, some releases land inside the
/// window a rollback's own registry reads could observe half-updated.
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

const ROUNDS: usize = 1_500;

#[test]
fn a_checkpoint_released_on_another_thread_never_corrupts_a_racing_rollback() {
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
    let mut held: Vec<(champ_trie::ChampCheckpoint<u64, u64>, HashMap<u64, u64>)> = Vec::new();

    map.insert(7, 0);
    oracle.insert(7, 0);

    for round in 0..ROUNDS {
        let round_u64 = u64::try_from(round).expect("round fits u64");

        // Remove and immediately reinsert the same key: the reinsert reuses
        // the slot the removal just freed without growing any arena,
        // exactly the equal-length shape a surviving checkpoint's own
        // window has to keep separate from a rollback that undoes it.
        map.remove(&7);
        oracle.remove(&7);
        map.insert(7, round_u64);
        oracle.insert(7, round_u64);

        let checkpoint = map.checkpoint();
        held.push((checkpoint.clone(), oracle.clone()));

        // Send a clone of the same checkpoint to race its release against
        // whatever rollback below still needs to know it is held.
        sender
            .send(checkpoint)
            .expect("the dropper thread outlives every checkpoint send");

        // Keep at most a handful of held checkpoints on this thread, so a
        // rollback below always has one to target and the dropper thread's
        // own releases stay the only thing deciding whether it survives.
        if held.len() > 4 {
            held.remove(0);
        }

        if round % 3 == 0 && !held.is_empty() {
            let index = usize::try_from(round_u64 % u64::try_from(held.len()).expect("fits"))
                .expect("index fits");
            let (target, snapshot) = held[index].clone();
            if map.try_rollback(target).is_ok() {
                oracle = snapshot;
            }
        }
    }

    drop(held);
    drop(sender);
    dropper.join().expect("the dropper thread never panics");

    assert_eq!(map.get(&7), oracle.get(&7), "content must match the oracle");
    assert!(
        !map.has_live_checkpoints(),
        "every sent checkpoint was received and dropped, and every held \
         clone was dropped here, before this join returned"
    );

    // The map must still accept ordinary reads and writes after the race.
    map.insert(9, 99);
    assert_eq!(map.get(&9), Some(&99));
}
