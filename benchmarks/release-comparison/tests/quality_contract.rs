use std::hash::{Hash, Hasher};
use std::panic::{AssertUnwindSafe, catch_unwind};

use champ_trie_current::{ChampMap as CurrentMap, ChampMapSync as CurrentSync};
use champ_trie_v2::{ChampMap as PreviousMap, ChampMapSync as PreviousMapSync};
use champ_trie_v3::ChampMap as PublishedMap;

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

    let published = PublishedMap::build_from_iter(collision_entries(256));
    let current = CurrentMap::build_from_iter(collision_entries(256));
    assert_eq!(current.len(), 256);
    assert_eq!(published.len(), current.len());
    for value in 0..256 {
        let key = CollidingKey(value);
        assert_eq!(current.get(&key), Some(&value));
        assert_eq!(published.get(&key), Some(&value));
    }
    // v0.3.0 and the candidate derive route, key, and value fingerprints
    // from the same domain-separated hash scheme, so identical content
    // fingerprints identically across the two. v0.2.0 derives its
    // fingerprint from a different, non-domain-separated scheme, so its
    // AdHash is not comparable here and is left out of this assertion.
    assert_eq!(published.adhash(), current.adhash());
}

#[test]
fn v03_sync_facade_is_storage_transparent() {
    fn assert_send_sync<T: Send + Sync>() {}

    assert_send_sync::<CurrentMap<u64, u64>>();
    assert_send_sync::<CurrentSync<u64, u64>>();

    // v0.2's `ChampMapSync` is a wholly separate implementation: it stores
    // through `SharedArena` (a `ChunkedStorage` of lazily initialized chunks)
    // instead of `ChampMap`'s plain `Arena` (a `Vec`), so it duplicates the
    // whole backend rather than wrapping it — at least 20x the inline size here.
    assert!(
        std::mem::size_of::<PreviousMapSync<u64, u64>>()
            >= 20 * std::mem::size_of::<PreviousMap<u64, u64>>(),
        "v0.2's sync map must witness a distinct, larger backend, not a transparent \
         facade — its inline size must stay at least 20x its own ChampMap's"
    );

    // v0.3's `ChampMapSync` is a `#[repr(transparent)]` newtype over
    // `ChampMap`: identical size and alignment, zero added storage.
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

// v0.2's `ChampCheckpoint` holds three length-only arena checkpoints
// (`Checkpoint::from_len` for nodes, entries, children) plus root/size/adhash
// — no branch identity — and `rollback` only asserts each length does not
// exceed the current one. A checkpoint from a *discarded* branch that named a
// length beyond the live arena is still caught by that assert — that scenario
// Finds a key whose v0.3 (current) route hash does *not* share `other`'s
// root fragment (lowest 5 bits), and that is not one of `exclude`.
//
// `champ_trie`'s route hash now derives its three domains from one raw hash
// observation instead of a domain-prefix-seeded `DefaultHasher` per domain
// (see `champ_trie::adhash`), which incidentally reassigns which small
// integers share a root fragment. The literal key that witnesses this
// scenario's inline (non-split) shape is therefore chosen relative to v0.3's
// own route hash instead of relying on a hardcoded literal staying lucky
// across an internal hash-scheme change — mirroring
// `find_v02_root_fragment_collision` below for the opposite (non-colliding)
// property.
fn find_current_non_colliding_key(other: u64, exclude: &[u64]) -> u64 {
    let target = champ_trie_current::adhash::route_hash(&other) & 0x1F;
    (2..5000u64)
        .find(|candidate| {
            champ_trie_current::adhash::route_hash(candidate) & 0x1F != target
                && !exclude.contains(candidate)
        })
        .expect("a non-colliding key exists within 5000 candidates")
}

// alone is not a differential witness, since v0.2 already rejects it
// correctly. But once a rollback shrinks the arenas and a *different*, later
// branch happens to regrow them back to the exact same lengths, the
// length-only check cannot tell the two branches apart (an ABA on
// `Checkpoint`'s identity): v0.2 replays the stale checkpoint without
// complaint; its restored size happens to match the live count here, so only
// the discarded branch's `AdHash`, reported against the new branch's arena
// content, witnesses the corruption.
//
// v0.3's checkpoints depend on `safe-bump` 0.3.0's own per-arena validation
// instead of a bare length: each of the three arenas (nodes, entries,
// children) stamps every allocation and rejects a checkpoint whose saved
// slot was discarded and replaced, even when the replacement reaches the
// exact same length. `ChampMap::rollback` validates all three arenas before
// changing anything, so this stale checkpoint is refused outright —
// independent of whether arena lengths happen to coincide, and without
// requiring every rollback to invalidate every other outstanding checkpoint:
// an *earlier* checkpoint whose own prefix was never touched remains valid
// even after a later one was applied.
#[test]
fn v03_rejects_a_checkpoint_from_a_discarded_branch_transactionally() {
    // --- v0.2: silent corruption on the length-coincidence (ABA) case ---
    let mut previous = PreviousMap::new();
    previous.insert(1_u64, 10_u64);
    let previous_retained = previous.checkpoint();
    previous.insert(2, 20);
    let previous_discarded = previous.checkpoint();
    let discarded_arena_len = previous.arena_len();
    let discarded_len = previous.len();
    let discarded_adhash = previous.adhash();
    previous.rollback(previous_retained);
    // A different branch that happens to reach the same arena lengths.
    previous.insert(3, 99);
    assert_eq!(
        previous.arena_len(),
        discarded_arena_len,
        "the replacement branch must reach v0.2's discarded-checkpoint arena \
         lengths for the length-only identity to be fooled"
    );

    previous.rollback(previous_discarded);
    assert_eq!(
        previous.get(&2),
        None,
        "expected v0.2 to accept the stale checkpoint silently and lose key 2; \
         it behaved differently"
    );
    assert_eq!(
        previous.get(&3),
        Some(&99),
        "expected v0.2's stale rollback to leave the replacement branch's key 3 \
         in place instead of restoring key 2; it behaved differently"
    );
    assert_eq!(
        previous.len(),
        discarded_len,
        "v0.2 restores the recorded size verbatim; in this scenario it \
         coincides with the live count, so length alone cannot expose the \
         stale rollback"
    );
    assert_eq!(
        previous.adhash(),
        discarded_adhash,
        "expected v0.2 to report the discarded branch's AdHash rather than an \
         AdHash reflecting the replacement branch's actual content after the \
         stale rollback; it behaved differently"
    );
    let mut fresh = PreviousMap::new();
    fresh.insert(1_u64, 10_u64);
    fresh.insert(3_u64, 99_u64);
    assert_ne!(
        previous.adhash(),
        fresh.adhash(),
        "v0.2's stale, reported AdHash must differ from the honest AdHash of \
         the replacement branch's actual content {{1: 10, 3: 99}}"
    );

    // --- v0.3: transactional rejection of the identical scenario ---
    let mut current = CurrentMap::new();
    current.insert(1_u64, 10_u64);
    let current_retained = current.checkpoint();
    current.insert(2, 20);
    let current_discarded = current.checkpoint();
    let current_discarded_arena_len = current.arena_len();
    // A live checkpoint still protecting a node's prefix forces the next
    // mutation to copy it instead of rewriting it in place; cloning
    // `current_retained` before it is consumed by rollback keeps it live
    // across the replacement insert below, so that insert copies the root
    // the same way the discarded branch's insert did, reaching the
    // discarded branch's arena lengths again. Without the clone, no
    // checkpoint stays live after this rollback, and the candidate rewrites
    // the root in place instead of copying it.
    current.rollback(current_retained.clone());
    // Stays inline alongside `1` under v0.3's own route hash — unlike the
    // literal `3` used on the v0.2 side above, which is free to (and does)
    // collide with `1`'s root fragment under v0.3's reworked route hash.
    let replacement_key = find_current_non_colliding_key(1, &[1, 2]);
    current.insert(replacement_key, 99);
    assert_eq!(
        current.arena_len(),
        current_discarded_arena_len,
        "the replacement branch must reach v0.3's discarded-checkpoint arena \
         lengths too, so the rejection below is driven by the per-arena tail \
         stamp, not by length"
    );

    let before = (
        current.len(),
        current.adhash(),
        current.get(&1).copied(),
        current.get(&replacement_key).copied(),
    );
    let result = catch_unwind(AssertUnwindSafe(|| current.rollback(current_discarded)));
    assert!(
        result.is_err(),
        "v0.3 must reject a stale checkpoint even when arena lengths coincide"
    );
    assert_eq!(
        (
            current.len(),
            current.adhash(),
            current.get(&1).copied(),
            current.get(&replacement_key).copied()
        ),
        before,
        "a rejected rollback must leave the map untouched"
    );
    drop(current_retained);
}

// Finds a key whose v0.2 route hash shares key `1`'s lowest 5 bits (the root
// fragment): inserting it right after `1` forces v0.2 to split both into a
// child subtree instead of keeping them inline as two root data entries, so
// the two branches below reach the discarded checkpoint's arena lengths by
// *different* shapes rather than by growing the identical shape further.
fn find_v02_root_fragment_collision(other: u64) -> u64 {
    let target = champ_trie_v2::adhash::hash_one(&other) & 0x1F;
    (2..5000u64)
        .find(|candidate| champ_trie_v2::adhash::hash_one(candidate) & 0x1F == target)
        .expect("a root-fragment collision with a small key exists within 5000 candidates")
}

// v0.2's `rollback` validates each arena with a bare `checkpoint.len <=
// current.len` — not equality, and not branch identity. So it is fooled
// whenever a later, unrelated branch's arenas are merely *at least as long*
// as a discarded checkpoint's, in every one of the three arenas — a strictly
// easier bar than reproducing the exact same lengths. The two directions
// below reach that bar with two *differently shaped* branches: branch A
// inlines a second key (`2`) alongside `1` in the root; branch B inserts a
// key sharing `1`'s root fragment, forcing a split into a child subtree.
fn arena_len_at_least(actual: (usize, usize, usize), minimum: (usize, usize, usize)) -> bool {
    actual.0 >= minimum.0 && actual.1 >= minimum.1 && actual.2 >= minimum.2
}

#[test]
fn v03_rejects_a_differently_shaped_stale_checkpoint_in_both_replacement_orders() {
    let split_key = find_v02_root_fragment_collision(1);

    // --- Forward: A (inline `2`) is discarded, B (split on `split_key`)
    // replaces it. v0.2 *accepts* the stale checkpoint: every key becomes
    // unreachable, even though `len()` still reports 2. ---
    {
        let mut previous = PreviousMap::new();
        previous.insert(1_u64, 10_u64);
        let retained = previous.checkpoint();
        previous.insert(2, 20);
        let discarded = previous.checkpoint();
        let discarded_arena_len = previous.arena_len();

        previous.rollback(retained);
        previous.insert(split_key, 99);
        assert!(
            arena_len_at_least(previous.arena_len(), discarded_arena_len),
            "the split-branch replacement ({:?}) must reach or exceed the inline \
             branch's discarded arena lengths ({discarded_arena_len:?}) in every \
             arena for v0.2's length-only check to accept it",
            previous.arena_len()
        );

        let result = catch_unwind(AssertUnwindSafe(|| previous.rollback(discarded)));
        assert!(
            result.is_ok(),
            "v0.2 must silently accept this differently-shaped stale checkpoint"
        );
        assert_eq!(
            previous.len(),
            2,
            "v0.2 restores the discarded branch's recorded size"
        );
        assert_eq!(
            (
                previous.get(&1).copied(),
                previous.get(&2).copied(),
                previous.get(&split_key).copied(),
            ),
            (None, None, None),
            "every key — from either branch — becomes unreachable after the stale rollback"
        );

        // v0.3's own route hash is domain-separated from v0.2's `hash_one`
        // (see `champ_trie::adhash`), so `split_key` need not reproduce the
        // same split shape here; v0.3's rejection does not depend on it —
        // that is exactly the point being witnessed.
        let mut current = CurrentMap::new();
        current.insert(1_u64, 10_u64);
        let retained = current.checkpoint();
        current.insert(2, 20);
        let discarded = current.checkpoint();

        current.rollback(retained);
        current.insert(split_key, 99);

        let before = (
            current.len(),
            current.adhash(),
            current.get(&1).copied(),
            current.get(&split_key).copied(),
        );
        let result = catch_unwind(AssertUnwindSafe(|| current.rollback(discarded)));
        assert!(
            result.is_err(),
            "v0.3 must reject the same stale checkpoint"
        );
        assert_eq!(
            (
                current.len(),
                current.adhash(),
                current.get(&1).copied(),
                current.get(&split_key).copied(),
            ),
            before,
            "a rejected rollback must leave the map untouched"
        );
    }

    // --- Reverse: A (split on `split_key`) is discarded, B (inline `2`, `3`)
    // replaces it. v0.2's rollback panics on the children arena's length —
    // but only *after* it has already destructively truncated the entries
    // arena down to A's shorter length, discarding B's live entries out from
    // under B's still-published, unmodified node graph. The rollback call
    // itself fails, and the map is left non-transactionally broken: an
    // ordinary read on the "live" map panics too. ---
    {
        let mut previous = PreviousMap::new();
        previous.insert(1_u64, 10_u64);
        let retained = previous.checkpoint();
        previous.insert(split_key, 99);
        let discarded = previous.checkpoint();
        let discarded_arena_len = previous.arena_len();

        previous.rollback(retained);
        previous.insert(2, 20);
        previous.insert(3, 30);
        let (nodes, entries, children) = previous.arena_len();
        let (discarded_nodes, discarded_entries, discarded_children) = discarded_arena_len;
        assert!(
            nodes >= discarded_nodes
                && entries >= discarded_entries
                && children < discarded_children,
            "the inline-branch replacement ({:?}) must reach or exceed the split \
             branch's discarded nodes and entries lengths while falling *short* on \
             children ({discarded_arena_len:?}), so v0.2 truncates nodes and entries \
             silently before panicking on children specifically",
            previous.arena_len()
        );

        let rollback_result = catch_unwind(AssertUnwindSafe(|| previous.rollback(discarded)));
        assert!(
            rollback_result.is_err(),
            "v0.2's children-arena length check must still catch this direction"
        );
        let message = rollback_result
            .unwrap_err()
            .downcast_ref::<String>()
            .cloned()
            .unwrap_or_default();
        assert!(
            message.contains("beyond current length"),
            "expected a length-check panic, got {message:?}"
        );

        // The failed rollback already truncated the entries arena before
        // panicking on the children arena: the "live" map's own node graph
        // now points past the end of it.
        let read_result = catch_unwind(AssertUnwindSafe(|| previous.get(&2).copied()));
        assert!(
            read_result.is_err(),
            "v0.2 must leave the map broken: even an ordinary read now panics"
        );
        let read_message = read_result
            .unwrap_err()
            .downcast_ref::<String>()
            .cloned()
            .unwrap_or_default();
        assert!(
            read_message.contains("index out of bounds"),
            "expected the broken map's read to panic on an out-of-bounds index \
             into the truncated entries arena, got {read_message:?}"
        );

        let mut current = CurrentMap::new();
        current.insert(1_u64, 10_u64);
        let retained = current.checkpoint();
        current.insert(split_key, 99);
        let discarded = current.checkpoint();

        current.rollback(retained);
        current.insert(2, 20);
        current.insert(3, 30);

        let before = (
            current.len(),
            current.adhash(),
            current.get(&1).copied(),
            current.get(&2).copied(),
            current.get(&3).copied(),
        );
        let result = catch_unwind(AssertUnwindSafe(|| current.rollback(discarded)));
        assert!(
            result.is_err(),
            "v0.3 must reject the same stale checkpoint"
        );
        // Unlike v0.2, v0.3 validates every arena before mutating any of
        // them, so the rejected rollback leaves the map fully usable.
        assert_eq!(
            (
                current.len(),
                current.adhash(),
                current.get(&1).copied(),
                current.get(&2).copied(),
                current.get(&3).copied(),
            ),
            before,
            "a rejected rollback must leave the map untouched and fully usable"
        );
    }
}
