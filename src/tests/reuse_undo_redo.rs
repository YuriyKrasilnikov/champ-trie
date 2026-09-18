//! Undoing a reuse a surviving checkpoint still needs, and redoing it once
//! a later rollback reaches that checkpoint again: the journal record
//! itself survives the round trip, so the slot is neither handed out while
//! still needed nor stranded, untracked, once it no longer is.

use crate::ChampMap;

/// Two equal-length checkpoints taken before a reuse, both still held: a
/// rollback to the older one must not let the slot the newer one's own
/// version still needs be handed out, and once every checkpoint at or
/// after the reuse is released, the slot must become reusable again rather
/// than staying allocated but untracked.
#[test]
fn a_reused_slot_is_reusable_again_once_every_later_checkpoint_releases() {
    let mut map: ChampMap<u64, u64> = ChampMap::new();
    map.insert(7, 10);
    map.remove(&7);
    let before1 = map.checkpoint();
    let before2 = map.checkpoint();
    let lens = map.arena_len();
    map.insert(7, 20);
    assert_eq!(map.arena_len(), lens, "the reuse must not grow any arena");
    let after = map.checkpoint();

    map.rollback(before1.clone());
    assert!(map.validate_checkpoint(&after).is_ok());
    assert!(map.validate_checkpoint(&before2).is_ok());

    // The slot `after`'s own version still needs must not be handed out.
    map.insert(7, 30);
    let grown = map.arena_len();
    assert_ne!(grown, lens, "the still-needed slot must not be reused");

    // Rolling forward to `after` redoes the reuse: its own saved value
    // comes back, from the same journal record the earlier rollback left
    // undone rather than a reconstructed stand-in.
    map.rollback(after.clone());
    assert_eq!(map.get(&7), Some(&20), "`after` must restore its own value");

    // Releasing every checkpoint at or after the reuse — here, `after`
    // itself — leaves nothing that could still need the reused content.
    drop(after);
    map.rollback(before2);
    let before_reinsert = map.arena_len();
    map.insert(7, 40);
    assert_eq!(
        map.arena_len(),
        before_reinsert,
        "with every checkpoint at or after the reuse released, the slot \
         must be reused again rather than left allocated and untracked"
    );
    drop(before1);
}

/// Rolling back to a newer, still-held checkpoint C (whose own version
/// needs a reuse), then further back to an older target T predating the
/// reuse, then releasing C: the slot must end up reusable, never stranded,
/// regardless of which order the rollbacks visited C and T in.
#[test]
fn forward_then_back_then_release_leaves_the_slot_tracked() {
    let mut map: ChampMap<u64, u64> = ChampMap::new();
    map.insert(7, 10);
    map.remove(&7);
    let t = map.checkpoint();
    let lens = map.arena_len();
    map.insert(7, 20);
    assert_eq!(map.arena_len(), lens, "the reuse must not grow any arena");
    let c = map.checkpoint();

    // Forward: roll to C first — its own version needs the reuse, so this
    // is a same-length rollback that changes nothing about the reuse.
    map.rollback(c.clone());
    assert_eq!(map.get(&7), Some(&20));

    // Back: roll to T, undoing the reuse while C is still held.
    map.rollback(t.clone());
    assert_eq!(map.get(&7), None);
    map.insert(7, 30);
    assert_ne!(
        map.arena_len(),
        lens,
        "the slot C still needs must not be reused while C is held"
    );

    // Release C: nothing held any longer needs the reused content.
    drop(c);
    map.rollback(t.clone());
    let before_reinsert = map.arena_len();
    map.insert(7, 50);
    assert_eq!(
        map.arena_len(),
        before_reinsert,
        "once C releases, the slot must be reusable rather than stranded"
    );
    drop(t);
}
