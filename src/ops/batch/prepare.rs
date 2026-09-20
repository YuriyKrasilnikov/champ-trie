//! Turning a raw input batch into sorted, deduplicated entries.

use std::hash::Hash;

use crate::adhash;
use crate::node::Entry;
use crate::ops::trie_order::{collapse_duplicate_keys, sort_by_trie_order};
use crate::store::ChampStore;

/// Hashes and duplicate-collapses a raw input batch against an existing
/// subtree without touching the arena.
///
/// This is the fallible-user-`Hash`-only prefix of a non-empty-root batch
/// merge: every key/value observation and the sort-and-dedup pass here read
/// and write only the input iterator and a plain `Vec` — never the arena —
/// so a panic from user `Hash` or `Eq`, or from dropping a superseded
/// duplicate's value, has no arena allocation to unwind. Only
/// [`merge_node`](super::merge_node), which follows and does allocate, needs
/// rollback-on-panic protection.
///
/// The returned entries are already the stored entry form and sorted by
/// [`trie_order_key`](crate::node::trie_order_key), with one entry per unique
/// key:
/// [`merge_node`](super::merge_node) both routes and dedup-compares by this
/// order, so it never allocates a per-node index or bucket to do either, and
/// it moves each entry into place directly from this one vector instead of
/// copying it into a second one first.
///
/// # Panics
///
/// Panics if one route hash gathers more than `u32::MAX` of this batch's
/// own keys — the boundary a collision node's length field sets — checked
/// here, as bulk preparation checks its own input, before any arena
/// mutation begins. What preparation cannot see from here is a bucket the
/// map already holds: a batch that carries one past the boundary is refused
/// by the merge that rebuilds it.
pub fn collect_batch<K, V, S, I>(store: &mut S, iter: I) -> Vec<Entry<K, V>>
where
    K: Hash + Eq + Clone,
    V: Hash + Clone,
    S: ChampStore<K, V>,
    I: IntoIterator<Item = (K, V)>,
{
    let iter = iter.into_iter();
    let mut entries: Vec<Entry<K, V>> = Vec::with_capacity(iter.size_hint().0);

    for (key, value) in iter {
        store.tracer_mut().hash_key();
        let key_hashes = adhash::observe_key(&key);
        store.tracer_mut().hash_value();
        let value_fingerprint = adhash::value_fingerprint(&value);
        let contribution = adhash::entry_adhash(key_hashes.fingerprint, value_fingerprint);
        store.tracer_mut().create_entry();
        entries.push(Entry {
            route_hash: key_hashes.route_hash,
            key,
            value,
            contribution,
        });
    }

    if entries.is_empty() {
        return entries;
    }

    sort_by_trie_order(&mut entries);
    // No entry of a raw batch is known distinct from the ones before it.
    let largest_bucket = collapse_duplicate_keys(&mut entries, 0, store.tracer_mut());
    assert!(
        u32::try_from(largest_bucket).is_ok(),
        "collision node length exceeds u32 capacity"
    );
    store.tracer_mut().batch_dedup();
    entries
}
