//! Turning a raw input batch into sorted, deduplicated entries.

use std::hash::Hash;

use crate::adhash;
use crate::node::Entry;
use crate::ops::trace::TraceCounters;
use crate::ops::trie_order::sort_by_trie_order;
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
    collapse_duplicate_keys(&mut entries, store.tracer_mut());
    store.tracer_mut().batch_dedup();
    entries
}

/// Collapses `entries`, sorted by
/// [`trie_order_key`](crate::node::trie_order_key) with the arrival index as
/// a tiebreaker, to one entry per key: the position of a key's first
/// occurrence, holding the key and value of its last one — what a sequence of
/// inserts of the same occurrences leaves behind.
///
/// Two entries with the same key always share a route hash, so every key's
/// occurrences fall inside one contiguous run of equal route hashes, in
/// arrival order within that run. This walks each run once, comparing every
/// occurrence against the keys the run has kept so far — at most one
/// comparison per key already kept — and moving a repeat's key and value into
/// the position its first occurrence already holds. Every superseded key and
/// value ends up past the collapsed length and is destroyed at the truncation
/// below: still inside preparation, so a panic from a superseded value's own
/// `Drop` surfaces before any arena write.
fn collapse_duplicate_keys<K: Eq, V>(entries: &mut Vec<Entry<K, V>>, tracer: &mut TraceCounters) {
    let len = entries.len();
    let mut write = 0_usize;
    let mut run_start = 0_usize;
    while run_start < len {
        let route_hash = entries[run_start].route_hash;
        let kept_start = write;
        let mut index = run_start;
        while index < len && entries[index].route_hash == route_hash {
            let first = (kept_start..write).find(|&kept| {
                tracer.compare_key();
                entries[kept].key == entries[index].key
            });
            if let Some(kept) = first {
                // The repeat carries the representation that wins; the
                // superseded one takes its place past the kept prefix.
                entries.swap(kept, index);
            } else {
                if write != index {
                    entries.swap(write, index);
                }
                write += 1;
            }
            index += 1;
        }
        run_start = index;
    }
    entries.truncate(write);
}
