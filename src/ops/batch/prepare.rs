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
    dedup_last_occurrence(&mut entries, store.tracer_mut());
    store.tracer_mut().batch_dedup();
    entries
}

/// Collapses `entries`, sorted by
/// [`trie_order_key`](crate::node::trie_order_key) with the arrival index as
/// a tiebreaker, to one entry per key.
///
/// Two entries with the same key always share a route hash, so every key's
/// occurrences fall inside one contiguous run of equal route hashes, in
/// arrival order within that run. This walks each run once, keeping only the
/// entries whose key does not recur later in the same run — the run's last
/// occurrence of each key — and drops every earlier one immediately, here,
/// rather than deferring it: a panic from a superseded value's own `Drop`
/// then surfaces during preparation, before any arena write.
fn dedup_last_occurrence<K: Eq, V>(entries: &mut Vec<Entry<K, V>>, tracer: &mut TraceCounters) {
    let len = entries.len();
    let mut write = 0_usize;
    let mut run_start = 0_usize;
    while run_start < len {
        let route_hash = entries[run_start].route_hash;
        let mut run_end = run_start + 1;
        while run_end < len && entries[run_end].route_hash == route_hash {
            run_end += 1;
        }

        for i in run_start..run_end {
            let superseded = (i + 1..run_end).any(|j| {
                tracer.compare_key();
                entries[i].key == entries[j].key
            });
            if !superseded {
                if write != i {
                    entries.swap(write, i);
                }
                write += 1;
            }
        }

        run_start = run_end;
    }
    entries.truncate(write);
}
