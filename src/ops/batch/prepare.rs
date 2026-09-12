//! Turning a raw input batch into sorted, deduplicated entries.

use std::hash::Hash;

use crate::adhash;
use crate::node::{self, Entry};
use crate::ops::trace::TraceCounters;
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
/// [`node::trie_order_key`], with one entry per unique key:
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

/// Sorts `entries` by [`node::trie_order_key`] of each entry's route hash,
/// breaking ties by original position — the same order a stable sort
/// produces — without a stable sort's own merge buffer sized for the
/// elements being sorted.
///
/// An unstable sort of the entries themselves would lose each entry's
/// original position once it starts swapping them, so this instead sorts a
/// separate array of positions (an unstable sort has nothing to preserve
/// there, so it needs no auxiliary buffer of its own), inverts the result
/// into a destination for each original position, and applies that
/// permutation to `entries` in place by following its cycles.
fn sort_by_trie_order<K, V>(entries: &mut [Entry<K, V>]) {
    let len = entries.len();
    let to_u32 = |i: usize| u32::try_from(i).expect("batch length fits u32");
    let to_usize = |i: u32| usize::try_from(i).expect("u32 index fits usize");

    let mut source: Vec<u32> = (0..len).map(to_u32).collect();
    source.sort_unstable_by_key(|&i| (node::trie_order_key(entries[to_usize(i)].route_hash), i));

    // `source[new]` names the original position of the entry that belongs at
    // sorted position `new`. Inverted, `destination[original]` names where
    // that entry must end up — the form the swap loop below needs to walk
    // each permutation cycle and place every entry directly.
    let mut destination = vec![0_u32; len];
    for (new, &original) in source.iter().enumerate() {
        destination[to_usize(original)] = to_u32(new);
    }
    drop(source);

    for i in 0..len {
        loop {
            let target = to_usize(destination[i]);
            if target == i {
                break;
            }
            entries.swap(i, target);
            destination.swap(i, target);
        }
    }
}

/// Collapses `entries`, sorted by [`node::trie_order_key`] with the arrival
/// index as a tiebreaker, to one entry per key.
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

#[cfg(test)]
mod tests {
    use super::sort_by_trie_order;
    use crate::node;

    #[derive(Clone, Debug, PartialEq, Eq)]
    struct Tagged {
        route_hash: u64,
        arrival: u32,
    }

    #[test]
    fn matches_a_stable_sort_by_trie_order_key() {
        // A deliberately small route-hash domain forces repeated ties, which
        // is exactly the case a stable sort and this permutation must agree
        // on: the tied entries keep their arrival order.
        let mut arrival = 0_u32;
        let mut entries: Vec<super::Entry<u64, ()>> = [3_u64, 1, 3, 2, 1, 1, 0, 2]
            .into_iter()
            .map(|route_hash| {
                let entry = super::Entry {
                    route_hash,
                    key: u64::from(arrival),
                    value: (),
                    contribution: 0,
                };
                arrival += 1;
                entry
            })
            .collect();

        let mut expected: Vec<Tagged> = entries
            .iter()
            .enumerate()
            .map(|(arrival, e)| Tagged {
                route_hash: e.route_hash,
                arrival: u32::try_from(arrival).expect("small test size fits u32"),
            })
            .collect();
        expected.sort_by_key(|t| (node::trie_order_key(t.route_hash), t.arrival));

        sort_by_trie_order(&mut entries);
        let actual: Vec<Tagged> = entries
            .iter()
            .map(|e| Tagged {
                route_hash: e.route_hash,
                arrival: u32::try_from(e.key).expect("small test size fits u32"),
            })
            .collect();
        assert_eq!(actual, expected);
    }

    #[test]
    fn leaves_a_single_entry_untouched() {
        let mut entries = vec![super::Entry {
            route_hash: 7,
            key: 0_u64,
            value: (),
            contribution: 0,
        }];
        sort_by_trie_order(&mut entries);
        assert_eq!(entries[0].route_hash, 7);
    }
}
