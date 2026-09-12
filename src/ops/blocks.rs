//! Builders of entry and child blocks derived from an existing block.
//!
//! Each builder reads one block through the store and returns the items of
//! its replacement in bitmap order: the same items with one inserted,
//! replaced or removed. Entries are cloned, so `K::clone` and `V::clone` run
//! here and every clone is recorded as a user event; child pointers are
//! copied. The two same-length rewrites at the end
//! first ask the store to patch the block in place and fall back to a copy.

use safe_bump::{Block, Idx};

use crate::node::{self, Entry, Node};
use crate::store::ChampStore;

/// Number of set bits of a node bitmap as a block length.
#[must_use]
pub fn bitmap_len(bitmap: u32) -> usize {
    usize::try_from(bitmap.count_ones())
        .expect("a u32 population count is at most 32 and fits usize")
}

/// Clones the entry at `idx`, recording the clone as a user event.
pub fn clone_entry<K: Clone, V: Clone, S: ChampStore<K, V>>(
    store: &mut S,
    idx: Idx<Entry<K, V>>,
) -> Entry<K, V> {
    store.tracer_mut().create_entry();
    let e = store.get_entry(idx);
    Entry {
        route_hash: e.route_hash,
        key: e.key.clone(),
        value: e.value.clone(),
        contribution: e.contribution,
    }
}

/// The entries of `block` with `entry` inserted before offset `at`.
pub fn entries_inserting<K: Clone, V: Clone, S: ChampStore<K, V>>(
    store: &mut S,
    block: Block<Entry<K, V>>,
    at: usize,
    entry: Entry<K, V>,
) -> Vec<Entry<K, V>> {
    let len = block.len();
    assert!(
        at <= len,
        "insertion position must be inside entry block boundary"
    );
    let mut out = Vec::with_capacity(len + 1);
    for i in 0..at {
        out.push(clone_entry(store, node::block_index(block, i)));
    }
    out.push(entry);
    for i in at..len {
        out.push(clone_entry(store, node::block_index(block, i)));
    }
    out
}

/// The entries of `block` with the one at offset `at` replaced by `entry`.
pub fn entries_replacing<K: Clone, V: Clone, S: ChampStore<K, V>>(
    store: &mut S,
    block: Block<Entry<K, V>>,
    at: usize,
    entry: Entry<K, V>,
) -> Vec<Entry<K, V>> {
    let len = block.len();
    assert!(at < len, "replacement position must be inside entry block");
    let mut out = Vec::with_capacity(len);
    for i in 0..at {
        out.push(clone_entry(store, node::block_index(block, i)));
    }
    out.push(entry);
    for i in (at + 1)..len {
        out.push(clone_entry(store, node::block_index(block, i)));
    }
    out
}

/// The entries of `block` without the one at offset `at`.
pub fn entries_removing<K: Clone, V: Clone, S: ChampStore<K, V>>(
    store: &mut S,
    block: Block<Entry<K, V>>,
    at: usize,
) -> Vec<Entry<K, V>> {
    let len = block.len();
    assert!(at < len, "removal position must be inside entry block");
    let mut out = Vec::with_capacity(len - 1);
    for i in 0..len {
        if i != at {
            out.push(clone_entry(store, node::block_index(block, i)));
        }
    }
    out
}

/// The child pointers of `block` with `child` inserted before offset `at`.
pub fn children_inserting<K, V, S: ChampStore<K, V>>(
    store: &S,
    block: Block<Idx<Node<K, V>>>,
    at: usize,
    child: Idx<Node<K, V>>,
) -> Vec<Idx<Node<K, V>>> {
    let len = block.len();
    assert!(
        at <= len,
        "insertion position must be inside child block boundary"
    );
    let mut out = Vec::with_capacity(len + 1);
    for i in 0..at {
        out.push(*store.get_child(node::block_index(block, i)));
    }
    out.push(child);
    for i in at..len {
        out.push(*store.get_child(node::block_index(block, i)));
    }
    out
}

/// The child pointers of `block` with the one at offset `at` replaced by
/// `child`.
pub fn children_replacing<K, V, S: ChampStore<K, V>>(
    store: &S,
    block: Block<Idx<Node<K, V>>>,
    at: usize,
    child: Idx<Node<K, V>>,
) -> Vec<Idx<Node<K, V>>> {
    let len = block.len();
    assert!(at < len, "replacement position must be inside child block");
    let mut out = Vec::with_capacity(len);
    for i in 0..at {
        out.push(*store.get_child(node::block_index(block, i)));
    }
    out.push(child);
    for i in (at + 1)..len {
        out.push(*store.get_child(node::block_index(block, i)));
    }
    out
}

/// The child pointers of `block` without the one at offset `at`.
pub fn children_removing<K, V, S: ChampStore<K, V>>(
    store: &S,
    block: Block<Idx<Node<K, V>>>,
    at: usize,
) -> Vec<Idx<Node<K, V>>> {
    let len = block.len();
    assert!(at < len, "removal position must be inside child block");
    let mut out = Vec::with_capacity(len - 1);
    for i in 0..len {
        if i != at {
            out.push(*store.get_child(node::block_index(block, i)));
        }
    }
    out
}

/// Places `entry` at offset `at` of `block`: in the block itself when the
/// store allows it, otherwise in a fresh copy. Returns the block that holds
/// the entry after commit.
pub fn replace_entry<K: Clone, V: Clone, S: ChampStore<K, V>>(
    store: &mut S,
    block: Block<Entry<K, V>>,
    at: usize,
    entry: Entry<K, V>,
) -> Block<Entry<K, V>> {
    match store.patch_entry(node::block_index(block, at), entry) {
        Ok(()) => block,
        Err(entry) => {
            let entries = entries_replacing(store, block, at, entry);
            let copy = store.alloc_entries(entries);
            store.tracer_mut().copy_entry_block();
            copy
        }
    }
}

/// Places `child` at offset `at` of `block`: in the block itself when the
/// store allows it, otherwise in a fresh copy. Returns the block that holds
/// the pointer after commit.
pub fn replace_child<K, V, S: ChampStore<K, V>>(
    store: &mut S,
    block: Block<Idx<Node<K, V>>>,
    at: usize,
    child: Idx<Node<K, V>>,
) -> Block<Idx<Node<K, V>>> {
    match store.patch_child(node::block_index(block, at), child) {
        Ok(()) => block,
        Err(child) => {
            let children = children_replacing(store, block, at, child);
            let copy = store.alloc_children(children);
            store.tracer_mut().copy_child_block();
            copy
        }
    }
}

/// Places every `(offset, entry)` change from `changes` — ascending,
/// distinct offsets — into `block`, leaving every other offset as `block`
/// already has it. Returns the block that holds the result after commit.
///
/// One contiguous block is allocated either entirely above the front or
/// entirely below it, so the store's outcome for the first changed offset
/// is its outcome for every other one too: patches every offset in place,
/// with no allocation of its own, once the first succeeds; once the first
/// instead names a fresh copy, builds the whole replacement in one pass —
/// reading every untouched offset from `block` itself, never from a copy
/// this same call only planned to write, whose displaced content a later
/// read would otherwise still see.
pub fn replace_entries<K, V, S, I>(
    store: &mut S,
    block: Block<Entry<K, V>>,
    mut changes: I,
) -> (Block<Entry<K, V>>, bool)
where
    K: Clone,
    V: Clone,
    S: ChampStore<K, V>,
    I: Iterator<Item = (usize, Entry<K, V>)>,
{
    let Some((first, first_entry)) = changes.next() else {
        return (block, false);
    };
    match store.patch_entry(node::block_index(block, first), first_entry) {
        Ok(()) => {
            for (at, entry) in changes {
                assert!(
                    store
                        .patch_entry(node::block_index(block, at), entry)
                        .is_ok(),
                    "one contiguous block is uniformly above or below the front"
                );
            }
            (block, true)
        }
        Err(first_entry) => {
            store.tracer_mut().copy_entry_block();
            let mut next = Some((first, first_entry));
            let materialized: Vec<Entry<K, V>> = (0..block.len())
                .map(|at| match next.take_if(|&mut (pos, _)| pos == at) {
                    Some((_, entry)) => {
                        next = changes.next();
                        entry
                    }
                    None => clone_entry(store, node::block_index(block, at)),
                })
                .collect();
            (store.alloc_entries(materialized), true)
        }
    }
}

/// Places every `(offset, child)` change from `changes` — ascending,
/// distinct offsets — into `block`, leaving every other offset as `block`
/// already has it. Returns the block that holds the result after commit.
/// Same rule as [`replace_entries`], for the same reason.
pub fn replace_children<K, V, S, I>(
    store: &mut S,
    block: Block<Idx<Node<K, V>>>,
    mut changes: I,
) -> (Block<Idx<Node<K, V>>>, bool)
where
    S: ChampStore<K, V>,
    I: Iterator<Item = (usize, Idx<Node<K, V>>)>,
{
    let Some((first, first_child)) = changes.next() else {
        return (block, false);
    };
    match store.patch_child(node::block_index(block, first), first_child) {
        Ok(()) => {
            for (at, child) in changes {
                assert!(
                    store
                        .patch_child(node::block_index(block, at), child)
                        .is_ok(),
                    "one contiguous block is uniformly above or below the front"
                );
            }
            (block, true)
        }
        Err(first_child) => {
            store.tracer_mut().copy_child_block();
            let mut next = Some((first, first_child));
            let materialized: Vec<Idx<Node<K, V>>> = (0..block.len())
                .map(|at| match next.take_if(|&mut (pos, _)| pos == at) {
                    Some((_, child)) => {
                        next = changes.next();
                        child
                    }
                    None => *store.get_child(node::block_index(block, at)),
                })
                .collect();
            (store.alloc_children(materialized), true)
        }
    }
}
