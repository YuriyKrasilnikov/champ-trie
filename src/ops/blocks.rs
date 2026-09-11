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
