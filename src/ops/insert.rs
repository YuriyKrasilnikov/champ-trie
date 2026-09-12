//! Insertion with `AdHash` maintenance.
//!
//! Every node on the route to the key is rewritten with its new contents:
//! in place when no live checkpoint names its slot, as a fresh copy
//! otherwise. The store makes that choice for each node record, child
//! pointer and entry through its patch methods, so the insert only describes
//! the new contents and continues with whatever index the store hands back.
//! An entry block whose length changes is always allocated anew; a block
//! that keeps its length is patched where the store allows it.

use std::hash::Hash;

use safe_bump::{Block, Idx};

use crate::adhash;
use crate::node::{self, Entry, Node};
use crate::ops::blocks::{
    children_inserting, clone_entry, entries_inserting, entries_removing, replace_child,
    replace_entry,
};
use crate::store::ChampStore;

mod collision;
mod subtree;

use collision::insert_into_collision;
use subtree::create_subtree;

/// Outcome of an insert into a subtree.
pub struct InsertOutcome<K, V> {
    /// Index that holds the root of the modified subtree once the operation
    /// commits: the visited node when it was patched in place, a fresh node
    /// otherwise.
    pub node: Idx<Node<K, V>>,
    /// Wrapping `AdHash` delta to add to the parent's adhash.
    pub adhash_delta: u64,
    /// Previous value if the key already existed (`Some(old)`), or `None` if newly inserted.
    pub old_value: Option<V>,
}

/// Field copy of an inner node taken before rewriting it.
struct InnerParts<K, V> {
    data_map: u32,
    node_map: u32,
    data: Block<Entry<K, V>>,
    children: Block<Idx<Node<K, V>>>,
    adhash: u64,
}

// InnerParts contains only indices (Copy) and primitives — no K/V data, so
// the impls carry no `K: Clone, V: Clone` bounds.

impl<K, V> Clone for InnerParts<K, V> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<K, V> Copy for InnerParts<K, V> {}

/// Routing coordinates shared by the four inner-node insertion transitions.
struct InnerInsertLayout<K, V> {
    idx: Idx<Node<K, V>>,
    parts: InnerParts<K, V>,
    bit: u32,
    shift: u32,
}

impl<K, V> Clone for InnerInsertLayout<K, V> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<K, V> Copy for InnerInsertLayout<K, V> {}

/// Hashes and packages a key-value pair into an [`Entry`] without touching
/// the arena.
///
/// `K::hash` and `V::hash` are user code and may panic; since nothing here
/// allocates, such a panic leaves no arena state to unwind. This
/// deliberately runs outside `rollback_allocations_on_unwind` — only
/// grafting the resulting entry into the tree ([`insert_root`]) allocates,
/// so only that step needs rollback-on-panic protection.
pub fn prepare_entry<K, V, S>(store: &mut S, key: K, value: V) -> Entry<K, V>
where
    K: Hash,
    V: Hash,
    S: ChampStore<K, V>,
{
    store.tracer_mut().hash_key();
    let key_hashes = adhash::observe_key(&key);
    let route_hash = key_hashes.route_hash;
    store.tracer_mut().hash_value();
    let value_fingerprint = adhash::value_fingerprint(&value);
    let contribution = adhash::entry_adhash(key_hashes.fingerprint, value_fingerprint);
    let entry = Entry {
        route_hash,
        key,
        value,
        contribution,
    };
    store.tracer_mut().create_entry();
    entry
}

/// Grafts an already-prepared entry at the map root, creating the root when
/// absent.
///
/// This is the single root-level insert used by the map implementation.
pub fn insert_root<K, V, S>(
    store: &mut S,
    root: Option<Idx<Node<K, V>>>,
    entry: Entry<K, V>,
) -> InsertOutcome<K, V>
where
    K: Hash + Eq + Clone,
    V: Hash + Clone,
    S: ChampStore<K, V>,
{
    let route_hash = entry.route_hash;
    let contribution = entry.contribution;

    if let Some(root) = root {
        insert_recursive(store, root, entry, 0)
    } else {
        let bit = node::mask(node::fragment(route_hash, 0));
        let data = store.alloc_entries(std::iter::once(entry));
        let children = store.alloc_children([]);
        store.tracer_mut().create_inner_node();
        let node = store.alloc_node(Node::Inner {
            data_map: bit,
            node_map: 0,
            data,
            children,
            adhash: contribution,
        });
        InsertOutcome {
            node,
            adhash_delta: contribution,
            old_value: None,
        }
    }
}

/// Inserts `entry` into the subtree rooted at `node_idx`.
pub fn insert_recursive<K, V, S>(
    store: &mut S,
    node_idx: Idx<Node<K, V>>,
    entry: Entry<K, V>,
    shift: u32,
) -> InsertOutcome<K, V>
where
    K: Hash + Eq + Clone,
    V: Hash + Clone,
    S: ChampStore<K, V>,
{
    store.tracer_mut().visit_node();
    let node = *store.get_node(node_idx);
    match node {
        Node::Inner {
            data_map,
            node_map,
            data,
            children,
            adhash,
        } => insert_into_inner(
            store,
            node_idx,
            InnerParts {
                data_map,
                node_map,
                data,
                children,
                adhash,
            },
            entry,
            shift,
        ),
        Node::Collision {
            route_hash: node_hash,
            entries,
            adhash,
        } => insert_into_collision(store, node_idx, node_hash, entries, adhash, entry),
    }
}

// ---------------------------------------------------------------------------
// Inner node insert
// ---------------------------------------------------------------------------

fn insert_into_inner<K, V, S>(
    store: &mut S,
    idx: Idx<Node<K, V>>,
    parts: InnerParts<K, V>,
    entry: Entry<K, V>,
    shift: u32,
) -> InsertOutcome<K, V>
where
    K: Hash + Eq + Clone,
    V: Hash + Clone,
    S: ChampStore<K, V>,
{
    let frag = node::fragment(entry.route_hash, shift);
    let bit = node::mask(frag);
    let data_len = usize::try_from(parts.data_map.count_ones())
        .expect("a 32-bit population count is at most 32 and fits usize");
    let children_len = usize::try_from(parts.node_map.count_ones())
        .expect("a 32-bit population count is at most 32 and fits usize");
    debug_assert_eq!(parts.data.len(), data_len, "data bitmap/block mismatch");
    debug_assert_eq!(
        parts.children.len(),
        children_len,
        "node bitmap/block mismatch"
    );
    let layout = InnerInsertLayout {
        idx,
        parts,
        bit,
        shift,
    };

    if parts.data_map & bit != 0 {
        let pos = node::index(parts.data_map, bit);
        let existing_idx = node::block_index(parts.data, pos);
        let route_hash_matches = store.get_entry(existing_idx).route_hash == entry.route_hash;
        store.tracer_mut().read_entry();
        let existing_key_eq = route_hash_matches && {
            store.tracer_mut().compare_key();
            store.get_entry(existing_idx).key == entry.key
        };

        if existing_key_eq {
            replace_inline_entry(store, layout, pos, entry)
        } else {
            split_inline_entry(store, layout, pos, entry)
        }
    } else if parts.node_map & bit != 0 {
        insert_into_child(store, layout, entry)
    } else {
        insert_inline_entry(store, layout, entry)
    }
}

/// Replaces the value of the matching inline key.
fn replace_inline_entry<K, V, S>(
    store: &mut S,
    layout: InnerInsertLayout<K, V>,
    pos: usize,
    entry: Entry<K, V>,
) -> InsertOutcome<K, V>
where
    K: Clone,
    V: Clone,
    S: ChampStore<K, V>,
{
    let parts = layout.parts;
    store.tracer_mut().clone_value();
    let (old_contrib, old_value) = {
        let old = store.get_entry(node::block_index(parts.data, pos));
        (old.contribution, old.value.clone())
    };
    let delta = entry.contribution.wrapping_sub(old_contrib);
    let data = replace_entry(store, parts.data, pos, entry);
    debug_assert!(
        parts.data_map & parts.node_map == 0,
        "inner node bitmaps must be disjoint (data_map & node_map == 0)"
    );
    let node = store.patch_node(
        layout.idx,
        Node::Inner {
            data_map: parts.data_map,
            node_map: parts.node_map,
            data,
            children: parts.children,
            adhash: parts.adhash.wrapping_add(delta),
        },
    );
    InsertOutcome {
        node,
        adhash_delta: delta,
        old_value: Some(old_value),
    }
}

/// Replaces a conflicting inline entry with a child subtree holding both keys.
fn split_inline_entry<K, V, S>(
    store: &mut S,
    layout: InnerInsertLayout<K, V>,
    pos: usize,
    entry: Entry<K, V>,
) -> InsertOutcome<K, V>
where
    K: Hash + Clone,
    V: Hash + Clone,
    S: ChampStore<K, V>,
{
    let parts = layout.parts;
    let existing = clone_entry(store, node::block_index(parts.data, pos));
    let new_contrib = entry.contribution;
    let subtree = create_subtree(store, existing, entry, node::next_shift(layout.shift));

    let new_data_map = parts.data_map & !layout.bit;
    let new_node_map = node::with_disjoint_bit(parts.node_map, layout.bit);
    let child_pos = node::index(new_node_map, layout.bit);
    let entries = entries_removing(store, parts.data, pos);
    let children = children_inserting(store, parts.children, child_pos, subtree);
    let new_data = store.alloc_entries(entries);
    let new_children = store.alloc_children(children);
    {
        let t = store.tracer_mut();
        t.copy_entry_block();
        t.copy_child_block();
    }
    debug_assert!(
        new_data_map & new_node_map == 0,
        "inner node bitmaps must be disjoint (data_map & node_map == 0)"
    );
    let node = store.patch_node(
        layout.idx,
        Node::Inner {
            data_map: new_data_map,
            node_map: new_node_map,
            data: new_data,
            children: new_children,
            adhash: parts.adhash.wrapping_add(new_contrib),
        },
    );
    InsertOutcome {
        node,
        adhash_delta: new_contrib,
        old_value: None,
    }
}

/// Recurses into an existing child and re-points exactly its pointer when
/// the child moved.
fn insert_into_child<K, V, S>(
    store: &mut S,
    layout: InnerInsertLayout<K, V>,
    entry: Entry<K, V>,
) -> InsertOutcome<K, V>
where
    K: Hash + Eq + Clone,
    V: Hash + Clone,
    S: ChampStore<K, V>,
{
    let parts = layout.parts;
    let child_pos = node::index(parts.node_map, layout.bit);
    let old_child = *store.get_child(node::block_index(parts.children, child_pos));
    store.tracer_mut().read_child();
    let outcome = insert_recursive(store, old_child, entry, node::next_shift(layout.shift));
    let children = if outcome.node == old_child {
        parts.children
    } else {
        replace_child(store, parts.children, child_pos, outcome.node)
    };
    debug_assert!(
        parts.data_map & parts.node_map == 0,
        "inner node bitmaps must be disjoint (data_map & node_map == 0)"
    );
    let node = store.patch_node(
        layout.idx,
        Node::Inner {
            data_map: parts.data_map,
            node_map: parts.node_map,
            data: parts.data,
            children,
            adhash: parts.adhash.wrapping_add(outcome.adhash_delta),
        },
    );
    InsertOutcome {
        node,
        adhash_delta: outcome.adhash_delta,
        old_value: outcome.old_value,
    }
}

/// Adds a new inline entry at an unoccupied fragment.
fn insert_inline_entry<K, V, S>(
    store: &mut S,
    layout: InnerInsertLayout<K, V>,
    entry: Entry<K, V>,
) -> InsertOutcome<K, V>
where
    K: Clone,
    V: Clone,
    S: ChampStore<K, V>,
{
    let parts = layout.parts;
    let new_data_map = node::with_disjoint_bit(parts.data_map, layout.bit);
    let insert_at = node::index(new_data_map, layout.bit);
    let new_contrib = entry.contribution;
    let entries = entries_inserting(store, parts.data, insert_at, entry);
    let new_data = store.alloc_entries(entries);
    store.tracer_mut().copy_entry_block();
    debug_assert!(
        new_data_map & parts.node_map == 0,
        "inner node bitmaps must be disjoint (data_map & node_map == 0)"
    );
    let node = store.patch_node(
        layout.idx,
        Node::Inner {
            data_map: new_data_map,
            node_map: parts.node_map,
            data: new_data,
            children: parts.children,
            adhash: parts.adhash.wrapping_add(new_contrib),
        },
    );
    InsertOutcome {
        node,
        adhash_delta: new_contrib,
        old_value: None,
    }
}
