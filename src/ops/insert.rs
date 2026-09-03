//! Insertion operation — COW path-copy insert with `AdHash` maintenance.

use std::cmp::Ordering;
use std::hash::Hash;

use safe_bump::{Block, Idx};

use crate::adhash;
use crate::node::{self, Entry, Node};
use crate::store::ChampStore;

/// Outcome of a recursive insert.
pub struct InsertOutcome<K, V> {
    /// Index of the new (COW-copied) root of the modified subtree.
    pub node: Idx<Node<K, V>>,
    /// Wrapping `AdHash` delta to add to the parent's adhash.
    pub adhash_delta: u64,
    /// Previous value if the key already existed (`Some(old)`), or `None` if newly inserted.
    pub old_value: Option<V>,
}

/// Outcome of a root-level insert.
pub struct RootInsertOutcome<K, V> {
    /// New root node; freshly created when the map was empty.
    pub node: Idx<Node<K, V>>,
    /// Wrapping `AdHash` delta to add to the map's adhash.
    pub adhash_delta: u64,
    /// Previous value if the key already existed (`Some(old)`), or `None` if newly inserted.
    pub old_value: Option<V>,
}

/// Field copy of an inner node taken before COW rebuilding.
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
    let key_hashes = adhash::observe_key(&key);
    let route_hash = key_hashes.route_hash;
    store.tracer_mut().hash_key();
    let value_fingerprint = adhash::value_fingerprint(&value);
    store.tracer_mut().hash_value();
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
///
pub fn insert_root<K, V, S>(
    store: &mut S,
    root: Option<Idx<Node<K, V>>>,
    entry: Entry<K, V>,
) -> RootInsertOutcome<K, V>
where
    K: Hash + Eq + Clone,
    V: Hash + Clone,
    S: ChampStore<K, V>,
{
    let route_hash = entry.route_hash;
    let contribution = entry.contribution;

    if let Some(root) = root {
        let outcome = insert_recursive(store, root, entry, 0);
        RootInsertOutcome {
            node: outcome.node,
            adhash_delta: outcome.adhash_delta,
            old_value: outcome.old_value,
        }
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
        RootInsertOutcome {
            node,
            adhash_delta: contribution,
            old_value: None,
        }
    }
}

/// Inserts `entry` into the subtree rooted at `node_idx` via COW path-copy.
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
        } => insert_into_collision(store, node_hash, entries, adhash, entry),
    }
}

// ---------------------------------------------------------------------------
// Inner node insert
// ---------------------------------------------------------------------------

fn insert_into_inner<K, V, S>(
    store: &mut S,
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
    let layout = InnerInsertLayout { parts, bit, shift };

    if parts.data_map & bit != 0 {
        let pos = node::index(parts.data_map, bit);
        let existing_key_eq = {
            let e = store.get_entry(node::block_index(parts.data, pos));
            e.route_hash == entry.route_hash && e.key == entry.key
        };
        {
            let t = store.tracer_mut();
            t.read_entry();
            t.compare_key();
        }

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
    let (old_contrib, old_value) = {
        let old = store.get_entry(node::block_index(parts.data, pos));
        (old.contribution, old.value.clone())
    };
    let delta = entry.contribution.wrapping_sub(old_contrib);
    let entries = build_entries_replacing(store, parts.data, pos, entry);
    let new_data = store.alloc_entries(entries);
    {
        let t = store.tracer_mut();
        t.copy_entry_block();
        t.copy_node();
        t.create_inner_node();
    }
    debug_assert!(
        parts.data_map & parts.node_map == 0,
        "inner node bitmaps must be disjoint (data_map & node_map == 0)"
    );
    let new_node = store.alloc_node(Node::Inner {
        data_map: parts.data_map,
        node_map: parts.node_map,
        data: new_data,
        children: parts.children,
        adhash: parts.adhash.wrapping_add(delta),
    });
    InsertOutcome {
        node: new_node,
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
    store.tracer_mut().create_entry();
    let new_contrib = entry.contribution;
    let subtree = create_subtree(store, existing, entry, node::next_shift(layout.shift));

    let new_data_map = parts.data_map & !layout.bit;
    let new_node_map = node::with_disjoint_bit(parts.node_map, layout.bit);
    let child_pos = node::index(new_node_map, layout.bit);
    let entries = build_entries_removing(store, parts.data, pos);
    let children = build_children_inserting(store, parts.children, child_pos, subtree);
    let new_data = store.alloc_entries(entries);
    let new_children = store.alloc_children(children);
    {
        let t = store.tracer_mut();
        t.copy_entry_block();
        t.copy_child_block();
        t.copy_node();
        t.create_inner_node();
    }
    debug_assert!(
        new_data_map & new_node_map == 0,
        "inner node bitmaps must be disjoint (data_map & node_map == 0)"
    );
    let new_node = store.alloc_node(Node::Inner {
        data_map: new_data_map,
        node_map: new_node_map,
        data: new_data,
        children: new_children,
        adhash: parts.adhash.wrapping_add(new_contrib),
    });
    InsertOutcome {
        node: new_node,
        adhash_delta: new_contrib,
        old_value: None,
    }
}

/// Recurses into an existing child and COW-replaces exactly its pointer.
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
    let children = build_children_replacing(store, parts.children, child_pos, outcome.node);
    let new_children = store.alloc_children(children);
    {
        let t = store.tracer_mut();
        t.copy_child_block();
        t.copy_node();
        t.create_inner_node();
    }
    debug_assert!(
        parts.data_map & parts.node_map == 0,
        "inner node bitmaps must be disjoint (data_map & node_map == 0)"
    );
    let new_node = store.alloc_node(Node::Inner {
        data_map: parts.data_map,
        node_map: parts.node_map,
        data: parts.data,
        children: new_children,
        adhash: parts.adhash.wrapping_add(outcome.adhash_delta),
    });
    InsertOutcome {
        node: new_node,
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
    let entries = build_entries_inserting(store, parts.data, insert_at, entry);
    let new_data = store.alloc_entries(entries);
    {
        let t = store.tracer_mut();
        t.copy_entry_block();
        t.copy_node();
        t.create_inner_node();
    }
    debug_assert!(
        new_data_map & parts.node_map == 0,
        "inner node bitmaps must be disjoint (data_map & node_map == 0)"
    );
    let new_node = store.alloc_node(Node::Inner {
        data_map: new_data_map,
        node_map: parts.node_map,
        data: new_data,
        children: parts.children,
        adhash: parts.adhash.wrapping_add(new_contrib),
    });
    InsertOutcome {
        node: new_node,
        adhash_delta: new_contrib,
        old_value: None,
    }
}

// ---------------------------------------------------------------------------
// Collision node insert
// ---------------------------------------------------------------------------

fn insert_into_collision<K, V, S>(
    store: &mut S,
    node_hash: u64,
    entries_block: Block<Entry<K, V>>,
    adhash: u64,
    entry: Entry<K, V>,
) -> InsertOutcome<K, V>
where
    K: Hash + Eq + Clone,
    V: Hash + Clone,
    S: ChampStore<K, V>,
{
    let len = entries_block.len();

    // Search for existing key.
    for i in 0..len {
        let key_eq = {
            let e = store.get_entry(node::block_index(entries_block, i));
            e.key == entry.key
        };
        {
            let t = store.tracer_mut();
            t.read_entry();
            t.compare_key();
        }
        if key_eq {
            let (old_contrib, old_val) = {
                let e = store.get_entry(node::block_index(entries_block, i));
                (e.contribution, e.value.clone())
            };
            let delta = entry.contribution.wrapping_sub(old_contrib);
            let replacement = build_entries_replacing(store, entries_block, i, entry);
            let new_entries = store.alloc_entries(replacement);
            {
                let t = store.tracer_mut();
                t.copy_entry_block();
                t.copy_node();
                t.create_collision_node();
            }
            let new_node = store.alloc_node(Node::Collision {
                route_hash: node_hash,
                entries: new_entries,
                adhash: adhash.wrapping_add(delta),
            });
            return InsertOutcome {
                node: new_node,
                adhash_delta: delta,
                old_value: Some(old_val),
            };
        }
    }

    // Key not found → append.
    let new_contrib = entry.contribution;
    let _new_len = len
        .checked_add(1)
        .and_then(|value| u32::try_from(value).ok())
        .expect("collision node length exceeds u32 capacity");
    let mut entries = Vec::with_capacity(len + 1);
    for i in 0..len {
        entries.push(clone_entry(store, node::block_index(entries_block, i)));
        store.tracer_mut().create_entry();
    }
    entries.push(entry);
    let new_entries = store.alloc_entries(entries);
    {
        let t = store.tracer_mut();
        t.copy_entry_block();
        t.copy_node();
        t.create_collision_node();
    }
    let new_node = store.alloc_node(Node::Collision {
        route_hash: node_hash,
        entries: new_entries,
        adhash: adhash.wrapping_add(new_contrib),
    });
    InsertOutcome {
        node: new_node,
        adhash_delta: new_contrib,
        old_value: None,
    }
}

// ---------------------------------------------------------------------------
// Batch subtree creation
// ---------------------------------------------------------------------------

/// Creates a subtree from two entries that collide at the current depth.
///
/// Recursively descends until hash fragments differ, or creates a collision
/// node at `MAX_SHIFT`.
fn create_subtree<K, V, S>(
    store: &mut S,
    e1: Entry<K, V>,
    e2: Entry<K, V>,
    shift: u32,
) -> Idx<Node<K, V>>
where
    K: Hash + Clone,
    V: Hash + Clone,
    S: ChampStore<K, V>,
{
    store.tracer_mut().visit_node();
    if shift > node::MAX_SHIFT {
        assert_eq!(
            e1.route_hash, e2.route_hash,
            "terminal collision nodes require one shared full hash"
        );
        let route_hash = e1.route_hash;
        let c1 = e1.contribution;
        let c2 = e2.contribution;
        let entries = store.alloc_entries([e1, e2]);
        store.tracer_mut().create_collision_node();
        return store.alloc_node(Node::Collision {
            route_hash,
            entries,
            adhash: c1.wrapping_add(c2),
        });
    }

    let f1 = node::fragment(e1.route_hash, shift);
    let f2 = node::fragment(e2.route_hash, shift);

    let c1 = e1.contribution;
    let c2 = e2.contribution;
    let entries = match f1.cmp(&f2) {
        Ordering::Equal => {
            let child = create_subtree(store, e1, e2, node::next_shift(shift));
            let child_adhash = store.get_node(child).adhash();
            store.tracer_mut().read_entry();
            let data = store.alloc_entries([]);
            let children = store.alloc_children([child]);
            store.tracer_mut().create_inner_node();
            return store.alloc_node(Node::Inner {
                data_map: 0,
                node_map: node::mask(f1),
                data,
                children,
                adhash: child_adhash,
            });
        }
        Ordering::Less => [e1, e2],
        Ordering::Greater => [e2, e1],
    };
    let data = store.alloc_entries(entries);
    let children = store.alloc_children([]);
    store.tracer_mut().create_inner_node();
    store.alloc_node(Node::Inner {
        data_map: node::with_disjoint_bit(node::mask(f1), node::mask(f2)),
        node_map: 0,
        data,
        children,
        adhash: c1.wrapping_add(c2),
    })
}

// ---------------------------------------------------------------------------
// Entry / children block builders
// ---------------------------------------------------------------------------

fn clone_entry<K: Clone, V: Clone, S: ChampStore<K, V>>(
    store: &S,
    idx: Idx<Entry<K, V>>,
) -> Entry<K, V> {
    let e = store.get_entry(idx);
    Entry {
        route_hash: e.route_hash,
        key: e.key.clone(),
        value: e.value.clone(),
        contribution: e.contribution,
    }
}

fn build_entries_inserting<K: Clone, V: Clone, S: ChampStore<K, V>>(
    store: &S,
    block: Block<Entry<K, V>>,
    at: usize,
    entry: Entry<K, V>,
) -> Vec<Entry<K, V>> {
    let len = block.len();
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

fn build_entries_replacing<K: Clone, V: Clone, S: ChampStore<K, V>>(
    store: &S,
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

fn build_entries_removing<K: Clone, V: Clone, S: ChampStore<K, V>>(
    store: &S,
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

fn build_children_inserting<K, V, S: ChampStore<K, V>>(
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

fn build_children_replacing<K, V, S: ChampStore<K, V>>(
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
    let after = at.checked_add(1).expect("valid child position plus one");
    for i in after..len {
        out.push(*store.get_child(node::block_index(block, i)));
    }
    out
}
