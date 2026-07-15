//! Test-only byte encoding of a live CHAMP tree.
//!
//! The encoding records node tags, bitmaps, routed hashes, and content
//! fingerprints while ignoring arena indices and unreachable allocations.
//! Collision entries are sorted before encoding so insertion history does not
//! change the result. The standard hasher is not stable across Rust releases,
//! so these bytes are only suitable for comparisons inside the test suite.

use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

use safe_bump::Idx;

use crate::adhash;
use crate::node::{self, Node};
use crate::store::ChampStore;

const TAG_EMPTY: u8 = 0x00;
const TAG_INNER: u8 = 0x01;
const TAG_COLLISION: u8 = 0x02;

trait ByteSink {
    fn put(&mut self, bytes: &[u8]);
}

impl ByteSink for Vec<u8> {
    fn put(&mut self, bytes: &[u8]) {
        self.extend_from_slice(bytes);
    }
}

impl ByteSink for DefaultHasher {
    fn put(&mut self, bytes: &[u8]) {
        Hasher::write(self, bytes);
    }
}

/// Encodes the current live tree for exact test comparisons.
#[must_use]
pub fn structural_bytes<K, V, S>(store: &S, root: Option<Idx<Node<K, V>>>) -> Vec<u8>
where
    K: Hash,
    V: Hash,
    S: ChampStore<K, V>,
{
    let mut out = Vec::new();
    write_structure(store, root, &mut out);
    out
}

/// Hashes the same byte encoding without first allocating a vector.
#[must_use]
pub fn structural_digest<K, V, S>(store: &S, root: Option<Idx<Node<K, V>>>) -> u64
where
    K: Hash,
    V: Hash,
    S: ChampStore<K, V>,
{
    let mut hasher = DefaultHasher::new();
    write_structure(store, root, &mut hasher);
    hasher.finish()
}

fn write_structure<K, V, S, B>(store: &S, root: Option<Idx<Node<K, V>>>, out: &mut B)
where
    K: Hash,
    V: Hash,
    S: ChampStore<K, V>,
    B: ByteSink,
{
    match root {
        None => out.put(&[TAG_EMPTY]),
        Some(idx) => write_node(store, idx, out),
    }
}

fn write_node<K, V, S, B>(store: &S, idx: Idx<Node<K, V>>, out: &mut B)
where
    K: Hash,
    V: Hash,
    S: ChampStore<K, V>,
    B: ByteSink,
{
    match *store.get_node(idx) {
        Node::Inner {
            data_map,
            node_map,
            data,
            children,
            ..
        } => {
            out.put(&[TAG_INNER]);
            out.put(&data_map.to_le_bytes());
            out.put(&node_map.to_le_bytes());

            let data_len = usize::try_from(data_map.count_ones())
                .expect("a 32-bit population count fits usize");
            for offset in 0..data_len {
                let entry = store.get_entry(node::block_index(data, offset));
                out.put(&entry.route_hash.to_le_bytes());
                out.put(&adhash::key_fingerprint(&entry.key).to_le_bytes());
                out.put(&adhash::value_fingerprint(&entry.value).to_le_bytes());
            }

            let child_len = usize::try_from(node_map.count_ones())
                .expect("a 32-bit population count fits usize");
            for offset in 0..child_len {
                let child = *store.get_child(node::block_index(children, offset));
                write_node(store, child, out);
            }
        }
        Node::Collision {
            route_hash,
            entries,
            ..
        } => {
            out.put(&[TAG_COLLISION]);
            out.put(&route_hash.to_le_bytes());
            let entry_len = u32::try_from(entries.len())
                .expect("collision node length exceeds the encoded u32 range");
            out.put(&entry_len.to_le_bytes());

            let mut units: Vec<(u64, u64)> = (0..entries.len())
                .map(|offset| {
                    let entry = store.get_entry(node::block_index(entries, offset));
                    (
                        adhash::key_fingerprint(&entry.key),
                        adhash::value_fingerprint(&entry.value),
                    )
                })
                .collect();
            units.sort_unstable();
            for (key_fingerprint, value_fingerprint) in units {
                out.put(&key_fingerprint.to_le_bytes());
                out.put(&value_fingerprint.to_le_bytes());
            }
        }
    }
}
