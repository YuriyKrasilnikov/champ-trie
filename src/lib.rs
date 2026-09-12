//! Rewindable hash map based on CHAMP.
//!
//! CHAMP (Compressed Hash-Array Mapped Prefix-tree) is a refined HAMT that
//! keeps a canonical trie shape for hash-distinguished entries. True full-hash
//! collision nodes are structurally canonical modulo collision-entry order.
//!
//! # Key properties
//!
//! - **Canonical CHAMP shape**: same contents = same structure modulo
//!   full-hash collision-entry order
//! - **O(1) content fingerprint**: via incrementally maintained `AdHash`
//!   (non-adversarial setting; see `adhash` module docs for the boundary)
//! - **Rewindable arena storage**: nodes are rewritten in place above the
//!   checkpoint front and copied below it, with checkpoint and release
//!   logarithmic in the checkpoints currently held and a rollback linear in
//!   the checkpoints it discards and the items it truncates. This is not
//!   multi-version persistence: the map holds a single live version and no
//!   cheap `Clone` (yet)
//! - **Zero `unsafe`**: enforced by `#![forbid(unsafe_code)]`
//!
//! # References
//!
//! - Steindorfer & Vinju, 2015 — "Optimizing Hash-Array Mapped Tries
//!   for Fast and Lean Immutable JVM Collections", OOPSLA 2015
//! - Bagwell, 2001 — "Ideal Hash Trees"

#![forbid(unsafe_code)]
#![deny(missing_docs)]
#![expect(
    clippy::module_name_repetitions,
    reason = "public types deliberately repeat their module name for clarity in the flattened API"
)]

use std::fmt;

use safe_bump::Idx;

pub mod adhash;
pub mod iter;
mod node;
mod store;

mod arena;
mod checkpoint_error;
mod map;
mod map_sync;
mod memory;
mod ops;
mod policy;
mod registry;

#[cfg(test)]
mod tests;

pub use checkpoint_error::{ChampCheckpointError, CheckpointArena};
pub use map::ChampMap;
pub use map_sync::ChampMapSync;
pub use memory::{ArenaCounts, BufferCounts, CheckpointCounts, MemoryReport, ScratchCounts};
pub use policy::MemoryPolicy;

/// Saved map state for rollback.
///
/// Created by [`ChampMap::checkpoint`]. The operation is also available on
/// [`ChampMapSync`] through its
/// transparent compatibility dereference. Restoring via `rollback` discards
/// all changes made after the checkpoint.
///
/// A checkpoint holds no key or value: it names a prefix of the map's
/// storage and the root, length and fingerprint at that moment. Clones share
/// one registration in the map; the map counts the checkpoint as live until
/// the last clone is applied or dropped. Because it holds no key or value,
/// a checkpoint may outlive the data its map's keys or values borrow:
///
/// ```
/// use champ_trie::ChampMap;
///
/// let _checkpoint;
/// let key = String::from("key");
/// let mut map: ChampMap<&str, u64> = ChampMap::new();
/// map.insert(key.as_str(), 1);
/// _checkpoint = map.checkpoint();
/// // `map` is dropped first, then `key`, and the checkpoint last.
/// ```
///
/// ```
/// use champ_trie::ChampMap;
///
/// let _checkpoint;
/// let value = String::from("value");
/// let mut map: ChampMap<u64, &str> = ChampMap::new();
/// map.insert(1, value.as_str());
/// _checkpoint = map.checkpoint();
/// ```
pub struct ChampCheckpoint<K, V> {
    store: store::StoreCheckpoint<K, V>,
    root: Option<Idx<node::Node<K, V>>>,
    size: usize,
    adhash: u64,
    registration: registry::Registration,
}

impl<K, V> Clone for ChampCheckpoint<K, V> {
    fn clone(&self) -> Self {
        Self {
            store: self.store,
            root: self.root,
            size: self.size,
            adhash: self.adhash,
            registration: self.registration.clone(),
        }
    }
}

impl<K, V> fmt::Debug for ChampCheckpoint<K, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ChampCheckpoint")
            .field("size", &self.size)
            .field("adhash", &self.adhash)
            .finish_non_exhaustive()
    }
}
