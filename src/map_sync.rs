//! A newtype over [`ChampMap`], with its own name for code that needs a
//! distinct concrete type in signatures, fields or trait impls.

use std::fmt;
use std::hash::{Hash, Hasher};
use std::ops::{self, Deref, DerefMut};

use crate::ChampMap;
use crate::iter::Iter;
use crate::policy::MemoryPolicy;

/// A newtype over [`ChampMap`] with its own name, for a distinct concrete
/// type.
///
/// This transparent newtype gives `ChampMapSync<K, V>` its own name, distinct
/// from [`ChampMap`], for code that needs a concrete type to reference in
/// signatures, fields or trait impls. All instance operations dereference to
/// one [`ChampMap`] implementation and one arena backend; the facade adds no
/// storage, algorithm, synchronization primitive, or mutation semantics of
/// its own.
///
/// Both types are `Send` and `Sync` automatically when `K` and `V` carry the
/// corresponding auto-traits. Mutation still requires `&mut self`; there is no
/// shared-reference writer, lock-free writer, or wait-free writer.
///
/// ```compile_fail
/// use champ_trie::ChampMapSync;
/// use std::sync::Arc;
/// use std::thread;
///
/// let map: Arc<ChampMapSync<u64, u64>> = Arc::new(ChampMapSync::new());
/// let left = Arc::clone(&map);
/// let right = Arc::clone(&map);
///
/// let a = thread::spawn(move || left.insert(1, 10));
/// let b = thread::spawn(move || right.insert(2, 20));
/// a.join().unwrap();
/// b.join().unwrap();
/// ```
#[repr(transparent)]
pub struct ChampMapSync<K, V>(ChampMap<K, V>);

impl<K, V> ChampMapSync<K, V> {
    /// Creates an empty map.
    #[must_use]
    pub const fn new() -> Self {
        Self(ChampMap::new())
    }

    /// Creates an empty map governed by `policy` instead of the default.
    #[must_use]
    pub const fn with_policy(policy: MemoryPolicy) -> Self {
        Self(ChampMap::with_policy(policy))
    }
}

impl<K: Hash + Eq + Clone, V: Hash + Clone> ChampMapSync<K, V> {
    /// Builds a map directly from an iterator without repeated COW inserts.
    ///
    /// Duplicate keys keep their first structural position and the last
    /// key-value representation wins.
    ///
    /// # Panics
    ///
    /// Panics if more than `u32::MAX` of the keys it is given share one
    /// 64-bit hash, which is past what a full-hash collision bucket can
    /// hold. Preparation sees every one of those keys and raises it before
    /// any storage is written.
    #[must_use]
    pub fn build_from_iter<I>(iter: I) -> Self
    where
        I: IntoIterator<Item = (K, V)>,
    {
        Self(ChampMap::build_from_iter(iter))
    }
}

impl<K, V> Deref for ChampMapSync<K, V> {
    type Target = ChampMap<K, V>;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<K, V> DerefMut for ChampMapSync<K, V> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl<K, V> Default for ChampMapSync<K, V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K, V> fmt::Debug for ChampMapSync<K, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ChampMapSync")
            .field("len", &self.len())
            .field("adhash", &format_args!("{:#018x}", self.adhash()))
            .finish_non_exhaustive()
    }
}

/// Compares the two maps underneath by content: same length and every key
/// of one mapped to an equal value in the other, independent of insertion
/// order or checkpoint history.
impl<K: Hash + Eq, V: Hash + Eq> PartialEq for ChampMapSync<K, V> {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

/// `V: Eq` makes value comparison itself an equivalence relation, so content
/// equality over `ChampMapSync` is reflexive, symmetric and transitive.
impl<K: Hash + Eq, V: Hash + Eq> Eq for ChampMapSync<K, V> {}

/// Hashes the same content fingerprint and length as the map underneath, so
/// two maps that compare equal under [`PartialEq`] always hash equally.
impl<K: Hash + Eq, V: Hash + Eq> Hash for ChampMapSync<K, V> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

impl<K: Hash + Eq + Clone, V: Hash + Clone> Extend<(K, V)> for ChampMapSync<K, V> {
    /// Extends the map through [`insert`](ChampMap::insert) for one pair and
    /// [`batch_extend`](ChampMap::batch_extend) for two or more pairs.
    ///
    /// # Panics
    ///
    /// Panics where `batch_extend` does: on more than `u32::MAX` keys
    /// sharing one 64-bit hash.
    fn extend<I: IntoIterator<Item = (K, V)>>(&mut self, iter: I) {
        self.0.extend(iter);
    }
}

impl<K: Hash + Eq + Clone, V: Hash + Clone> FromIterator<(K, V)> for ChampMapSync<K, V> {
    /// Builds a map through
    /// [`build_from_iter`](ChampMapSync::build_from_iter).
    ///
    /// # Panics
    ///
    /// Panics where `build_from_iter` does: on more than `u32::MAX` of the
    /// keys it is given sharing one 64-bit hash.
    fn from_iter<I: IntoIterator<Item = (K, V)>>(iter: I) -> Self {
        Self(ChampMap::build_from_iter(iter))
    }
}

impl<K: Hash + Eq, V> ops::Index<&K> for ChampMapSync<K, V> {
    type Output = V;

    fn index(&self, key: &K) -> &V {
        &self.0[key]
    }
}

impl<'a, K, V> IntoIterator for &'a ChampMapSync<K, V> {
    type Item = (&'a K, &'a V);
    type IntoIter = Iter<'a, K, V>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}
