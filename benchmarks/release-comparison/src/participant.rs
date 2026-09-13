//! A uniform benchmark-facing API shared by the three champ-trie map
//! implementations under comparison, so every workload drives all three
//! through one call surface instead of branching on which one it holds.

use std::hash::Hash;

/// One comparable map implementation: a specific champ-trie release's
/// `ChampMap` or `ChampMapSync`.
pub trait Participant<K, V> {
    /// Label distinguishing this participant in bench and raw-pair output.
    const VERSION: &'static str;

    /// Undo token produced by [`checkpoint`](Self::checkpoint) and consumed
    /// by [`rollback`](Self::rollback).
    type Checkpoint;

    /// Builds a map from an iterator of entries.
    fn build<I>(entries: I) -> Self
    where
        I: IntoIterator<Item = (K, V)>;

    /// Merges a batch of entries into an existing map.
    fn extend_batch<I>(&mut self, batch: I)
    where
        I: IntoIterator<Item = (K, V)>;

    /// Saves an undo point for a later rollback.
    fn checkpoint(&self) -> Self::Checkpoint;

    /// Restores a previously saved undo point.
    fn rollback(&mut self, checkpoint: Self::Checkpoint);

    /// Looks up a key's current value.
    fn get(&self, key: &K) -> Option<&V>;

    /// Number of live entries.
    fn len(&self) -> usize;

    /// Whether the map holds no entries.
    fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Content fingerprint of the live entries.
    fn adhash(&self) -> u64;
}

/// Implements [`Participant`] for a `ChampMap`/`ChampMapSync` whose crate
/// exposes `build_from_iter`, `batch_extend`, `checkpoint`, and `rollback`
/// directly — the shape champ-trie 0.3.0 and the candidate share.
///
/// `$host` names the type that actually declares `checkpoint`/`rollback`/
/// `get`/`len`/`adhash` as inherent methods: `$map` itself for `ChampMap`,
/// or `$map`'s `Deref` target for `ChampMapSync` (a transparent facade that
/// reaches those methods only through `Deref`/`DerefMut`, never redeclaring
/// them). Calling through `$host` explicitly, instead of `Self`, avoids
/// resolving to this very trait method — `Self::get` would otherwise name
/// `Participant::get` before Rust's method lookup ever reaches the facade's
/// `Deref` target, recursing forever.
macro_rules! impl_participant_via_batch_api {
    ($map:ty, $host:ty, $checkpoint:ty, $version:literal) => {
        impl<K, V> Participant<K, V> for $map
        where
            K: Hash + Eq + Clone,
            V: Hash + Clone,
        {
            const VERSION: &'static str = $version;
            type Checkpoint = $checkpoint;

            fn build<I>(entries: I) -> Self
            where
                I: IntoIterator<Item = (K, V)>,
            {
                Self::build_from_iter(entries)
            }

            fn extend_batch<I>(&mut self, batch: I)
            where
                I: IntoIterator<Item = (K, V)>,
            {
                self.batch_extend(batch);
            }

            fn checkpoint(&self) -> Self::Checkpoint {
                <$host>::checkpoint(self)
            }

            fn rollback(&mut self, checkpoint: Self::Checkpoint) {
                <$host>::rollback(self, checkpoint);
            }

            fn get(&self, key: &K) -> Option<&V> {
                <$host>::get(self, key)
            }

            fn len(&self) -> usize {
                <$host>::len(self)
            }

            fn adhash(&self) -> u64 {
                <$host>::adhash(self)
            }
        }
    };
}

/// Implements [`Participant`] for a `ChampMap`/`ChampMapSync` whose crate
/// predates `build_from_iter`/`batch_extend` and offers only the standard
/// `FromIterator`/`Extend` traits — champ-trie 0.2.0's shape. `checkpoint`
/// and `rollback` are already its own API and need no emulation.
macro_rules! impl_participant_via_std_traits {
    ($map:ty, $checkpoint:ty, $version:literal) => {
        impl<K, V> Participant<K, V> for $map
        where
            K: Hash + Eq + Clone,
            V: Hash + Clone,
        {
            const VERSION: &'static str = $version;
            type Checkpoint = $checkpoint;

            fn build<I>(entries: I) -> Self
            where
                I: IntoIterator<Item = (K, V)>,
            {
                Self::from_iter(entries)
            }

            fn extend_batch<I>(&mut self, batch: I)
            where
                I: IntoIterator<Item = (K, V)>,
            {
                Extend::extend(self, batch);
            }

            fn checkpoint(&self) -> Self::Checkpoint {
                Self::checkpoint(self)
            }

            fn rollback(&mut self, checkpoint: Self::Checkpoint) {
                Self::rollback(self, checkpoint);
            }

            fn get(&self, key: &K) -> Option<&V> {
                Self::get(self, key)
            }

            fn len(&self) -> usize {
                Self::len(self)
            }

            fn adhash(&self) -> u64 {
                Self::adhash(self)
            }
        }
    };
}

impl_participant_via_std_traits!(
    champ_trie_v2::ChampMap<K, V>,
    champ_trie_v2::ChampCheckpoint<K, V>,
    "v0.2.0"
);
impl_participant_via_std_traits!(
    champ_trie_v2::ChampMapSync<K, V>,
    champ_trie_v2::ChampCheckpoint<K, V>,
    "v0.2.0"
);

impl_participant_via_batch_api!(
    champ_trie_v3::ChampMap<K, V>,
    champ_trie_v3::ChampMap<K, V>,
    champ_trie_v3::ChampCheckpoint<K, V>,
    "v0.3.0"
);
impl_participant_via_batch_api!(
    champ_trie_v3::ChampMapSync<K, V>,
    champ_trie_v3::ChampMap<K, V>,
    champ_trie_v3::ChampCheckpoint<K, V>,
    "v0.3.0"
);

impl_participant_via_batch_api!(
    champ_trie_current::ChampMap<K, V>,
    champ_trie_current::ChampMap<K, V>,
    champ_trie_current::ChampCheckpoint<K, V>,
    "candidate"
);
impl_participant_via_batch_api!(
    champ_trie_current::ChampMapSync<K, V>,
    champ_trie_current::ChampMap<K, V>,
    champ_trie_current::ChampCheckpoint<K, V>,
    "candidate"
);

/// Concrete participant aliases shared by the Criterion harness and the raw
/// paired runner, so both name the same six types the same way.
pub type V2Map<K, V> = champ_trie_v2::ChampMap<K, V>;
pub type V2Sync<K, V> = champ_trie_v2::ChampMapSync<K, V>;
pub type V3Map<K, V> = champ_trie_v3::ChampMap<K, V>;
pub type V3Sync<K, V> = champ_trie_v3::ChampMapSync<K, V>;
pub type CandidateMap<K, V> = champ_trie_current::ChampMap<K, V>;
pub type CandidateSync<K, V> = champ_trie_current::ChampMapSync<K, V>;

#[cfg(test)]
mod tests {
    use super::Participant;

    fn build_get_extend_roundtrip<P>()
    where
        P: Participant<u64, u64>,
    {
        let mut map = P::build([(1_u64, 10_u64), (2, 20)]);
        assert_eq!(map.len(), 2);
        assert_eq!(map.get(&1), Some(&10));

        let checkpoint = map.checkpoint();
        map.extend_batch([(3_u64, 30_u64)]);
        assert_eq!(map.len(), 3);

        map.rollback(checkpoint);
        assert_eq!(map.len(), 2);
        assert_eq!(map.get(&3), None);
    }

    #[test]
    fn every_participant_implements_the_same_surface() {
        build_get_extend_roundtrip::<champ_trie_v2::ChampMap<u64, u64>>();
        build_get_extend_roundtrip::<champ_trie_v2::ChampMapSync<u64, u64>>();
        build_get_extend_roundtrip::<champ_trie_v3::ChampMap<u64, u64>>();
        build_get_extend_roundtrip::<champ_trie_v3::ChampMapSync<u64, u64>>();
        build_get_extend_roundtrip::<champ_trie_current::ChampMap<u64, u64>>();
        build_get_extend_roundtrip::<champ_trie_current::ChampMapSync<u64, u64>>();
    }

    #[test]
    fn version_labels_are_distinct_per_baseline() {
        assert_eq!(
            <champ_trie_v2::ChampMap<u64, u64> as Participant<u64, u64>>::VERSION,
            "v0.2.0"
        );
        assert_eq!(
            <champ_trie_v3::ChampMap<u64, u64> as Participant<u64, u64>>::VERSION,
            "v0.3.0"
        );
        assert_eq!(
            <champ_trie_current::ChampMap<u64, u64> as Participant<u64, u64>>::VERSION,
            "candidate"
        );
    }
}
