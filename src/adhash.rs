//! `AdHash` — incremental multiset hash.
//!
//! Each stored entry contributes a stable 64-bit value. Insertion adds that
//! contribution, replacement swaps it, and removal subtracts it. The result
//! is independent of insertion order and can be updated without walking the
//! whole trie.
//!
//! This is an unkeyed, non-cryptographic fingerprint. Equality is only a fast
//! precheck; callers that need certainty must compare entries. Key routing,
//! key content, and value content use separate hash-stream domains so one
//! user `Hash` call can safely feed the required outputs.
//!
//! # Fingerprint definition
//!
//! Every domain (route, content-key, content-value) is derived from exactly
//! one raw [`DefaultHasher`] observation of the value being hashed — there is
//! no per-domain `Hasher` instance and no domain-prefix bytes fed to the user
//! `Hash` implementation. The raw 64-bit output is combined with a
//! domain-specific odd constant by XOR and then run through `mix64`, a
//! fixed full-avalanche finalizer. `mix64` is a bijection on `u64`, so
//! distinct domain constants always produce distinct fingerprints from the
//! same raw hash, even when two domains happen to observe an identical byte
//! stream (for example `K = V` and a key equal to its own value).
//!
//! This replaces an earlier, unpublished draft that seeded a separate
//! `DefaultHasher` per domain with a byte-string prefix (up to five hasher
//! instances per insert). That draft was never released, so no compatibility
//! promise is broken by redefining `route_hash`, `key_fingerprint`, and
//! `value_fingerprint`: the published `champ-trie` 0.2.0 exposed only an
//! undifferentiated [`std::hash::Hash`] projection (no route/content-key
//! split) and did not name any of these three functions. [`entry_adhash`]'s
//! formula and mixing seeds, which 0.2.0 *did* publish, are unchanged here.
//!
//! `DefaultHasher` is not stable across Rust releases, so none of these
//! fingerprints are a cross-toolchain persistence format.
//!
//! [`DefaultHasher`]: std::collections::hash_map::DefaultHasher

use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

/// Domain separation constant for CHAMP route selection.
const ROUTE_DOMAIN: u64 = 0x9E37_79B1_85EB_CA87;

/// Domain separation constant for the key coordinate of a content fingerprint.
const CONTENT_KEY_DOMAIN: u64 = 0xC2B2_AE3D_27D4_EB4F;

/// Domain separation constant for the value coordinate of a content fingerprint.
const CONTENT_VALUE_DOMAIN: u64 = 0x1656_67B1_9E37_79F9;

/// First fixed mixing seed used by [`entry_adhash`].
const SEED_1: u64 = 0x9E37_79B9_7F4A_7C15;

/// Second fixed mixing seed used by [`entry_adhash`].
const SEED_2: u64 = 0x517C_C1B7_2722_0A95;

/// Full-avalanche 64-bit finalizer (the `fmix64` step from `MurmurHash3`).
///
/// Bijective on `u64`: every input maps to a distinct output. `XOR`-ing a raw
/// hash with a domain constant before mixing therefore keeps domains
/// pairwise disjoint (`x ^ a != x ^ b` for `a != b`, and a bijection cannot
/// collapse that inequality) without a second `Hasher` pass over the input.
const fn mix64(mut x: u64) -> u64 {
    x ^= x >> 33;
    x = x.wrapping_mul(0xFF51_AFD7_ED55_8CCD);
    x ^= x >> 33;
    x = x.wrapping_mul(0xC4CE_B9FE_1A85_EC53);
    x ^= x >> 33;
    x
}

/// Route and content observations obtained from one invocation of `K::hash`.
pub(crate) struct KeyHashObservation {
    /// Hash used only for CHAMP routing and equality prechecks.
    pub route_hash: u64,
    /// Hash used only as the key coordinate of the content fingerprint.
    pub fingerprint: u64,
}

/// Observes both key hash domains with exactly one invocation of user `Hash`.
///
/// A single [`DefaultHasher`] records every byte the key's `Hash`
/// implementation writes; both outputs are pure post-hoc mixes of that one
/// raw result, so mid-stream `Hasher::finish` calls made by an unusual `Hash`
/// implementation observe the same value here as in a lone [`route_hash`] or
/// [`key_fingerprint`] call over the same key, keeping insert and lookup
/// routing consistent.
#[must_use]
pub(crate) fn observe_key<T: Hash + ?Sized>(key: &T) -> KeyHashObservation {
    let mut hasher = DefaultHasher::new();
    key.hash(&mut hasher);
    let raw = hasher.finish();
    KeyHashObservation {
        route_hash: mix64(raw ^ ROUTE_DOMAIN),
        fingerprint: mix64(raw ^ CONTENT_KEY_DOMAIN),
    }
}

/// Computes the 64-bit route hash used to choose CHAMP fragments.
///
/// This observation controls tree shape and lookup only. It is deliberately
/// distinct from the two content-fingerprint projections, so changing a route
/// policy cannot silently redefine map content. `DefaultHasher` is not stable
/// across Rust releases, so route hashes and canonical shape are not a
/// cross-toolchain persistence format.
#[must_use]
pub fn route_hash<T: Hash + ?Sized>(value: &T) -> u64 {
    let mut hasher = DefaultHasher::new();
    value.hash(&mut hasher);
    mix64(hasher.finish() ^ ROUTE_DOMAIN)
}

/// Computes the key coordinate of an `AdHash` content fingerprint.
///
/// The domain is disjoint from both routing and value fingerprinting. Equal
/// keys must hash equally by Rust's `Eq`/`Hash` contract.
#[must_use]
pub fn key_fingerprint<T: Hash + ?Sized>(key: &T) -> u64 {
    let mut hasher = DefaultHasher::new();
    key.hash(&mut hasher);
    mix64(hasher.finish() ^ CONTENT_KEY_DOMAIN)
}

/// Computes the value coordinate of an `AdHash` content fingerprint.
///
/// The domain is disjoint from both routing and key fingerprinting.
#[must_use]
pub fn value_fingerprint<T: Hash + ?Sized>(value: &T) -> u64 {
    let mut hasher = DefaultHasher::new();
    value.hash(&mut hasher);
    mix64(hasher.finish() ^ CONTENT_VALUE_DOMAIN)
}

/// Computes the `AdHash` contribution of a single entry.
///
/// A map snapshots this value into the entry at insert or replace time and
/// subtracts the stored amount on removal or replacement, so its running
/// `AdHash` follows the key-value multiset as of the last store — it does not
/// re-derive the contribution from a value that was mutated in place afterwards.
#[must_use]
pub const fn entry_adhash(key_fingerprint: u64, value_fingerprint: u64) -> u64 {
    key_fingerprint.wrapping_mul(SEED_1) ^ value_fingerprint.wrapping_mul(SEED_2)
}
