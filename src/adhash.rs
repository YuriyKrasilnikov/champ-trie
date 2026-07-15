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

use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

/// Hash-stream domain for CHAMP route selection.
const ROUTE_DOMAIN: &[u8] = b"champ-trie/route/v1\0";

/// Hash-stream domain for the key coordinate of a content fingerprint.
const CONTENT_KEY_DOMAIN: &[u8] = b"champ-trie/content-key/v1\0";

/// Hash-stream domain for the value coordinate of a content fingerprint.
const CONTENT_VALUE_DOMAIN: &[u8] = b"champ-trie/content-value/v1\0";

/// Hash-stream domain returned to a user `Hash` implementation that calls
/// `Hasher::finish` while it is still describing a value.
const CONTROL_DOMAIN: &[u8] = b"champ-trie/hash-control/v1\0";

/// First fixed mixing seed.
const SEED_1: u64 = 0x9E37_79B9_7F4A_7C15;

/// Second fixed mixing seed.
const SEED_2: u64 = 0x517C_C1B7_2722_0A95;

fn seeded_hasher(domain: &[u8]) -> DefaultHasher {
    let mut hasher = DefaultHasher::new();
    hasher.write(domain);
    hasher
}

/// One invocation of user `Hash` projected into one or two independent output
/// streams.
///
/// A third control stream supplies `finish()` during the invocation. This
/// matters for arbitrary legal `Hash` implementations that inspect the
/// hasher mid-stream. Every public projection and the paired key observation
/// use this same concrete `Hasher` type: a `Hash` implementation can legally
/// depend on `H`'s type or size, so using a cheaper distinct hasher type for
/// lookup would make an inserted key unreachable. Disabled outputs are absent,
/// preserving the route-only read cost without changing the observable `H`.
struct ProjectionHasher {
    control: DefaultHasher,
    first: Option<DefaultHasher>,
    second: Option<DefaultHasher>,
}

impl ProjectionHasher {
    fn one(domain: &[u8]) -> Self {
        Self {
            control: seeded_hasher(CONTROL_DOMAIN),
            first: Some(seeded_hasher(domain)),
            second: None,
        }
    }

    fn pair(first_domain: &[u8], second_domain: &[u8]) -> Self {
        Self {
            control: seeded_hasher(CONTROL_DOMAIN),
            first: Some(seeded_hasher(first_domain)),
            second: Some(seeded_hasher(second_domain)),
        }
    }

    fn first_output(&self) -> u64 {
        self.first
            .as_ref()
            .expect("every projection has a first output")
            .finish()
    }

    fn second_output(&self) -> u64 {
        self.second
            .as_ref()
            .expect("paired projection has a second output")
            .finish()
    }
}

impl Hasher for ProjectionHasher {
    fn finish(&self) -> u64 {
        self.control.finish()
    }

    fn write(&mut self, bytes: &[u8]) {
        self.control.write(bytes);
        if let Some(first) = &mut self.first {
            first.write(bytes);
        }
        if let Some(second) = &mut self.second {
            second.write(bytes);
        }
    }
}

/// Route and content observations obtained from one invocation of `K::hash`.
pub(crate) struct KeyHashObservation {
    /// Hash used only for CHAMP routing and equality prechecks.
    pub route_hash: u64,
    /// Hash used only as the key coordinate of the content fingerprint.
    pub fingerprint: u64,
}

/// Observes both key hash domains with exactly one invocation of user `Hash`.
#[must_use]
pub(crate) fn observe_key<T: Hash + ?Sized>(key: &T) -> KeyHashObservation {
    let mut hasher = ProjectionHasher::pair(ROUTE_DOMAIN, CONTENT_KEY_DOMAIN);
    key.hash(&mut hasher);
    KeyHashObservation {
        route_hash: hasher.first_output(),
        fingerprint: hasher.second_output(),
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
    let mut hasher = ProjectionHasher::one(ROUTE_DOMAIN);
    value.hash(&mut hasher);
    hasher.first_output()
}

/// Computes the key coordinate of an `AdHash` content fingerprint.
///
/// The domain is disjoint from both routing and value fingerprinting. Equal
/// keys must hash equally by Rust's `Eq`/`Hash` contract.
#[must_use]
pub fn key_fingerprint<T: Hash + ?Sized>(key: &T) -> u64 {
    let mut hasher = ProjectionHasher::one(CONTENT_KEY_DOMAIN);
    key.hash(&mut hasher);
    hasher.first_output()
}

/// Computes the value coordinate of an `AdHash` content fingerprint.
///
/// The domain is disjoint from both routing and key fingerprinting.
#[must_use]
pub fn value_fingerprint<T: Hash + ?Sized>(value: &T) -> u64 {
    let mut hasher = ProjectionHasher::one(CONTENT_VALUE_DOMAIN);
    value.hash(&mut hasher);
    hasher.first_output()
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
