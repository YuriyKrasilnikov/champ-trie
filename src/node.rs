//! CHAMP trie node types and bitmap helpers.

use std::fmt;

use safe_bump::{Block, Idx};

/// Bits per trie level (5 → 32-way branching).
pub const BITS_PER_LEVEL: u32 = 5;

/// Maximum bit-shift value (depth 12, last level uses 4 bits).
pub const MAX_SHIFT: u32 = 60;

/// Fragment positions one inner node's bitmaps name between them, and so the
/// most inline entries or children a single node can hold.
pub const NODE_WIDTH: usize = 1 << BITS_PER_LEVEL;

/// Inline entry storing a key-value pair with its precomputed route hash.
pub struct Entry<K, V> {
    /// Precomputed 64-bit route hash of the key.
    pub route_hash: u64,
    /// The key.
    pub key: K,
    /// The value.
    pub value: V,
    /// `AdHash` contribution captured when the value was stored:
    /// `entry_adhash(key_fingerprint(&key), value_fingerprint(&value))` as of
    /// the last insert or replace.
    ///
    /// The map's `AdHash` is the wrapping sum of the live entries' stored
    /// contributions, so it stays fixed under later interior mutation of the
    /// value — removal and replacement subtract this stored amount rather than
    /// re-deriving it from the possibly-mutated value.
    pub contribution: u64,
}

/// CHAMP trie node.
///
/// Two variants maintain the CHAMP shape invariant:
/// - [`Inner`](Self::Inner) — bitmap-compressed node at depth `d < D`
/// - [`Collision`](Self::Collision) — linear node for full 64-bit hash collisions
pub enum Node<K, V> {
    /// Bitmap-compressed inner node.
    ///
    /// Invariant: `data_map & node_map == 0` (disjoint positions).
    Inner {
        /// Bitmap of positions occupied by inline entries.
        data_map: u32,
        /// Bitmap of positions occupied by child subtrees.
        node_map: u32,
        /// Allocation block containing the inline entries in bitmap order.
        data: Block<Entry<K, V>>,
        /// Allocation block containing child pointers in bitmap order.
        children: Block<Idx<Self>>,
        /// `AdHash` of this subtree.
        adhash: u64,
    },
    /// Collision node for keys sharing the same 64-bit route hash.
    ///
    /// Invariant: `entries.len() >= 2`.
    Collision {
        /// The shared 64-bit route hash value.
        route_hash: u64,
        /// Allocation block containing every colliding entry.
        entries: Block<Entry<K, V>>,
        /// `AdHash` of this subtree.
        adhash: u64,
    },
}

// ---------------------------------------------------------------------------
// Bitmap helpers
// ---------------------------------------------------------------------------

/// Extracts the 5-bit hash fragment at the given bit-shift depth.
///
/// # Panics
///
/// Panics when `shift >= 64` instead of relying on profile-dependent shift
/// overflow. Live CHAMP paths use shifts `0..=60`.
#[inline]
#[must_use]
pub fn fragment(hash: u64, shift: u32) -> u32 {
    assert!(shift < 64, "hash fragment shift must be below 64");
    u32::try_from((hash >> shift) & 0x1F)
        .expect("a hash fragment is masked to five bits and fits u32")
}

/// Returns the single-bit mask for the given fragment (0..31).
///
/// # Panics
///
/// Panics when `frag >= 32`.
#[inline]
#[must_use]
pub const fn mask(frag: u32) -> u32 {
    assert!(frag < 32, "CHAMP fragment must be below 32");
    1 << frag
}

/// Adds a one-hot bit that is known to be absent from `bitmap`.
///
/// This is the structural CHAMP operation for moving into a previously empty
/// fragment position.  Keeping the premise here avoids relying on the
/// observational equivalence of OR, XOR, and addition for disjoint bits.
///
/// # Panics
///
/// Panics unless `bit` is one-hot and disjoint from `bitmap`.
#[inline]
#[must_use]
pub const fn with_disjoint_bit(bitmap: u32, bit: u32) -> u32 {
    assert!(
        bit.is_power_of_two(),
        "CHAMP bitmap insertion requires a non-zero one-hot bit"
    );
    assert!(
        bitmap & bit == 0,
        "CHAMP bitmap insertion requires an unoccupied bit"
    );
    let Some(result) = bitmap.checked_add(bit) else {
        panic!("adding a disjoint bitmap bit must fit u32");
    };
    result
}

/// Reorders `hash`'s fragments so that ascending numeric order matches the
/// order [`fragment`] extracts and visits them in: the fragment used at
/// `shift = 0` becomes the most significant bits of the result, the one used
/// at `shift = BITS_PER_LEVEL` the next, and so on down to the deepest live
/// level's four-bit fragment, which becomes the least significant.
///
/// Each fragment keeps its own bit order — only the fragments change places,
/// as whole units — so a fragment's numeric value, and hence the ascending
/// order of same-prefix entries by that fragment, is preserved exactly.
/// Sorting entries by this key therefore groups them by their first-level
/// fragment ascending, then within each group by their second-level fragment
/// ascending, and so on to the last level, all from one ascending sort.
#[inline]
#[must_use]
pub const fn trie_order_key(hash: u64) -> u64 {
    let mut key = 0_u64;
    let mut shift = 0_u32;
    while shift < MAX_SHIFT {
        let chunk = (hash >> shift) & 0x1F;
        let dest = u64::BITS - BITS_PER_LEVEL - shift;
        key |= chunk << dest;
        shift += BITS_PER_LEVEL;
    }
    // The deepest live level's fragment is only four bits wide (64 - 60);
    // shifting it into place needs no further masking.
    key | (hash >> MAX_SHIFT)
}

/// Returns the next recursive CHAMP shift.
///
/// Live inner nodes occur only at five-bit level boundaries `0..=60`; the
/// returned value may be `65`, which is the terminal full-hash-collision
/// sentinel consumed before another fragment extraction.
///
/// # Panics
///
/// Panics unless `shift` is a live CHAMP level boundary.
#[inline]
#[must_use]
pub const fn next_shift(shift: u32) -> u32 {
    assert!(
        shift <= MAX_SHIFT,
        "CHAMP shift exceeds the last live level"
    );
    assert!(
        shift.is_multiple_of(BITS_PER_LEVEL),
        "CHAMP shift must lie on a five-bit level boundary"
    );
    let Some(next) = shift.checked_add(BITS_PER_LEVEL) else {
        panic!("advancing a live CHAMP shift must fit u32");
    };
    next
}

/// Returns the compact index of `bit` within `bitmap`.
///
/// Counts the number of set bits below `bit`.
///
/// # Panics
///
/// Panics unless `bit` is a non-zero one-hot `u32` mask.
#[inline]
#[must_use]
pub fn index(bitmap: u32, bit: u32) -> usize {
    assert!(
        bit.is_power_of_two(),
        "CHAMP bitmap index requires a non-zero one-hot bit"
    );
    usize::try_from((bitmap & (bit - 1)).count_ones())
        .expect("a u32 population count is at most 32 and fits usize")
}

/// Derives an index inside an allocation block.
///
/// # Panics
///
/// Panics when `offset` lies outside the block. Live callers derive their
/// offsets from the corresponding bitmap population count or block length.
#[inline]
#[must_use]
pub fn block_index<T>(block: Block<T>, offset: usize) -> Idx<T> {
    block
        .get(offset)
        .unwrap_or_else(|| panic!("CHAMP block offset {offset} exceeds length {}", block.len()))
}

// ---------------------------------------------------------------------------
// Node accessors
// ---------------------------------------------------------------------------

impl<K, V> Node<K, V> {
    /// Returns the `AdHash` of this node's subtree.
    #[must_use]
    pub const fn adhash(&self) -> u64 {
        match self {
            Self::Inner { adhash, .. } | Self::Collision { adhash, .. } => *adhash,
        }
    }

    /// Returns the number of inline data entries.
    ///
    /// # Panics
    ///
    /// Panics if the target cannot represent a `u32` population count. Every
    /// Rust target supported by this crate can represent the maximum value 32.
    #[cfg(test)]
    #[must_use]
    pub fn data_len(&self) -> usize {
        match self {
            Self::Inner { data_map, .. } => usize::try_from(data_map.count_ones())
                .expect("a u32 population count is at most 32 and fits usize"),
            Self::Collision { entries, .. } => entries.len(),
        }
    }

    /// Returns the number of child subtrees (always 0 for collision nodes).
    ///
    /// # Panics
    ///
    /// Panics if the target cannot represent a 32-bit bitmap population count;
    /// every supported target satisfies this arena invariant.
    #[cfg(test)]
    #[must_use]
    pub fn children_len(&self) -> usize {
        match self {
            Self::Inner { node_map, .. } => usize::try_from(node_map.count_ones())
                .expect("a u32 population count is at most 32 and fits usize"),
            Self::Collision { .. } => 0,
        }
    }

    /// Checks the representation invariant tying bitmaps to bounded blocks.
    #[must_use]
    pub(crate) fn layout_is_valid(&self) -> bool {
        match self {
            Self::Inner {
                data_map,
                node_map,
                data,
                children,
                ..
            } => {
                data_map & node_map == 0
                    && data.len()
                        == usize::try_from(data_map.count_ones())
                            .expect("a u32 population count fits usize")
                    && children.len()
                        == usize::try_from(node_map.count_ones())
                            .expect("a u32 population count fits usize")
            }
            Self::Collision { entries, .. } => entries.len() >= 2,
        }
    }
}

// ---------------------------------------------------------------------------
// Manual trait impls — avoid false `K: Trait, V: Trait` bounds.
// Node contains only indices (Copy) and primitives — no actual K/V data.
// ---------------------------------------------------------------------------

impl<K, V> Clone for Node<K, V> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<K, V> Copy for Node<K, V> {}

impl<K, V> fmt::Debug for Node<K, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Inner {
                data_map,
                node_map,
                adhash,
                ..
            } => f
                .debug_struct("Inner")
                .field("data_map", &format_args!("{data_map:#034b}"))
                .field("node_map", &format_args!("{node_map:#034b}"))
                .field("adhash", adhash)
                .finish(),
            Self::Collision {
                route_hash,
                entries,
                adhash,
                ..
            } => f
                .debug_struct("Collision")
                .field("route_hash", route_hash)
                .field("entries_len", &entries.len())
                .field("adhash", adhash)
                .finish(),
        }
    }
}

#[cfg(test)]
mod domain_tests {
    use super::*;

    #[test]
    fn public_bitmap_helpers_fail_first_outside_their_domains() {
        macro_rules! assert_panics {
            ($label:literal, $expression:expr) => {
                assert!(
                    std::panic::catch_unwind(|| std::hint::black_box($expression)).is_err(),
                    "{} accepted an out-of-domain input",
                    $label,
                );
            };
        }

        assert_eq!(fragment(u64::MAX, 60), 15);
        assert_eq!(mask(31), 1_u32 << 31);
        assert_eq!(with_disjoint_bit(0b0010, 0b1000), 0b1010);
        assert_eq!(with_disjoint_bit(u32::MAX >> 1, 1_u32 << 31), u32::MAX);
        assert_eq!(next_shift(0), 5);
        assert_eq!(next_shift(MAX_SHIFT), 65);
        assert_eq!(index(0b1010, 0b1000), 1);
        assert_panics!("fragment", fragment(0, 64));
        assert_panics!("mask", mask(32));
        assert_panics!("with_disjoint_bit/zero", with_disjoint_bit(0, 0));
        assert_panics!("with_disjoint_bit/multi-bit", with_disjoint_bit(0, 0b11));
        assert_panics!("with_disjoint_bit/occupied", with_disjoint_bit(0b10, 0b10));
        assert_panics!("next_shift/off-level", next_shift(4));
        assert_panics!("next_shift/past-terminal", next_shift(61));
        assert_panics!("index/zero", index(0, 0));
        assert_panics!("index/multi-bit", index(0, 3));
        let mut values = safe_bump::Arena::new();
        let block = values.alloc_block([7_u8, 8]);
        assert_eq!(values[block_index(block, 1)], 8);
        assert_panics!("block_index", block_index(block, 2));
    }

    #[test]
    fn public_node_accessors_and_debug_report_each_variant() {
        let mut entries_arena = safe_bump::Arena::new();
        let data = entries_arena.alloc_block([
            Entry {
                route_hash: 1,
                key: 1_u8,
                value: 10_u8,
                contribution: 11,
            },
            Entry {
                route_hash: 2,
                key: 2,
                value: 20,
                contribution: 22,
            },
        ]);
        let empty_children = safe_bump::Arena::new().alloc_block([]);
        let inner = Node::<u8, u8>::Inner {
            data_map: 0b1010,
            node_map: 0,
            data,
            children: empty_children,
            adhash: 0xA5,
        };
        assert_eq!(inner.adhash(), 0xA5);
        assert_eq!(inner.data_len(), 2);
        assert_eq!(inner.children_len(), 0);
        assert!(inner.layout_is_valid());
        let inner_debug = format!("{inner:?}");
        assert!(inner_debug.starts_with("Inner {"), "{inner_debug}");
        assert!(inner_debug.contains("data_map:"), "{inner_debug}");
        assert!(inner_debug.contains("node_map:"), "{inner_debug}");
        assert!(inner_debug.contains("adhash: 165"), "{inner_debug}");

        let entries = entries_arena.alloc_block([
            Entry {
                route_hash: 0xCAFE,
                key: 3,
                value: 30,
                contribution: 33,
            },
            Entry {
                route_hash: 0xCAFE,
                key: 4,
                value: 40,
                contribution: 44,
            },
            Entry {
                route_hash: 0xCAFE,
                key: 5,
                value: 50,
                contribution: 55,
            },
        ]);
        let collision = Node::<u8, u8>::Collision {
            route_hash: 0xCAFE,
            entries,
            adhash: 0x5A,
        };
        assert_eq!(collision.adhash(), 0x5A);
        assert_eq!(collision.data_len(), 3);
        assert_eq!(collision.children_len(), 0);
        assert!(collision.layout_is_valid());
        let collision_debug = format!("{collision:?}");
        assert!(
            collision_debug.starts_with("Collision {"),
            "{collision_debug}"
        );
        assert!(
            collision_debug.contains("route_hash: 51966"),
            "{collision_debug}"
        );
        assert!(
            collision_debug.contains("entries_len: 3"),
            "{collision_debug}"
        );
        assert!(collision_debug.contains("adhash: 90"), "{collision_debug}");

        let invalid = Node::<u8, u8>::Inner {
            data_map: 1,
            node_map: 0,
            data: safe_bump::Arena::new().alloc_block([]),
            children: safe_bump::Arena::new().alloc_block([]),
            adhash: 0,
        };
        assert!(!invalid.layout_is_valid());
    }
}
