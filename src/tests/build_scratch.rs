//! What the per-depth build pool costs the work that uses it.

use crate::adhash;
use crate::node::{self, Entry};
use crate::ops::tree_builder::BuildScratch;
use crate::{ChampMap, MemoryPolicy};

/// Bytes a pool of empty per-depth buffers costs: the array of per-depth
/// descriptors alone.
fn empty_pool_bytes<K, V>() -> usize {
    BuildScratch::<K, V>::new().capacity_bytes()
}

/// A build of one entry reaches one depth and puts one entry there, so the
/// pool it leaves behind holds room for that one entry, not for the
/// thirty-two an inner node could name at each of the thirteen depths — a
/// difference of three orders of magnitude on a four-kibibyte value, and the
/// difference between a pool that stays warm under the default ceiling and
/// one dropped at the end of every call that builds it.
#[test]
fn a_one_entry_build_leaves_a_pool_sized_for_one_entry() {
    let map = ChampMap::build_from_iter([(1_u64, [0_u8; 4096])]);
    let build_scratch = map.memory_report().scratch.build_scratch_bytes;

    assert!(
        build_scratch > 0,
        "the build pool stays warm under the default ceiling"
    );
    assert!(
        build_scratch
            < 2 * size_of::<Entry<u64, [u8; 4096]>>() + empty_pool_bytes::<u64, [u8; 4096]>(),
        "build scratch of {build_scratch} bytes for a single entry"
    );
}

/// A node holds at most one inline entry and at most one child per fragment
/// position, so neither buffer of a depth may ever reserve past the node
/// width, however many entries the node is built from. The input here is
/// small enough that the retention ceiling never fires and so cannot hide
/// an over-wide reservation behind a pool it emptied, and wide enough that
/// the top depths do build nodes of a full thirty-two positions.
#[test]
fn no_depth_buffer_reserves_past_the_node_width() {
    let levels = usize::try_from(node::MAX_SHIFT / node::BITS_PER_LEVEL + 1)
        .expect("a trie depth count fits usize");
    let widest = levels
        * node::NODE_WIDTH
        * (size_of::<Entry<u64, u64>>() + size_of::<safe_bump::Idx<node::Node<u64, u64>>>())
        + empty_pool_bytes::<u64, u64>();

    let map: ChampMap<u64, u64> = ChampMap::build_from_iter(
        (0..2_000_u64).map(|index| (index.wrapping_mul(0x9E37_79B9_7F4A_7C15), index)),
    );
    let build_scratch = map.memory_report().scratch.build_scratch_bytes;

    assert!(
        build_scratch > 0,
        "the build pool stays warm here, or this proves nothing"
    );
    assert!(
        build_scratch <= widest,
        "build pool of {build_scratch} bytes over the {widest} bytes \
         a buffer pair per depth at the node width comes to"
    );
}

/// The same for a batch that merges into an existing map: the pools a two
/// entry batch leaves are the ones its next call reuses, not allocations
/// the retention ceiling undoes the moment they are made.
#[test]
fn a_two_entry_batch_leaves_both_pools_warm_under_the_default_ceiling() {
    let mut map: ChampMap<u64, [u8; 4096]> = ChampMap::new();
    map.insert(1, [0; 4096]);
    map.batch_extend([(2_u64, [0_u8; 4096]), (3, [0; 4096])]);

    let scratch = map.memory_report().scratch;
    assert!(
        scratch.merge_scratch_bytes > 0,
        "the merge pool stays warm under the default ceiling"
    );
    assert!(
        scratch.plan_scratch_bytes() < MemoryPolicy::new().retained_scratch_bytes,
        "plan scratch of {} bytes for a two-entry batch",
        scratch.plan_scratch_bytes()
    );
}

/// The depths a build of these route hashes reaches, each holding what the
/// widest node built at that depth asks for rounded up to a power of two:
/// the same bound the pool reserves, derived here from the route hashes
/// alone.
fn reserved_per_depth(route_hashes: &[u64]) -> Vec<usize> {
    let mut ordered = route_hashes.to_vec();
    ordered.sort_unstable_by_key(|&hash| node::trie_order_key(hash));
    let mut per_depth = Vec::new();
    record_depth(&ordered, 0, &mut per_depth);
    per_depth
}

/// Records what one node built from `ordered` at `shift` reserves, then
/// recurses into every fragment run that needs a node of its own.
fn record_depth(ordered: &[u64], shift: u32, per_depth: &mut Vec<usize>) {
    if shift > node::MAX_SHIFT {
        return;
    }
    let depth = usize::try_from(shift / node::BITS_PER_LEVEL).expect("a trie depth fits usize");
    if per_depth.len() <= depth {
        per_depth.resize(depth + 1, 0);
    }
    per_depth[depth] =
        per_depth[depth].max(ordered.len().min(node::NODE_WIDTH).next_power_of_two());

    let mut start = 0;
    while start < ordered.len() {
        let fragment = node::fragment(ordered[start], shift);
        let end = start
            + ordered[start..]
                .iter()
                .take_while(|&&hash| node::fragment(hash, shift) == fragment)
                .count();
        if end - start > 1 {
            record_depth(&ordered[start..end], node::next_shift(shift), per_depth);
        }
        start = end;
    }
}

/// Depths a million distinct `u64` keys reach. Four levels would separate a
/// million keys if their route hashes were spread evenly over the twenty
/// bits those levels name; they are not, and the deepest pair of them shares
/// a thirty-five bit prefix, which is seven levels plus the node that
/// separates the pair.
const DEPTHS_A_MILLION_KEYS_REACH: usize = 8;

/// A build of a million pairs pays for the depths it walks and for nothing
/// below them, and at each of those depths for the widest node it built
/// there.
#[test]
#[ignore = "release-only, million-key build"]
fn a_million_key_build_pays_for_the_depths_it_reaches() {
    let pairs: Vec<(u64, u64)> = (0..1_000_000_u64)
        .map(|index| (index.wrapping_mul(0x9E37_79B9_7F4A_7C15), index))
        .collect();
    let route_hashes: Vec<u64> = pairs
        .iter()
        .map(|(key, _)| adhash::route_hash(key))
        .collect();
    let per_depth = reserved_per_depth(&route_hashes);
    assert_eq!(per_depth.len(), DEPTHS_A_MILLION_KEYS_REACH);

    let map = ChampMap::build_from_iter(pairs);

    let expected = per_depth
        .iter()
        .map(|&bound| level_bytes::<u64, u64>(bound))
        .sum::<usize>()
        + empty_pool_bytes::<u64, u64>();
    assert_eq!(map.memory_report().scratch.build_scratch_bytes, expected);
}

/// Bytes one depth's two buffers hold once reserved for `bound` items, read
/// from vectors reserved the same way rather than from the item sizes, so
/// the oracle answers for what an allocator actually hands out.
fn level_bytes<K, V>(bound: usize) -> usize {
    let mut entries: Vec<Entry<K, V>> = Vec::new();
    entries.reserve_exact(bound);
    let mut children: Vec<safe_bump::Idx<node::Node<K, V>>> = Vec::new();
    children.reserve_exact(bound);
    entries.capacity() * size_of::<Entry<K, V>>()
        + children.capacity() * size_of::<safe_bump::Idx<node::Node<K, V>>>()
}
