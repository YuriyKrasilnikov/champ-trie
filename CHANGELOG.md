# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.3.0] - 2026-09-03

This release rebuilds the hot paths and picks up validated arena handles.
Building a map, building it in parallel and merging disjoint batches are
several times faster than 0.2.0 once a map holds a thousand entries or more,
and a handle into the backing arena is now rejected when it is stale instead
of reading whatever value later took its slot. Maps of a handful of entries
and short speculative rollbacks are slower than 0.2.0; the measured picture is
under "Changed".

### Added

- `ChampMap::build_from_iter` / `ChampMapSync::build_from_iter` — direct bulk
  construction from an iterator without repeated COW inserts; also powers
  `FromIterator`.
- `ChampMap::batch_extend` / `ChampMapSync::batch_extend` — one-pass COW batch
  merge into an existing map; also powers `Extend` for two or more items (a
  single item still inserts directly).
- `ChampMap::extend_rebuild_whole_map` / `ChampMapSync::extend_rebuild_whole_map`
  — an explicit whole-map compaction that rebuilds every live entry into fresh
  storage, reclaiming space earlier COW updates left behind, and invalidates
  checkpoints taken before a rebuild that actually runs.
- `ChampMap::has_live_checkpoints` — reports whether a `ChampCheckpoint` handle
  taken since the map was constructed (or since its last whole-map rebuild) is
  still alive outside the map.
- Transactional panic safety: an unpublished `insert`, `remove`, or
  `batch_extend` rolls back its own arena allocations if user `Hash`/`Eq`/
  `Clone` code or an internal invariant panics mid-operation, leaving the
  published root, length, `AdHash`, and arena lengths exactly as they were —
  provided none of the discarded allocations' own destructors panic during
  that rollback. A `Drop` implementation that itself panics during that
  cleanup is the unavoidable weaker boundary: logical state has already been
  published and remains valid, but an unreachable arena suffix may remain
  retained instead of finishing its drop.
- A release-comparison benchmark harness and executable cross-version quality
  witnesses (`benchmarks/release-comparison`) comparing this source directly
  against the published v0.2.0 crate on shared workloads.

### Changed

- **Breaking:** `ChampMap::adhash` reports a different value than 0.2.0 for
  the same set of entries. Key and value fingerprints are now derived from
  one hash observation per value with a domain constant and a bijective
  finalizer, so a fingerprint persisted under 0.2.0 does not compare equal
  under 0.3.0 and has to be recomputed. Equality within one version is
  unaffected.
- **Breaking:** `ChampCheckpoint` is no longer `Copy` and its fields are no
  longer public; it stays `Clone`. Rolling back a clone of an already-applied
  checkpoint remains valid as long as its saved arena prefix is still
  untouched.
- **Breaking:** `mod node` and `mod store` are no longer public; `Node`,
  `Entry`, `ChampStore`, and `StoreCheckpoint` are internal.
- **Breaking:** `adhash::hash_one` is removed. Route hashing and content
  fingerprinting are now domain-separated: `adhash::route_hash` drives trie
  routing independently of `adhash::key_fingerprint` /
  `adhash::value_fingerprint`, the two inputs `adhash::entry_adhash` combines
  into an entry's `AdHash` contribution. 0.1.0/0.2.0 derived both roles from
  one shared `hash_one`.
- **Breaking:** `ChampMapSync<K, V>` is now a `#[repr(transparent)]` newtype
  dereferencing to one `ChampMap<K, V>` implementation, replacing the previous
  independent backend built on `SharedArena`/`ChunkedStorage` (at least 20x
  `ChampMap`'s inline size). Every instance method and storage path is now
  shared with `ChampMap`; the type keeps its own identity only for downstream
  trait coherence.
- Full-hash collision buckets use a `u32` length bound instead of `u8`: a
  0.2.0 bucket panics past 255 entries, 0.3.0 stores and retrieves a witnessed
  256-entry bucket (and up to `u32::MAX` in principle).
- `Extend` and `FromIterator` route through the new batch/bulk machinery
  instead of one `insert` call per item.
- Checkpoint/rollback validity now depends on `safe-bump` 0.3.0's per-arena
  allocation-tail-stamp validation (`Arena::validate_checkpoint`) across all
  three internal arenas (nodes, entries, children) instead of 0.2.0's bare
  saved lengths, which only checked `checkpoint.len <= current.len` per arena.
  A checkpoint stays valid for as long as its saved prefix in every arena is
  untouched — including after a later rollback to a more recent, *inner*
  checkpoint, so rolling further back to an earlier, *outer* one afterward is
  supported. A checkpoint whose prefix was discarded — by a rollback that ran
  past it, or by a whole-map rebuild — is rejected before any state changes,
  even when unrelated later work has regrown the arenas to lengths at or past
  the checkpoint's own (the ABA case 0.2.0's length-only, no-branch-identity
  check could not distinguish, and could partially, non-transactionally apply
  when only some of the three arenas cleared that bar).
- Raised the minimum supported Rust version from 1.93 to 1.96.
- `safe-bump` dependency raised from `0.2.1` to `0.3.0`.
- `adhash::route_hash`, `adhash::key_fingerprint`, and `adhash::value_fingerprint`
  now derive their three domains from one raw `DefaultHasher` observation of
  the hashed value instead of a separate, domain-prefix-seeded `DefaultHasher`
  per domain (up to five hasher instances per insert). Domain separation
  moves from a byte-string prefix fed to the hasher to XORing the raw 64-bit
  output with a domain-specific constant and running it through a fixed
  full-avalanche 64-bit finalizer; the finalizer is a bijection, so distinct
  domain constants still yield disjoint fingerprints. This redefines the
  three fingerprint functions' output values, and with them the value
  `ChampMap::adhash` reports for a given set of entries; see the breaking
  note above. `adhash::entry_adhash`'s formula and mixing seeds, which 0.2.0
  did publish, are unchanged, so the group structure is the same and only its
  inputs moved.
- `ChampMap`'s checkpoint-liveness token is now allocated lazily on the first
  `checkpoint()` call (`OnceLock<Arc<CheckpointEpoch>>`) instead of eagerly in
  `new()` and after every whole-map rebuild. A map that never checkpoints no
  longer pays for that heap allocation; `has_live_checkpoints` and rollback
  observe identical results either way.
- `insert` and `batch_extend` now checkpoint the arena only around the
  allocating COW rebuild step, after hashing the input key/value (and, for
  `batch_extend`, after deduplicating the whole input batch) — steps that
  touch no arena state and so have nothing to roll back if user `Hash` panics
  mid-call. `remove` already checkpointed only around its own COW rebuild.
  Rollback-on-panic behavior for the allocating step itself is unchanged.
- Bulk construction (`ChampMap::build_from_iter`, whole-map rebuild) validates
  the full-hash collision-capacity bound by reusing the route-hash index
  already built during input deduplication instead of re-scanning the
  deduplicated entries into a second `HashMap`.
- Batch merge (`ChampMap::batch_extend` into an existing subtree) visits only
  the CHAMP fragments occupied by the old node or touched by the incoming
  batch at each level, instead of unconditionally probing all 32 fragments.
- A single-host paired diagnostic comparison against the published v0.2.0
  crate (`benchmarks/release-comparison`) shows bulk construction, the
  compatibility facade's construction and batch extension several times
  faster than v0.2.0 on maps of a thousand entries and more, and lookup on
  large maps roughly twice as fast. Construction and lookups on small
  maps (tens to about a thousand entries) remain somewhat slower than
  v0.2.0, because every trie hop now validates the arena capability behind
  it instead of trusting a bare index. Speculative insert-then-rollback
  cycles on small maps remain markedly slower than v0.2.0, because a
  rollback validates and truncates three arenas and restores the map's
  summary fields, rather than comparing one saved length. This comparison is
  a single-host paired diagnostic protocol, not a portable performance
  guarantee — see `benchmarks/release-comparison/QUALITY.md`.

## [0.2.0] - 2026-02-23

### Changed

- **Breaking:** `insert` returns `Option<V>` (`None` for a new key,
  `Some(old_value)` for a replaced one) instead of the 0.1.0 `InsertResult`
  enum (`Inserted`/`Updated`).
- **Breaking:** `remove` returns `Option<V>` (the removed value) instead of
  the 0.1.0 `bool` presence flag.

## [0.1.0] - 2026-02-23

Initial release: single-threaded `ChampMap<K, V>` (`Arena`-backed) and a
separate `ChampMapSync<K, V>` (`SharedArena`-backed) implementing the CHAMP
trie, with canonical shape, an incrementally maintained `AdHash` content
fingerprint, and O(1) checkpoint / O(k) rollback. `ChampMap::new` and
`ChampMapSync::new` are `const fn`; `ChampCheckpoint` is `Copy` with public
fields; full-hash collision buckets are bounded by `u8` (panics past 255
entries); `insert` returns `InsertResult`, `remove` returns `bool`.
