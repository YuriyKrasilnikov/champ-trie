# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.3.0] - 2026-09-02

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

- **Breaking:** `ChampMap::new` and `ChampMapSync::new` are no longer
  `const fn`. Both were `pub const fn` through 0.2.0; constructing a map now
  assigns its arenas a process-unique identity (a `safe-bump` allocation
  stamp), which cannot be computed in a `const` context.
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
