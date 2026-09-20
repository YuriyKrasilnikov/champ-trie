# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.4.0] - 2026-09-20

### Changed

- **Breaking:** `ChampMap::len`, `ChampMap::is_empty`, and
  `ChampMap::adhash` are no longer `const`, so they cannot be called from a
  downstream `const` context.
- `MemoryPolicy`, `MemoryReport`, and `ScratchCounts` are new public APIs in
  this release.
- **Breaking:** `insert` and `remove` rewrite the nodes on their route in
  place when no live checkpoint covers the nodes' arena slots, and copy them
  only below a live checkpoint. The old value an overwrite returns is still a
  clone, but the displaced key and value are now dropped at the end of the
  same `insert` call when they were rewritten in place; previously every
  displaced entry stayed in the arena until a rollback, a rebuild or the
  map's drop. Below a live checkpoint nothing changes. One million single
  inserts of `u64` pairs peak at approximately 68 MiB resident against
  approximately 2032 MiB on
  0.3.0 — measured on one host
  with `examples/memprobe.rs`, and overwriting existing keys afterwards
  allocates nothing.
- **Breaking:** `batch_extend` follows the same rule: it prepares the whole
  merge — hashing, duplicate collapsing, cloning, allocating — before it
  writes, then rewrites the touched nodes, child pointers and entries in
  place when no live checkpoint covers their slots and copies each touched
  node once when one does; previously it copied every touched node
  regardless of checkpoints. The entries a batch overwrites in place are
  dropped at the end of the same call, as for `insert`. Overwriting all 64
  keys of a 64-key map in one batch allocates no node and no entry block.
  A node or child block a batch's own plan finds unreachable becomes
  available to a later allocation of matching width within that same
  plan, so a batch on a map without live checkpoints allocates no more
  node or child slots than the same items inserted one by one, checked
  over 200 seeded workloads; entries stay within 17 slots of the insert
  loop on every one of those seeds, where the free list's exact-width
  match favors the many smaller entry blocks an insert loop leaves behind
  over the few larger ones a batch allocates up front for a newly built
  subtree.
- A mutation runs user `Hash`, `Eq`, and `Clone` work while it prepares,
  before it writes anything, so a panic in those operations still leaves the
  map's logical contents unchanged. Cleanup after publication can run `Drop`;
  a cleanup panic does not roll back the successfully published mutation. An
  internal panic between the
  first structural write and the publication of the new root, length and
  fingerprint leaves the storage unusable, and every later operation that
  reads or changes it — lookups, the indexing operator, iteration,
  `Extend::extend`, the memory report, checkpoints, rollbacks, rebuilds
  and mutations — panics instead of touching it. Two diagnostics keep
  answering regardless: `arena_len` still reports the three arenas' slot
  counts, and `has_live_checkpoints` still reports whether a checkpoint
  handle is outstanding, so a caller can inspect a map that refuses
  everything else. The same holds for a rollback interrupted before the
  entries arena is truncated.
- `checkpoint` registers its handle with the map and releasing one is
  O(log H) in the checkpoints currently held: the registry keeps one record
  per checkpoint in creation order, plus an ordered set of the held ones'
  sequence numbers and, per arena, an index of the same records ordered by
  saved length; the newest held, undiscarded record bounds the slots
  mutations may write in place, and a copied node or block below that
  bound checks its own protection against that length index in O(log H),
  one range probe over the held checkpoints ordered by that length, so a
  mutation's own registry work is O(D log H) for the D nodes and blocks it
  copies. A rollback's own registry work is O(q + log H) for q discarded
  checkpoints: one split of the ordered set and the length index.
  The registry gives its storage back once the last handle is gone. A
  checkpoint still holds no key or value and may outlive borrowed keys or
  values of its map, as in 0.3.0.
- A rollback truncates the nodes arena, then the children arena, then the
  entries arena, so a panicking destructor of a discarded value finds the
  other two arenas already truncated.
- A batch's write plan is typed by what each planned write actually
  carries — an entry's target slot, a node's `AdHash`-only fingerprint
  patch, a full node record, or a child pointer — and the entry buffer
  that holds entries about to be placed doubles as the buffer for the
  entries a commit displaces, swapped in place instead of copied through a
  separate buffer. A 64-key full-overlap overwrite batch retains under 40
  bytes per entry across its four plan buffers alone (entry targets, node
  fingerprint patches, node records, child pointers), or under 60 bytes
  together with the entry buffer. `batch_extend` reserves the entry buffer
  and the entry targets once, from the deduplicated batch size, instead
  of growing them one push at a time; a first 10 000-entry overwrite
  batch on a fresh map allocates within 40 events of a repeat of the same
  batch. A sorted, deduplicated batch is adopted into the entry buffer
  outright instead of copied into it entry by entry, so a merge reads and
  takes each entry from the same buffer its eventual write occupies. A
  1 000 000-key full-overlap overwrite batch peaks around 62 MiB above the
  map's own footprint during the call — this call's own peak, not a
  running maximum carried over from an earlier one — driven by the entry
  buffer, the plan's entry targets and node fingerprint patches; measured
  on one host with `examples/memprobe.rs`.
- `MemoryReport` gains `scratch: ScratchCounts`, `#[non_exhaustive]` like
  `MemoryPolicy`, of `BufferCounts` fields (also `#[non_exhaustive]`): the
  capacity and per-item byte size of the entry buffer, entry targets, node
  fingerprint patches, node record patches, child patches, and the plan's
  distinctness scratch; `capacity_bytes` now includes it.
- A node, entry or child slot no longer reachable from the
  live trie, and outside every held checkpoint's reach, is offered to the
  next allocation of matching width instead of always growing the arena.
  Its old content is dropped through the same displaced-value path as an
  in-place overwrite, once the reusing write publishes, rather than only
  at a rollback, a rebuild or the map's drop. `MemoryReport` gains
  `reusable: ArenaCounts`: the slots each arena already tracks as
  available for that reuse. One million single inserts of `u64` pairs
  followed by overwriting every key allocates 1.13x the live footprint
  where the same run needs 5.8x without reuse; the same build under a
  checkpoint taken and released every 1000 keys allocates 1.20x where it
  needs 13.3x without reuse; a checkpoint held for the whole build
  allocates the same either way, since nothing below it is ever free to
  reuse; measured on one host with `examples/memprobe.rs`.
- Tracking a dead block protected by a held checkpoint, or a position's own
  live-history record, costs bytes of its own; each arena's dead deque,
  deferred deque, free lists and live-history table are capped by
  `MemoryPolicy::dead_tracking_bytes`, past which a death is left
  allocated but untracked instead — the arena keeps the same slot either
  way, only the bookkeeping for it is skipped. `MemoryReport` gains
  `dead_tracking_bytes: ArenaCounts`, included in `capacity_bytes`. A
  build of 1 000 000 single inserts holding every one of 1000 checkpoints
  to the end allocates about 739 MiB in its arenas whatever the ceiling
  and peaks at approximately 853 MiB resident under the eight-mebibyte
  default, approximately 972 MiB at thirty-two mebibytes, approximately
  1122 MiB at sixty-four mebibytes and approximately 1133 MiB with the cap
  disabled on one host. With every checkpoint held, nothing
  the bookkeeping tracks can be reused yet, so on this build the ceiling
  only bounds a cost, and the default is the lowest of the four measured settings.
  A build releasing each checkpoint before the next one peaks at approximately 75 MiB
  either way, since a live-history record is discarded as soon as no held
  checkpoint could still need it, well before any cap is reached. A build
  that also holds one checkpoint from its first 100 000 inserts on peaks
  at 96 to 99 MiB and allocates 76 MiB for 56 MiB live: a record about a
  position is kept only for held checkpoints whose saved length reaches
  that position, so a long-held checkpoint costs what it protects and
  nothing for what is reused above it. Measured on one host with
  `examples/memprobe.rs`. The free lists and a plan's
  dying blocks group handles by width; at most 32 emptied width buckets
  stay allocated for the next handle of the same width, so a collision
  bucket's history of widths never leaves more than 32 empty keys behind.
- A rollback's own scan of the dead deque for entries it discards is
  O(discarded) rather than the deque's full length: the dead deque and a
  second, deferred deque `try_reuse` moves a still-protected candidate to,
  instead of rotating it back into the dead deque, both stay in
  nondecreasing death order, so discarded entries are always a suffix of
  one or the other, found by popping from the back. `rollback` and
  `try_rollback` are O(q + k + (d + s)(log n + log H) + G): d = dead
  entries in the walked suffix, s = live-history records demoted back to
  dead and appended to the dead deque, n = the size of the live-history
  table, G = the stretches its records carry, each compared with the
  target and asked of the registry only on the first rollback after a
  checkpoint has left the held set. A block that dies or is reused runs
  one step of live-history upkeep over at most eight records, and none
  between two departures of a checkpoint. Ten rollbacks to a checkpoint
  taken after 100 000 protected overwrites under an older, still-held
  checkpoint visit zero of those older dead entries.
- `extend_rebuild_whole_map` takes each live entry's route hash and
  `AdHash` contribution from the entry itself, so the keys and values it
  hashes are the pairs it is given and no others. A rebuild that adds
  nothing publishes the fingerprint the map already held — for a value
  mutated in place through a shared-mutability wrapper as well — and
  completes over keys whose `Hash` would panic. User `Eq` runs only
  where an incoming key can repeat a key already prepared.
- One ordering serves both bulk paths: `build_from_iter`, the batch that
  starts from an empty map and the rebuild all order their prepared
  entries by route hash with the arrival position as the tiebreak, and
  collapse a repeated key onto its first position within that order.
  Against published 0.3.0, three interleaved rounds on one host observed
  seven-iteration build and duplicate medians of 0.26 to 0.29 s for
  building 1 000 000 `u64` pairs, against 0.52 to 0.61 s; fifteen-iteration
  batch medians of 0.20 to 0.24 s for extending 500 000 entries by 500 000,
  against 0.30 to 0.36 s; and seven-iteration duplicate medians of 0.74 to
  0.85 s for building 1 000 000 keys that each arrive four times, against
  2.60 to 2.98 s.
- A batch or single-key write plan checks that no two planned writes into
  the same arena name the same slot, using one bit per slot: a repeat is
  rejected wherever it sits among interleaved writes, and every bit a
  check sets is cleared again immediately afterward — by a guard, on the
  success path and on a panic alike — so nothing from one plan's check
  can affect a later plan naming the same slot. `ScratchCounts`'
  `entry_target_bits`, `node_patch_bits`, and `child_patch_bits` report
  each bitmap's reserved capacity; sized per arena rather than per plan,
  they are the one part of `ScratchCounts` that
  `MemoryPolicy::retained_scratch_bytes` does not bound.
- A batch merge's per-depth entry and child buffers, and a freshly built
  subtree's own per-depth buffers, live on the map's storage instead of
  being rebuilt for every `batch_extend` or bulk build; the subtree-build
  buffers are allocated only once some call actually builds a fresh
  subtree, and both are governed by the same
  `MemoryPolicy::retained_scratch_bytes` ceiling as the plan's other
  scratch. Each pool reserves room at the depths its work reaches, and
  there only for the one node built or rebuilt at each depth, rounded up
  to a power of two: a `build_from_iter` of one entry with a 4 KiB value
  leaves 4 760 bytes of build scratch warm, 8 880 bytes of scratch in
  all. A warmed, full-overlap 100 000-entry overwrite batch performs 49
  allocation events against 189 515 on 0.3.0; measured on one host.
  `ScratchCounts` gains `merge_scratch_bytes` and `build_scratch_bytes`.
- `ScratchCounts` gains `dying_nodes`, `dying_entries`, `dying_children`,
  `claimed_nodes`, `claimed_entries`, and `claimed_children`: capacity and
  per-item byte size of a plan's dying-block trackers and its claims from
  the persistent reuse state, the two width-grouped trackers' capacity
  also counting one unit per bucket for the grouping map's own overhead.
  `plan_scratch_bytes` sums all six with the rest, and
  `enforce_scratch_retention` resets them the same way.
- `safe-bump` dependency raised to `0.3.3`: `Arena::alloc_block` writes
  each item straight into the arena under a drop guard instead of
  collecting the iterator into a vector of its own first, so a panicking
  iterator leaves the arena exactly as it was. `alloc_entries` and
  `alloc_children` collect a fresh block's values into buffers that stay
  warm across calls instead of a new one every time; the copy-on-write
  arm of a same-length entry or child block replacement stages into
  those same two buffers, and a batch merge's list of actually changed
  child pointers, a full-hash collision merge's matched positions and
  rebuilt block, an inner node's rebuilt inline-entry block, and the
  entries a batch bucket contributes to a freshly built subtree each get
  their own pool on `MergeScratch` instead of a fresh `Vec` per node.
  `tree_builder::build_prepared_node` drains its caller's buffer in place
  instead of taking ownership of it, so the pooled buffer comes back
  empty for the next node. Measured with `examples/opsprobe.rs` on one
  host, allocations per operation: a 100 000-entry direct build 0.000700,
  a 100 000-entry full-overlap overwrite batch 0.000480, a 100 000-entry
  disjoint extend against an existing map 0.002630, forced full-hash
  collisions 0.003900, a 50 000-entry batch half overlapping an existing
  map under one held checkpoint 0.005700, and a warmed single-key overwrite
  allocates nothing under the default memory policy, at any map size: the
  retention ceiling governs only plan-proportional scratch, never the
  per-arena distinctness bitmaps.
- A destructor that panics while displaced entries are dropped leaves the
  rest waiting in the map, and every later call destroys them one pair at
  a time: `rollback` and `try_rollback` drain them before they release
  scratch space, a discarded plan puts back every block it had claimed and
  only then destroys the entries it had staged, and a whole-map rebuild
  hands what the retired storage still owed to the storage that replaces
  it. A panic raised while a plan is being discarded is the one the caller
  sees; the panic it supersedes is disposed of first, where nothing is
  unwinding. The guarantee lasts as long as the map: dropping the map
  destroys whatever is still waiting in one pass.
- `batch_extend` drains any entry an earlier commit's interrupted
  cleanup left in the entry buffer as its first step, before it builds
  its own batch, so a leftover value's panicking destructor can never
  run alongside a freshly prepared batch on the same unwind.
  `adopt_entries` is O(1) unconditionally, checked by a debug assertion
  that the buffer is already empty, so every `take_prepared_entry` call
  a batch makes stays O(1) regardless of how large a leftover was rather
  than O(leftover) per call. `src/tests/batch/leftover_scaling.rs` checks
  both directly: the entry buffer is already empty at the moment a batch
  adopts it, a stranded leftover finishes dropping before the batch
  hashes the first key of its own preparation, and no
  `take_prepared_entry` call shifts an element.

### Added

- `MemoryPolicy` controls how much of a map's plan-proportional scratch —
  its write plan's typed buffers and its entry buffer — a mutation or a
  rollback keeps warm for the next call; a call that leaves their
  combined capacity over `retained_scratch_bytes` drops every one of
  those buffers instead of keeping it warm, one mebibyte by default. The
  three per-arena distinctness bitmaps are not governed by this ceiling:
  their size follows the arena, not the plan, so they stay warm
  regardless of the map's size. A 1 000 000-key batch overwrite under the
  default policy leaves plan-proportional scratch at zero and the
  process's live bytes unchanged from before the batch;
  `retained_scratch_bytes = usize::MAX` keeps the batch's own peak
  instead, visible in `MemoryReport.scratch`, and `0` frees every
  plan-proportional buffer after every successful mutation. An occupied
  entry buffer remains until its one-at-a-time cleanup debt drain ends;
  other plan buffers over the ceiling release before that panic resumes.
  `ChampMap::with_policy`, `set_memory_policy` and
  `memory_policy` construct, set and read the policy; `ChampMapSync`
  mirrors `with_policy`. `dead_tracking_bytes` and `with_dead_tracking_bytes`
  govern the same ceiling for each arena's dead-block and reuse
  bookkeeping, eight mebibytes by default.

- `ChampMap::validate_checkpoint` reports whether a checkpoint would be
  accepted by a rollback, without changing the map.
- `ChampMap::try_rollback` restores a checkpoint and returns
  `ChampCheckpointError` instead of panicking when the checkpoint is
  foreign, already discarded, or discarded and replaced; the error names the
  arena that rejected it (`CheckpointArena`) and the saved and current
  lengths. `rollback` keeps its panicking contract on top of it. Both are
  available on `ChampMapSync` through its dereference.
- `ChampMap::memory_report` returns a `MemoryReport`, `#[non_exhaustive]`
  like `MemoryPolicy`: allocated, live and reserved slots of the three
  arenas (`ArenaCounts`) with the byte size of one slot in each, so the
  storage a rebuild would reclaim can be read before deciding to rebuild,
  and the checkpoint records the map keeps (`CheckpointCounts`, also
  `#[non_exhaustive]`).
- `examples/memprobe.rs` measures a map's footprint by allocator windows
  and prints one JSON line per workload.
- `Iter`, the iterator `iter` and `IntoIterator` return, implements `Debug`,
  printing its type name and how many pairs remain without requiring
  `K: Debug` or `V: Debug`.
- `ChampMap<K, V>` and `ChampMapSync<K, V>` implement `PartialEq`, `Eq` and
  `Hash` for `K: Hash + Eq, V: Hash + Eq`. Two maps are equal when they hold
  the same length, the same `adhash` fingerprint and every key of one maps
  to an equal value in the other, independent of insertion order and of
  checkpoint or rollback history. Each entry's share of the fingerprint is
  captured when its value is inserted or replaced: changing, while a value
  is in the map, anything its own `Eq` or `Hash` observes is a logic error,
  as it is for the keys of the standard library's maps, and leaves the
  result of `eq` and `hash` unspecified. The map adds no undefined behavior
  of its own: a panic raised by the key's or value's `Eq` or `Hash`
  propagates to the caller, and `eq` and `hash` leave the map unchanged.
  `Hash` folds `adhash` together with `len`, so two equal maps always hash
  equally; two unequal maps may still land in the same hash bucket at the
  rate `adhash`'s own fingerprint collisions occur.

## [0.3.0] - 2026-09-03

This release adds three things 0.2.0 did not have: a checkpoint that can be
rolled back, an O(1) content fingerprint, and a canonical trie shape. It also
builds and merges large maps faster, and it makes every arena handle
validated, which costs a lookup more than 0.2.0 charged. Take it for building
and merging; weigh it if your workload is lookup-bound. The measured picture
is under "Changed".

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
- Checkpoint/rollback validity now depends on `safe-bump` 0.3's per-arena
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
- `safe-bump` dependency raised from `0.2.1` to `0.3.1`.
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
- Measured against the published v0.2.0 by the repository benchmark workflow
  with two estimators in one run, the paired alternating-order protocol and
  same-process Criterion medians. At 65536 entries v0.3.0 builds in 0.43 to
  0.51 of v0.2.0's time and merges in 0.42 to 0.62; `ChampMapSync` builds
  16384 entries in 0.14, a figure that grows with core count and was taken
  on four cores.
- The same run costs 1.11 to 1.34 for lookup at every size, 1.09 to 1.42
  inside a full-hash collision bucket, 1.5 to 3.2 on maps of a handful of
  entries, and 2.6 to 4.4 for an insert-then-rollback cycle at 64 entries or
  fewer. Every trie hop validates its arena handle instead of trusting a
  bare index, the handle is 16 bytes wide rather than an offset, and a
  rollback validates and truncates three arenas. Diagnostic figures from one
  host; the protocol and its limits are in
  `benchmarks/release-comparison/QUALITY.md`.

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

[Unreleased]: https://github.com/YuriyKrasilnikov/champ-trie/compare/v0.4.0...HEAD
[0.4.0]: https://github.com/YuriyKrasilnikov/champ-trie/compare/v0.3.0...v0.4.0
