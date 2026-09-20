# champ-trie

Rewindable hash map for Rust based on CHAMP (Compressed Hash-Array Mapped
Prefix-tree).

**Canonical CHAMP shape. O(1) content fingerprint. Arena-backed in-place
mutation with checkpoint/rollback.**

[![Benchmarks](https://github.com/YuriyKrasilnikov/champ-trie/actions/workflows/benchmarks.yml/badge.svg?branch=main)](https://github.com/YuriyKrasilnikov/champ-trie/actions/workflows/benchmarks.yml)

The minimum supported Rust version is 1.96.

## Why champ-trie?

| Feature | `champ-trie` | `rpds` | `imbl` | `im` |
|---------|-------------|--------|--------|------|
| O(1) content fingerprint | **yes** (`AdHash`) | no | no | no |
| Checkpoint and rollback | **yes** | no | no | no |
| Canonical shape for equal content | **yes, modulo full-hash collision entry order** | no | no | no |
| Multi-version persistence | no, one live version | yes | yes | yes |
| `unsafe` anywhere in the chain | **none**, `#![forbid(unsafe_code)]` | in `archery` | in `imbl-sized-chunks` | in `sized-chunks` |

Existing persistent map crates ([`rpds`](https://crates.io/crates/rpds),
[`imbl`](https://crates.io/crates/imbl), [`im`](https://crates.io/crates/im))
use classic HAMT. `champ-trie`
implements the CHAMP algorithm (Steindorfer & Vinju, OOPSLA 2015), which
provides properties HAMT lacks:

- **Canonical form under a fixed route projection**: in one route-hash policy,
  the same set of key-value pairs produces the same CHAMP shape modulo ordering
  inside true full-hash collision nodes. Classic HAMT does not guarantee this —
  the structure depends on history. The current policy uses deterministic
  `DefaultHasher`; its algorithm is not a Rust stability guarantee, so the
  shape is not a cross-toolchain persistence format.
- **`AdHash`**: O(1) probabilistic content fingerprint via incrementally
  maintained wrapping arithmetic. No traversal is required for fingerprint
  comparison, and insert/remove update the value in constant time. It is
  unkeyed and non-cryptographic; do not use it for trust decisions.
- **Compact layout**: key-value pairs stored inline in interior nodes at the
  shallowest unique level, reducing pointer chasing compared with HAMT's
  leaf-only layout. Actual latency and memory use still depend on key/value
  sizes, hashing, equality, cloning, dropping, allocator behavior and host
  cache topology; benchmark your own workload.

## What "rewindable" means (and what it does not)

`champ-trie` holds **one live version** of the map. Nodes live in arenas,
and every `checkpoint` records how far into each arena the map reached. A
mutation rewrites the nodes on its route in place when no live checkpoint
covers their slots, and copies them when one does; the copies land above
every checkpoint, so a checkpoint costs at most one copy per node touched
afterwards. `checkpoint` and releasing its handle are O(log H) in H, the
checkpoints currently held; `rollback` is O(q + k + (d + s)(log n + log H) +
G) for q discarded checkpoints, k truncated items, d dead entries in the
walked suffix, s live-history records demoted back to dead, n the size of
the live-history table and G the stretches its records carry. A checkpoint
stays valid for as long as its saved arena prefix is untouched, so rolling
back to an inner checkpoint and later rolling back further to an earlier,
outer one is supported; a checkpoint on a branch a rollback or whole-map
rebuild discarded is rejected, even once unrelated later work has regrown the
arena to a coincidentally equal length. `validate_checkpoint` answers whether
a checkpoint would be accepted without changing the map, and `try_rollback`
reports a rejected checkpoint as a `ChampCheckpointError` instead of
panicking. There is no cheap `Clone` and no API for two coexisting versions;
if you need multi-version persistence today, use `rpds` or `imbl`.

## Arena ownership — why not `Rc`/`Arc`?

`champ-trie` uses [`safe-bump`](https://crates.io/crates/safe-bump) arenas.
The arena is owned by the map — no manual arena management:

- **Sole ownership**: arena owns all nodes. No reference counting.
- **Bump allocation**: O(1) allocation. No per-node heap overhead.
- **Checkpoint/rollback**: speculative mutations — allocate tentatively,
  validate invariants, then keep or discard.
- **Batch deallocation**: drop the map to free everything at once. No
  cascading `Arc::drop` traversals.

The tradeoff: a node's entry block is reallocated whenever its length
changes, and the block it replaces stays in the arena until a rollback
discards it, the map is dropped, or the map is compacted with
`extend_rebuild_whole_map` (or the application creates a fresh map from the
live entries). Overwriting an existing key allocates nothing.

## Usage

```rust
use champ_trie::ChampMap;

// Standard mutable API — arena managed internally
let mut map = ChampMap::new();
assert_eq!(map.insert("alice", 1), None);        // new key → None
assert_eq!(map.insert("alice", 2), Some(1));     // update → old value
assert_eq!(map.get(&"alice"), Some(&2));

assert_eq!(map.remove(&"alice"), Some(2));       // removed → value
assert_eq!(map.remove(&"alice"), None);          // missing → None

// O(1) content fingerprint via AdHash — same contents produce the same
// fingerprint, regardless of insertion order
let mut a = ChampMap::new();
a.insert("x", 1);
a.insert("y", 2);

let mut b = ChampMap::new();
b.insert("y", 2);
b.insert("x", 1);

assert_eq!(a.adhash(), b.adhash()); // same contents → same AdHash
assert_eq!(a.len(), b.len());
```

```rust
use champ_trie::ChampMapSync;

// Transparent compatibility facade — one implementation and backend, but a
// distinct Rust type identity for downstream trait coherence.
let mut map = ChampMapSync::new();
assert_eq!(map.insert("key", 42), None);  // Send + Sync
```

### Bulk construction and extension

Collecting an iterator builds the trie directly. Extending an existing map is
a no-op for an empty iterator, inserts a single item directly, and uses the
batch merge for two or more items. Duplicate keys and full-hash collisions are
supported on every path; the last value for a duplicate key wins. The batch
merge rewrites the nodes and entries it touches in place when no live
checkpoint covers them and copies each touched node once when one does, so
a batch never allocates more node or child slots than inserting its items
one by one, and at most a few entry slots more — reused blocks are matched
by exact width, and a batch's own handful of larger fresh blocks does not
always fit the free pool an insert loop's many smaller ones left behind.

```rust
use champ_trie::ChampMap;

let mut map: ChampMap<_, _> = [(1, "one"), (2, "two")].into_iter().collect();
map.extend([(2, "updated"), (3, "three")]);

assert_eq!(map.get(&2), Some(&"updated"));
assert_eq!(map.get(&3), Some(&"three"));
```

`build_from_iter` and `batch_extend` expose those bulk operations directly.
`extend_rebuild_whole_map` is an explicit compaction operation: it rebuilds
live contents in fresh storage and invalidates older checkpoints when a
replacement actually occurs.

## Benchmarks

The repository contains Criterion benchmarks for the public workloads that
distinguish the CHAMP implementation:

- unique and duplicate-heavy construction, comparing direct bulk build,
  repeated insertion, and `std::collections::HashMap`;
- present and missing lookup, full iteration, and constant-time `AdHash`;
- deterministic mixed insert/overwrite/remove traces;
- the public `Extend` boundary at batches of one and two, larger batch merge,
  repeated insertion, and explicit whole-map rebuild;
- checkpoint creation and repeatable speculative extend/remove followed by
  rollback;
- construction and first/last/missing lookup under deliberate full-hash
  collision buckets.

Run the current candidate suite with:

```console
cargo bench --locked
```

A separate release harness compares the current candidate source with both
published v0.2.0 and v0.3.0 implementations in one process on identical
common-operation inputs:

```console
cargo bench --locked --manifest-path benchmarks/release-comparison/Cargo.toml
```

That cross-version harness covers ordinary and compatibility-facade construction,
lookup, build-plus-disjoint-extend, existing-map disjoint and full-overlap
updates, speculative rollback, and full-collision lookup. The end-to-end
build-plus-extend group includes base construction in the timed region. The
two update-only groups instead construct a fresh equivalent base outside each
timed region and measure only `extend`; separating those projections prevents
construction cost from being misattributed to mutation. The current candidate
and v0.3 use their native bulk APIs; the v0.2 participant uses its standard
`FromIterator`/`Extend` insert-loop fallback. Candidate-only operations remain
in the current suite, where each is compared with its real insert-loop or
rebuild alternative.

The following v0.3.0-versus-v0.2.0 results are historical benchmark records,
not measurements of the current candidate. On the four-core runner used for
those records, v0.3.0 builds a 65536-entry map in
0.43 to 0.51 of v0.2.0's time and merges one in 0.42 to 0.62; `ChampMapSync`
builds 16384 entries in 0.14, a figure that grows with core count. It costs
1.11 to 1.34 for lookup at every size, 1.09 to 1.42 inside a collision
bucket, 1.5 to 3.2 on maps of a handful of entries, and 2.6 to 4.4 for an
insert-then-rollback cycle at 64 entries or fewer: every trie hop validates
its arena handle instead of trusting a bare offset, and the handle is 16
bytes wide. Both estimators agree on every direction. Diagnostic figures from
one host, not portable guarantees.

Timing is accompanied by executable cross-version quality witnesses. They verify
the v0.2 255-entry collision limit versus a live 256-entry v0.3 bucket, the
v0.2 duplicated sync backend versus the size-transparent v0.3 compatibility
facade, and v0.2's replay of a checkpoint from a discarded branch once a later
branch — same shape or differently shaped — regrows the arenas at least as far:
silently, when every arena clears that bar, and non-transactionally otherwise,
truncating whichever arenas do clear it before panicking on the one that does
not and leaving the live map broken. v0.3 rejects every one of these before
any mutation, by validating each arena's own allocation-tail stamp instead of
a bare length. See
[`benchmarks/release-comparison/QUALITY.md`](https://github.com/YuriyKrasilnikov/champ-trie/blob/main/benchmarks/release-comparison/QUALITY.md).

The release report is deliberately diagnostic. Its workload manifest makes
missing, extra, or duplicate observations fatal, while its confidence
intervals remain Criterion's separate marginal intervals. It does not label
endpoint arithmetic as a paired ratio interval and does not choose the
production strategy from a single hosted run.
The workflow additionally publishes alternating AB/BA raw observations with
pair IDs and content witnesses for downstream analysis; it deliberately does
not claim a performance winner from one hosted run.

Criterion writes local reports under `target/criterion`. The GitHub
`Benchmarks` workflow compiles every harness on pull requests and runs both
the current and the cross-version suites on `main`, version tags, a weekly
schedule, and manual dispatch. Full runs publish both Criterion reports, raw
output, a host passport, and a generated diagnostic point-ratio table
carrying each function's separate marginal confidence interval; the delta
table is also written to the job summary and makes no paired verdict.

`HashMap` is a familiar mutable-map baseline, not a claim of identical safety,
hash policy, canonicality, rollback, or fingerprint semantics. Wall-clock
results depend on compiler, CPU, operating system, and runner load. Compare
runs from the same host class and inspect the attached passport; one hosted
run is evidence for that environment, not a portable latency guarantee.

## Map facades and concurrency

| Type | Backend | Auto-traits | Mutation | Per-slot synchronization |
|------|---------|-------------|----------|--------------------------|
| `ChampMap<K, V>` | contiguous `Arena<T>` | `Send + Sync`¹ | `&mut self` | none |
| `ChampMapSync<K, V>` | transparent facade over `ChampMap<K, V>` | `Send + Sync`¹ | `&mut self` | none |

¹ Auto-derived, present exactly when `K` and `V` are `Send`/`Sync`.

Both types are `Send + Sync` and mutate only through `&mut self`, so neither
offers concurrent writes through a shared `&` — there is no wait-free or
lock-free write path on either. `ChampMapSync<K,V>` is a zero-overhead
`#[repr(transparent)]` compatibility newtype that dereferences to the single
`ChampMap<K,V>` implementation. This keeps distinct Rust type identities (so
downstream trait implementations do not overlap), while every instance
method and storage path is shared. The `Sync` name does not claim
stronger mutation semantics. Sharing one map for writing across threads means
exclusive handoff (`Mutex`, a channel, a scoped join), not `Arc` aliasing.

## Design

Each CHAMP node contains two bitmaps over 32 positions:

```text
data_map : which positions hold inline (key, value) pairs
node_map : which positions hold child subtree references
invariant: data_map & node_map == 0
```

Entries are stored at the **shallowest level** where their hash prefix is
unique. When a collision occurs, both entries migrate to a deeper subtree.
When deletion reduces a subtree to a single entry, it migrates back to the
parent (inlining). This bidirectional migration maintains the canonical CHAMP
shape. True full-hash collision nodes preserve insertion order internally, so
their structural canonicality is modulo collision-entry permutation.

### Complexity

| Operation | Time | Notes |
|-----------|------|-------|
| `get` | O(d + c) | `d ≤ 13` routed inner levels; `c` entries inspected in a selected full-hash collision bucket |
| `insert` | O(d + c + D log H) | route rewritten in place above the checkpoint front, copied below it; collision-bucket scan; each of the D nodes or entry/child blocks copied below the front settles against the checkpoint registry in O(log H); D ≤ 2d + 1 for a single key; every block that dies or is reused also runs one bounded step of live-history upkeep — at most eight records, none at all between two departures of a checkpoint; amortized: a free-list handle a rollback's truncation left stale is discarded when an allocation meets it, and an active distinctness bitmap reserves for its arena's capacity in 64-slot words |
| `remove` | O(d + c + D log H) | route rewritten in place above the checkpoint front, copied below it; inlining; collision-bucket scan; same per-block registry settlement as `insert`, D ≤ 2d + 1 for a single key; every block that dies or is reused also runs one bounded step of live-history upkeep — at most eight records, none at all between two departures of a checkpoint; amortized: a free-list handle a rollback's truncation left stale is discarded when an allocation meets it, and an active distinctness bitmap reserves for its arena's capacity in 64-slot words |
| `adhash` | O(1) | incrementally maintained |
| `checkpoint` | O(log H) | saves three arena cursors and fixed map metadata, appends one registry record and one entry to its ordered set of held sequence numbers; H = checkpoints currently held |
| checkpoint handle drop | O(log H) | releases the registry record; removes its sequence number from the ordered set when the record leaves the held list |
| `rollback` | O(q + k + (d + s)(log n + log H) + G) | q = checkpoints the rollback discards, k = items truncated, one ordered-set split removes the discarded checkpoints' sequence numbers at once; d = dead entries in the walked suffix of the dead and deferred deques, each kept in nondecreasing death order; s = live-history records demoted back to dead, appended to the dead deque, n = the size of the live-history table, each of the d + s entries costing one table operation and one registry probe; G = stretches carried by live-history records, every one compared with the target, and asked of the registry (G log H) only on the first rollback after a checkpoint has left the held set — a record carries a stretch only while a checkpoint registered between a death and the revival that ended it is still held; validation and registry work do not otherwise depend on how many checkpoints were ever taken |
| `validate_checkpoint` | O(1) | checks the three saved arena cursors and the registry record, mutates nothing |
| `try_rollback` | O(q + k + (d + s)(log n + log H) + G) | validated rollback; a rejected checkpoint is returned as an error |
| `memory_report` | O(n + T) | walks the live trie; allocated and capacity counts are O(1); T = tracked dead and free handles, each validated against its arena |
| `iter` | O(n) | eager DFS collect; currently also O(n) temporary pointer storage |
| `len` | O(1) | tracked in map |
| `eq` | O(1) best case, O(n (d + c)) worst case | short-circuits on a length or `adhash` mismatch; otherwise looks up every key of one map in the other, each lookup costing `d + c` as `get` does; quadratic when every key of the n shares one collision bucket |
| `hash` | O(1) | folds the incrementally maintained `adhash` and `len` |

For collision-free routes the trie has at most 13 routed inner levels. Keys
that share one full route hash use a collision bucket, so lookup and mutation
within that bucket are linear in its size. A batch settles every node or
block it copies below the checkpoint front the same way a single-key
mutation does, so its own D — the count of those copies — scales with the
batch's own footprint rather than with a single key's route; each still
settles against the registry in O(log H), by a range probe of held
checkpoints ordered by saved length per arena.

### Trait bounds

- Read operations: `K: Hash + Eq`
- Write operations: `K: Hash + Eq + Clone, V: Hash + Clone`
- Equality and hashing: `K: Hash + Eq, V: Hash + Eq`

`Clone` is required because an entry block is rebuilt when its length
changes or when a live checkpoint covers it: the entries that stay are
cloned into the new block, and an overwritten value is returned as a clone.
`V: Hash` is required for `AdHash` (O(1) content fingerprinting). `V: Eq` is
required so value comparison is itself an equivalence relation, making
`PartialEq` over the map reflexive, symmetric and transitive.

### Standard traits

`ChampMap<K, V>` and `ChampMapSync<K, V>` implement `Debug`, `Default`,
`FromIterator<(K, V)>`, `Extend<(K, V)>`, `Index<&K>`, `PartialEq`, `Eq`,
`Hash`, and `IntoIterator` for `&map` (yields `(&K, &V)`). The iterator this
yields, `Iter`, implements `Debug` itself, printing its type name and how
many pairs remain, so it needs neither `K: Debug` nor `V: Debug`. Two maps
are equal when they have the same length, the same content fingerprint and
every key of one maps to an equal value in the other; each entry's share of
the fingerprint is captured when its value was last inserted or replaced.
Changing, while a value is in the map, anything that value's own `Eq` or
`Hash` observes is a logic error, exactly as the standard library documents
for the keys of its own maps: the result of `eq` and `hash` on such a map is
unspecified. The map adds no undefined behavior of its own: a panic raised
by the key's or value's `Eq` or `Hash` propagates to the caller, and `eq`
and `hash` leave the map unchanged. Insertion order, checkpoints and
rollbacks play no part; `Hash` folds `adhash` together with `len`, so equal
maps always hash equally.

## Limitations

- **Single live version**: no cheap `Clone`, no coexisting map versions;
  checkpoint/rollback is undo along the map's one arena history, not
  branching persistence. A checkpoint stays valid as long as its saved arena
  prefix is untouched, so rolling back to an inner checkpoint and then
  further back to an earlier, outer one is supported; a checkpoint on a
  branch a rollback or whole-map rebuild discarded is rejected, even once
  later work regrows the arena to a coincidentally equal length.
- **Arena waste**: an insert that grows a node reallocates the node's entry
  block, and a split that adds a child reallocates its child block; the old
  block is offered to the next allocation of the same width once no held
  checkpoint can still reach it, so it does not always stay behind. One
  million `insert` calls with `u64` keys and values leave the entries arena
  at 1.1 million slots and the children arena at 0.48 million while the
  live trie references 1.0 million and 0.3 million; nodes are allocated
  once. Measured on one host with `examples/memprobe.rs` (release build;
  `VmHWM` from `/proc`, where kB means 1024 bytes): the process peaks at
  approximately 68 MiB resident, against approximately 2032 MiB for the same
  inserts on 0.3.0 and approximately 105 MiB for `build_from_iter` on the
  same entries. Overwriting every key
  afterwards allocates nothing; on 0.3.0 the same pass grows the arenas
  again. A checkpoint taken and released every 1000 inserts raises the
  peak to approximately 75 MiB, since each release lets the blocks it alone protected be
  reused again; holding one more checkpoint from the first 100 000 inserts
  to the end raises it to 96 to 99 MiB, the arenas allocating 76 MiB for
  56 MiB live: a long-held checkpoint costs what it protects and nothing
  for what is reused above it. Holding every one of those 1000 checkpoints
  to the end instead forces every node touched after each to stay copied
  and never reused: the arenas allocate about 739 MiB, and the process peaks at
  approximately 853 MiB under the default `MemoryPolicy::dead_tracking_bytes`
  ceiling on one host, or approximately 1133 MiB with the ceiling disabled.
  The arenas' reserved capacity is larger than their resident pages: the
  allocator holds approximately 110 MiB for the million-insert map, of which
  approximately 63 MiB are
  allocated slots. Build in bulk with `build_from_iter` or `batch_extend`;
  use checkpoint/rollback for speculative operations and
  `extend_rebuild_whole_map` for long-lived maps; `memory_report` shows the
  allocated, live, reusable and dead slots of each arena, the bytes their
  bookkeeping occupies, and the checkpoint records at any moment.
- **Scratch retention**: a batch's write plan, its entry buffer, its
  dying-block trackers, its claimed-handle buffers, its per-depth merge
  scratch and its subtree-build scratch stay warm between calls so a later
  mutation of similar shape need not reallocate them — the build scratch
  only once some call has actually needed to build a fresh subtree — but a
  call that leaves their combined capacity over
  `MemoryPolicy::retained_scratch_bytes` (one mebibyte by default) drops
  every one of them instead; the three per-arena distinctness bitmaps stay
  warm regardless, since their size follows the arena rather than any one
  plan. Both per-depth pools reserve room only at the depths a call
  actually reaches, and there only for the one node built or rebuilt at
  each, rounded up to a power of two, so what a small mutation leaves
  warm is measured in the entries it touched rather than in the trie's
  full depth times a node's full width. A 1 000 000-key batch overwrite
  under the default policy leaves that scratch at zero and the map's live
  bytes unchanged from before the batch; construct a map with
  `ChampMap::with_policy` or call
  `set_memory_policy` to raise the ceiling for a workload of consistently
  large batches, or lower it — `retained_scratch_bytes = 0` frees the
  scratch after every successful mutation — for a workload that mixes one large batch with
  many small ones. If a displaced key or value panics while its destructor
  runs, the occupied entry buffer remains as one-at-a-time cleanup debt and
  every other plan buffer over the ceiling is released before the panic
  resumes.
- **Displaced values**: an overwrite that rewrites an entry's slot in place —
  an `insert` of a key already in the map, or a `batch_extend` overwrite in a
  block the same batch does not also grow — drops the previous key and value at
  the end of that call when no live checkpoint covers the slot (an `insert`
  caller receives a clone of the old value), so an overwrite pays for that
  destructor. A block a write grows, shrinks or copies below a live checkpoint
  is left behind whole, with the keys and values it held: the originals of the
  entries cloned into the block that takes its place, the entry a `remove` took
  out, and the previous entry of an overwrite a batch combined with growing the
  same block. They stay until every checkpoint that could still reach the block
  is released and a later allocation of the same width reuses its slots, which
  drops them at the end of that later call; a block no allocation ever reuses
  stays until a rollback discards it, a rebuild replaces it, or the map is
  dropped. A value that owns a resource — a reference count, a handle — holds
  it for that long.
- **Hash collisions**: equal route hashes are handled correctly via collision
  nodes with linear search by `Eq`.
  A single 64-bit hash bucket holds up to `u32::MAX` colliding keys; every
  entry is preserved — no data loss. The current deterministic, unkeyed route
  policy is not a HashDoS boundary: chosen inputs or a `Hash` implementation
  that emits identical descriptions can deliberately create a linear bucket.
- **`AdHash` blind spots**: different contents can share a fingerprint. The
  route hash affects CHAMP shape and lookup but not `AdHash`. Always compare
  entries when certainty is required.

## References

- Steindorfer & Vinju, 2015 — "Optimizing Hash-Array Mapped Tries
  for Fast and Lean Immutable JVM Collections", OOPSLA 2015
- Bagwell, 2001 — "Ideal Hash Trees"

## License

Apache License 2.0. See [LICENSE](https://github.com/YuriyKrasilnikov/champ-trie/blob/main/LICENSE).
