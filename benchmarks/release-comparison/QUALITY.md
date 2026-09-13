# Release comparison quality contract

This harness compares the candidate source against two published releases,
champ-trie 0.2.0 and champ-trie 0.3.0, on the same host in the same process.
Raw paired observations use schema `champ-trie-paired-raw-v3`: each row
carries a `baseline` column naming which of the two published releases that
row's series measures against the candidate, alongside the pair ID,
execution order and position, version, elapsed time, and content witness.

The timing table is only one projection of release quality. The cross-version
`quality_contract` tests preserve semantic deltas that cannot be represented
as nanoseconds:

- champ-trie 0.2.0 panics when a full-hash collision bucket grows past 255
  entries; champ-trie 0.3.0 and the candidate both store and retrieve a
  witnessed 256-entry bucket using a `u32` length bound, and report the same
  `AdHash` for identical content — 0.2.0's `AdHash` uses a different,
  non-domain-separated hash scheme and is not compared here;
- `ChampMapSync` in champ-trie 0.2.0 duplicates the whole storage backend (a
  `SharedArena` of lazily initialized chunked storage in place of `ChampMap`'s
  plain `Vec`-backed `Arena`), at least 20x the inline size of its own
  `ChampMap`; `ChampMapSync` in champ-trie 0.3.0 and the candidate is a
  `#[repr(transparent)]` newtype over `ChampMap` — layout-identical, remains
  `Send + Sync`, and matches the primary facade through insert, overwrite,
  remove, checkpoint, rollback, lookup, length, and AdHash;
- champ-trie 0.2.0's checkpoint stores per-arena lengths plus root/size/
  adhash, but no branch identity, and `rollback` only checks
  `checkpoint.len <= current.len` per arena: once a rollback shrinks the
  arenas and a later, different branch happens to regrow them to lengths at
  or past a discarded checkpoint's — not even necessarily the *same* lengths,
  and not even the same shape — replaying that checkpoint is silently
  accepted. Its recorded size is restored verbatim, which happens to coincide
  with the second branch's actual count in the same-length case; its AdHash
  is restored verbatim too, and still reflects the first branch's content
  against the second branch's actual arena content — the executable witness
  of the corruption. When the two branches' shapes differ enough that only
  *some* of the three arenas clear that bar, champ-trie 0.2.0 is worse than
  silently wrong: it destructively truncates the arenas that do clear it
  before panicking on the one that does not, leaving the live map
  non-transactionally broken — an ordinary read afterward itself panics with
  an internal index-out-of-bounds. champ-trie 0.3.0 and the candidate depend
  on `safe-bump` 0.3's per-arena allocation-tail stamp instead of a bare
  length: `ChampMap::rollback` validates all three arenas — nodes, entries,
  children — before changing anything, so a checkpoint whose prefix in *any*
  arena was discarded and replaced is rejected outright, before any mutation,
  independent of whether arena lengths happen to coincide or exceed it.

The root crate's unit, differential, panic-safety, canonicality, trace, and NFR
tests cover their declared properties. This file prevents the release
benchmark from being misread as a substitute for those checks. One of those
properties is not a cross-version witness and is called out here only to
avoid confusion: the candidate's checkpoint validity is a per-arena-prefix
check, not a single global "last rollback" cutover — rolling back to an inner
checkpoint does not itself invalidate an earlier, outer checkpoint whose
shorter prefix was never touched, so undo can continue further back along the
same history (`src/tests/persistence.rs`). This is not listed as a witness
above because it is not differential: champ-trie 0.2.0's bare per-arena
length check permits the same nested-undo pattern too.

## Pre-registered limits

These are gates a human reads against the rendered delta tables and the raw
observations; the harness does not enforce them itself.

Against champ-trie 0.3.0:

- insert, get, and batch time per operation: ratio to 0.3.0 at most 1.10
  (empty-map construction: at most 1.05);
- heap allocations per operation: at most 0.3.0's own count;
- a warmed single-key overwrite: zero heap allocations.

Against champ-trie 0.2.0, no workload may fall short of the ratio champ-trie
0.3.0 already published for that workload:

- construction: 0.43 to 0.51 of 0.2.0's time;
- merges: 0.42 to 0.62;
- lookup: at most 1.34 times slower;
- maps of a handful of entries: at most 3.2 times slower;
- an insert-then-rollback cycle: at most 4.4 times slower.

Any degradation against champ-trie 0.3.0 must be explained by a number (an
allocation count, a validated-handle width, a specific added check) rather
than left as an unexplained regression.

Criterion's public report contains marginal intervals and a point ratio only.
It is diagnostic evidence, not a paired statistical verdict or evidence of
runtime dominance.

The raw runner adds alternating execution order and pair identity, one paired
series per baseline. Its content witness is a hard validity gate: timing from
semantically different results is rejected instead of compared. Raw timing
still requires an external host passport, controlled repeated runs, and
paired analysis appropriate to the question before it supports a performance
conclusion.

End-to-end construction-plus-extension and existing-map update cost are
separate workloads. Both update-only variants begin from a freshly constructed
base outside the timer; one inserts disjoint keys and the other replaces every
existing key. This prevents base construction and rollback-retained allocator
capacity from being folded into the meaning of `extend`.
