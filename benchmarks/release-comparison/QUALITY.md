# v0.2.0 → v0.3.0 quality contract

The timing table is only one projection of release quality. The cross-version
`quality_contract` tests preserve semantic deltas that cannot be represented
as nanoseconds:

- v0.2.0 panics when a full-hash collision bucket grows past 255 entries;
  v0.3.0 stores and retrieves a witnessed 256-entry bucket and uses a `u32`
  length bound in production;
- `ChampMapSync` v0.3.0 is layout-identical to the single `ChampMap` backend,
  remains `Send + Sync`, and matches the primary facade through insert,
  overwrite, remove, checkpoint, rollback, lookup, length, and AdHash;
- v0.3.0 rejects checkpoints from discarded history branches before changing
  the live map.

The root crate's unit, differential, panic-safety, canonicality, trace, and NFR
tests cover their declared properties. This file prevents the release
benchmark from being misread as a substitute for those checks.
Criterion's public report contains marginal intervals and a point ratio only.
It is diagnostic evidence, not a paired statistical verdict or evidence of
runtime dominance.

The raw runner adds alternating execution order and pair identity. Its content
witness is a hard validity gate: timing from semantically different results is
rejected instead of compared. Raw timing still requires an external host
passport, controlled repeated runs, and paired analysis appropriate to the
question before it supports a performance conclusion.

End-to-end construction-plus-extension and existing-map update cost are
separate workloads. Both update-only variants begin from a freshly constructed
base outside the timer; one inserts disjoint keys and the other replaces every
existing key. This prevents base construction and rollback-retained allocator
capacity from being folded into the meaning of `extend`.
