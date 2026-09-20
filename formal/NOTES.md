# NOTES.md — modelling choices and scope boundaries

Every item below is also flagged, closer to the code, in the header comment of the
file it applies to. This file collects them in one place.

## Global conventions (all files)

- **No axioms.** Every "parameter" of the model (the abstract value type per file,
  `alpha_num`/`alpha_den`, the three arena lengths, etc.) is a `Section Variable` that
  Rocq discharges into an explicit function/record argument once the section closes,
  or a record field — never a top-level `Parameter`/`Axiom`. `Print Assumptions`
  confirms every theorem is "Closed under the global context."
- **Decidable equality on values.** The specification's convention asks for the abstract value
  type to carry decidable equality. Arena.v, Frontier.v and Registry.v never need to
  compare two values at all (their statements are purely about lengths, slots and
  markers), so no `eqb`/`value_type` bundle is threaded through them. Journal.v's
  counterexamples are the one place a concrete distinctness fact is load-bearing
  (`Some 999 <> Some 20`, `1 <> 0`); they discharge it by instantiating the abstract
  `Value` with `nat`, whose equality is already decidable, rather than by carrying an
  abstract `(eqb, eqb_spec)` pair through the general theorems, which never need it.
  This is narrower than the letter of the convention but preserves its substance
  (every concrete claim that needs to distinguish two values is proved, not assumed).
- **No frames, no allocator overflow.** Every arena append and every in-range write
  always succeeds; there is no failure/panic path in the model. This is stated once
  in Arena.v's header and inherited by every file built on it.
- **Time is positional, not wall-clock.** "At time t" always means "after replaying
  the first t elements of an explicit event list." Validity, ordering and "before/
  after" are phrased entirely through list prefixes/suffixes/positions.
- **Out of scope everywhere:** root/size/adhash and the CHAMP tree shape itself,
  user `Drop`/`Clone` semantics, the Rust panic/phase protocol,
  `RollbackPin`, and the registry's `seq`/clone count bookkeeping beyond what
  Theorem 2 itself needs. The batch protocol enters only through the order a
  full-hash collision bucket ends up holding: its two passes' own allocation,
  tracing and rollback arrangements are not modelled. K/V content enters only as an
  identity that equality compares and a representation carried beside it, never as
  concrete keys or values except in the computed counterexamples. What is
  mechanised is the three-arena append/write/truncate model, the checkpoint
  registry, the metadata journal, the budget arithmetic, the block-reuse
  accounting, the live-history table with its index and gapped set, and the order
  of a full-hash collision bucket.

## EpilogueBitmap.v

- The cleanup model orders its list in **destruction order**: the head denotes the
  value that `VecDeque::pop_back` removed next. It therefore proves that an
  interruption leaves the remaining tail in that abstract order and that a later
  drain continues from it. It does not assert a physical deque order, execute a
  Rust `Drop`, or prove panic, unwind, aliasing, or allocator behaviour.
- The resource state has separate `entry_bytes` and `other_bytes`; their sum is the
  policy-governed scratch quantity. Retention is exact: at or below the ceiling it
  preserves both groups, above it clears `other_bytes`, and it clears `entry_bytes`
  only if the debt list is empty. Drain preserves both capacities. Thus a partial
  drain can retain exactly its entry-buffer capacity while releasing all other
  governed scratch, and a successful full drain followed by ceiling zero releases
  both groups. The theory is a contract for successful exits and caught post-publish
  drain interruption, not a control-flow proof of every Rust return or unwind path.
- Bitmap capacity is `max(4, ceil(observed / 64))` words. A reservation step carries
  the previous returned bitmap capacity, the current observed arena capacity, the
  `reserve_for` target comparison, and a returned capacity covering the target. The
  strict-growth side condition in the trace is derived from those premises. The bound
  counts logical reservation requests: first activation plus strict increases among
  observed capacities. It makes no claim about `GlobalAlloc` realloc events, exact
  `Vec` capacity, alignment, or a doubling factor; their correspondence remains a
  Rust witness obligation.
  The trace itself also carries the returned word capacity into its next step, so an
  over-allocation remains retained across later observations; the checked `999/513`
  example records the distinguishing case.
- Observed arena capacity is monotone only during one storage lifetime. A storage
  replacement through `extend_rebuild_whole_map` starts a separate trace with
  `None` predecessor and that replacement's own current bitmap capacity, because a
  replacement may reset or shrink capacity. This boundary is not an allocator or
  Rust control-flow proof.

## Arena.v

- The per-slot "tail stamp" convention is not reified as a separate field. Its
  entire semantic effect — Lemma 0's "truncating below a checkpoint's length
  invalidates it forever" — is folded directly into `checkpoint_valid`: a checkpoint
  of length `c` is valid against a trace exactly when no `Truncate` event in it ever
  dropped the arena below `c`. This is equivalent to the stamp discipline for
  everything the later files need (arena identity below the checkpoint's length),
  and is exactly the simplification this development makes.
- An out-of-range `Write` is a modelling no-op rather than an error. Every lemma
  about `Write` instead carries the real precondition (`slot < length`) as an
  explicit hypothesis where it matters; the no-op branch is never relied upon to
  prove anything.
- `Value` is left explicit on `state`/`event` (there is nothing else to infer it
  from when they are used as bare types) but made implicit everywhere else
  (`Arguments … {Value}`), since downstream files always have another argument that
  pins it down.

## Frontier.v

- A map checkpoint is exactly the triple of recorded arena lengths
  (`mc_len_N/C/E`); root/size/adhash and the tree itself are not modelled (see
  "Global conventions").
- Theorem 1's hypothesis "every write at time t satisfies x ≥ F_A(t)", where F_A(t)
  is a *dynamic* maximum over all checkpoints valid at t, is used here only in the
  *specialised* form `respects_frontier`: every write in the checkpoint's own future
  trace targets a slot at or above that one checkpoint's own recorded length. This
  specialisation is sound because the checkpoint under analysis, if valid at
  application, is valid throughout its own future trace (Arena.v's backward
  monotonicity), so it always contributes to the true maximum defining F_A(t) — the
  general rule therefore entails the specialised one. Explicitly constructing F_A(t)
  as a running maximum over a *dynamic* registry of many checkpoints (which
  checkpoints are valid when, and how pruning keeps the maximum accurate) is
  Registry.v's subject, not re-derived here.
- Remarks 1 and 3 of §1 (why P1/P2 rather than "blocks placed before the node"; the
  frontier-snapshot F\* conservativeness argument) are summarised in the header
  comment but not separately mechanised as theorems — only Theorem 1 itself and
  Remark 2's counterexample were asked for.
- The three arenas are handled by three independent applications of Arena.v's
  single-arena lemma (`respects_frontier`/`checkpoint_valid_at_application` are each
  a 3-way conjunction); nothing about *interaction between* the three arenas is
  modelled, using independent single-arena arguments.

## Registry.v

- Covers only the "B strategy" (length-only pruning); the journal-marker extension
  of Theorem 2 for strategy H is Journal.v's subject.
- Pruning is modelled as monotone by construction: `prune_entry`'s `e_pruned` field
  is combined with the *previous* flag via `||`, so a pruned entry can never become
  unpruned by a later, less-restrictive target. This mirrors Arena.v's Lemma 0
  permanence at the registry level; The public contract requires it, and Theorem 2(a)'s "after a
  completed rollback" reading implicitly assumes it (an entry is compared once,
  against the *current* completed target).
- Theorem 2(d)'s scope is truncation order safety under a panic in E's user `Drop`.
  The physical, element-by-element release inside E is not modelled at all: only
  whether E's arena-level stamp-fix (`Truncate`) has logically happened is tracked,
  because the model assumes a panic in the release loop can only be observed *after* that stamp-fix, never before or during it (N and C carry
  no user code, so no panic is observable there either). Consequently, for a given
  order, there is exactly one panic-reachable interruption point, not a continuum:
  for N→C→E it is "all three arenas already at target" (`apply_NCE_upto 3`), and for
  the wrong order N→E→C it is "N and E at target, C untouched"
  (`apply_NEC_upto 2`) — these two specific points are modelled directly rather
  than through a general reachability analysis over all prefixes of an order.
- The target-validation scenario example (`R0ScenarioExample`) works entirely at
  the registry bookkeeping level — no arena replay is modelled — because it is
  about prune-then-recompute-front operations rather than arena content. All three lengths of every example entry
  are kept equal (e.g. `c200 = {|len_N:=200; len_C:=200; len_E:=200|}`) purely for
  readability; the theorem does not depend on which arena is being tracked.

## Journal.v

- Models one arena only (standing for N or C — the journal is never used for E,
  by the model contract). The three-arena composition would be the same direct
  product Frontier.v already performs for the length-only case; it is not repeated
  here to keep the file to one arena's worth of journal bookkeeping.
- The main theorem (`rollback_restores_prefix`) proves the *base case* of Theorem 3:
  one eventual rollback to a fixed `target` marker, with **no intermediate
  application of a different, journal-based rollback** inside the future trace
  being analysed (ordinary structural arena events — `Append`, frontier-respecting
  `Write`, and arena `Truncate` — are freely allowed; what is excluded is another
  checkpoint's own replay-and-truncate happening partway through). a full extension handles nested applications through an induction over
  "which records remain in J" across each intermediate application; composing that
  induction with the single-rollback argument mechanised here is a direct but
  unmechanised extension. The related corollaries ("clone of an
  applied point stays applicable", "mode switches don't break the path") are
  discussed in the header comment but not separately proved as theorems, for the
  same reason.
- `combined_trace_wf` (the journal's `old` field always equals the value truly at
  that slot just before the logged write) is taken as a **hypothesis** of the
  theorem — the correctness property a real logging write must maintain — rather
  than derived from a lower-level "how a real write computes its own `old` field"
  operational semantics.
- A logged write is intended for a slot below the frontier; that
  constraint is **not** imposed as a hypothesis of `event_ok` for `CLoggedWrite`,
  because it is not needed for the prefix-restoration proof (a logged write at or
  above the frontier would just be undone harmlessly by the same argument that
  handles ordinary logged writes; real systems simply never issue one). Only the
  marker-ordering constraint (`target <= marker`) is required.
- Markers are plain `nat` fields (`jr_marker` on each record, and the checkpoint's own `target`/`m(c)`). The journal covers `[head, tail)`; a rollback resets `tail` to the target's marker, so the next branch reuses coordinates. The closing Example states the reused values by hand (marker 0 again, tail count 1 again) and shows that only the irreversible registry prune, not any journal quantity, rejects the discarded checkpoint.

## Budget.v

- Of the accounting quantities, only "the base recorded at each
  admission" is modelled, as a chunk's first component supplied directly by the
  caller. `CurrentLive`, `CurrentBase` and `AllocatedJournal`/`BudgetDebt` bookkeeping
  are not computed from any arena state here — `base` is a hypothesis at each
  `Admit` event, exactly as the theorem needs, not a derived quantity.
- Discards are two named whole-chunk operations, `ReleaseOldest` (drop the head —
  the oldest admission's bytes, matching "освобождение головы при продвижении
  старейшей точки") and `DiscardNewest` (drop the tail — a rollback truncating the
  most recent operation's records). There is no half-chunk/byte-granular release;
  this is the model's segmented-chunk representation ("сегментированная
  очередь... голова освобождается чанками целиком").
- The admission check (`event_ok` on `Admit`) is stated against the *plain running
  total* of the current journal (`sum_sizes J`), not against a `CurrentBase` derived
  from arena state; `base` itself is exactly the "CurrentBase(t)" the real admission
  rule would have computed, supplied as data.
- The invariant actually carried through the induction, `all_retained_ok`
  ("every retained sub-selection, chosen by an arbitrary boolean mask, already
  respects the budget on its own"), is *strictly stronger* than the single fact
  Theorem 4a states. This strengthening is what makes the induction over
  `Admit`/`ReleaseOldest`/`DiscardNewest` go through compositionally regardless of
  interleaving; it is a standard induction-strengthening device, a proof device. It is logically sound (Theorem 4a is exactly the
  "keep everything" instance, `all_retained_ok_whole`) and does not weaken the
  conclusion. The theorem follows from this stronger invariant.
- α is represented as a fraction `alpha_num / alpha_den` (both fixed `nat`
  parameters) rather than a rational number, to avoid a rationals library;
  "`size <= α·base`" is modelled as `alpha_den * size <= alpha_num * base`
  throughout.
- Theorem 4b is not proved; nothing in this
  file compares strategy H's memory to strategy B's.

## BucketOrder.v

- An entry is a pair: the identity equality compares, and the representation
  carried beside it — the key object's own stored form and the value taken
  together. Nothing distinguishes "the same key object" from "an equal one", so
  one insert replaces the whole entry at the position of an equal identity,
  which is what the reference step does (it writes the arriving entry over the
  stored one, key object and value alike).
- The route hash is absent from this file: every entry here belongs to one
  bucket. Where the merge compares the route hash before the identity, the model
  relies on equal identities having equal route hashes, which holds because the
  route hash is a function of the identity (stated as such in
  BucketOrderPaths.v). A hash that disagreed with equality would separate two
  equal identities into two buckets, and no statement here would apply.
- `collapse` is written as a specification — each identity once, at the position
  of its first occurrence, carrying the entry of its last — and *proved* equal to
  the insert loop from nothing, rather than as the scan that computes it. The
  scan's own run-by-run walk (one contiguous run of equal route hashes at a time,
  comparing each occurrence against the identities that run has kept) is not
  modelled; what it computes for one run is the class-wise restriction that
  BucketOrderPaths.v supplies.
- Every merge statement carries `NoDup (idents base)` — a stored bucket holds
  each identity once — as an explicit premise. This is an invariant of the map,
  not something the merge checks or re-establishes: without it two stored
  positions would claim one candidate, the first would take it, and the second
  would be left cloning its old entry where a sequence of inserts would have
  overwritten both.
- The collapse rewrites the entry at a kept position but not its identity, so it
  moves nothing across route hashes: an order-key-ordered input stays
  order-key-ordered, which is all the builder downstream asks of it. What the
  collapse does *not* keep is the arrival order within one route hash — a kept
  position carries the arrival of the occurrence that won it — and nothing here
  needs it to, because no statement orders a sequence twice.
- No failure path: no length check, no allocation, no panic. Inserting is total.
  A bucket's length is unbounded here, so the refusal of an over-long run of one
  route hash — which both preparations now perform before any arena write — has
  no counterpart in the model.

## BucketOrderPaths.v

- The ordering of a batch is specified, not implemented: a permutation of the
  entries paired with their arrival positions, sorted under the route hash with
  the arrival position breaking its ties. The three shapes the implementation
  chooses between — a slice already in order, the in-place moves, and the
  permutation built from one packed key per item — are not modelled separately;
  the theorem that any two permutations sorted by the packed key coincide is what
  makes the choice invisible. What is *not* covered is the step from the sorted
  key array to the items: inverting the sorted keys and walking the permutation's
  cycles is taken to place each item where its sorted key says, not proved to.
- The arrival positions are read as `0 .. n-1` along the sequence: the model
  pairs each entry with its position rather than carrying an ordinal the entry
  was given earlier. The two coincide because one place assigns ordinals and
  assigns the position the entry takes there; what the ordering itself needs is
  only that no two are equal.
- Only transitivity and irreflexivity of the trie order on hash values are
  assumed. Totality is never needed, so every statement holds for any strict
  partial order, the numeric order on the route hash's order key among them.
- A bucket is the entries whose route hash is one value, read off through a
  decidable equality on hash values. The fragment tree that routes an entry to
  its bucket is not modelled at all; that the classes do not interfere is proved
  from the insert step alone.
- The walk that pulls each match to the front models the rotation the merge
  performs: the matched candidate moves to the front of the still-unmatched
  suffix and the others keep their relative order, which is exactly one right
  rotation of the span from the first unmatched candidate to the match. Its cost,
  and the scratch buffers it borrows, are not modelled.
- The main theorem's cases read the three fragment positions a merge meets: one
  holding nothing, one holding a single entry that the batch splits, and one
  holding a bucket already. Recursion into an existing child is not a fourth
  case: a bucket is named by a whole route hash, and the theorem quantifies over
  all of them at once.

## BucketOrderVariants.v

- Each of the four variants is a definition of its own, applied to one concrete
  batch and computed, with identities and representations as plain numbers —
  the one place two representations must be told apart.
- The collapse that skips a search is modelled by a mark on each item rather
  than by the arrival bound the caller passes: a marked item is kept without
  being compared, and the theorems say what a mark costs. The bound itself —
  "every item that arrived before this one is already known apart" — is one way
  of putting the mark on, and the only one used; which items the bound marks is
  read off the arrivals, which are not modelled here.
- The shortcut's hypothesis is stated on the sequence the pass walks, not on the
  batch the caller assembled: no marked item's identity occurs earlier in that
  sequence. The seeded form derives it from two facts the caller supplies — the
  seed's identities are pairwise distinct, and nothing outside the seed is
  marked. Of the two, only the first is left to a caller to keep: the second,
  and the third fact the derivation needs (within one route hash, everything
  seeded sorts before everything incoming), follow from the single owner of an
  arrival ordinal, which numbers entries by the position they are handed over
  in and lets nothing else write one.
- Taking a match out by moving the last candidate into its place is written with
  a reversal and a map rather than by index; it computes the same list as writing
  the last element over the match and dropping the tail slot.

## ReuseIndex.v

- The table is a list of records kept strictly sorted by handle, standing for the
  map the handle order keys. The index and the gapped set are lists read as
  sets — membership only, neither order nor multiplicity. So dropping an index
  group once it empties, and inserting a handle already in the gapped set, are
  invisible here, as they are to any reader of the two sets.
- The budget test is an arbitrary function of the table and the record offered,
  not the byte arithmetic that decides it: every statement holds whatever the
  test returns, which is strictly stronger than fixing one rule. The bytes
  themselves, and the ceiling they are compared against, are not modelled.
- Filing a record takes out whatever the handle already named *before* the test,
  and a refusal leaves the handle naming nothing rather than restoring what was
  there. The model keeps that exactly.
- Pruning is given the stretches that survive, as a predicate. Which stretches a
  prune keeps — the query behind it — is not modelled.
- Removing from the index removes the one pair of the record's own starting
  number and the handle, not every pair carrying the handle. The two coincide
  exactly because the table names each handle once, which is what the `NoDup`
  premise of each statement supplies.

## ReuseIndexTrim.v

- The walk is given an explicit step count, and every statement about it is read
  at a count at least as large as the table it starts from. The walk it models
  carries no counter: it stops when the largest handle's slot falls below the
  length. The count is what makes the recursion structural here, nothing more.
- The truncation the walk accompanies is not modelled. The length enters only as
  a number the slots are compared against.
- That the table is strictly sorted by handle is a premise of every statement,
  not something derived: it is the map's own invariant, and it is also what makes
  the records at or beyond a length a suffix. The handle order being slot first
  is likewise taken as given — it is a property of the handle type, which lives
  outside this development.
