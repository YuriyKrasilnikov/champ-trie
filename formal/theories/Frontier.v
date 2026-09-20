(** Frontier.v — maximum-frontier prefix restoration and its minimum-rule counterexample.

    Stands for: a map checkpoint c = three arena checkpoints (one per
    arena N/C/E, §0: "точка карты c = три точки арен + root + size +
    adhash"). This file omits root/size/adhash and the CHAMP tree shape
    itself (see NOTES.md): a map checkpoint here is exactly the triple of
    recorded arena lengths (ℓ_N(c), ℓ_C(c), ℓ_E(c)), and "applying"/
    "rolling back to" c is exactly truncating each arena via the events
    already recorded in its future trace, matching Arena.v's [run].

    Theorem 1's hypothesis "every structural write at time t satisfies
    x ≥ F_A(t)" (the *maximum* recorded length over all checkpoints
    still valid at t) is used here in the specialised form Arena.v
    already proves is sufficient for one fixed checkpoint: since the
    checkpoint c under analysis is assumed valid at application time,
    Arena.checkpoint_valid_prefix (Lemma 0's monotonicity half) makes it
    valid at every earlier point of its own future trace too, so it
    always contributes to the max defining F_A(t); hence x ≥ F_A(t)
    entails x ≥ ℓ_A(c) for every write in c's future trace. That
    reduction is exactly [Arena.event_writes_at_or_above] applied with
    bound ℓ_A(c), which is what [respects_frontier] below demands. This
    file does not separately construct F_A(t) as an explicit running
    maximum over a dynamic registry of checkpoints — that bookkeeping
    (which checkpoints are valid when, and how pruning keeps the
    maximum accurate) is Registry.v's subject matter, not Theorem 1's.

    The Negative Example below (§1, Remark 2, "минимум неверен") shows
    why the bound must be the maximum and not the minimum over
    concurrently valid checkpoints: with two checkpoints c1 (length 100)
    and c2 (length 120), a write at slot 110 is allowed by an (incorrect)
    minimum-based rule bound (100) but corrupts the prefix that c2, once
    applied, is supposed to restore. *)

From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.
From ChampMemory Require Import Arena.

Module Frontier.

Section Frontier.

(** The three arenas may hold values of different types, matching
    §0's N (nodes), C (children), E (entries). *)
Variable Value_N Value_C Value_E : Type.

(** A map checkpoint: the three recorded arena lengths (§0, "точка
    карты"; root/size/adhash are out of scope, see NOTES.md). *)
Record map_checkpoint := {
  mc_len_N : nat;
  mc_len_C : nat;
  mc_len_E : nat
}.

(** The system: the three arenas' states at the moment [c] was created,
    together with everything that happens to each arena afterwards, up
    to and including the moment [c] is applied (rolled back to). Other
    checkpoints and their own rollbacks are not modelled as separate
    entities; their effect on arena A, if any, appears simply as
    [Truncate]/[Write] events already present in the corresponding
    future trace, exactly as Arena.v's single-arena model expects. *)
Record system := {
  sys_s0_N : Arena.state Value_N;
  sys_s0_C : Arena.state Value_C;
  sys_s0_E : Arena.state Value_E;
  sys_future_N : list (Arena.event Value_N);
  sys_future_C : list (Arena.event Value_C);
  sys_future_E : list (Arena.event Value_E)
}.

(** The checkpoint's recorded lengths are exactly the arena lengths at
    its creation (§0: "точка арены = ... длина ℓ"). *)
Definition checkpoint_created_lengths (c : map_checkpoint) (sys : system) : Prop :=
  length sys.(sys_s0_N) = c.(mc_len_N) /\
  length sys.(sys_s0_C) = c.(mc_len_C) /\
  length sys.(sys_s0_E) = c.(mc_len_E).

(** [c] is valid at the moment of application: none of the three arenas
    was truncated below c's recorded length for that arena since c's
    creation (§0, Lemma 0). *)
Definition checkpoint_valid_at_application (c : map_checkpoint) (sys : system) : Prop :=
  Arena.checkpoint_valid c.(mc_len_N) sys.(sys_future_N) /\
  Arena.checkpoint_valid c.(mc_len_C) sys.(sys_future_C) /\
  Arena.checkpoint_valid c.(mc_len_E) sys.(sys_future_E).

(** Frontier discipline (§1 hypothesis, specialised to [c] as explained
    above): every write to arena A since c's creation targets a slot at
    or above c's own recorded length for A. *)
Definition respects_frontier (c : map_checkpoint) (sys : system) : Prop :=
  Forall (Arena.event_writes_at_or_above c.(mc_len_N)) sys.(sys_future_N) /\
  Forall (Arena.event_writes_at_or_above c.(mc_len_C)) sys.(sys_future_C) /\
  Forall (Arena.event_writes_at_or_above c.(mc_len_E)) sys.(sys_future_E).

(** Applying (rolling back to) [c]: replay each arena's future trace via
    [Arena.run]. The truncation to length ℓ_A(c) that a real rollback
    performs is one of the events already recorded in the future trace
    (see the header comment); [apply_checkpoint] just plays the whole
    trace forward, which is exactly [Arena.run]'s job. *)
Definition apply_checkpoint (sys : system)
    : Arena.state Value_N * Arena.state Value_C * Arena.state Value_E :=
  (Arena.run sys.(sys_s0_N) sys.(sys_future_N),
   Arena.run sys.(sys_s0_C) sys.(sys_future_C),
   Arena.run sys.(sys_s0_E) sys.(sys_future_E)).

(** Theorem 1 (§1): if the frontier discipline holds for [c] throughout
    its future trace, and [c] is valid at application, then applying
    (rolling back to) [c] restores, on every arena, exactly the prefix
    the arena had when [c] was created. *)
Theorem rollback_restores_prefix :
  forall c sys,
    checkpoint_created_lengths c sys ->
    checkpoint_valid_at_application c sys ->
    respects_frontier c sys ->
    let '(final_N, final_C, final_E) := apply_checkpoint sys in
    firstn c.(mc_len_N) final_N = firstn c.(mc_len_N) sys.(sys_s0_N) /\
    firstn c.(mc_len_C) final_C = firstn c.(mc_len_C) sys.(sys_s0_C) /\
    firstn c.(mc_len_E) final_E = firstn c.(mc_len_E) sys.(sys_s0_E).
Proof.
  intros c sys [HcN [HcC HcE]] [HvN [HvC HvE]] [HwN [HwC HwE]].
  unfold apply_checkpoint.
  split; [| split].
  - apply Arena.frontier_discipline_preserves_prefix.
    + rewrite HcN; apply Nat.le_refl.
    + exact HvN.
    + exact HwN.
  - apply Arena.frontier_discipline_preserves_prefix.
    + rewrite HcC; apply Nat.le_refl.
    + exact HvC.
    + exact HwC.
  - apply Arena.frontier_discipline_preserves_prefix.
    + rewrite HcE; apply Nat.le_refl.
    + exact HvE.
    + exact HwE.
Qed.

End Frontier.

Arguments map_checkpoint : clear implicits.
Arguments system Value_N Value_C Value_E : clear implicits.

End Frontier.

(** * Negative Example (§1, Remark 2): the minimum rule is unsound.

    Single arena, [Value := nat], values equal to their own slot index
    for readability (so a corrupted slot is visible by inspection).
    Two checkpoints: c1 at length 100, c2 at length 120 (created after
    the arena grew from 100 to 120 elements, so c2's snapshot includes
    the value 110 at slot 110). A write to slot 110 with a fresh value
    999 is then attempted:
    - it is permitted by a (wrong) rule using the *minimum* of the two
      checkpoints' lengths, min(100, 120) = 100, since 110 >= 100;
    - it is correctly forbidden by the rule this file's Theorem 1 uses,
      the checkpoint's own (i.e. the *maximum* relevant) length 120,
      since 110 < 120;
    - after the write, applying (rolling back to) c2 does not recover
      the value 110 originally at slot 110 — the "forgery" of §1 Remark
      2 ("применение c₂ показывает подделку"). *)

Module FrontierMinimumRuleCounterexample.

Import Arena.

Definition arena_at_c2_creation : Arena.state nat := seq 0 120.

Definition bad_write : Arena.event nat := Arena.Write 110 999.

(** Permitted by the incorrect minimum-based bound (100). *)
Example minimum_rule_permits_the_write :
  Arena.event_writes_at_or_above 100 bad_write.
Proof. simpl. lia. Qed.

(** Forbidden by the correct bound, the checkpoint's own length (120). *)
Example maximum_rule_forbids_the_write :
  ~ Arena.event_writes_at_or_above 120 bad_write.
Proof. simpl. lia. Qed.

(** The slot the write touches lies strictly inside c2's protected
    prefix [0, 120). *)
Example touched_slot_is_inside_c2_prefix : 110 < 120.
Proof. lia. Qed.

(** c2's snapshot held the value 110 at slot 110. *)
Example c2_snapshot_value_at_110 :
  nth_error arena_at_c2_creation 110 = Some 110.
Proof. vm_compute. reflexivity. Qed.

(** After the (minimum-rule-permitted) write and applying c2, slot 110
    holds the forged value 999, not the original 110: the prefix [0,120)
    that Theorem 1 promises is restored has, in fact, been corrupted. *)
Example applying_c2_shows_the_forgery :
  nth_error (Arena.run arena_at_c2_creation (bad_write :: nil)) 110 = Some 999.
Proof. vm_compute. reflexivity. Qed.

Theorem minimum_rule_breaks_theorem_1 :
  nth_error (Arena.run arena_at_c2_creation (bad_write :: nil)) 110 <>
  nth_error arena_at_c2_creation 110.
Proof.
  rewrite applying_c2_shows_the_forgery, c2_snapshot_value_at_110.
  discriminate.
Qed.

End FrontierMinimumRuleCounterexample.
