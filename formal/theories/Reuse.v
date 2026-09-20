(** Reuse.v — writing into a dead block below the frontier.

    Stands for: one arena A of §0 and one block B inside it — a run of
    [blk_len] contiguous slots allocated at once at position [blk_idx].
    Theorem 1 keeps every write at or above the frontier, protecting the
    prefix each held checkpoint recorded slot by slot. A dead block may
    be written again *below* that frontier, protected there by
    reachability instead of by slot content: it may be reused exactly
    when no checkpoint created while it was live is still held, and what
    is preserved is what a rollback denotes, not the bytes it restores.

    A version is a root together with the arena prefix a rollback
    truncates to, and what it denotes depends only on the slots
    reachable from that root — the interface [reach]/[obs] below, of
    which exactly two facts are assumed: a reachable slot is allocated,
    and an observation is determined by the slots it reaches.

    Modelling choices (see also Arena.v's header): one arena, a block
    living in exactly one of N/C/E and the three-arena statement being
    the direct product of three independent single-arena facts
    (Frontier.v); a checkpoint carrying the sequence number it was
    created with, this rule comparing creation order where Theorem 1
    compares lengths; one reuse write per application of the theorem,
    the rule itself being stated per write; and a same-length side
    condition on [obs_agree], free at every use here — the two arenas it
    compares are one arena before and after one in-place write. *)

From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.
From ChampMemory Require Import Arena.

Module Reuse.

(** * Slot-level facts about an in-place write *)

Lemma nth_error_replace_other :
  forall (A : Type) (x : nat) (s : list A) (v : A) (i : nat),
    x < length s ->
    i <> x ->
    nth_error (firstn x s ++ (v :: nil) ++ skipn (S x) s) i = nth_error s i.
Proof.
  intros A x.
  induction x as [|x IH]; intros s v i Hx Hne.
  - destruct s as [|a s]; simpl in Hx; [lia |].
    destruct i as [|i]; [lia |]. reflexivity.
  - destruct s as [|a s]; simpl in Hx; [lia |].
    destruct i as [|i]; [reflexivity |].
    simpl. apply IH; lia.
Qed.

(** An in-place write changes the slot it targets and no other. *)
Lemma nth_error_step_write_other :
  forall (A : Type) (s : Arena.state A) (x : nat) (v : A) (i : nat),
    i <> x ->
    nth_error (Arena.step s (Arena.Write x v)) i = nth_error s i.
Proof.
  intros A s x v i Hne. unfold Arena.step.
  destruct (x <? length s) eqn:Hcmp; [| reflexivity].
  apply Nat.ltb_lt in Hcmp. apply nth_error_replace_other; assumption.
Qed.

(** An in-place write leaves the arena's length alone. *)
Lemma step_write_preserves_length :
  forall (A : Type) (s : Arena.state A) (x : nat) (v : A),
    length (Arena.step s (Arena.Write x v)) = length s.
Proof.
  intros A s x v. unfold Arena.step.
  destruct (x <? length s) eqn:Hcmp; [| reflexivity].
  apply Nat.ltb_lt in Hcmp.
  rewrite !length_app, length_firstn, length_skipn. simpl length.
  rewrite Nat.min_l by lia. lia.
Qed.

Section Reuse.

(** The arena carries values of an abstract type, as in Arena.v; a root
    is the handle a rollback reinstalls; [Obs] is what a version denotes. *)
Variable Value : Type.
Variable Root : Type.
Variable Obs : Type.

(** [reach r s i]: slot [i] of arena [s] takes part in what the version
    rooted at [r] denotes. [obs r s]: what that version denotes. *)
Variable reach : Root -> Arena.state Value -> nat -> Prop.
Variable obs : Root -> Arena.state Value -> Obs.

(** A slot that takes part in an observation is an allocated slot. *)
Hypothesis reach_in_range :
  forall r s i, reach r s i -> i < length s.

(** Two arenas of equal length carrying the same content on every slot
    reachable from [r] in the first denote the same thing at [r]. *)
Hypothesis obs_agree :
  forall r s s',
    length s = length s' ->
    (forall i, reach r s i -> nth_error s i = nth_error s' i) ->
    obs r s = obs r s'.

(** A block: [blk_len] slots allocated at once at arena position
    [blk_idx], occupying the slots [blk_idx, blk_idx + blk_len). *)
Record block := {
  blk_idx : nat;
  blk_len : nat
}.

Variable B : block.

Definition in_block (i : nat) : Prop :=
  blk_idx B <= i /\ i < blk_idx B + blk_len B.

(** Every slot of [B] is allocated in [s]. *)
Definition block_allocated (s : Arena.state Value) : Prop :=
  blk_idx B + blk_len B <= length s.

(** A checkpoint: the sequence number it was created with (these
    increase with time), the arena length recorded at its creation, and
    the root a rollback to it reinstalls. *)
Record checkpoint := {
  cp_seq : nat;
  cp_len : nat;
  cp_root : Root
}.

(** Rolling back to [c] truncates the arena to the length [c] recorded;
    the map then denotes the observation of [c]'s root over it. *)
Definition rollback (c : checkpoint) (s : Arena.state Value) : Arena.state Value :=
  firstn (cp_len c) s.

Definition observation_after_rollback (c : checkpoint) (s : Arena.state Value) : Obs :=
  obs (cp_root c) (rollback c s).

(** [alloc_seq]: the sequence number of the first checkpoint created
    after [B] was allocated, so a checkpoint with a smaller one was
    created when [B] did not exist yet. [death_seq]: the sequence number
    at which [B] died; from then on no current root reaches it. *)
Variable alloc_seq death_seq : nat.

(** [c] was created while [B] was live. *)
Definition created_in_lifetime (c : checkpoint) : Prop :=
  alloc_seq <= cp_seq c /\ cp_seq c <= death_seq.

(** The reuse rule: no checkpoint held at the moment of the reuse was
    created while [B] was live. *)
Definition reuse_permitted (held : checkpoint -> Prop) : Prop :=
  forall c, held c -> ~ created_in_lifetime c.

(** Some slot of [B] takes part in what [r] denotes over arena [s]. *)
Definition reaches_block (r : Root) (s : Arena.state Value) : Prop :=
  exists i, in_block i /\ reach r s i.

(** A held checkpoint created before [B] was allocated recorded the
    arena length it saw at its creation; being still held, nothing
    truncated the arena below that length since; and [B] was allocated
    on an arena of length [blk_idx B]. [tr] is that stretch of history. *)
Definition earlier_checkpoints_precede_allocation (held : checkpoint -> Prop) : Prop :=
  forall c,
    held c ->
    cp_seq c < alloc_seq ->
    exists (s_c : Arena.state Value) (tr : list (Arena.event Value)),
      length s_c = cp_len c /\
      Arena.checkpoint_valid (cp_len c) tr /\
      length (Arena.run s_c tr) = blk_idx B.

(** A reference to a block is introduced only by its allocation or by
    its reuse, so between the death of [B] and its reuse no version
    created after the death reaches a slot of [B]. *)
Definition dead_block_unreferenced (held : checkpoint -> Prop) s : Prop :=
  forall c,
    held c ->
    death_seq < cp_seq c ->
    ~ reaches_block (cp_root c) (rollback c s).

(** L1. A checkpoint created before [B] was allocated recorded a length
    at or below [B]'s position: the arena never dropped below that
    length while it stayed held, and had grown to [blk_idx B] there. *)
Lemma earlier_checkpoint_length_below_block :
  forall (c : checkpoint) (s_c : Arena.state Value) (tr : list (Arena.event Value)),
    length s_c = cp_len c ->
    Arena.checkpoint_valid (cp_len c) tr ->
    length (Arena.run s_c tr) = blk_idx B ->
    cp_len c <= blk_idx B.
Proof.
  intros c s_c tr Hlen Hvalid Hgrown.
  rewrite <- Hgrown. apply Arena.run_length_lower_bound.
  - rewrite Hlen. apply Nat.le_refl.
  - exact Hvalid.
Qed.

(** L1, as it bears on the rollback: the prefix such a checkpoint
    restores stops at or before [B], so the rollback truncates [B] away
    and a write into [B] leaves that prefix untouched (Theorem 1's case,
    the write being at or above the recorded length). *)
Lemma rollback_truncates_block :
  forall (c : checkpoint) (s : Arena.state Value) (x : nat) (v : Value),
    block_allocated s ->
    cp_len c <= blk_idx B ->
    in_block x ->
    rollback c (Arena.step s (Arena.Write x v)) = rollback c s.
Proof.
  intros c s x v Halloc Hbelow [Hlo Hhi].
  unfold block_allocated in Halloc. unfold rollback.
  apply Arena.step_preserves_prefix.
  - lia.
  - simpl. lia.
  - simpl. exact I.
Qed.

(** L2. A checkpoint created after [B] died does not reach [B]: no slot
    of [B] takes part in what it restores. *)
Lemma later_checkpoint_does_not_reach_block :
  forall (held : checkpoint -> Prop) (s : Arena.state Value) (c : checkpoint),
    dead_block_unreferenced held s ->
    held c ->
    death_seq < cp_seq c ->
    forall i, in_block i -> ~ reach (cp_root c) (rollback c s) i.
Proof.
  intros held s c Hdead Hheld Hlater i Hi Hreach.
  apply (Hdead c Hheld Hlater). exists i. split; assumption.
Qed.

(** A write into a block a version does not reach leaves that version's
    observation alone, however deep below the frontier the slot sits. *)
Lemma write_outside_reach_preserves_observation :
  forall (c : checkpoint) (s : Arena.state Value) (x : nat) (v : Value),
    in_block x ->
    (forall i, in_block i -> ~ reach (cp_root c) (rollback c s) i) ->
    observation_after_rollback c (Arena.step s (Arena.Write x v)) =
    observation_after_rollback c s.
Proof.
  intros c s x v Hx Hunreached.
  unfold observation_after_rollback. symmetry. apply obs_agree.
  - unfold rollback.
    rewrite !length_firstn, step_write_preserves_length. reflexivity.
  - intros i Hreach.
    assert (Hne : i <> x) by (intros ->; exact (Hunreached x Hx Hreach)).
    assert (Hlt : (i <? cp_len c) = true).
    { apply Nat.ltb_lt.
      pose proof (reach_in_range _ _ _ Hreach) as Hi.
      unfold rollback in Hi. rewrite length_firstn in Hi. lia. }
    unfold rollback. rewrite !nth_error_firstn, Hlt.
    symmetry. apply nth_error_step_write_other. exact Hne.
Qed.

(** The reuse rule in the form the theorem uses: every held checkpoint
    either records a length at or below [B]'s position (created before
    [B] was allocated, so L1 applies) or was created after [B] died. *)
Lemma reuse_rule_splits :
  forall (held : checkpoint -> Prop) (c : checkpoint),
    reuse_permitted held ->
    earlier_checkpoints_precede_allocation held ->
    held c ->
    cp_len c <= blk_idx B \/ death_seq < cp_seq c.
Proof.
  intros held c Hrule Hhistory Hheld.
  destruct (le_lt_dec alloc_seq (cp_seq c)) as [Hge | Hlt].
  - right. destruct (le_lt_dec (cp_seq c) death_seq) as [Hle | Hgt].
    + exfalso. apply (Hrule c Hheld). split; assumption.
    + exact Hgt.
  - left. destruct (Hhistory c Hheld Hlt) as [s_c [tr [Hlen [Hvalid Hgrown]]]].
    exact (earlier_checkpoint_length_below_block c s_c tr Hlen Hvalid Hgrown).
Qed.

(** Reusing a dead block is invisible to every held version: for every
    checkpoint held at the moment of a reuse write into [B], a rollback
    to it after the write denotes exactly what a rollback to it before
    the write denoted. Either the checkpoint's prefix stops at or before
    [B] (L1), or no slot of [B] takes part in what it restores (L2). *)
Theorem reuse_preserves_every_held_version :
  forall (held : checkpoint -> Prop) (s : Arena.state Value)
         (c : checkpoint) (x : nat) (v : Value),
    block_allocated s ->
    reuse_permitted held ->
    earlier_checkpoints_precede_allocation held ->
    dead_block_unreferenced held s ->
    held c ->
    in_block x ->
    observation_after_rollback c (Arena.step s (Arena.Write x v)) =
    observation_after_rollback c s.
Proof.
  intros held s c x v Halloc Hrule Hhistory Hdead Hheld Hx.
  destruct (reuse_rule_splits held c Hrule Hhistory Hheld) as [Hbelow | Hlater].
  - unfold observation_after_rollback.
    rewrite (rollback_truncates_block c s x v Halloc Hbelow Hx). reflexivity.
  - apply (write_outside_reach_preserves_observation c s x v Hx).
    exact (later_checkpoint_does_not_reach_block held s c Hdead Hheld Hlater).
Qed.

End Reuse.

Arguments block : clear implicits.
Arguments checkpoint : clear implicits.
Arguments cp_seq {Root}.
Arguments cp_len {Root}.
Arguments cp_root {Root}.
Arguments rollback {Value Root}.
Arguments observation_after_rollback {Value Root Obs}.
Arguments reaches_block {Value Root}.
Arguments created_in_lifetime {Root}.

End Reuse.

(** * Negative Example: reusing a block a held version still reaches.

    Single arena, [Value := nat]; a root names the one slot the version
    it roots observes, and [reach_slot]/[obs_slot] are shown below to
    satisfy both hypotheses of the observation interface above. The
    arena is [10; 20; 30]; the block is slot 1 alone, allocated before
    the checkpoint boundary 3 and dead at 7; the held checkpoint was
    created at 5 — inside the lifetime the rule excludes — records
    length 3 and is rooted at slot 1. Reusing the block with a write of
    999 into slot 1 is forbidden by the rule, is covered by neither case
    of the theorem (the block lies strictly inside the prefix the
    checkpoint restores, and the checkpoint's root reaches it), and
    changes what a rollback denotes: 999 in place of the recorded 20. *)

Module ReuseDuringLifetimeCounterexample.

Import Reuse.

Definition reach_slot (r : nat) (s : Arena.state nat) (i : nat) : Prop :=
  i = r /\ i < length s.

Definition obs_slot (r : nat) (s : Arena.state nat) : option nat :=
  nth_error s r.

Example reach_slot_in_range :
  forall r s i, reach_slot r s i -> i < length s.
Proof. intros r s i [_ Hi]. exact Hi. Qed.

Example obs_slot_agree :
  forall r s s',
    length s = length s' ->
    (forall i, reach_slot r s i -> nth_error s i = nth_error s' i) ->
    obs_slot r s = obs_slot r s'.
Proof.
  intros r s s' Hlen Hagree. unfold obs_slot.
  destruct (le_lt_dec (length s) r) as [Hge | Hlt].
  - rewrite (proj2 (nth_error_None s r)) by exact Hge.
    rewrite (proj2 (nth_error_None s' r)) by lia. reflexivity.
  - apply Hagree. split; [reflexivity | exact Hlt].
Qed.

Definition arena_before : Arena.state nat := [10; 20; 30].
Definition reused_block : block := {| blk_idx := 1; blk_len := 1 |}.
Definition reuse_write : Arena.event nat := Arena.Write 1 999.

Definition held_checkpoint : checkpoint nat :=
  {| cp_seq := 5; cp_len := 3; cp_root := 1 |}.

(** The write targets a slot of the block. *)
Example write_targets_the_block : in_block reused_block 1.
Proof. unfold in_block. simpl. lia. Qed.

(** The rule forbids the reuse: the held checkpoint was created while
    the block was live. *)
Example checkpoint_created_during_lifetime :
  created_in_lifetime 3 7 held_checkpoint.
Proof. unfold created_in_lifetime. simpl. lia. Qed.

(** The first case is closed: the block is inside the restored prefix. *)
Example block_inside_restored_prefix :
  blk_idx reused_block < cp_len held_checkpoint.
Proof. simpl. lia. Qed.

(** The second too: the version the checkpoint restores reaches it. *)
Example held_version_reaches_the_block :
  reaches_block reach_slot reused_block (cp_root held_checkpoint)
    (rollback held_checkpoint arena_before).
Proof.
  exists 1. split.
  - unfold in_block. simpl. lia.
  - unfold reach_slot, rollback. simpl. split; [reflexivity | lia].
Qed.

Example observation_before_reuse :
  observation_after_rollback obs_slot held_checkpoint arena_before = Some 20.
Proof. vm_compute. reflexivity. Qed.

Example observation_after_reuse :
  observation_after_rollback obs_slot held_checkpoint
    (Arena.step arena_before reuse_write) = Some 999.
Proof. vm_compute. reflexivity. Qed.

(** The rule is necessary, not merely sufficient: with a checkpoint
    created during the block's lifetime still held, the reuse write
    changes what a rollback to it denotes. *)
Theorem reuse_during_lifetime_changes_the_observation :
  observation_after_rollback obs_slot held_checkpoint
    (Arena.step arena_before reuse_write) <>
  observation_after_rollback obs_slot held_checkpoint arena_before.
Proof.
  rewrite observation_after_reuse, observation_before_reuse.
  discriminate.
Qed.

End ReuseDuringLifetimeCounterexample.
