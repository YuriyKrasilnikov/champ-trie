(** ReuseWindow.v — the window of sequence numbers recorded at a death.

    Stands for: one lifetime of the run of slots B — the [k]-th of its
    history (ReuseLifetimes.v) — and the comparison made when that run is
    handed out again below the arena's checkpoint front.

    A death records a window of sequence numbers: the oldest checkpoint
    held then whose recorded length reaches the run's position, and the
    newest held then. A reuse is refused while any checkpoint inside that
    window is still held.

    The window covers every checkpoint a reuse write could show. A held
    checkpoint whose version reaches a slot of the run was created while
    the lifetime was live: one created earlier either recorded a prefix
    stopping before the run, or fixed a root that names none of the
    lifetime's slots — the handle naming them is issued by the allocator
    when the lifetime begins, and their content is written after that;
    one created from the death on holds no reference at all. And such a
    checkpoint was still held when the lifetime ended, having recorded a
    length past the run's position, so it lies between the window's
    ends.

    The window is wider than that set in general: it also holds the
    checkpoints that recorded a long prefix without ever reaching the run
    — every lifetime after the first begins on an arena already longer
    than the run's position — and a reuse is refused while one of those
    is held, though the version it restores could not tell the
    difference. Safety needs the other direction: every version that
    could tell is inside the window, so refusing a reuse whenever some
    held checkpoint falls in it leaves every held version as it was. No
    case of that argument rests on recorded length.

    Modelling choices (see also Reuse.v's header): the arena at the
    reuse, the checkpoints held then and those held when the lifetime
    ended are separate parameters, related only by the hypotheses below,
    each of which names the discipline it stands for; the observation
    interface [reach]/[obs] and the two facts assumed of it are Reuse.v's,
    used here unchanged; one reuse write per application. *)

From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.
From ChampMemory Require Import Arena.
From ChampMemory Require Import Reuse.
From ChampMemory Require Import ReuseLifetimes.

Module ReuseWindow.

Section Observation.

(** The observation interface of Reuse.v: an arena of values, a root a
    rollback reinstalls, what a version denotes, the slots it reaches,
    and the two facts assumed of that pair. *)
Variable Value : Type.
Variable Root : Type.
Variable Obs : Type.
Variable reach : Root -> Arena.state Value -> nat -> Prop.
Variable obs : Root -> Arena.state Value -> Obs.

Hypothesis reach_in_range :
  forall r s i, reach r s i -> i < length s.

Hypothesis obs_agree :
  forall r s s',
    length s = length s' ->
    (forall i, reach r s i -> nth_error s i = nth_error s' i) ->
    obs r s = obs r s'.

(** The run of slots under analysis. *)
Variable B : Reuse.block.

Section HistoryOfOneRun.

(** The reuse write follows the lifetime [L], the [k]-th of the run's
    history. *)
Variable hist : list ReuseLifetimes.lifetime.
Variable k : nat.
Variable L : ReuseLifetimes.lifetime.

Hypothesis history_ordered : ReuseLifetimes.ordered_history hist.
Hypothesis L_is_the_kth_lifetime : nth_error hist k = Some L.

(** [s] is the arena at the moment of the reuse write, [held] the
    checkpoints held then, [held_at_death] those held at the moment [L]
    ended. *)
Variable held : Reuse.checkpoint Root -> Prop.
Variable held_at_death : Reuse.checkpoint Root -> Prop.
Variable s : Arena.state Value.

(** The window recorded at the death: the sequence number of the oldest
    checkpoint held then whose recorded length reaches the run's
    position, and that of the newest held then. *)
Variable window_first : nat.
Variable window_last : nat.

(** The slots [L] occupies are named by a handle the allocator issues at
    [L]'s beginning, the content [L] puts in them is written after that,
    and the slots a version reaches are fixed by the root it recorded at
    its creation. A root fixed before [L] began therefore names none of
    them, whatever prefix length that checkpoint recorded — and it may
    have recorded one past the run's position, since every lifetime after
    the first begins on an arena already longer than that. *)
Hypothesis roots_fixed_before_the_lifetime_miss_it :
  forall c, held c -> ReuseLifetimes.created_before L c ->
    Reuse.blk_idx B < Reuse.cp_len c ->
    ~ Reuse.reaches_block reach B (Reuse.cp_root c) (Reuse.rollback c s).

(** At the death the run is unreachable from the live version, and a
    reference to it is introduced only by an allocation. The number
    recorded at the death is the registry's next one, so this covers
    every checkpoint created from the death on. *)
Hypothesis death_ends_every_reference :
  forall c, held c -> ReuseLifetimes.created_after L c ->
    ~ Reuse.reaches_block reach B (Reuse.cp_root c) (Reuse.rollback c s).

(** A checkpoint is held continuously from its registration to its
    release: one held at the reuse and created before the death was held
    at the death too. *)
Hypothesis held_since_creation :
  forall c,
    held c -> Reuse.cp_seq c < ReuseLifetimes.lt_death L -> held_at_death c.

(** The run's slots are allocated throughout [L], so the arena length at
    any moment of [L] is past the run's position, and a checkpoint
    records the length it saw. *)
Hypothesis lifetime_checkpoints_saw_the_block :
  forall c, held c -> ReuseLifetimes.created_during L c ->
    Reuse.blk_idx B < Reuse.cp_len c.

(** [window_first] names the oldest checkpoint held at the death whose
    recorded length reaches the run's position. *)
Hypothesis window_first_is_the_oldest_protector :
  forall c, held_at_death c -> Reuse.blk_idx B < Reuse.cp_len c ->
    window_first <= Reuse.cp_seq c.

(** [window_last] names the newest checkpoint held at the death. *)
Hypothesis window_last_is_the_newest_held_at_death :
  forall c, held_at_death c -> Reuse.cp_seq c <= window_last.

(** A checkpoint held at the reuse whose version reaches some slot of the
    run — the only kind a reuse write into the run could show. *)
Definition could_observe (c : Reuse.checkpoint Root) : Prop :=
  held c /\ Reuse.reaches_block reach B (Reuse.cp_root c) (Reuse.rollback c s).

(** The window the death recorded, as a set of sequence numbers. *)
Definition in_window (c : Reuse.checkpoint Root) : Prop :=
  window_first <= Reuse.cp_seq c /\ Reuse.cp_seq c <= window_last.

(** The rule applied at a reuse: no checkpoint held then falls in the
    window. *)
Definition window_rule_permits_reuse : Prop :=
  forall c, held c -> ~ in_window c.

(** Only a checkpoint created while [L] was live can reach the run at the
    moment of the reuse: one created earlier either recorded a prefix
    stopping before the run or fixed a root that names none of [L]'s
    slots, and one created from the death on holds no reference at all. *)
Lemma observer_is_created_during_the_lifetime :
  forall c, could_observe c -> ReuseLifetimes.created_during L c.
Proof.
  intros c [Hheld Hreaches].
  destruct (ReuseLifetimes.lifetime_trichotomy Root L c)
    as [Hbefore | [Hduring | Hafter]].
  - exfalso.
    destruct (le_lt_dec (Reuse.cp_len c) (Reuse.blk_idx B)) as [Hshort | Hlong].
    + exact (ReuseLifetimes.short_prefix_misses_the_block Value Root reach
               reach_in_range B c s Hshort Hreaches).
    + exact (roots_fixed_before_the_lifetime_miss_it c Hheld Hbefore Hlong Hreaches).
  - exact Hduring.
  - exfalso. exact (death_ends_every_reference c Hheld Hafter Hreaches).
Qed.

(** The window recorded at the death covers every checkpoint a reuse
    write could show. *)
Theorem window_covers_every_observer :
  forall c, could_observe c -> in_window c.
Proof.
  intros c Hobserve.
  pose proof (observer_is_created_during_the_lifetime c Hobserve) as Hduring.
  destruct Hobserve as [Hheld _].
  assert (Hat_death : held_at_death c)
    by (apply held_since_creation; [exact Hheld | exact (proj2 Hduring)]).
  split.
  - apply window_first_is_the_oldest_protector; [exact Hat_death |].
    exact (lifetime_checkpoints_saw_the_block c Hheld Hduring).
  - exact (window_last_is_the_newest_held_at_death c Hat_death).
Qed.

(** Reusing the run under the window rule is invisible to every held
    version: a rollback to any checkpoint held at the moment of a reuse
    write into the run denotes exactly what a rollback to it before the
    write denoted. *)
Theorem window_rule_preserves_every_held_version :
  forall (c : Reuse.checkpoint Root) (x : nat) (v : Value),
    window_rule_permits_reuse ->
    held c ->
    Reuse.in_block B x ->
    Reuse.observation_after_rollback obs c (Arena.step s (Arena.Write x v)) =
    Reuse.observation_after_rollback obs c s.
Proof.
  intros c x v Hrule Hheld Hx.
  apply (Reuse.write_outside_reach_preserves_observation Value Root Obs reach obs
           reach_in_range obs_agree B c s x v Hx).
  intros i Hi Hreach.
  apply (Hrule c Hheld), window_covers_every_observer.
  split; [exact Hheld | exists i; split; assumption].
Qed.

(** A checkpoint a reuse write in [L] could show was created during [L]
    and during no other lifetime of the same run. *)
Theorem observer_belongs_to_no_other_lifetime :
  forall (c : Reuse.checkpoint Root) (j : nat) (lj : ReuseLifetimes.lifetime),
    nth_error hist j = Some lj ->
    j <> k ->
    could_observe c ->
    ~ ReuseLifetimes.created_during lj c.
Proof.
  intros c j lj Hj Hne Hobserve.
  pose proof (observer_is_created_during_the_lifetime c Hobserve) as Hduring.
  destruct (lt_eq_lt_dec j k) as [[Hlt | Heq] | Hgt];
    [| exfalso; exact (Hne Heq) |].
  - intros Hother.
    exact (ReuseLifetimes.lifetimes_do_not_overlap Root hist j k lj L c
             history_ordered Hj L_is_the_kth_lifetime Hlt Hother Hduring).
  - exact (ReuseLifetimes.lifetimes_do_not_overlap Root hist k j L lj c
             history_ordered L_is_the_kth_lifetime Hj Hgt Hduring).
Qed.

End HistoryOfOneRun.

End Observation.

End ReuseWindow.

(** * Example: the second lifetime of one run of slots.

    Single arena, [Value := nat], with the observation interface of
    Reuse.v's example — a root names the one slot the version it roots
    observes. The arena is [10; 20; 30]; the run is slot 1 alone; its
    history is two lifetimes, [0, 3) and [5, 9), the second beginning
    while the arena already covers slot 1. Three checkpoints stand around
    that second lifetime, one per side of the rule: one created at 1,
    recording length 3 — past the run's position — and rooted at slot 2,
    which cannot observe a reuse write although the window [1, 7] holds
    it; one created at 7, rooted at the run, which does reach it and for
    which the reuse write changes what a rollback denotes; and one
    created at 9, the number the second death recorded, which lies inside
    the closed interval [5, 9] and outside both the lifetime [5, 9) and
    the window. *)

Module SecondLifetimeReuseExample.

Import Reuse.

Module Slot := ReuseDuringLifetimeCounterexample.

Definition arena_before : Arena.state nat := [10; 20; 30].
Definition reused_run : block := {| blk_idx := 1; blk_len := 1 |}.
Definition reuse_write : Arena.event nat := Arena.Write 1 999.

Definition first_lifetime : ReuseLifetimes.lifetime :=
  {| ReuseLifetimes.lt_alloc := 0; ReuseLifetimes.lt_death := 3 |}.
Definition second_lifetime : ReuseLifetimes.lifetime :=
  {| ReuseLifetimes.lt_alloc := 5; ReuseLifetimes.lt_death := 9 |}.
Definition history : list ReuseLifetimes.lifetime :=
  [first_lifetime; second_lifetime].

(** The run's lifetimes, oldest first: the second begins after the first
    has ended. *)
Example history_is_ordered : ReuseLifetimes.ordered_history history.
Proof.
  split.
  - intros i l Hi. destruct i as [| [| i]]; simpl in Hi.
    + inversion Hi; subst; simpl; lia.
    + inversion Hi; subst; simpl; lia.
    + destruct i; discriminate.
  - intros i l1 l2 H1 H2. destruct i as [| [| i]]; simpl in H1, H2.
    + inversion H1; inversion H2; subst; simpl; lia.
    + discriminate.
    + discriminate.
Qed.

Example second_lifetime_is_the_one_at_index_one :
  nth_error history 1 = Some second_lifetime.
Proof. reflexivity. Qed.

Definition older_checkpoint : checkpoint nat :=
  {| cp_seq := 1; cp_len := 3; cp_root := 2 |}.
Definition lifetime_checkpoint : checkpoint nat :=
  {| cp_seq := 7; cp_len := 3; cp_root := 1 |}.
Definition boundary_checkpoint : checkpoint nat :=
  {| cp_seq := 9; cp_len := 3; cp_root := 1 |}.

Definition held (c : checkpoint nat) : Prop :=
  c = older_checkpoint \/ c = lifetime_checkpoint.

Definition window_first : nat := 1.
Definition window_last : nat := 7.

(** The older checkpoint recorded a prefix reaching past the run's
    position: recorded length alone does not place it before the second
    lifetime's content. *)
Example older_checkpoint_recorded_a_prefix_past_the_run :
  blk_idx reused_run < cp_len older_checkpoint.
Proof. simpl. lia. Qed.

Example older_checkpoint_precedes_the_second_lifetime :
  ReuseLifetimes.created_before second_lifetime older_checkpoint.
Proof. unfold ReuseLifetimes.created_before. simpl. lia. Qed.

(** Its root names slot 2, so it reaches no slot of the run. *)
Example older_checkpoint_misses_the_run :
  ~ reaches_block Slot.reach_slot reused_run (cp_root older_checkpoint)
      (rollback older_checkpoint arena_before).
Proof. intros [i [[Hlo Hhi] [Heq _]]]. simpl in *. lia. Qed.

Example older_checkpoint_could_not_observe :
  ~ ReuseWindow.could_observe nat nat Slot.reach_slot reused_run held
      arena_before older_checkpoint.
Proof. intros [_ Hreaches]. exact (older_checkpoint_misses_the_run Hreaches). Qed.

(** The window holds it all the same, and the rule therefore refuses the
    reuse while it is held: the answer is the safe one, not the exact
    one. *)
Example window_contains_the_older_checkpoint :
  ReuseWindow.in_window nat window_first window_last older_checkpoint.
Proof. unfold ReuseWindow.in_window, window_first, window_last. simpl. lia. Qed.

Example window_rule_refuses_the_reuse_while_it_is_held :
  ~ ReuseWindow.window_rule_permits_reuse nat held window_first window_last.
Proof.
  intros H. exact (H older_checkpoint (or_introl eq_refl)
                     window_contains_the_older_checkpoint).
Qed.

(** The checkpoint created while the second lifetime was live does reach
    the run, and the window holds it. *)
Example lifetime_checkpoint_was_created_during_the_second_lifetime :
  ReuseLifetimes.created_during second_lifetime lifetime_checkpoint.
Proof. unfold ReuseLifetimes.created_during. simpl. lia. Qed.

Example lifetime_checkpoint_reaches_the_run :
  reaches_block Slot.reach_slot reused_run (cp_root lifetime_checkpoint)
    (rollback lifetime_checkpoint arena_before).
Proof.
  exists 1. split.
  - unfold in_block. simpl. lia.
  - unfold Slot.reach_slot, rollback. simpl. split; [reflexivity | lia].
Qed.

Example lifetime_checkpoint_could_observe :
  ReuseWindow.could_observe nat nat Slot.reach_slot reused_run held
    arena_before lifetime_checkpoint.
Proof. split; [right; reflexivity | exact lifetime_checkpoint_reaches_the_run].
Qed.

Example window_contains_the_lifetime_checkpoint :
  ReuseWindow.in_window nat window_first window_last lifetime_checkpoint.
Proof. unfold ReuseWindow.in_window, window_first, window_last. simpl. lia. Qed.

Example observation_before_the_reuse :
  observation_after_rollback Slot.obs_slot lifetime_checkpoint arena_before
  = Some 20.
Proof. vm_compute. reflexivity. Qed.

Example observation_after_the_reuse :
  observation_after_rollback Slot.obs_slot lifetime_checkpoint
    (Arena.step arena_before reuse_write) = Some 999.
Proof. vm_compute. reflexivity. Qed.

(** The rule is necessary, not merely sufficient: with a checkpoint
    created during the run's second lifetime still held, the reuse write
    changes what a rollback to it denotes. *)
Theorem reuse_during_the_second_lifetime_changes_the_observation :
  observation_after_rollback Slot.obs_slot lifetime_checkpoint
    (Arena.step arena_before reuse_write) <>
  observation_after_rollback Slot.obs_slot lifetime_checkpoint arena_before.
Proof.
  rewrite observation_after_the_reuse, observation_before_the_reuse.
  discriminate.
Qed.

(** The checkpoint carrying the number recorded at the death lies inside
    the closed interval but outside the lifetime and outside the window,
    so a reuse is permitted while it is held. *)
Example boundary_checkpoint_is_inside_the_closed_interval :
  created_in_lifetime 5 9 boundary_checkpoint.
Proof. unfold created_in_lifetime. simpl. lia. Qed.

Example boundary_checkpoint_is_after_the_death :
  ReuseLifetimes.created_after second_lifetime boundary_checkpoint /\
  ~ ReuseLifetimes.created_during second_lifetime boundary_checkpoint.
Proof. apply ReuseLifetimes.death_number_is_after_the_death. reflexivity. Qed.

Example window_excludes_the_boundary_checkpoint :
  ~ ReuseWindow.in_window nat window_first window_last boundary_checkpoint.
Proof. intros [_ Hhi]. unfold window_last in Hhi. simpl in Hhi. lia. Qed.

End SecondLifetimeReuseExample.
