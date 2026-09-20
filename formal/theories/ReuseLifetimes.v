(** ReuseLifetimes.v — the lifetimes of one physical run of arena slots.

    Stands for: the arena A and the block B of Reuse.v — [blk_len]
    contiguous slots at position [blk_idx] — seen as a run of slots that
    outlives any one occupant of it: it is allocated, dies, is handed out
    again, dies again. Its history is the list of those lifetimes, each
    beginning at or after the previous one ended.

    A lifetime spans a half-open interval of sequence numbers. A death
    records the registry's next number: every checkpoint held at that
    moment carries a smaller one, and the first checkpoint created
    afterwards carries exactly it — which is also how a rollback reads
    that number when it decides which deaths the version it restores had
    already seen. The lifetime is therefore [alloc, death), and the rule
    below excludes exactly the checkpoints created strictly inside it:
    no checkpoint held at the moment of a reuse was created while the run
    was live.

    For the first lifetime of a run, recorded length settles every
    checkpoint created earlier: the run was allocated by growing the
    arena to [blk_idx] slots, so an older checkpoint recorded a prefix
    stopping at or before the run and a rollback to it truncates the run
    away (L1). A checkpoint created from the death on holds no reference
    to the run at all (L2). Those are the two cases the theorem here
    splits on.

    A later lifetime begins while the arena is already longer than
    [blk_idx], so a checkpoint created before it may well have recorded a
    prefix covering the run's position, and L1 says nothing about it.
    What separates the versions that can observe a reuse write from those
    that cannot is then reachability from the root each version fixed at
    its creation; ReuseWindow.v states the rule in those terms, for the
    [k]-th lifetime of a history.

    Modelling choices (see also Reuse.v's header): the observation
    interface [reach]/[obs] and the two facts assumed of it are Reuse.v's,
    used here unchanged; a lifetime is a pair of sequence numbers, the
    slots themselves being fixed by B; and, as in Reuse.v, one reuse
    write per application of the theorem. *)

From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.
From ChampMemory Require Import Arena.
From ChampMemory Require Import Reuse.

Module ReuseLifetimes.

(** * Lifetimes and the history of one run of slots *)

(** One lifetime of a run of slots: the sequence number at which the
    allocator handed the run out, and the number recorded when it died,
    which is the registry's next number at that moment. *)
Record lifetime := {
  lt_alloc : nat;
  lt_death : nat
}.

(** [c] was created while [l] was live: at or after the allocation,
    strictly before the death. *)
Definition created_during {Root : Type} (l : lifetime)
    (c : Reuse.checkpoint Root) : Prop :=
  lt_alloc l <= Reuse.cp_seq c /\ Reuse.cp_seq c < lt_death l.

(** [c] was created before [l] began. *)
Definition created_before {Root : Type} (l : lifetime)
    (c : Reuse.checkpoint Root) : Prop :=
  Reuse.cp_seq c < lt_alloc l.

(** [c] was created at or after the number recorded at [l]'s death. *)
Definition created_after {Root : Type} (l : lifetime)
    (c : Reuse.checkpoint Root) : Prop :=
  lt_death l <= Reuse.cp_seq c.

(** Every checkpoint sits on exactly one side of a lifetime. *)
Lemma lifetime_trichotomy :
  forall (Root : Type) (l : lifetime) (c : Reuse.checkpoint Root),
    created_before l c \/ created_during l c \/ created_after l c.
Proof.
  intros Root l c. unfold created_before, created_during, created_after.
  destruct (le_lt_dec (lt_alloc l) (Reuse.cp_seq c)) as [Hge | Hlt];
    [| left; exact Hlt].
  destruct (le_lt_dec (lt_death l) (Reuse.cp_seq c)) as [Hd | Hd];
    [right; right; exact Hd |].
  right; left; split; assumption.
Qed.

(** The number recorded at a death belongs to the checkpoints created
    after it: no checkpoint held at that moment carries it, and the first
    one created afterwards does. *)
Lemma death_number_is_after_the_death :
  forall (Root : Type) (l : lifetime) (c : Reuse.checkpoint Root),
    Reuse.cp_seq c = lt_death l ->
    created_after l c /\ ~ created_during l c.
Proof.
  intros Root l c Heq. unfold created_after, created_during. rewrite Heq.
  split; [apply Nat.le_refl | intros [_ Hlt]; lia].
Qed.

(** The history of one run of slots: its lifetimes, oldest first. Each
    lifetime ends at or after it begins, and the next one begins at or
    after it ended. *)
Definition ordered_history (hist : list lifetime) : Prop :=
  (forall i l, nth_error hist i = Some l -> lt_alloc l <= lt_death l) /\
  (forall i l1 l2,
     nth_error hist i = Some l1 ->
     nth_error hist (S i) = Some l2 ->
     lt_death l1 <= lt_alloc l2).

Lemma nth_error_earlier_exists :
  forall (A : Type) (l : list A) (i j : nat) (x : A),
    nth_error l j = Some x -> i < j -> exists y, nth_error l i = Some y.
Proof.
  intros A l i j x Hj Hlt.
  destruct (nth_error l i) as [y |] eqn:Hi; [exists y; reflexivity |].
  apply nth_error_None in Hi.
  assert (Hsome : nth_error l j <> None) by (rewrite Hj; discriminate).
  apply nth_error_Some in Hsome. lia.
Qed.

(** A later lifetime of the same run begins at or after an earlier one
    ended, however many lifetimes lie between them. *)
Lemma later_lifetime_starts_after :
  forall (hist : list lifetime) (i j : nat) (li lj : lifetime),
    ordered_history hist ->
    nth_error hist i = Some li ->
    nth_error hist j = Some lj ->
    i < j ->
    lt_death li <= lt_alloc lj.
Proof.
  intros hist i j. revert i.
  induction j as [| j IH]; intros i li lj Hord Hi Hj Hlt; [lia |].
  destruct (Nat.eq_dec i j) as [-> | Hne]; [exact (proj2 Hord j li lj Hi Hj) |].
  destruct (nth_error_earlier_exists lifetime hist j (S j) lj Hj
              (Nat.lt_succ_diag_r j)) as [lm Hm].
  apply (Nat.le_trans _ (lt_alloc lm)).
  - apply (IH i li lm Hord Hi Hm). lia.
  - pose proof (proj1 Hord j lm Hm) as Hspan.
    pose proof (proj2 Hord j lm lj Hm Hj) as Hgap. lia.
Qed.

(** A checkpoint created while one lifetime of a run was live was created
    during no other lifetime of the same run. *)
Lemma lifetimes_do_not_overlap :
  forall (Root : Type) (hist : list lifetime) (i j : nat)
         (li lj : lifetime) (c : Reuse.checkpoint Root),
    ordered_history hist ->
    nth_error hist i = Some li ->
    nth_error hist j = Some lj ->
    i < j ->
    created_during li c -> ~ created_during lj c.
Proof.
  intros Root hist i j li lj c Hord Hi Hj Hlt [_ Hbefore] [Hafter _].
  pose proof (later_lifetime_starts_after hist i j li lj Hord Hi Hj Hlt) as Hgap.
  lia.
Qed.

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

(** A checkpoint whose recorded prefix stops at or before the run reaches
    none of its slots: the rollback truncates them away. This is the case
    recorded length settles on its own, and the only one it settles. *)
Lemma short_prefix_misses_the_block :
  forall (c : Reuse.checkpoint Root) (s : Arena.state Value),
    Reuse.cp_len c <= Reuse.blk_idx B ->
    ~ Reuse.reaches_block reach B (Reuse.cp_root c) (Reuse.rollback c s).
Proof.
  intros c s Hshort [i [[Hlo _] Hreach]].
  pose proof (reach_in_range _ _ _ Hreach) as Hi.
  unfold Reuse.rollback in Hi. rewrite length_firstn in Hi. lia.
Qed.

(** A run whose position no held checkpoint's recorded length reaches is
    free the moment it dies, whatever its lifetime and with no window to
    record: a write into it leaves every held version as it was. *)
Lemma unprotected_position_reuse_preserves_every_held_version :
  forall (held : Reuse.checkpoint Root -> Prop) (s : Arena.state Value)
         (c : Reuse.checkpoint Root) (x : nat) (v : Value),
    (forall c', held c' -> Reuse.cp_len c' <= Reuse.blk_idx B) ->
    held c ->
    Reuse.in_block B x ->
    Reuse.observation_after_rollback obs c (Arena.step s (Arena.Write x v)) =
    Reuse.observation_after_rollback obs c s.
Proof.
  intros held s c x v Hshort Hheld Hx.
  apply (Reuse.write_outside_reach_preserves_observation Value Root Obs reach obs
           reach_in_range obs_agree B c s x v Hx).
  intros i Hi Hreach.
  exact (short_prefix_misses_the_block c s (Hshort c Hheld)
           (ex_intro _ i (conj Hi Hreach))).
Qed.

Section OneLifetime.

(** The lifetime a reuse write follows. *)
Variable L : lifetime.

(** The rule: no checkpoint held at the moment of the reuse was created
    while the run was live. *)
Definition reuse_permitted (held : Reuse.checkpoint Root -> Prop) : Prop :=
  forall c, held c -> ~ created_during L c.

(** A reference to the run is introduced by an allocation, so from the
    death on no version created afterwards reaches any of its slots. *)
Definition dead_block_unreferenced
    (held : Reuse.checkpoint Root -> Prop) (s : Arena.state Value) : Prop :=
  forall c,
    held c ->
    created_after L c ->
    ~ Reuse.reaches_block reach B (Reuse.cp_root c) (Reuse.rollback c s).

(** L2. A checkpoint created at or after the recorded death does not
    reach the run: no slot of it takes part in what that checkpoint
    restores. *)
Lemma later_checkpoint_does_not_reach_block :
  forall (held : Reuse.checkpoint Root -> Prop) (s : Arena.state Value)
         (c : Reuse.checkpoint Root),
    dead_block_unreferenced held s ->
    held c ->
    created_after L c ->
    forall i,
      Reuse.in_block B i -> ~ reach (Reuse.cp_root c) (Reuse.rollback c s) i.
Proof.
  intros held s c Hdead Hheld Hafter i Hi Hreach.
  apply (Hdead c Hheld Hafter). exists i. split; assumption.
Qed.

(** The rule in the two-case form the theorem uses: a held checkpoint
    either recorded a length at or below the run's position (L1, for the
    lifetime that first allocated the run) or was created at or after the
    recorded death. *)
Lemma reuse_rule_splits :
  forall (held : Reuse.checkpoint Root -> Prop) (c : Reuse.checkpoint Root),
    reuse_permitted held ->
    Reuse.earlier_checkpoints_precede_allocation Value Root B (lt_alloc L) held ->
    held c ->
    Reuse.cp_len c <= Reuse.blk_idx B \/ created_after L c.
Proof.
  intros held c Hrule Hhistory Hheld.
  destruct (lifetime_trichotomy Root L c) as [Hbefore | [Hduring | Hafter]].
  - left. destruct (Hhistory c Hheld Hbefore) as [s_c [tr [Hlen [Hvalid Hgrown]]]].
    exact (Reuse.earlier_checkpoint_length_below_block Value Root B c s_c tr
             Hlen Hvalid Hgrown).
  - exfalso. exact (Hrule c Hheld Hduring).
  - right. exact Hafter.
Qed.

(** Reusing the run is invisible to every held version: for every
    checkpoint held at the moment of a reuse write into the run, a
    rollback to it after the write denotes exactly what a rollback to it
    before the write denoted. *)
Theorem reuse_preserves_every_held_version :
  forall (held : Reuse.checkpoint Root -> Prop) (s : Arena.state Value)
         (c : Reuse.checkpoint Root) (x : nat) (v : Value),
    Reuse.block_allocated Value B s ->
    reuse_permitted held ->
    Reuse.earlier_checkpoints_precede_allocation Value Root B (lt_alloc L) held ->
    dead_block_unreferenced held s ->
    held c ->
    Reuse.in_block B x ->
    Reuse.observation_after_rollback obs c (Arena.step s (Arena.Write x v)) =
    Reuse.observation_after_rollback obs c s.
Proof.
  intros held s c x v Halloc Hrule Hhistory Hdead Hheld Hx.
  destruct (reuse_rule_splits held c Hrule Hhistory Hheld) as [Hbelow | Hafter].
  - unfold Reuse.observation_after_rollback.
    rewrite (Reuse.rollback_truncates_block Value Root B c s x v Halloc Hbelow Hx).
    reflexivity.
  - apply (Reuse.write_outside_reach_preserves_observation Value Root Obs reach obs
             reach_in_range obs_agree B c s x v Hx).
    exact (later_checkpoint_does_not_reach_block held s c Hdead Hheld Hafter).
Qed.

(** Demanding that no held checkpoint be created in the closed interval
    forbids strictly more reuses: it also forbids the one permitted when
    a held checkpoint carries exactly the number recorded at the death. *)
Lemma closed_interval_rule_is_stronger :
  forall held : Reuse.checkpoint Root -> Prop,
    Reuse.reuse_permitted Root (lt_alloc L) (lt_death L) held ->
    reuse_permitted held.
Proof.
  intros held Hclosed c Hheld [Hlo Hhi].
  apply (Hclosed c Hheld). split; [exact Hlo | lia].
Qed.

(** The closed-interval rule, being the stronger one, preserves every
    held version too. *)
Corollary reuse_preserves_every_held_version_under_the_closed_rule :
  forall (held : Reuse.checkpoint Root -> Prop) (s : Arena.state Value)
         (c : Reuse.checkpoint Root) (x : nat) (v : Value),
    Reuse.block_allocated Value B s ->
    Reuse.reuse_permitted Root (lt_alloc L) (lt_death L) held ->
    Reuse.earlier_checkpoints_precede_allocation Value Root B (lt_alloc L) held ->
    dead_block_unreferenced held s ->
    held c ->
    Reuse.in_block B x ->
    Reuse.observation_after_rollback obs c (Arena.step s (Arena.Write x v)) =
    Reuse.observation_after_rollback obs c s.
Proof.
  intros held s c x v Halloc Hclosed Hhistory Hdead Hheld Hx.
  apply (reuse_preserves_every_held_version held s c x v Halloc
           (closed_interval_rule_is_stronger held Hclosed) Hhistory Hdead Hheld Hx).
Qed.

End OneLifetime.

End Observation.

End ReuseLifetimes.
