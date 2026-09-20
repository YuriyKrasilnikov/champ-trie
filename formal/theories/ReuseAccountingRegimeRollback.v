(** ReuseAccountingRegimeRollback.v — the shortest runs found for the regimes of
    a rollback: where its target stands in the line of held checkpoints, whether
    a newer checkpoint that saved a prefix of the same length survives it, and —
    position by position — every way the truth and the record can meet.

    A rollback is written as the target together with the status it leaves at
    every position; the side condition is exactly the per-position move, so each
    run states which of the four readings of which position it exercises. Two of
    the moves omit what the plain rollback would have recorded, and are the
    rollback followed by a trim, which is how they appear here: a trim step whose
    position is live from the very number the clock stands at, the mark of a
    revival that has just run. *)
From Stdlib Require Import Arith Lia List Bool.
Import ListNotations.
From ChampMemory Require Import ReuseInventory ReuseLiveness ReuseAccounting
  ReuseAccountingCount ReuseAccountingSteps ReuseAccountingLifecycle
  ReuseAccountingPrune ReuseAccountingRollback ReuseAccountingMachine
  ReuseAccountingRegimes ReuseAccountingRegimeList ReuseAccountingRegimeRuns.
Import ReuseInventory.
Import ReuseLiveness.
Import ReuseAccounting.
Import ReuseAccountingSteps.
Import ReuseAccountingRollback.
Import ReuseAccountingRegimes.
Import ReuseAccountingRegimeList.
Import ReuseAccountingRegimeRuns.

Module ReuseAccountingRegimeRollback.

(** * The statuses the rollbacks leave *)
Definition nsNone : nat -> status := fun _ => SNone.
Definition nsAt (v : status) : nat -> status := sset (fun _ => SNone) 0 v.
Lemma nsNone_move : forall s T, cp_len T = 0 ->
  forall p, rb_stat Ver s T (ar_time s) p (nsNone p).
Proof. intros s T Hlen p. left. split; [lia | reflexivity]. Qed.
Lemma nsAt_off : forall v p, nsAt v (S p) = SNone.
Proof. intros v p. reflexivity. Qed.
Lemma nsAt_on : forall v, nsAt v 0 = v.
Proof. intros v. reflexivity. Qed.

(** * Where the target stands in the line *)
Definition length_RollbackNewestNoSibling := 3.
Theorem regime_RollbackNewestNoSibling_needs_at_most :
  Within 3 RollbackNewestNoSibling.
Proof.
  assert (HT : In k1 (ar_held A2)) by (left; reflexivity).
  assert (Hm : forall p, rb_stat Ver A2 k1 (ar_time A2) p (nsNone p))
    by exact (nsNone_move A2 k1 eq_refl).
  apply (witness 2 RollbackNewestNoSibling A2 (s_rollback A2 k1 nsNone) rA2
    (as_rollback A2 k1 nsNone HT Hm)).
  exists k1. split; [exact (rollback_holds A2 k1 nsNone HT Hm) |].
  intros c [<- | [<- | []]]; simpl; lia. Qed.
Definition length_RollbackOldestWithSibling := 3.
Theorem regime_RollbackOldestWithSibling_needs_at_most :
  Within 3 RollbackOldestWithSibling.
Proof.
  assert (HT : In k0 (ar_held A2)) by (right; left; reflexivity).
  assert (Hm : forall p, rb_stat Ver A2 k0 (ar_time A2) p (nsNone p))
    by exact (nsNone_move A2 k0 eq_refl).
  apply (witness 2 RollbackOldestWithSibling A2 (s_rollback A2 k0 nsNone) rA2
    (as_rollback A2 k0 nsNone HT Hm)).
  exists k0. split; [exact (rollback_holds A2 k0 nsNone HT Hm) |].
  split; [intros c [<- | [<- | []]]; simpl; lia |].
  exists k1. split; [left; reflexivity | simpl; split; [lia | reflexivity]]. Qed.
Definition length_RollbackMiddleWithSibling := 4.
Theorem regime_RollbackMiddleWithSibling_needs_at_most :
  Within 4 RollbackMiddleWithSibling.
Proof.
  assert (HT : In k1 (ar_held A3)) by (right; left; reflexivity).
  assert (Hm : forall p, rb_stat Ver A3 k1 (ar_time A3) p (nsNone p))
    by exact (nsNone_move A3 k1 eq_refl).
  apply (witness 3 RollbackMiddleWithSibling A3 (s_rollback A3 k1 nsNone) rA3
    (as_rollback A3 k1 nsNone HT Hm)).
  exists k1. split; [exact (rollback_holds A3 k1 nsNone HT Hm) |].
  split; [exists k0; split; [right; right; left; reflexivity | simpl; lia] |].
  exists k2. split; [left; reflexivity | simpl; split; [lia | reflexivity]]. Qed.
Definition length_RollbackOldestNoSibling := 4.
Theorem regime_RollbackOldestNoSibling_needs_at_most :
  Within 4 RollbackOldestNoSibling.
Proof.
  assert (HT : In k0 (ar_held E3)) by (rewrite (proj1 E3_facts); right; left; reflexivity).
  assert (Hm : forall p, rb_stat Ver E3 k0 (ar_time E3) p (nsNone p))
    by exact (nsNone_move E3 k0 eq_refl).
  apply (witness 3 RollbackOldestNoSibling E3 (s_rollback E3 k0 nsNone) rE3
    (as_rollback E3 k0 nsNone HT Hm)).
  exists k0. split; [exact (rollback_holds E3 k0 nsNone HT Hm) |].
  split; [rewrite (proj1 E3_facts); intros c [<- | [<- | []]]; simpl; lia |].
  split; [rewrite (proj1 E3_facts); eexists; split;
            [left; reflexivity | simpl; lia] |].
  intros c Hc. simpl in Hc. destruct Hc as [<- | []]. simpl. lia. Qed.
Definition length_RollbackMiddleNoSibling := 5.
Theorem regime_RollbackMiddleNoSibling_needs_at_most :
  Within 5 RollbackMiddleNoSibling.
Proof.
  assert (HT : In k1 (ar_held F4)) by (rewrite F4_held; right; left; reflexivity).
  assert (Hm : forall p, rb_stat Ver F4 k1 (ar_time F4) p (nsNone p))
    by exact (nsNone_move F4 k1 eq_refl).
  apply (witness 4 RollbackMiddleNoSibling F4 (s_rollback F4 k1 nsNone) rF4
    (as_rollback F4 k1 nsNone HT Hm)).
  exists k1. split; [exact (rollback_holds F4 k1 nsNone HT Hm) |].
  split; [rewrite F4_held; exists k0; split;
            [right; right; left; reflexivity | simpl; lia] |].
  split; [rewrite F4_held; eexists; split; [left; reflexivity | simpl; lia] |].
  intros c Hc. simpl in Hc. destruct Hc as [<- | [<- | []]]; simpl; lia. Qed.

(** * One position the target finds alive *)
Definition length_StaysLiveUntouched := 3.
Theorem regime_StaysLiveUntouched_needs_at_most : Within 3 StaysLiveUntouched.
Proof.
  assert (HT : In q0 (ar_held Q2)) by (rewrite (proj1 (proj2 Q2_facts)); left; reflexivity).
  assert (Hm : forall p, rb_stat Ver Q2 q0 (ar_time Q2) p (nsAt (SLive 0 None) p)).
  { intros p. destruct p as [| p]; [| left; split; [simpl; lia | reflexivity]].
    right. split; [simpl; lia |]. left.
    split; [right; simpl; lia | split; [exact I |]].
    right. split; [exact I | reflexivity]. }
  apply (witness 2 StaysLiveUntouched Q2 (s_rollback Q2 q0 (nsAt (SLive 0 None))) rQ2
    (as_rollback Q2 q0 _ HT Hm)).
  exists q0, 0. split; [exact (rollback_holds Q2 q0 _ HT Hm) |].
  split; [simpl; lia | split; [exact I | reflexivity]]. Qed.
Definition length_RevivedWithRecordAndStretch := 5.
Theorem regime_RevivedWithRecordAndStretch_needs_at_most :
  Within 5 RevivedWithRecordAndStretch.
Proof.
  assert (HT : In q0 (ar_held Q4)) by (right; left; reflexivity).
  apply (witness 4 RevivedWithRecordAndStretch Q4 Q5 rQ4
    (as_rollback Q4 q0 nsQ5 HT Q5_move)).
  exists q0, 0, {| e_from := 0; e_death := 1; e_gaps := [] |}, 0, 0.
  split; [exact (rollback_holds Q4 q0 nsQ5 HT Q5_move) |].
  split; [simpl; lia | split; [reflexivity | split; [reflexivity | simpl; lia]]]. Qed.
Definition length_RevivedDroppedPosition := 5.
Theorem regime_RevivedDroppedPosition_needs_at_most :
  Within 5 RevivedDroppedPosition.
Proof.
  assert (HT : In q0 (ar_held Q4x)) by (left; reflexivity).
  assert (Hm : forall p, rb_stat Ver Q4x q0 (ar_time Q4x) p (nsAt (SLive 1 None) p)).
  { intros p. destruct p as [| p]; [| left; split; [simpl; lia | reflexivity]].
    right. split; [simpl; lia |]. right. left.
    split; [alive_at 0 1 | split; [intros Hx; destruct Hx |
    split; [intros Hx; destruct Hx | reflexivity]]]. }
  apply (witness 4 RevivedDroppedPosition Q4x (s_rollback Q4x q0 _) rQ4x
    (as_rollback Q4x q0 _ HT Hm)).
  exists q0, 0. split; [exact (rollback_holds Q4x q0 _ HT Hm) |].
  split; [simpl; lia | split; [reflexivity | reflexivity]]. Qed.

(** * One position the target finds out of the live trie *)
Definition length_KeptFreeStaysFree := 4.
Theorem regime_KeptFreeStaysFree_needs_at_most : Within 4 KeptFreeStaysFree.
Proof.
  assert (HT : In g0 (ar_held G3)) by (rewrite (proj1 (proj2 (proj2 G3_facts))); left; reflexivity).
  assert (Hm : forall p, rb_stat Ver G3 g0 (ar_time G3) p (nsAt SFree p)).
  { intros p. destruct p as [| p]; [| left; split; [simpl; lia | reflexivity]].
    right. split; [simpl; lia |]. right. right. right.
    split; [no_alive | split; [intros Hx; destruct Hx |
    left; split; [intros Hx; destruct Hx | reflexivity]]]. }
  apply (witness 3 KeptFreeStaysFree G3 (s_rollback G3 g0 _) rG3
    (as_rollback G3 g0 _ HT Hm)).
  exists g0, 0. split; [exact (rollback_holds G3 g0 _ HT Hm) |].
  split; [simpl; lia | split; [exact (proj1 G3_facts) | reflexivity]]. Qed.
Definition length_KeptBornAfterTarget := 6.
Theorem regime_KeptBornAfterTarget_needs_at_most : Within 6 KeptBornAfterTarget.
Proof.
  assert (HT : In g0 (ar_held G5d)) by (rewrite (proj2 (proj2 (proj2 G5d_facts))); left; reflexivity).
  assert (Hm : forall p, rb_stat Ver G5d g0 (ar_time G5d) p
                 (nsAt (SDead {| e_from := 1; e_death := 1; e_gaps := [] |} 1 1) p)).
  { intros p. destruct p as [| p]; [| left; split; [simpl; lia | reflexivity]].
    right. split; [simpl; lia |]. right. right. right.
    split; [no_alive | split].
    - intros [[Hx _] _]. simpl in Hx. lia.
    - left. split; [intros Hx; destruct Hx | reflexivity]. }
  apply (witness 5 KeptBornAfterTarget G5d (s_rollback G5d g0 _) rG5d
    (as_rollback G5d g0 _ HT Hm)).
  exists g0, 0, {| e_from := 1; e_death := 1; e_gaps := [] |}, 1, 1.
  split; [exact (rollback_holds G5d g0 _ HT Hm) |].
  split; [simpl; lia | split; [exact (proj1 G5d_facts) |
  split; [reflexivity | simpl; lia]]]. Qed.
Definition length_KeptTargetInsideStretch := 7.
Theorem regime_KeptTargetInsideStretch_needs_at_most :
  Within 7 KeptTargetInsideStretch.
Proof.
  assert (HT : In q1 (ar_held Q6)) by (left; reflexivity).
  assert (Hm : forall p, rb_stat Ver Q6 q1 (ar_time Q6) p
                 (nsAt (SDead {| e_from := 0; e_death := 2; e_gaps := [(1, 2)] |} 0 1) p)).
  { intros p. destruct p as [| p]; [| left; split; [simpl; lia | reflexivity]].
    right. split; [simpl; lia |]. right. right. right.
    split; [no_alive | split].
    - intros [_ Hg]. apply Hg. alive_at 1 2.
    - left. split; [intros Hx; destruct Hx | reflexivity]. }
  apply (witness 6 KeptTargetInsideStretch Q6 (s_rollback Q6 q1 _) rQ6
    (as_rollback Q6 q1 _ HT Hm)).
  exists q1, 0, {| e_from := 0; e_death := 2; e_gaps := [(1, 2)] |}, 0, 1.
  split; [exact (rollback_holds Q6 q1 _ HT Hm) |].
  split; [simpl; lia | split; [exact (proj1 Q6_facts) |
  split; [reflexivity | alive_at 1 2]]]. Qed.

(** * One live position the target finds out of the live trie *)
Definition length_DemotedToFreeByLiveFrom := 5.
Theorem regime_DemotedToFreeByLiveFrom_needs_at_most :
  Within 5 DemotedToFreeByLiveFrom.
Proof.
  assert (HT : In g0 (ar_held G4)) by (rewrite (proj1 (proj2 (proj2 G4_facts))); left; reflexivity).
  assert (Hm : forall p, rb_stat Ver G4 g0 (ar_time G4) p (nsAt SFree p)).
  { intros p. destruct p as [| p]; [| left; split; [simpl; lia | reflexivity]].
    right. split; [simpl; lia |]. right. right. right.
    split; [intros [Ha | Hb]; [revert Ha; no_alive | simpl in Hb; lia] | split].
    - intros [Hx _]. simpl in Hx. lia.
    - right. split; [exact I |]. left. split; [| reflexivity].
      intros c Hc Hle. rewrite (proj1 (proj2 (proj2 G4_facts))) in Hc.
      destruct Hc as [<- | []]. right. simpl. lia. }
  apply (witness 4 DemotedToFreeByLiveFrom G4 (s_rollback G4 g0 _) rG4
    (as_rollback G4 g0 _ HT Hm)).
  exists g0, 0, 1, 1, []. split; [exact (rollback_holds G4 g0 _ HT Hm) |].
  split; [simpl; lia | split; [exact (proj1 G4_facts) |
  split; [reflexivity | simpl; lia]]]. Qed.
Definition length_DemotedToDeadByLiveFrom := 6.
Theorem regime_DemotedToDeadByLiveFrom_needs_at_most :
  Within 6 DemotedToDeadByLiveFrom.
Proof.
  assert (HT : In g0 (ar_held G5))
    by (rewrite (proj1 (proj2 G5_facts)); right; left; reflexivity).
  assert (Hm : forall p, rb_stat Ver G5 g0 (ar_time G5) p
                 (nsAt (SDead {| e_from := 1; e_death := 2; e_gaps := [] |} 1 1) p)).
  { intros p. destruct p as [| p]; [| left; split; [simpl; lia | reflexivity]].
    right. split; [simpl; lia |]. right. right. right.
    split; [intros [Ha | Hb]; [revert Ha; no_alive | simpl in Hb; lia] | split].
    - intros [Hx _]. simpl in Hx. lia.
    - right. split; [exact I |]. right. exists 1, 1.
      split; [simpl; lia | split].
      + intros c Hc Hle Hlen Hfrom. rewrite (proj1 (proj2 G5_facts)) in Hc.
        destruct Hc as [<- | [<- | []]]; simpl in Hfrom |- *; lia.
      + split; [| reflexivity].
        intros c Hc Hle Hlen. rewrite (proj1 (proj2 G5_facts)) in Hc.
        destruct Hc as [<- | [<- | []]]; simpl; lia. }
  apply (witness 5 DemotedToDeadByLiveFrom G5 (s_rollback G5 g0 _) rG5
    (as_rollback G5 g0 _ HT Hm)).
  exists g0, 0, 1, 1, [], {| e_from := 1; e_death := 2; e_gaps := [] |}, 1, 1.
  split; [exact (rollback_holds G5 g0 _ HT Hm) |].
  split; [simpl; lia | split; [exact (proj1 (proj2 (proj2 G5_facts))) |
  split; [reflexivity | simpl; lia]]]. Qed.
Definition length_DemotedByStretch := 6.
Theorem regime_DemotedByStretch_needs_at_most : Within 6 DemotedByStretch.
Proof.
  assert (HT : In q1 (ar_held Q5)) by (left; reflexivity).
  assert (Hm : forall p, rb_stat Ver Q5 q1 (ar_time Q5) p
                 (nsAt (SDead {| e_from := 0; e_death := 2; e_gaps := [(1, 2)] |} 0 1) p)).
  { intros p. destruct p as [| p]; [| left; split; [simpl; lia | reflexivity]].
    right. split; [simpl; lia |]. right. right. right.
    split; [intros [Ha | Hb]; [revert Ha; no_alive | simpl in Hb; lia] | split].
    - intros [_ Hg]. apply Hg. alive_at 1 2.
    - right. split; [exact I |]. right. exists 0, 1.
      split; [simpl; lia | split].
      + intros c [<- | [<- | []]] Hle Hlen Hfrom; simpl; lia.
      + split; [intros c [<- | [<- | []]] Hle Hlen; simpl; lia | reflexivity]. }
  apply (witness 5 DemotedByStretch Q5 (s_rollback Q5 q1 _) rQ5
    (as_rollback Q5 q1 _ HT Hm)).
  exists q1, 0, 2, 0, [(1, 2)]. split; [exact (rollback_holds Q5 q1 _ HT Hm) |].
  split; [simpl; lia | split; [exact (proj1 Q5_facts) |
  split; [intros Hx; destruct Hx | split; [discriminate |
  split; [discriminate | alive_at 1 2]]]]]. Qed.
Definition length_UntrackedByDroppedHistory := 7.
Theorem regime_UntrackedByDroppedHistory_needs_at_most :
  Within 7 UntrackedByDroppedHistory.
Proof.
  assert (HT : In q1 (ar_held Q6d)) by (left; reflexivity).
  assert (Hm : forall p, rb_stat Ver Q6d q1 (ar_time Q6d) p (nsAt SDropped p)).
  { intros p. destruct p as [| p]; [| left; split; [simpl; lia | reflexivity]].
    right. split; [simpl; lia |]. right. right. left.
    split; [intros [Ha | Hb]; [revert Ha; no_alive | simpl in Hb; lia] |
    split; [exact I | reflexivity]]. }
  apply (witness 6 UntrackedByDroppedHistory Q6d (s_rollback Q6d q1 _) rQ6d
    (as_rollback Q6d q1 _ HT Hm)).
  exists q1, 0. split; [exact (rollback_holds Q6d q1 _ HT Hm) |].
  split; [simpl; lia | split; [exact I | reflexivity]]. Qed.

(** * The positions the target's prefix does not reach *)
Definition length_LiveEntryTruncatedAway := 3.
Theorem regime_LiveEntryTruncatedAway_needs_at_most :
  Within 3 LiveEntryTruncatedAway.
Proof.
  assert (HT : In k0 (ar_held E2))
    by (rewrite (proj1 (proj2 (proj2 E2_facts))); left; reflexivity).
  assert (Hm : forall p, rb_stat Ver E2 k0 (ar_time E2) p (nsNone p))
    by exact (nsNone_move E2 k0 eq_refl).
  apply (witness 2 LiveEntryTruncatedAway E2 (s_rollback E2 k0 nsNone) rE2
    (as_rollback E2 k0 nsNone HT Hm)).
  exists k0, 0. split; [exact (rollback_holds E2 k0 nsNone HT Hm) |].
  split; [simpl; lia |].
  split; [rewrite (proj1 E2_facts); exact I | reflexivity]. Qed.
Definition length_SuffixEntryTruncatedAway := 4.
Theorem regime_SuffixEntryTruncatedAway_needs_at_most :
  Within 4 SuffixEntryTruncatedAway.
Proof.
  assert (HT : In k0 (ar_held E3d))
    by (rewrite (proj1 (proj2 (proj2 E3d_facts))); left; reflexivity).
  assert (Hm : forall p, rb_stat Ver E3d k0 (ar_time E3d) p (nsNone p))
    by exact (nsNone_move E3d k0 eq_refl).
  apply (witness 3 SuffixEntryTruncatedAway E3d (s_rollback E3d k0 nsNone) rE3d
    (as_rollback E3d k0 nsNone HT Hm)).
  exists k0, 0, {| e_from := 0; e_death := 1; e_gaps := [] |}, 0, 0.
  split; [exact (rollback_holds E3d k0 nsNone HT Hm) |].
  split; [simpl; lia | split; [exact (proj1 E3d_facts) | reflexivity]]. Qed.
Definition length_DroppedEntryTruncatedAway := 5.
Theorem regime_DroppedEntryTruncatedAway_needs_at_most :
  Within 5 DroppedEntryTruncatedAway.
Proof.
  assert (HT : In k0 (ar_held E4d)) by (left; reflexivity).
  assert (Hm : forall p, rb_stat Ver E4d k0 (ar_time E4d) p (nsNone p))
    by exact (nsNone_move E4d k0 eq_refl).
  apply (witness 4 DroppedEntryTruncatedAway E4d (s_rollback E4d k0 nsNone) rE4d
    (as_rollback E4d k0 nsNone HT Hm)).
  exists k0, 0. split; [exact (rollback_holds E4d k0 nsNone HT Hm) |].
  split; [simpl; lia | split; reflexivity]. Qed.

(** * The two moves that record less than the plain rollback *)
(** The just-revived position's record: live from the number the clock stands at,
    carrying the span it spent out of the live trie. *)
Lemma the_revived_record : ar_stat Q6p 0 = SLive (ar_time Q6p) (Some (0, [(1, 2)])) /\
  ar_held Q6p = [q0] /\ ar_time Q6p = 2.
Proof. repeat split; reflexivity. Qed.
Lemma the_revived_gap_is_needless : ReuseAccountingSteps.gaps_needless Ver Q6p 0 [].
Proof. intros c [Hc Hlen] Hin. rewrite (proj1 (proj2 the_revived_record)) in Hc.
  destruct Hc as [<- | []]. exfalso. revert Hin. no_alive. Qed.
Definition length_RevivedWithRecordNoStretch := 7.
Theorem regime_RevivedWithRecordNoStretch_needs_at_most :
  Within 7 RevivedWithRecordNoStretch.
Proof.
  assert (Hne : ar_stat Q6p 0 <> SNone) by discriminate.
  assert (Hincl : incl ([] : list stretch) (gaps_of (ar_stat Q6p 0)))
    by (intros x Hx; destruct Hx).
  apply (witness 6 RevivedWithRecordNoStretch Q6p
    (s_touch Q6p 0 (regaps (ar_stat Q6p 0) [])) rQ6p
    (as_prune_gaps Q6p 0 [] Hne Hincl the_revived_gap_is_needless)).
  split; [exact (ex_intro _ 0 (ex_intro _ [] (conj Hne (conj Hincl
    (conj the_revived_gap_is_needless (touch_holds Q6p 0 _)))))) |].
  exists 0, 0, [(1, 2)], [], 1.
  split; [exact (proj1 the_revived_record) |].
  split; [left; reflexivity |].
  split; [reflexivity | intros Hx; destruct Hx]. Qed.
Definition length_PruneGapsBoth := 7.
Theorem regime_PruneGapsBoth_needs_at_most : Within 7 PruneGapsBoth.
Proof.
  assert (Hne : ar_stat Q6p 0 <> SNone) by discriminate.
  assert (Hincl : incl ([] : list stretch) (gaps_of (ar_stat Q6p 0)))
    by (intros x Hx; destruct Hx).
  apply (witness 6 PruneGapsBoth Q6p
    (s_touch Q6p 0 (regaps (ar_stat Q6p 0) [])) rQ6p
    (as_prune_gaps Q6p 0 [] Hne Hincl the_revived_gap_is_needless)).
  split; [exact (ex_intro _ 0 (ex_intro _ [] (conj Hne (conj Hincl
    (conj the_revived_gap_is_needless (touch_holds Q6p 0 _)))))) |].
  exists 0, [], (1, 2). split; [reflexivity |].
  split; [exact the_revived_gap_is_needless |].
  split; [intros c Hc Hin; exfalso; rewrite (proj1 (proj2 the_revived_record)) in Hc;
          destruct Hc as [<- | []]; revert Hin; no_alive |].
  split; [left; reflexivity | intros Hx; destruct Hx]. Qed.
Definition length_RevivedWithoutRecordByPrune := 7.
Theorem regime_RevivedWithoutRecordByPrune_needs_at_most :
  Within 7 RevivedWithoutRecordByPrune.
Proof.
  assert (Hne : ReuseAccountingSteps.history_needless Ver Q6p 0 0 [(1, 2)]).
  { intros c [Hc Hlen]. rewrite (proj1 (proj2 the_revived_record)) in Hc.
    destruct Hc as [<- | []]. split; [simpl; lia | no_alive]. }
  apply (witness 6 RevivedWithoutRecordByPrune Q6p
    (s_touch Q6p 0 (SLive 2 None)) rQ6p
    (as_prune_history Q6p 0 2 0 [(1, 2)] (proj1 the_revived_record) Hne)).
  split; [exact (ex_intro _ 0 (ex_intro _ 2 (ex_intro _ 0 (ex_intro _ [(1, 2)]
    (conj (proj1 the_revived_record) (conj Hne (touch_holds Q6p 0 _))))))) |].
  exists 0, 0, [(1, 2)]. split; [exact (proj1 the_revived_record) | reflexivity]. Qed.
Definition length_PruneGapsOnDeadEntry := 8.
Theorem regime_PruneGapsOnDeadEntry_needs_at_most : Within 8 PruneGapsOnDeadEntry.
Proof.
  assert (Hfacts : ar_stat Q7r 0 =
      SDead {| e_from := 0; e_death := 2; e_gaps := [(1, 2)] |} 0 1 /\
      ar_held Q7r = [q0]) by (split; reflexivity).
  assert (Hne : ar_stat Q7r 0 <> SNone) by discriminate.
  assert (Hincl : incl ([] : list stretch) (gaps_of (ar_stat Q7r 0)))
    by (intros x Hx; destruct Hx).
  assert (Hgn : ReuseAccountingSteps.gaps_needless Ver Q7r 0 []).
  { intros c [Hc Hlen] Hin. rewrite (proj2 Hfacts) in Hc.
    destruct Hc as [<- | []]. exfalso. revert Hin. no_alive. }
  apply (witness 7 PruneGapsOnDeadEntry Q7r
    (s_touch Q7r 0 (regaps (ar_stat Q7r 0) [])) rQ7r
    (as_prune_gaps Q7r 0 [] Hne Hincl Hgn)).
  split; [exact (ex_intro _ 0 (ex_intro _ [] (conj Hne (conj Hincl
    (conj Hgn (touch_holds Q7r 0 _)))))) |].
  exists 0, {| e_from := 0; e_death := 2; e_gaps := [(1, 2)] |}, 0, 1, [], (1, 2).
  split; [exact (proj1 Hfacts) |]. split; [reflexivity |].
  split; [exact Hgn | split; [left; reflexivity | intros Hx; destruct Hx]]. Qed.

End ReuseAccountingRegimeRollback.
