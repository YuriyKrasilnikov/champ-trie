(** ReuseAccountingRegimeRuns.v — the shortest runs found for the regimes of the
    checkpoint line, of allocation and reuse, of a position leaving the live
    trie, of the two trims, and of the two budget refusals.

    Every run starts from the empty arena and is built one transition at a time,
    so its length is the number of machine steps it takes. Public calls and
    machine steps are not the same count: a checkpoint is one step, an insert
    that allocates is one step, an insert that reuses is a claim and — where the
    record it writes is read by nobody — the trim that follows it, and a remove
    is one step.

    One arena carries all of them. Positions are numbered from zero, a version is
    written as the set of positions it reaches, and every checkpoint records the
    number the clock stood at, the length of the arena it saved, and the version
    it holds. *)
From Stdlib Require Import Arith Lia List Bool.
Import ListNotations.
From ChampMemory Require Import ReuseInventory ReuseLiveness ReuseAccounting
  ReuseAccountingCount ReuseAccountingSteps ReuseAccountingLifecycle
  ReuseAccountingPrune ReuseAccountingRollback ReuseAccountingMachine
  ReuseAccountingRegimes ReuseAccountingRegimeList.
Import ReuseInventory.
Import ReuseLiveness.
Import ReuseAccounting.
Import ReuseAccountingSteps.
Import ReuseAccountingRollback.
Import ReuseAccountingRegimes.
Import ReuseAccountingRegimeList.

Module ReuseAccountingRegimeRuns.

(** * Reading the runs *)
Definition Enters (rg : regime) (s s' : ST) : Prop :=
  ReuseAccountingRegimeList.enters Ver sees rg s s'.
Definition Within (n : nat) (rg : regime) : Prop :=
  ReuseAccountingRegimeList.entered_within Ver sees reaches_in n rg.
Lemma witness : forall n rg s s', reaches_in n s -> Step s s' -> Enters rg s s' ->
  Within (S n) rg.
Proof. intros n rg s s' Hr Hst He.
  exact (ex_intro _ n (ex_intro _ s (ex_intro _ s'
    (conj (Nat.le_refl (S n)) (conj Hr (conj Hst He)))))). Qed.

Ltac no_alive := intros [bb [dd [Hin Hr]]]; simpl in Hin, Hr;
  repeat (destruct Hin as [Heq | Hin]; [injection Heq as Ha Hb; lia |]);
  destruct Hin.
Ltac alive_at b d := exists b, d; simpl; split; [tauto | lia].

(** * The versions and the checkpoints the runs use *)
Definition r1 : Ver := upd nothing 0 true.
Definition r1' : Ver := upd r1 0 false.
(** Checkpoints over an empty arena. *)
Definition k0 : CP := {| cp_seq := 0; cp_len := 0; cp_root := nothing |}.
Definition k1 : CP := {| cp_seq := 1; cp_len := 0; cp_root := nothing |}.
Definition k2 : CP := {| cp_seq := 2; cp_len := 0; cp_root := nothing |}.
(** Checkpoints over an arena one position long. *)
Definition q0 : CP := {| cp_seq := 0; cp_len := 1; cp_root := r1 |}.
Definition q1 : CP := {| cp_seq := 1; cp_len := 1; cp_root := r1' |}.

(** * A run of checkpoints over an empty arena *)
Definition A1 := s_register Init.
Definition A2 := s_register A1.
Definition A3 := s_register A2.
Lemma rA1 : reaches_in 1 A1.
Proof. exact (ri_next 0 Init A1 ri_here (as_register Init)). Qed.
Lemma rA2 : reaches_in 2 A2.
Proof. exact (ri_next 1 A1 A2 rA1 (as_register A1)). Qed.
Lemma rA3 : reaches_in 3 A3.
Proof. exact (ri_next 2 A2 A3 rA2 (as_register A2)). Qed.
Lemma A_held : ar_held A1 = [k0] /\ ar_held A2 = [k1; k0] /\
  ar_held A3 = [k2; k1; k0].
Proof. repeat split; reflexivity. Qed.

(** * A run of one position with nothing held *)
Definition P1 := s_fresh Init.
Definition P2 := s_die P1 0 SFree.
Definition P3 := s_claim P2 0.
Definition P4 := s_register P3.
Definition P5 := s_die P4 0 (dead_of P4 0 0 0).
Lemma rP1 : reaches_in 1 P1.
Proof. exact (ri_next 0 Init P1 ri_here (as_fresh Init)). Qed.
Lemma P1_stat : ar_stat P1 0 = SLive 0 None.
Proof. reflexivity. Qed.
Lemma rP2 : reaches_in 2 P2.
Proof. exact (ri_next 1 P1 P2 rP1
  (as_die_free P1 0 0 None P1_stat (fun c Hc => match Hc with end))). Qed.
Lemma P2_stat : ar_stat P2 0 = SFree /\ ar_hist P2 0 = [(0, 0)].
Proof. split; reflexivity. Qed.
Lemma rP3 : reaches_in 3 P3.
Proof. exact (ri_next 2 P2 P3 rP2 (as_claim P2 0 (or_introl (proj1 P2_stat)))). Qed.
Lemma P3_stat : ar_stat P3 0 = SLive 0 (Some (0, [])).
Proof. reflexivity. Qed.
Lemma rP4 : reaches_in 4 P4.
Proof. exact (ri_next 3 P3 P4 rP3 (as_register P3)). Qed.
Lemma P4_facts : ar_stat P4 0 = SLive 0 (Some (0, [])) /\ ar_time P4 = 1 /\
  ar_held P4 = [{| cp_seq := 0; cp_len := 1; cp_root := ar_root P3 |}].
Proof. repeat split; reflexivity. Qed.

(** * A run that parks a position under a window and brings it back *)
Definition Q2 := s_register P1.
Definition Q3 := s_die Q2 0 (dead_of Q2 0 0 0).
Definition Q4 := s_register Q3.
Definition nsQ5 : nat -> status :=
  sset (fun _ => SNone) 0 (SLive 2 (Some (0, [(1, 2)]))).
Definition Q5 := s_rollback Q4 q0 nsQ5.
Definition Q6 := s_die Q5 0 (dead_of Q5 0 0 1).
Lemma rQ2 : reaches_in 2 Q2.
Proof. exact (ri_next 1 P1 Q2 rP1 (as_register P1)). Qed.
Lemma Q2_facts : ar_time Q2 = 1 /\ ar_held Q2 = [q0] /\
  ar_stat Q2 0 = SLive 0 None /\ ar_hist Q2 0 = [].
Proof. repeat split; reflexivity. Qed.
Lemma Q3_window : ReuseAccountingSteps.death_window Ver Q2 0 0 0.
Proof. split; [simpl; lia | split];
  intros c [<- | []] Hlen; simpl in Hlen |- *; lia. Qed.
Lemma rQ3 : reaches_in 3 Q3.
Proof. exact (ri_next 2 Q2 Q3 rQ2
  (as_die_dead Q2 0 0 None 0 0 (proj1 (proj2 (proj2 Q2_facts))) Q3_window)). Qed.
Lemma Q3_facts : ar_stat Q3 0 = SDead {| e_from := 0; e_death := 1; e_gaps := [] |} 0 0
  /\ ar_hist Q3 0 = [(0, 1)] /\ ar_time Q3 = 1 /\ ar_held Q3 = [q0].
Proof. repeat split; reflexivity. Qed.
Lemma rQ4 : reaches_in 4 Q4.
Proof. exact (ri_next 3 Q3 Q4 rQ3 (as_register Q3)). Qed.
Lemma Q4_facts : ar_time Q4 = 2 /\ ar_held Q4 = [q1; q0] /\
  ar_stat Q4 0 = SDead {| e_from := 0; e_death := 1; e_gaps := [] |} 0 0 /\
  ar_hist Q4 0 = [(0, 1)] /\ ar_len Q4 = 1.
Proof. repeat split; reflexivity. Qed.
(** The rollback that revives the position, recording the span it spent out of
    the live trie. *)
Lemma Q5_move : forall p, rb_stat Ver Q4 q0 (ar_time Q4) p (nsQ5 p).
Proof. intros p. destruct p as [| p];
  [| left; split; [simpl; lia | reflexivity]].
  right. split; [simpl; lia |]. left. split; [alive_at 0 1 |].
  split; [split; [simpl; lia | no_alive] |].
  left. exists {| e_from := 0; e_death := 1; e_gaps := [] |}, 0, 0.
  split; reflexivity. Qed.
Lemma rQ5 : reaches_in 5 Q5.
Proof. exact (ri_next 4 Q4 Q5 rQ4
  (as_rollback Q4 q0 nsQ5 (or_intror (or_introl eq_refl)) Q5_move)). Qed.
Lemma Q5_facts : ar_stat Q5 0 = SLive 2 (Some (0, [(1, 2)])) /\
  ar_hist Q5 0 = [(0, 1)] /\ ar_time Q5 = 2 /\ ar_held Q5 = [q1; q0] /\
  ar_len Q5 = 1.
Proof. repeat split; reflexivity. Qed.
Lemma Q6_window : ReuseAccountingSteps.death_window Ver Q5 0 0 1.
Proof. split; [simpl; lia | split];
  intros c [<- | [<- | []]] Hlen; simpl in Hlen |- *; lia. Qed.
Lemma rQ6 : reaches_in 6 Q6.
Proof. exact (ri_next 5 Q5 Q6 rQ5 (as_die_dead Q5 0 2 (Some (0, [(1, 2)])) 0 1
  (proj1 Q5_facts) Q6_window)). Qed.
Lemma Q6_facts :
  ar_stat Q6 0 = SDead {| e_from := 0; e_death := 2; e_gaps := [(1, 2)] |} 0 1 /\
  ar_hist Q6 0 = [(0, 1); (2, 2)] /\ ar_time Q6 = 2 /\ ar_held Q6 = [q1; q0] /\
  ar_len Q6 = 1.
Proof. repeat split; reflexivity. Qed.

(** * The same run with the newer checkpoint released, and with records given up *)
Definition Q5r := s_release Q4 [q1].
Definition Q6r := s_claim Q5r 0.
Definition Q6p := s_release Q5 [q0].
Definition Q7r := s_release Q6 [q0].
Definition Q4x := s_touch Q3 0 SDropped.
Definition Q6d := s_touch Q5 0 (SLive 2 None).
Lemma rQ5r : reaches_in 5 Q5r.
Proof. exact (ri_next 4 Q4 Q5r rQ4
  (as_release Q4 [q1] (fun c Hc => or_introl (match Hc with
     | or_introl H => H | or_intror F => match F with end end)))). Qed.
Lemma rQ6p : reaches_in 6 Q6p.
Proof. exact (ri_next 5 Q5 Q6p rQ5
  (as_release Q5 [q0] (fun c Hc => or_intror (or_introl (match Hc with
     | or_introl H => H | or_intror F => match F with end end))))). Qed.
Lemma rQ7r : reaches_in 7 Q7r.
Proof. exact (ri_next 6 Q6 Q7r rQ6
  (as_release Q6 [q0] (fun c Hc => or_intror (or_introl (match Hc with
     | or_introl H => H | or_intror F => match F with end end))))). Qed.
Lemma rQ4x : reaches_in 4 Q4x.
Proof. exact (ri_next 3 Q3 Q4x rQ3 (as_drop_record Q3 0
  (or_introl (ex_intro _ _ (ex_intro _ 0 (ex_intro _ 0 (proj1 Q3_facts))))))). Qed.
Lemma rQ6d : reaches_in 6 Q6d.
Proof. exact (ri_next 5 Q5 Q6d rQ5
  (as_drop_history Q5 0 2 (Some (0, [(1, 2)])) (proj1 Q5_facts))). Qed.

(** * A run whose checkpoint was taken before the position existed *)
Definition E2 := s_fresh A1.
Definition E3 := s_register E2.
Definition E3d := s_die E2 0 (dead_of E2 0 0 0).
Definition E4d := s_touch E3d 0 SDropped.
Definition H3 := s_die E2 0 SFree.
Definition H4 := s_claim H3 0.
Lemma rE2 : reaches_in 2 E2.
Proof. exact (ri_next 1 A1 E2 rA1 (as_fresh A1)). Qed.
Lemma E2_facts : ar_stat E2 0 = SLive 1 None /\ ar_time E2 = 1 /\
  ar_held E2 = [k0] /\ ar_len E2 = 1.
Proof. repeat split; reflexivity. Qed.
Lemma rE3 : reaches_in 3 E3.
Proof. exact (ri_next 2 E2 E3 rE2 (as_register E2)). Qed.
Lemma E3_facts : ar_held E3 = [{| cp_seq := 1; cp_len := 1; cp_root := ar_root E2 |}; k0]
  /\ ar_stat E3 0 = SLive 1 None /\ ar_time E3 = 2.
Proof. repeat split; reflexivity. Qed.
Lemma E3d_window : ReuseAccountingSteps.death_window Ver E2 0 0 0.
Proof. split; [simpl; lia | split]; intros c [<- | []] Hlen; simpl in Hlen; lia. Qed.
Lemma E3d_free : ReuseAccountingSteps.dies_free Ver E2 0.
Proof. intros c [<- | []]. left. simpl. lia. Qed.
Lemma rE3d : reaches_in 3 E3d.
Proof. exact (ri_next 2 E2 E3d rE2
  (as_die_dead E2 0 1 None 0 0 (proj1 E2_facts) E3d_window)). Qed.
Lemma E3d_facts :
  ar_stat E3d 0 = SDead {| e_from := 0; e_death := 1; e_gaps := [] |} 0 0 /\
  ar_time E3d = 1 /\ ar_held E3d = [k0] /\ ar_len E3d = 1.
Proof. repeat split; reflexivity. Qed.
Lemma rE4d : reaches_in 4 E4d.
Proof. exact (ri_next 3 E3d E4d rE3d (as_drop_record E3d 0
  (or_introl (ex_intro _ _ (ex_intro _ 0 (ex_intro _ 0 (proj1 E3d_facts))))))). Qed.
Lemma rH3 : reaches_in 3 H3.
Proof. exact (ri_next 2 E2 H3 rE2
  (as_die_free E2 0 1 None (proj1 E2_facts) E3d_free)). Qed.
Lemma H3_facts : ar_stat H3 0 = SFree /\ ar_time H3 = 1 /\ ar_held H3 = [k0].
Proof. repeat split; reflexivity. Qed.
Lemma rH4 : reaches_in 4 H4.
Proof. exact (ri_next 3 H3 H4 rH3 (as_claim H3 0 (or_introl (proj1 H3_facts)))). Qed.
Lemma H4_facts : ar_stat H4 0 = SLive 1 (Some (1, [])) /\ ar_held H4 = [k0].
Proof. repeat split; reflexivity. Qed.

(** * A run whose checkpoints save a longer prefix than the target *)
Definition F3 := s_fresh A2.
Definition F4 := s_register F3.
Lemma rF3 : reaches_in 3 F3.
Proof. exact (ri_next 2 A2 F3 rA2 (as_fresh A2)). Qed.
Lemma rF4 : reaches_in 4 F4.
Proof. exact (ri_next 3 F3 F4 rF3 (as_register F3)). Qed.
Lemma F4_held :
  ar_held F4 = [{| cp_seq := 2; cp_len := 1; cp_root := ar_root F3 |}; k1; k0].
Proof. reflexivity. Qed.

(** * A run that reuses a position with a checkpoint standing over it *)
Definition G3 := s_register P2.
Definition G4 := s_claim G3 0.
Definition G5 := s_register G4.
Definition G5d := s_die G4 0 (dead_of G4 0 1 1).
Definition g0 : CP := {| cp_seq := 0; cp_len := 1; cp_root := r1' |}.
Lemma rG3 : reaches_in 3 G3.
Proof. exact (ri_next 2 P2 G3 rP2 (as_register P2)). Qed.
Lemma G3_facts : ar_stat G3 0 = SFree /\ ar_time G3 = 1 /\ ar_held G3 = [g0] /\
  ar_hist G3 0 = [(0, 0)] /\ ar_len G3 = 1.
Proof. repeat split; reflexivity. Qed.
Lemma rG4 : reaches_in 4 G4.
Proof. exact (ri_next 3 G3 G4 rG3 (as_claim G3 0 (or_introl (proj1 G3_facts)))). Qed.
Lemma G4_facts : ar_stat G4 0 = SLive 1 (Some (1, [])) /\ ar_time G4 = 1 /\
  ar_held G4 = [g0] /\ ar_hist G4 0 = [(0, 0)] /\ ar_len G4 = 1.
Proof. repeat split; reflexivity. Qed.
Lemma rG5 : reaches_in 5 G5.
Proof. exact (ri_next 4 G4 G5 rG4 (as_register G4)). Qed.
Lemma G5_facts : ar_time G5 = 2 /\
  ar_held G5 = [{| cp_seq := 1; cp_len := 1; cp_root := ar_root G4 |}; g0] /\
  ar_stat G5 0 = SLive 1 (Some (1, [])) /\ ar_hist G5 0 = [(0, 0)].
Proof. repeat split; reflexivity. Qed.
Lemma G5d_window : ReuseAccountingSteps.death_window Ver G4 0 1 1.
Proof. split; [simpl; lia | split]; intros c [<- | []] Hlen; simpl; lia. Qed.
Lemma rG5d : reaches_in 5 G5d.
Proof. exact (ri_next 4 G4 G5d rG4
  (as_die_dead G4 0 1 (Some (1, [])) 1 1 (proj1 G4_facts) G5d_window)). Qed.
Lemma G5d_facts :
  ar_stat G5d 0 = SDead {| e_from := 1; e_death := 1; e_gaps := [] |} 1 1 /\
  ar_hist G5d 0 = [(0, 0); (1, 1)] /\ ar_time G5d = 1 /\ ar_held G5d = [g0].
Proof. repeat split; reflexivity. Qed.

(** * The checkpoint line *)
Definition length_RegisterFirst := 1.
Theorem regime_RegisterFirst_needs_at_most : Within 1 RegisterFirst.
Proof. exact (witness 0 RegisterFirst Init A1 ri_here (as_register Init)
  (conj (register_holds Init) eq_refl)). Qed.
Definition length_RegisterNewest := 2.
Theorem regime_RegisterNewest_needs_at_most : Within 2 RegisterNewest.
Proof. apply (witness 1 RegisterNewest A1 A2 rA1 (as_register A1)).
  split; [exact (register_holds A1) | rewrite (proj1 A_held); discriminate]. Qed.
Definition length_ReleaseAll := 2.
Theorem regime_ReleaseAll_needs_at_most : Within 2 ReleaseAll.
Proof. apply (witness 1 ReleaseAll A1 (s_release A1 []) rA1
    (as_release A1 [] (fun c Hc => match Hc with end))).
  split; [exact (release_holds A1 [] (fun c Hc => match Hc with end)) |].
  split; [rewrite (proj1 A_held); discriminate | reflexivity]. Qed.
Definition length_ReleaseOldest := 3.
Theorem regime_ReleaseOldest_needs_at_most : Within 3 ReleaseOldest.
Proof.
  assert (Hincl : incl [k1] (ar_held A2))
    by (intros c [<- | []]; left; reflexivity).
  apply (witness 2 ReleaseOldest A2 (s_release A2 [k1]) rA2
    (as_release A2 [k1] Hincl)).
  split; [exact (release_holds A2 [k1] Hincl) |].
  exists k0. split; [right; left; reflexivity |].
  split; [intros [Hx | []]; discriminate |].
  split; [intros a [<- | [<- | []]]; simpl; lia |].
  exists k1. split; [left; reflexivity | simpl; lia]. Qed.
Definition length_ReleaseNewest := 3.
Theorem regime_ReleaseNewest_needs_at_most : Within 3 ReleaseNewest.
Proof.
  assert (Hincl : incl [k0] (ar_held A2))
    by (intros c [<- | []]; right; left; reflexivity).
  apply (witness 2 ReleaseNewest A2 (s_release A2 [k0]) rA2
    (as_release A2 [k0] Hincl)).
  split; [exact (release_holds A2 [k0] Hincl) |].
  exists k1. split; [left; reflexivity |].
  split; [intros [Hx | []]; discriminate |].
  split; [intros a [<- | [<- | []]]; simpl; lia |].
  exists k0. split; [left; reflexivity | simpl; lia]. Qed.
Definition length_ReleaseMiddle := 4.
Theorem regime_ReleaseMiddle_needs_at_most : Within 4 ReleaseMiddle.
Proof.
  assert (Hincl : incl [k2; k0] (ar_held A3))
    by (intros c [<- | [<- | []]]; [left; reflexivity | right; right; left; reflexivity]).
  apply (witness 3 ReleaseMiddle A3 (s_release A3 [k2; k0]) rA3
    (as_release A3 [k2; k0] Hincl)).
  split; [exact (release_holds A3 [k2; k0] Hincl) |].
  exists k1. split; [right; left; reflexivity |].
  split; [intros [Hx | [Hx | []]]; discriminate |].
  split; [exists k0; split; [right; left; reflexivity | simpl; lia] |].
  exists k2. split; [left; reflexivity | simpl; lia]. Qed.

(** * Allocation and reuse *)
Definition length_FreshPosition := 1.
Theorem regime_FreshPosition_needs_at_most : Within 1 FreshPosition.
Proof. apply (witness 0 FreshPosition Init P1 ri_here (as_fresh Init)).
  split; [exact (fresh_holds Init) | split; reflexivity]. Qed.
Definition length_ClaimFromFreeList := 3.
Theorem regime_ClaimFromFreeList_needs_at_most : Within 3 ClaimFromFreeList.
Proof.
  assert (Hcl : ReuseAccounting.unprotected Ver P2 0) by exact (or_introl (proj1 P2_stat)).
  apply (witness 2 ClaimFromFreeList P2 P3 rP2 (as_claim P2 0 Hcl)).
  split; [exact (claim_holds P2 0 Hcl) |].
  exists 0. split; [exact (proj1 P2_stat) | reflexivity]. Qed.
Definition length_SettleNoCheckpointHeld := 3.
Theorem regime_SettleNoCheckpointHeld_needs_at_most : Within 3 SettleNoCheckpointHeld.
Proof.
  assert (Hcl : ReuseAccounting.unprotected Ver P2 0) by exact (or_introl (proj1 P2_stat)).
  apply (witness 2 SettleNoCheckpointHeld P2 P3 rP2 (as_claim P2 0 Hcl)).
  exact (conj (claim_holds P2 0 Hcl) eq_refl). Qed.
Definition length_SettleRecorded := 4.
Theorem regime_SettleRecorded_needs_at_most : Within 4 SettleRecorded.
Proof.
  assert (Hcl : ReuseAccounting.unprotected Ver G3 0) by exact (or_introl (proj1 G3_facts)).
  apply (witness 3 SettleRecorded G3 G4 rG3 (as_claim G3 0 Hcl)).
  split; [exact (claim_holds G3 0 Hcl) |].
  exists 0. split; [rewrite (proj1 G3_facts); discriminate |].
  split; [reflexivity |]. exists g0. split; [left; reflexivity | simpl; lia]. Qed.
Definition length_SettleSkippedNoAudience := 4.
Theorem regime_SettleSkippedNoAudience_needs_at_most :
  Within 4 SettleSkippedNoAudience.
Proof.
  assert (Hcl : ReuseAccounting.unprotected Ver H3 0) by exact (or_introl (proj1 H3_facts)).
  apply (witness 3 SettleSkippedNoAudience H3 H4 rH3 (as_claim H3 0 Hcl)).
  split; [exact (claim_holds H3 0 Hcl) |].
  split; [rewrite (proj2 (proj2 H3_facts)); discriminate |].
  exists 0. split; [rewrite (proj1 H3_facts); discriminate |].
  split; [reflexivity | intros c [<- | []]; simpl; lia]. Qed.
Definition length_ClaimFromDeadDequeNoAudience := 4.
Theorem regime_ClaimFromDeadDequeNoAudience_needs_at_most :
  Within 4 ClaimFromDeadDequeNoAudience.
Proof.
  assert (Hcl : ReuseAccounting.unprotected Ver E3d 0).
  { right. exists {| e_from := 0; e_death := 1; e_gaps := [] |}, 0, 0.
    split; [exact (proj1 E3d_facts) |].
    intros c [Hc Hlen]. rewrite (proj1 (proj2 (proj2 E3d_facts))) in Hc.
    destruct Hc as [<- | []]. simpl in Hlen. lia. }
  apply (witness 3 ClaimFromDeadDequeNoAudience E3d (s_claim E3d 0) rE3d
    (as_claim E3d 0 Hcl)).
  split; [exact (claim_holds E3d 0 Hcl) |].
  exists 0, {| e_from := 0; e_death := 1; e_gaps := [] |}, 0, 0.
  split; [exact (proj1 E3d_facts) |]. split; [reflexivity |].
  intros c [Hc Hlen]. rewrite (proj1 (proj2 (proj2 E3d_facts))) in Hc.
  destruct Hc as [<- | []]. simpl in Hlen. lia. Qed.
Definition length_ClaimFromDeadDequeExpired := 6.
Theorem regime_ClaimFromDeadDequeExpired_needs_at_most :
  Within 6 ClaimFromDeadDequeExpired.
Proof.
  assert (Hcl : ReuseAccounting.unprotected Ver Q5r 0).
  { right. exists {| e_from := 0; e_death := 1; e_gaps := [] |}, 0, 0.
    split; [exact (proj1 (proj2 (proj2 Q4_facts))) |].
    intros c [[<- | []] Hlen]; simpl; lia. }
  apply (witness 5 ClaimFromDeadDequeExpired Q5r (s_claim Q5r 0) rQ5r
    (as_claim Q5r 0 Hcl)).
  split; [exact (claim_holds Q5r 0 Hcl) |].
  exists 0, {| e_from := 0; e_death := 1; e_gaps := [] |}, 0, 0.
  split; [exact (proj1 (proj2 (proj2 Q4_facts))) |]. split; [reflexivity |].
  split; [exists q1; split; [left; reflexivity | simpl; lia] |].
  intros c [[<- | []] Hlen]; simpl; lia. Qed.

(** * A position leaving the live trie *)
Definition length_DiesFreeNoRecord := 2.
Theorem regime_DiesFreeNoRecord_needs_at_most : Within 2 DiesFreeNoRecord.
Proof.
  assert (Hfr : ReuseAccountingSteps.dies_free Ver P1 0)
    by (intros c Hc; destruct Hc).
  apply (witness 1 DiesFreeNoRecord P1 P2 rP1 (as_die_free P1 0 0 None P1_stat Hfr)).
  split; [exact (die_free_holds P1 0 0 None P1_stat Hfr) |].
  exists 0, 0. exact (conj P1_stat eq_refl). Qed.
Definition length_DiesFreeWithRecord := 4.
Theorem regime_DiesFreeWithRecord_needs_at_most : Within 4 DiesFreeWithRecord.
Proof.
  assert (Hfr : ReuseAccountingSteps.dies_free Ver P3 0)
    by (intros c Hc; destruct Hc).
  apply (witness 3 DiesFreeWithRecord P3 (s_die P3 0 SFree) rP3
    (as_die_free P3 0 0 (Some (0, [])) P3_stat Hfr)).
  split; [exact (die_free_holds P3 0 0 (Some (0, [])) P3_stat Hfr) |].
  exists 0, 0, 0, []. exact (conj P3_stat eq_refl). Qed.
Definition length_DiesProtectedNoRecord := 3.
Theorem regime_DiesProtectedNoRecord_needs_at_most : Within 3 DiesProtectedNoRecord.
Proof.
  apply (witness 2 DiesProtectedNoRecord Q2 Q3 rQ2
    (as_die_dead Q2 0 0 None 0 0 (proj1 (proj2 (proj2 Q2_facts))) Q3_window)).
  split; [exact (die_dead_holds Q2 0 0 None 0 0
                   (proj1 (proj2 (proj2 Q2_facts))) Q3_window) |].
  exists 0, 0, {| e_from := 0; e_death := 1; e_gaps := [] |}, 0, 0.
  exact (conj (proj1 (proj2 (proj2 Q2_facts))) eq_refl). Qed.
Definition length_DiesProtectedWithRecord := 5.
Theorem regime_DiesProtectedWithRecord_needs_at_most :
  Within 5 DiesProtectedWithRecord.
Proof.
  assert (Hwin : ReuseAccountingSteps.death_window Ver P4 0 0 0).
  { split; [simpl; lia | split]; intros c Hc Hlen;
      rewrite (proj2 (proj2 P4_facts)) in Hc; destruct Hc as [<- | []];
      simpl; lia. }
  apply (witness 4 DiesProtectedWithRecord P4 P5 rP4
    (as_die_dead P4 0 0 (Some (0, [])) 0 0 (proj1 P4_facts) Hwin)).
  split; [exact (die_dead_holds P4 0 0 (Some (0, [])) 0 0 (proj1 P4_facts) Hwin) |].
  exists 0, 0, 0, [], {| e_from := 0; e_death := 1; e_gaps := [] |}, 0, 0.
  exact (conj (proj1 P4_facts) eq_refl). Qed.
Definition length_DiesProtectedWhileFreeEligible := 3.
Theorem regime_DiesProtectedWhileFreeEligible_needs_at_most :
  Within 3 DiesProtectedWhileFreeEligible.
Proof.
  apply (witness 2 DiesProtectedWhileFreeEligible E2 E3d rE2
    (as_die_dead E2 0 1 None 0 0 (proj1 E2_facts) E3d_window)).
  split; [exact (die_dead_holds E2 0 1 None 0 0 (proj1 E2_facts) E3d_window) |].
  exists 0, {| e_from := 0; e_death := 1; e_gaps := [] |}, 0, 0.
  split; [rewrite (proj1 E2_facts); exact I |].
  exact (conj E3d_free eq_refl). Qed.

(** * Trimming a record *)
Definition length_PruneHistoryBoth := 4.
Theorem regime_PruneHistoryBoth_needs_at_most : Within 4 PruneHistoryBoth.
Proof.
  assert (Hne : ReuseAccountingSteps.history_needless Ver P3 0 0 [])
    by (intros c [Hc _]; destruct Hc).
  apply (witness 3 PruneHistoryBoth P3 (s_touch P3 0 (SLive 0 None)) rP3
    (as_prune_history P3 0 0 0 [] P3_stat Hne)).
  split; [exact (ex_intro _ 0 (ex_intro _ 0 (ex_intro _ 0 (ex_intro _ []
    (conj P3_stat (conj Hne (touch_holds P3 0 _))))))) |].
  exists 0, 0, 0, [], 0.
  split; [exact P3_stat |]. split; [reflexivity |]. split; [exact Hne |].
  split; [intros c Hc; destruct Hc | split; [lia | intros c Hc; destruct Hc]]. Qed.
Definition length_PruneHistoryAudienceOnly := 5.
Theorem regime_PruneHistoryAudienceOnly_needs_at_most :
  Within 5 PruneHistoryAudienceOnly.
Proof.
  assert (Hne : ReuseAccountingSteps.history_needless Ver H4 0 1 []).
  { intros c [Hc Hlen]. rewrite (proj2 H4_facts) in Hc.
    destruct Hc as [<- | []]. simpl in Hlen. lia. }
  apply (witness 4 PruneHistoryAudienceOnly H4 (s_touch H4 0 (SLive 1 None)) rH4
    (as_prune_history H4 0 1 1 [] (proj1 H4_facts) Hne)).
  split; [exact (ex_intro _ 0 (ex_intro _ 1 (ex_intro _ 1 (ex_intro _ []
    (conj (proj1 H4_facts) (conj Hne (touch_holds H4 0 _))))))) |].
  exists 0, 1, 1, []. split; [exact (proj1 H4_facts) |]. split; [reflexivity |].
  split; [exact Hne |].
  intros m [Hm [Hlf _]]. pose proof (Hm k0 (or_introl eq_refl)) as Hx.
  simpl in Hx. lia. Qed.

(** * The budget refusals *)
Definition length_DropRecordFree := 3.
Theorem regime_DropRecordFree_needs_at_most : Within 3 DropRecordFree.
Proof.
  apply (witness 2 DropRecordFree P2 (s_touch P2 0 SDropped) rP2
    (as_drop_record P2 0 (or_intror (proj1 P2_stat)))).
  split; [exact (ex_intro _ 0 (conj (or_intror (proj1 P2_stat))
                   (touch_holds P2 0 SDropped))) |].
  exists 0. exact (conj (proj1 P2_stat) eq_refl). Qed.
Definition length_DropRecordDead := 4.
Theorem regime_DropRecordDead_needs_at_most : Within 4 DropRecordDead.
Proof.
  assert (Hd : (exists e f l, ar_stat Q3 0 = SDead e f l) \/ ar_stat Q3 0 = SFree)
    by exact (or_introl (ex_intro _ _ (ex_intro _ 0 (ex_intro _ 0 (proj1 Q3_facts))))).
  apply (witness 3 DropRecordDead Q3 Q4x rQ3 (as_drop_record Q3 0 Hd)).
  split; [exact (ex_intro _ 0 (conj Hd (touch_holds Q3 0 SDropped))) |].
  exists 0, {| e_from := 0; e_death := 1; e_gaps := [] |}, 0, 0.
  exact (conj (proj1 Q3_facts) eq_refl). Qed.
Definition length_DropHistoryOfRecord := 4.
Theorem regime_DropHistoryOfRecord_needs_at_most : Within 4 DropHistoryOfRecord.
Proof.
  apply (witness 3 DropHistoryOfRecord P3 (s_touch P3 0 (SLive 0 None)) rP3
    (as_drop_history P3 0 0 (Some (0, [])) P3_stat)).
  split; [exact (ex_intro _ 0 (ex_intro _ 0 (ex_intro _ (Some (0, []))
    (conj P3_stat (touch_holds P3 0 _))))) |].
  exists 0, 0, 0, []. exact (conj P3_stat eq_refl). Qed.

End ReuseAccountingRegimeRuns.
