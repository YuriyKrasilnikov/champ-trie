(** ReuseAccountingEpoch.v — the stretch of a run over which the answer about a
    record cannot change.

    A record about a position is kept for the checkpoints that can name it, so
    the answer "this record may go" can only turn from true to false when a
    checkpoint joins that audience, and from false to true when one leaves it.
    Only two transitions take a checkpoint out of the held set: a release, and a
    rollback whose prune discards a checkpoint that saved a longer prefix than
    the target. Every other transition either leaves the held set alone or adds
    the checkpoint carrying the number the clock stands at — which lies at or
    above the start of a recorded lifetime and inside no recorded gap, so it
    reads the record exactly as the bookkeeping already decided.

    Hence over any stretch of a run in which no checkpoint leaves the held set
    and the position's own record is not replaced, both answers are the same at
    the end as at the beginning, in both directions: a record found needed is
    still needed, one found needless is still needless, and re-examining it
    yields nothing. The records a claim and a revival write are of the same shape
    and are covered from the moment they are written. *)
From Stdlib Require Import Arith Lia List Bool Setoid.
Import ListNotations.
From ChampMemory Require Import ReuseInventory ReuseLiveness ReuseAccounting
  ReuseAccountingCount ReuseAccountingSteps ReuseAccountingLifecycle
  ReuseAccountingPrune ReuseAccountingRollback ReuseAccountingMachine.
Import ReuseInventory.
Import ReuseLiveness.
Import ReuseAccounting.
Import ReuseAccountingSteps.
Import ReuseAccountingRollback.
Import ReuseAccountingMachine.

Module ReuseAccountingEpoch.

Section Machine.
Variable Root : Type.
Variable reach : Root -> nat -> Prop.
Local Abbreviation ST := (state Root).
Local Abbreviation CP := (cp Root).
Local Abbreviation Wf := (ReuseAccounting.Wf Root).
Local Abbreviation Inv := (ReuseAccounting.Inv Root reach).
Local Abbreviation step := (ReuseAccountingMachine.step Root reach).
Local Abbreviation rollback := (ReuseAccountingRollback.rollback Root).
Local Abbreviation history_needless := (ReuseAccountingSteps.history_needless Root).
Local Abbreviation gaps_needless := (ReuseAccountingSteps.gaps_needless Root).

(** * The steps that take a checkpoint out of the held set *)
(** No checkpoint leaves: every one held before the step is held after it. *)
Definition holds_on (s s' : ST) : Prop :=
  forall c, In c (ar_held s) -> In c (ar_held s').
(** Every transition leaves the held set alone, puts one checkpoint in front of
    it, releases, or rolls back. *)
Lemma every_step_keeps_extends_releases_or_rolls_back : forall s s', step s s' ->
  ar_held s' = ar_held s \/ (exists c0, ar_held s' = c0 :: ar_held s) \/
  release Root s s' \/ (exists T, rollback T s s').
Proof. intros s s' [[H | [H | [H | [H | [H | [H | [H | [T H]]]]]]]] | [H | H]].
  - destruct H as [_ [_ [_ [Hh _]]]]. right. left. eexists. exact Hh.
  - right. right. left. exact H.
  - destruct H as [_ [_ [Hh _]]]. left. exact Hh.
  - destruct H as [q [_ [_ [_ [Hh _]]]]]. left. exact Hh.
  - destruct H as [q [open [rec [_ [_ [_ [Hh _]]]]]]]. left. exact Hh.
  - destruct H as [q [gs [_ [_ [_ [[_ [_ [_ [Hh _]]]] _]]]]]]. left. exact Hh.
  - destruct H as [q [open [lf [gs [_ [_ [[_ [_ [_ [Hh _]]]] _]]]]]]].
    left. exact Hh.
  - right. right. right. exists T. exact H.
  - destruct H as [q [_ [[_ [_ [_ [Hh _]]]] _]]]. left. exact Hh.
  - destruct H as [q [open [rec [_ [[_ [_ [_ [Hh _]]]] _]]]]]. left. exact Hh. Qed.
(** So a checkpoint can only be taken out of the held set by a release or a
    rollback. *)
Theorem only_a_release_or_a_rollback_can_drop_a_checkpoint : forall s s' c,
  step s s' -> In c (ar_held s) -> ~ In c (ar_held s') ->
  release Root s s' \/ (exists T, rollback T s s').
Proof. intros s s' c Hstep Hc Hout.
  destruct (every_step_keeps_extends_releases_or_rolls_back s s' Hstep)
    as [Hh | [[c0 Hh] | [H | H]]];
    [destruct (Hout (ltac:(rewrite Hh; exact Hc)))
    | destruct (Hout (ltac:(rewrite Hh; right; exact Hc)))
    | left; exact H | right; exact H]. Qed.
Corollary a_step_that_only_keeps_or_extends_the_held_set_holds_on : forall s s',
  ar_held s' = ar_held s \/ (exists c0, ar_held s' = c0 :: ar_held s) ->
  holds_on s s'.
Proof. intros s s' [Hh | [c0 Hh]] c Hc; rewrite Hh;
  [exact Hc | right; exact Hc]. Qed.
(** A rollback drops exactly the held checkpoints that saved a longer prefix than
    its target, so one that meets none keeps the whole held set. *)
Theorem a_rollback_drops_exactly_the_checkpoints_that_saved_a_longer_prefix :
  forall T s s' c, rollback T s s' -> In c (ar_held s) ->
    (~ In c (ar_held s') <-> cp_len T < cp_len c).
Proof. intros T s s' c [_ [_ [_ [_ [Hh _]]]]] Hc. split.
  - intros Hout. destruct (le_lt_dec (cp_len c) (cp_len T)) as [Hle | Hlt];
      [destruct (Hout (proj2 (Hh c) (conj Hc Hle))) | exact Hlt].
  - intros Hlt Hin. pose proof (proj2 (proj1 (Hh c) Hin)). lia. Qed.
Theorem a_rollback_that_discards_no_checkpoint_keeps_the_held_set :
  forall T s s', rollback T s s' ->
    (forall c, In c (ar_held s) -> cp_len c <= cp_len T) -> holds_on s s'.
Proof. intros T s s' [_ [_ [_ [_ [Hh _]]]]] Hshort c Hc.
  exact (proj2 (Hh c) (conj Hc (Hshort c Hc))). Qed.
Theorem a_release_that_gives_up_no_checkpoint_keeps_the_held_set :
  forall s s', release Root s s' ->
    (forall c, In c (ar_held s) -> In c (ar_held s')) -> holds_on s s'.
Proof. intros s s' _ H. exact H. Qed.

(** * The answer is the same at both ends of such a stretch *)
(** Nothing recorded as a gap holds the number the clock stands at. *)
Lemma the_clock_lies_in_no_recorded_gap : forall s p, Wf s ->
  ~ in_gaps (gaps_of (ar_stat s p)) (ar_time s).
Proof. intros s p [_ [_ [Hsok _]]] [b [d [Hin Hr]]].
  destruct (Hsok p) as [Hg _]. pose proof (Hg b d Hin). lia. Qed.
(** A step that takes no checkpoint out of the held set answers the question
    about a live position's record the same way, in both directions: the
    checkpoints it may add carry the number the clock stands at. *)
Theorem a_live_record_gets_the_same_answer_while_no_checkpoint_leaves :
  forall s s' p open lf gs, Wf s -> ar_stat s p = SLive open (Some (lf, gs)) ->
    step s s' -> holds_on s s' ->
    (history_needless s' p lf gs <-> history_needless s p lf gs).
Proof. intros s s' p open lf gs Hwf Hstp Hstep Hon. split.
  - intros Hne c [Hc Hlen]. exact (Hne c (conj (Hon c Hc) Hlen)).
  - intros Hne c [Hc Hlen].
    destruct (ReuseAccountingMachine.every_checkpoint_a_step_holds_was_held_or_carries_the_clock
                Root reach s s' c Hstep Hc) as [Hin | Hseq];
      [exact (Hne c (conj Hin Hlen)) | rewrite Hseq].
    exact (the_clock_is_above_a_recorded_history Root s p open lf gs Hwf Hstp). Qed.
(** The same for a set of gaps offered in place of the recorded ones, whatever
    the position's status, so long as the step leaves that status alone. *)
Theorem a_set_of_gaps_gets_the_same_answer_while_no_checkpoint_leaves :
  forall s s' p ks, Wf s -> step s s' -> holds_on s s' ->
    ar_stat s' p = ar_stat s p ->
    (gaps_needless s' p ks <-> gaps_needless s p ks).
Proof. intros s s' p ks Hwf Hstep Hon Hsame.
  unfold ReuseAccountingSteps.gaps_needless. rewrite Hsame. split.
  - intros H c [Hc Hlen] Hin. exact (H c (conj (Hon c Hc) Hlen) Hin).
  - intros H c [Hc Hlen] Hin.
    destruct (ReuseAccountingMachine.every_checkpoint_a_step_holds_was_held_or_carries_the_clock
                Root reach s s' c Hstep Hc) as [Hin0 | Hseq];
      [exact (H c (conj Hin0 Hlen) Hin) |].
    exfalso. rewrite Hseq in Hin.
    exact (the_clock_lies_in_no_recorded_gap s p Hwf Hin). Qed.

(** * A stretch of a run over which no checkpoint leaves *)
(** One step of the machine that takes no checkpoint out of the held set and
    leaves the position's own record standing. *)
Definition within_one_release_epoch (p : nat) (s s' : ST) : Prop :=
  step s s' /\ holds_on s s' /\ ar_stat s' p = ar_stat s p.
Inductive run_within_one_release_epoch (p : nat) (s : ST) : ST -> Prop :=
  | the_run_of_no_steps : run_within_one_release_epoch p s s
  | the_run_of_one_more_step : forall s1 s2,
      run_within_one_release_epoch p s s1 -> within_one_release_epoch p s1 s2 ->
      run_within_one_release_epoch p s s2.
(** Over such a stretch the record stands and both answers are unchanged. *)
Theorem re_examining_a_record_within_one_release_epoch_gives_the_same_answer :
  forall s s' p open lf gs, Inv s -> ar_stat s p = SLive open (Some (lf, gs)) ->
    run_within_one_release_epoch p s s' ->
    Inv s' /\ ar_stat s' p = SLive open (Some (lf, gs)) /\
    (history_needless s' p lf gs <-> history_needless s p lf gs) /\
    (forall ks, gaps_needless s' p ks <-> gaps_needless s p ks).
Proof. intros s s' p open lf gs HI Hstp Hrun.
  induction Hrun as [| s1 s2 Hrun IH [Hstep [Hon Hsame]]];
    [split; [exact HI | split; [exact Hstp |
       split; [reflexivity | intros ks; reflexivity]]] |].
  destruct IH as [HI1 [Hstp1 [Hhist Hgaps]]]. pose proof HI1 as [Hwf1 _].
  split; [exact (ReuseAccountingMachine.a_step_keeps_the_invariant Root reach s1 s2 HI1 Hstep) |].
  split; [rewrite Hsame; exact Hstp1 |]. split.
  - rewrite <- Hhist.
    exact (a_live_record_gets_the_same_answer_while_no_checkpoint_leaves
             s1 s2 p open lf gs Hwf1 Hstp1 Hstep Hon).
  - intros ks. rewrite <- (Hgaps ks).
    exact (a_set_of_gaps_gets_the_same_answer_while_no_checkpoint_leaves
             s1 s2 p ks Hwf1 Hstep Hon Hsame). Qed.
(** Read in both directions: a record still needed at one end is still needed at
    the other, and one found needless stays needless. *)
Corollary a_needed_record_stays_needed_and_a_needless_one_stays_needless :
  forall s s' p open lf gs, Inv s -> ar_stat s p = SLive open (Some (lf, gs)) ->
    run_within_one_release_epoch p s s' ->
    (history_needless s p lf gs -> history_needless s' p lf gs) /\
    (~ history_needless s p lf gs -> ~ history_needless s' p lf gs).
Proof. intros s s' p open lf gs HI Hstp Hrun.
  destruct (re_examining_a_record_within_one_release_epoch_gives_the_same_answer
              s s' p open lf gs HI Hstp Hrun) as [_ [_ [Hiff _]]].
  split; [exact (proj2 Hiff) | intros Hno Hx; exact (Hno (proj1 Hiff Hx))]. Qed.

(** * The records a claim and a revival write *)
(** A claim writes the lifetime it opens, and that record is covered from the
    moment it is written. *)
Theorem the_record_a_claim_writes_gets_the_same_answer_to_the_end_of_the_stretch :
  forall s s' s'' p, Inv s -> claim Root reach s s' ->
    ar_stat s' p = SLive (ar_time s) (Some (ar_time s, [])) ->
    run_within_one_release_epoch p s' s'' ->
    ar_stat s'' p = SLive (ar_time s) (Some (ar_time s, [])) /\
    (history_needless s'' p (ar_time s) [] <->
     history_needless s' p (ar_time s) []) /\
    (forall ks, gaps_needless s'' p ks <-> gaps_needless s' p ks).
Proof. intros s s' s'' p HI Hcl Hstp Hrun.
  destruct (re_examining_a_record_within_one_release_epoch_gives_the_same_answer
              s' s'' p (ar_time s) (ar_time s) []
              (ReuseAccountingLifecycle.claim_preserves_inv Root reach s s' HI Hcl)
              Hstp Hrun) as [_ [H1 [H2 H3]]].
  exact (conj H1 (conj H2 H3)). Qed.
(** A revival writes the start the dead entry carried and the stretch the
    position spent dead, and that record is covered the same way. *)
Theorem the_record_a_revival_writes_gets_the_same_answer_to_the_end_of_the_stretch :
  forall T s s' s'' p e, Inv s -> rollback T s s' ->
    ar_stat s' p =
      SLive (ar_time s) (Some (e_from e, e_gaps e ++ [(e_death e, ar_time s)])) ->
    run_within_one_release_epoch p s' s'' ->
    ar_stat s'' p =
      SLive (ar_time s) (Some (e_from e, e_gaps e ++ [(e_death e, ar_time s)])) /\
    (history_needless s'' p (e_from e) (e_gaps e ++ [(e_death e, ar_time s)]) <->
     history_needless s' p (e_from e) (e_gaps e ++ [(e_death e, ar_time s)])) /\
    (forall ks, gaps_needless s'' p ks <-> gaps_needless s' p ks).
Proof. intros T s s' s'' p e HI Hrb Hstp Hrun.
  destruct (re_examining_a_record_within_one_release_epoch_gives_the_same_answer
              s' s'' p (ar_time s) (e_from e) (e_gaps e ++ [(e_death e, ar_time s)])
              (ReuseAccountingRollback.rollback_preserves_inv Root reach T s s' HI Hrb)
              Hstp Hrun) as [_ [H1 [H2 H3]]].
  exact (conj H1 (conj H2 H3)). Qed.

(** * The form the bookkeeping uses *)
(** A number kept beside the arena counts the steps that take a checkpoint out of
    the held set when it changes at every such step. *)
Definition counts_the_steps_that_drop_a_checkpoint (E : ST -> nat) : Prop :=
  forall s s', step s s' -> E s' = E s -> holds_on s s'.
Inductive run_at_one_count (E : ST -> nat) (p : nat) (s : ST) : ST -> Prop :=
  | the_count_after_no_steps : run_at_one_count E p s s
  | the_count_after_one_more_step : forall s1 s2,
      run_at_one_count E p s s1 ->
      step s1 s2 -> E s2 = E s1 -> ar_stat s2 p = ar_stat s1 p ->
      run_at_one_count E p s s2.
Lemma a_run_at_one_count_is_a_run_within_one_release_epoch :
  forall E p s s', counts_the_steps_that_drop_a_checkpoint E ->
    run_at_one_count E p s s' -> run_within_one_release_epoch p s s'.
Proof. intros E p s s' HE Hrun.
  induction Hrun as [| s1 s2 Hrun IH Hstep Hcount Hsame];
    [exact (the_run_of_no_steps p s) |].
  exact (the_run_of_one_more_step p s s1 s2 IH
           (conj Hstep (conj (HE s1 s2 Hstep Hcount) Hsame))). Qed.
(** If that number has not changed since a record was last examined, examining it
    again gives the same answer. *)
Corollary an_unchanged_count_gives_the_same_answer : forall E s s' p open lf gs,
  counts_the_steps_that_drop_a_checkpoint E -> Inv s ->
  ar_stat s p = SLive open (Some (lf, gs)) -> run_at_one_count E p s s' ->
  ar_stat s' p = SLive open (Some (lf, gs)) /\
  (history_needless s' p lf gs <-> history_needless s p lf gs) /\
  (forall ks, gaps_needless s' p ks <-> gaps_needless s p ks).
Proof. intros E s s' p open lf gs HE HI Hstp Hrun.
  destruct (re_examining_a_record_within_one_release_epoch_gives_the_same_answer
              s s' p open lf gs HI Hstp
              (a_run_at_one_count_is_a_run_within_one_release_epoch E p s s' HE Hrun))
    as [_ [H1 [H2 H3]]].
  exact (conj H1 (conj H2 H3)). Qed.

End Machine.
End ReuseAccountingEpoch.
