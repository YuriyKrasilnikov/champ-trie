(** ReuseAccountingMachine.v — the accounting machine as a whole: the states an
    arena can reach, what holds in every one of them, and the two moves the
    implementation makes in a single step.

    Every transition keeps the invariant, so safety and the partition hold in
    every reachable state; a run with no budget event keeps the exact reading and
    the empty untracked set as well, and there the count of allocated positions
    less the reusable ones is the count of live ones.

    Two moves are composite. A claim of a position no held checkpoint can name
    writes no record: it is the claim followed by the prune of the record it
    would have written. A rollback that revives a position may leave the stretch
    it spent dead unrecorded, or leave the whole carried record unwritten: it is
    the rollback followed by a lossless prune. And the condition those prunes
    turn on, once true, stays true under every transition — so an answer computed
    once and kept is at worst conservative. *)
From Stdlib Require Import Arith Lia List Bool Setoid.
Import ListNotations.
From ChampMemory Require Import ReuseInventory ReuseLiveness ReuseAccounting
  ReuseAccountingCount ReuseAccountingSteps ReuseAccountingLifecycle
  ReuseAccountingPrune ReuseAccountingRollback.
Import ReuseInventory.
Import ReuseLiveness.
Import ReuseAccounting.
Import ReuseAccountingCount.
Import ReuseAccountingSteps.
Import ReuseAccountingLifecycle.
Import ReuseAccountingPrune.
Import ReuseAccountingRollback.

Module ReuseAccountingMachine.

Section Machine.
Variable Root : Type.
Variable reach : Root -> nat -> Prop.
Local Abbreviation ST := (state Root).
Local Abbreviation CP := (cp Root).
Local Abbreviation Wf := (ReuseAccounting.Wf Root).
Local Abbreviation Inv := (ReuseAccounting.Inv Root reach).
Local Abbreviation Exact := (ReuseAccounting.Exact Root).
Local Abbreviation unprotected := (ReuseAccounting.unprotected Root).
Local Abbreviation history_needless := (ReuseAccountingSteps.history_needless Root).
Local Abbreviation rollback := (ReuseAccountingRollback.rollback Root).
Local Abbreviation NoDrop := (ReuseAccountingRollback.NoDrop Root).
Local Abbreviation rollback_preserves_inv :=
  (ReuseAccountingRollback.rollback_preserves_inv Root reach).
Local Abbreviation rollback_preserves_exact :=
  (ReuseAccountingRollback.rollback_preserves_exact Root reach).

(** * The machine as a whole *)
Definition budget_free (s s' : ST) : Prop :=
  register Root s s' \/ release Root s s' \/ fresh Root reach s s' \/
  claim Root reach s s' \/ die Root reach s s' \/ prune_gaps Root s s' \/
  prune_history Root s s' \/ (exists T, rollback T s s').
Definition step (s s' : ST) : Prop :=
  budget_free s s' \/ drop_record Root s s' \/ drop_history Root s s'.
Inductive reachable (R : ST -> ST -> Prop) (s0 : ST) : ST -> Prop :=
  | reachable_here : reachable R s0 s0
  | reachable_next : forall s s', reachable R s0 s -> R s s' -> reachable R s0 s'.
(** An empty arena: nothing allocated, nothing held, a root reaching nothing. *)
Definition initial (r : Root) : ST :=
  {| ar_time := 0; ar_len := 0; ar_root := r; ar_held := [];
     ar_stat := fun _ => SNone; ar_hist := fun _ => [] |}.
Lemma the_empty_arena_holds_everything : forall r, (forall p, ~ reach r p) ->
  Inv (initial r) /\ Exact (initial r) /\ NoDrop (initial r).
Proof. intros r Hr. split; [split; [| split; [| split; [| split]]] | split].
  - split; [intros c [] | split; [intros q b d [] | split;
      [intros q; split; [intros b d [] | split; simpl; [lia | exact I]] |
       split; [intros q _; split; reflexivity | intros q Hq; simpl in Hq; lia]]]].
  - intros c q []. - intros q. simpl. split; [intros Hx; destruct (Hr q Hx) | intros []].
  - intros c q []. - intros q e f l Heq c []. - intros c q []. - intros q. discriminate. Qed.
Lemma regaps_not_dropped : forall st gs, st <> SDropped -> regaps st gs <> SDropped.
Proof. intros st gs H. destruct st as [open [[lf gs0] |] | e f l | | |]; simpl;
  try discriminate; exact H. Qed.
(** Every transition but the two budget events keeps the invariant, the exact
    reading and the empty untracked set. *)
Theorem a_budget_free_step_keeps_everything : forall s s',
  Inv s -> Exact s -> NoDrop s -> budget_free s s' -> Inv s' /\ Exact s' /\ NoDrop s'.
Proof. intros s s' HI HE HN Hstep.
  destruct Hstep as [H | [H | [H | [H | [H | [H | [H | [T H]]]]]]]].
  - pose proof H as [_ [_ [_ [_ [Hs _]]]]].
    split; [exact (register_preserves_inv Root reach s s' HI H) |].
    split; [exact (register_preserves_exact Root reach s s' HI HE H) |].
    intros q Hx. rewrite (Hs q) in Hx. exact (HN q Hx).
  - pose proof H as [_ [_ [_ [_ [Hs _]]]]].
    split; [exact (release_preserves_inv Root reach s s' HI H) |].
    split; [exact (release_preserves_exact Root s s' HE H) |].
    intros q Hx. rewrite (Hs q) in Hx. exact (HN q Hx).
  - pose proof H as [_ [_ [_ [_ [Hp [Hq _]]]]]].
    split; [exact (fresh_preserves_inv Root reach s s' HI H) |].
    split; [exact (fresh_preserves_exact Root reach s s' HI HE H) |].
    intros q Hx. destruct (Nat.eq_dec q (ar_len s)) as [-> | Hne];
      [rewrite Hp in Hx; discriminate | rewrite (Hq q Hne) in Hx; exact (HN q Hx)].
  - pose proof H as [p [_ [_ [_ [_ [_ [Hp [Hq _]]]]]]]].
    split; [exact (claim_preserves_inv Root reach s s' HI H) |].
    split; [exact (claim_preserves_exact Root reach s s' HI HE H) |].
    intros q Hx. destruct (Nat.eq_dec q p) as [-> | Hne];
      [rewrite Hp in Hx; discriminate | rewrite (Hq q Hne) in Hx; exact (HN q Hx)].
  - pose proof H as [p [open [rec [_ [_ [_ [_ [_ [_ [_ [Hq Hcase]]]]]]]]]]].
    split; [exact (die_preserves_inv Root reach s s' HI H) |].
    split; [exact (die_preserves_exact Root reach s s' HI HE H) |].
    intros q Hx. destruct (Nat.eq_dec q p) as [-> | Hne];
      [| rewrite (Hq q Hne) in Hx; exact (HN q Hx)].
    destruct Hcase as [[_ Hv] | [f [l [_ Hv]]]]; rewrite Hv in Hx; discriminate.
  - pose proof H as [p [gs [Hne [Hincl [_ [_ [Hp Hq]]]]]]].
    split; [exact (prune_gaps_preserves_inv Root reach s s' HI H) |].
    split; [exact (prune_gaps_preserves_exact Root reach s s' HI HE H) |].
    intros q Hx. destruct (Nat.eq_dec q p) as [-> | Hne2];
      [rewrite Hp in Hx; exact (regaps_not_dropped (ar_stat s p) gs (HN p) Hx)
      | rewrite (Hq q Hne2) in Hx; exact (HN q Hx)].
  - pose proof H as [p [open [lf [gs [Hstp [_ [_ [Hp Hq]]]]]]]].
    split; [exact (prune_history_preserves_inv Root reach s s' HI H) |].
    split; [exact (prune_history_preserves_exact Root s s' HE H) |].
    intros q Hx. destruct (Nat.eq_dec q p) as [-> | Hne];
      [rewrite Hp in Hx; discriminate | rewrite (Hq q Hne) in Hx; exact (HN q Hx)].
  - destruct (rollback_preserves_exact T s s' HI HE HN H) as [HE' HN'].
    exact (conj (rollback_preserves_inv T s s' HI H) (conj HE' HN')). Qed.
Theorem a_step_keeps_the_invariant : forall s s', Inv s -> step s s' -> Inv s'.
Proof. intros s s' HI [H | [H | H]].
  - destruct H as [H | [H | [H | [H | [H | [H | [H | [T H]]]]]]]].
    + exact (register_preserves_inv Root reach s s' HI H).
    + exact (release_preserves_inv Root reach s s' HI H).
    + exact (fresh_preserves_inv Root reach s s' HI H).
    + exact (claim_preserves_inv Root reach s s' HI H).
    + exact (die_preserves_inv Root reach s s' HI H).
    + exact (prune_gaps_preserves_inv Root reach s s' HI H).
    + exact (prune_history_preserves_inv Root reach s s' HI H).
    + exact (rollback_preserves_inv T s s' HI H).
  - exact (drop_record_preserves_inv Root reach s s' HI H).
  - exact (drop_history_preserves_inv Root reach s s' HI H). Qed.
(** Safety and the partition hold in every state the machine can reach. *)
Theorem every_reachable_state_holds_the_invariant : forall r s,
  (forall p, ~ reach r p) -> reachable step (initial r) s -> Inv s.
Proof. intros r s Hr Hreach. induction Hreach as [| s0 s1 _ IH Hstep];
  [exact (proj1 (the_empty_arena_holds_everything r Hr))
  | exact (a_step_keeps_the_invariant s0 s1 IH Hstep)]. Qed.
Theorem every_allocated_position_of_a_reachable_state_is_in_exactly_one_class :
  forall r s p, (forall q, ~ reach r q) -> reachable step (initial r) s ->
    p < ar_len s ->
    exists k, in_class Root reach s p k /\
      forall k', in_class Root reach s p k' -> k' = k.
Proof. intros r s p Hr Hreach Hp.
  exact (every_allocated_position_is_in_exactly_one_class Root reach s p
           (every_reachable_state_holds_the_invariant r s Hr Hreach) Hp). Qed.
(** With no budget event the untracked set stays empty, so the allocated
    positions less the reusable ones are exactly the live ones. *)
Theorem a_run_with_no_budget_event_tracks_every_position : forall r s,
  (forall p, ~ reach r p) -> reachable budget_free (initial r) s ->
  Inv s /\ Exact s /\ NoDrop s.
Proof. intros r s Hr Hreach. induction Hreach as [| s0 s1 _ IH Hstep];
  [exact (the_empty_arena_holds_everything r Hr) |].
  destruct IH as [HI [HE HN]]. exact (a_budget_free_step_keeps_everything s0 s1 HI HE HN Hstep). Qed.
Theorem the_arena_identity_of_a_budget_free_run : forall r s,
  (forall p, ~ reach r p) -> reachable budget_free (initial r) s ->
  cnt Root s CDropped = 0 /\
  ar_len s = cnt Root s CLive + (cnt Root s CDead + cnt Root s CFree) /\
  ar_len s - (cnt Root s CDead + cnt Root s CFree) = cnt Root s CLive.
Proof. intros r s Hr Hreach.
  destruct (a_run_with_no_budget_event_tracks_every_position r s Hr Hreach)
    as [HI [_ HN]].
  exact (allocated_minus_reusable_is_live Root reach s HI HN). Qed.

(** * A "still needed" answer never has to be taken back *)
(** Every checkpoint a transition leaves held was held before it, save for the
    one a registration adds, which carries the number the clock stood at. *)
Lemma every_checkpoint_a_step_holds_was_held_or_carries_the_clock :
  forall s s' c, step s s' -> In c (ar_held s') ->
    In c (ar_held s) \/ cp_seq c = ar_time s.
Proof. intros s s' c Hstep Hc.
  destruct Hstep as [[H | [H | [H | [H | [H | [H | [H | [T H]]]]]]]] | [H | H]].
  - destruct H as [_ [_ [_ [Hh _]]]]. rewrite Hh in Hc.
    destruct Hc as [<- | Hc]; [right; reflexivity | left; exact Hc].
  - destruct H as [_ [_ [_ [Hh _]]]]. left. exact (Hh c Hc).
  - destruct H as [_ [_ [Hh _]]]. rewrite Hh in Hc. left. exact Hc.
  - destruct H as [q [_ [_ [_ [Hh _]]]]]. rewrite Hh in Hc. left. exact Hc.
  - destruct H as [q [open [rec [_ [_ [_ [Hh _]]]]]]]. rewrite Hh in Hc.
    left. exact Hc.
  - destruct H as [q [gs [_ [_ [_ [[_ [_ [_ [Hh _]]]] _]]]]]]. rewrite Hh in Hc.
    left. exact Hc.
  - destruct H as [q [open [lf [gs [_ [_ [[_ [_ [_ [Hh _]]]] _]]]]]]].
    rewrite Hh in Hc. left. exact Hc.
  - destruct H as [_ [_ [_ [_ [Hh _]]]]]. left. exact (proj1 (proj1 (Hh c) Hc)).
  - destruct H as [q [_ [[_ [_ [_ [Hh _]]]] _]]]. rewrite Hh in Hc. left. exact Hc.
  - destruct H as [q [open [rec [_ [[_ [_ [_ [Hh _]]]] _]]]]]. rewrite Hh in Hc.
    left. exact Hc. Qed.
(** So a record found needless stays needless: the audience only loses members,
    and the one member a registration can add reads the record as the
    bookkeeping already decided. *)
Theorem a_needless_record_stays_needless : forall s s' p open lf gs,
  Wf s -> ar_stat s p = SLive open (Some (lf, gs)) -> step s s' ->
  history_needless s p lf gs -> history_needless s' p lf gs.
Proof. intros s s' p open lf gs Hwf Hstp Hstep Hne c [Hc Hlen].
  destruct (every_checkpoint_a_step_holds_was_held_or_carries_the_clock s s' c
              Hstep Hc) as [Hin | Hseq]; [exact (Hne c (conj Hin Hlen)) |].
  rewrite Hseq.
  exact (the_clock_is_above_a_recorded_history Root s p open lf gs Hwf Hstp). Qed.
(** An answer computed once and consulted later is therefore at worst
    conservative: while the record itself stands, it is still the right answer. *)
Corollary a_stale_needless_answer_is_still_true : forall s s' p open lf gs,
  Inv s -> ar_stat s p = SLive open (Some (lf, gs)) -> step s s' ->
  ar_stat s' p = ar_stat s p -> history_needless s p lf gs ->
  ar_stat s' p = SLive open (Some (lf, gs)) /\ history_needless s' p lf gs.
Proof. intros s s' p open lf gs [Hwf _] Hstp Hstep Hsame Hne.
  split; [rewrite Hsame; exact Hstp |].
  exact (a_needless_record_stays_needless s s' p open lf gs Hwf Hstp Hstep Hne). Qed.

(** * A claim that records nothing *)
(** A position no held checkpoint can name needs no record at all. *)
Definition claim_unrecorded (s s' : ST) : Prop :=
  exists p, unprotected s p /\
    (forall c, In c (ar_held s) -> cp_len c <= p) /\
    ar_time s' = ar_time s /\ ar_len s' = ar_len s /\ ar_held s' = ar_held s /\
    (forall q, reach (ar_root s') q <-> q = p \/ reach (ar_root s) q) /\
    ar_stat s' p = SLive (ar_time s) None /\
    (forall q, q <> p -> ar_stat s' q = ar_stat s q) /\
    (forall q, ar_hist s' q = ar_hist s q).
(** It is the claim that records the lifetime, followed by the lossless prune of
    the record it wrote. *)
Theorem an_unrecorded_claim_is_a_claim_and_a_lossless_prune : forall s s',
  claim_unrecorded s s' ->
  exists s0, claim Root reach s s0 /\ prune_history Root s0 s'.
Proof. intros s s' [p [Hcl [Hshort [Ht [Hl [Hh [Hrch [Hp [Hq Hhs]]]]]]]]].
  exists (with_stat Root s' p (SLive (ar_time s) (Some (ar_time s, [])))). split.
  - exists p. split; [exact Hcl |]. split; [exact Ht |]. split; [exact Hl |].
    split; [exact Hh |]. split; [exact Hrch |].
    split; [exact (with_stat_at Root s' p _) |].
    split; [intros q Hne; rewrite (with_stat_elsewhere Root s' p _ q Hne);
              exact (Hq q Hne) | exact Hhs].
  - exists p, (ar_time s), (ar_time s), []. split; [exact (with_stat_at Root s' p _) |].
    split.
    + intros c [Hc Hlen]. exfalso. change (In c (ar_held s')) in Hc.
      rewrite Hh in Hc. pose proof (Hshort c Hc). lia.
    + split; [exact (proj2 (with_stat_is_quiet Root s' p _)) |].
      split; [exact Hp | intros q Hne; symmetry;
                         exact (with_stat_elsewhere Root s' p _ q Hne)]. Qed.
Corollary an_unrecorded_claim_keeps_everything : forall s s',
  Inv s -> Exact s -> NoDrop s -> claim_unrecorded s s' ->
  Inv s' /\ Exact s' /\ NoDrop s'.
Proof. intros s s' HI HE HN Hcl.
  destruct (an_unrecorded_claim_is_a_claim_and_a_lossless_prune s s' Hcl)
    as [s0 [Hclaim Hprune]].
  destruct (a_budget_free_step_keeps_everything s s0 HI HE HN
              (or_intror (or_intror (or_intror (or_introl Hclaim))))) as [HI0 [HE0 HN0]].
  exact (a_budget_free_step_keeps_everything s0 s' HI0 HE0 HN0
           (or_intror (or_intror (or_intror (or_intror (or_intror
              (or_intror (or_introl Hprune)))))))). Qed.

(** * A revival that records less *)
(** The stretch between a death and this revival need not be recorded when no
    surviving checkpoint that can name the position carries a number inside it:
    the rollback, then a lossless gap prune. *)
Theorem a_revival_may_omit_the_closed_gap :
  forall T s s' p e f l, Inv s -> Exact s -> NoDrop s -> rollback T s s' ->
    ar_stat s p = SDead e f l ->
    ar_stat s' p = SLive (ar_time s)
                     (Some (e_from e, e_gaps e ++ [(e_death e, ar_time s)])) ->
    (forall c, In c (ar_held s') -> p < cp_len c -> cp_seq c < e_death e) ->
    exists s'', prune_gaps Root s' s'' /\
      ar_stat s'' p = SLive (ar_time s) (Some (e_from e, e_gaps e)) /\
      Inv s'' /\ Exact s'' /\ NoDrop s''.
Proof. intros T s s' p e f l HI HE HN Hrb Hdead Hlive Hmiss.
  pose proof (rollback_preserves_inv T s s' HI Hrb) as HI'.
  destruct (rollback_preserves_exact T s s' HI HE HN Hrb) as [HE' HN'].
  assert (Hstep : prune_gaps Root s'
            (with_stat Root s' p (SLive (ar_time s) (Some (e_from e, e_gaps e))))).
  { exists p, (e_gaps e). split; [rewrite Hlive; discriminate |].
    split; [rewrite Hlive; simpl; intros x Hx; apply in_or_app; left; exact Hx |].
    split.
    - intros c [Hc Hlen] Hin. rewrite Hlive in Hin. simpl in Hin.
      apply covers_app in Hin as [Hin | Hin]; [exact Hin |].
      apply covers_single in Hin. change (In c (ar_held s')) in Hc.
      pose proof (Hmiss c Hc Hlen). lia.
    - split; [exact (proj1 (with_stat_is_quiet Root s' p _)) |].
      split; [rewrite (with_stat_at Root s' p _), Hlive; reflexivity |].
      intros q Hne. exact (with_stat_elsewhere Root s' p _ q Hne). }
  exists (with_stat Root s' p (SLive (ar_time s) (Some (e_from e, e_gaps e)))).
  split; [exact Hstep |]. split; [exact (with_stat_at Root s' p _) |].
  exact (a_budget_free_step_keeps_everything s' _ HI' HE' HN'
           (or_intror (or_intror (or_intror (or_intror (or_intror
              (or_introl Hstep))))))). Qed.
(** And the whole record carried forward may go unwritten when every checkpoint
    that can name the position reads the position live without it. *)
Theorem a_revival_may_omit_the_whole_record :
  forall T s s' p open lf gs, Inv s -> Exact s -> NoDrop s -> rollback T s s' ->
    ar_stat s' p = SLive open (Some (lf, gs)) ->
    history_needless s' p lf gs ->
    exists s'', prune_history Root s' s'' /\ ar_stat s'' p = SLive open None /\
      Inv s'' /\ Exact s'' /\ NoDrop s''.
Proof. intros T s s' p open lf gs HI HE HN Hrb Hlive Hne.
  pose proof (rollback_preserves_inv T s s' HI Hrb) as HI'.
  destruct (rollback_preserves_exact T s s' HI HE HN Hrb) as [HE' HN'].
  assert (Hstep : prune_history Root s' (with_stat Root s' p (SLive open None))).
  { exists p, open, lf, gs. split; [exact Hlive |]. split; [exact Hne |].
    split; [exact (proj1 (with_stat_is_quiet Root s' p _)) |].
    split; [exact (with_stat_at Root s' p _) |].
    intros q Hne2. exact (with_stat_elsewhere Root s' p _ q Hne2). }
  exists (with_stat Root s' p (SLive open None)).
  split; [exact Hstep |]. split; [exact (with_stat_at Root s' p _) |].
  exact (a_budget_free_step_keeps_everything s' _ HI' HE' HN'
           (or_intror (or_intror (or_intror (or_intror (or_intror
              (or_intror (or_introl Hstep)))))))). Qed.

End Machine.
End ReuseAccountingMachine.
