(** ReuseAccountingRollback.v — the rollback of the accounting machine, and what
    it moves. A rollback to a held checkpoint [T] at the moment [R] the line
    stands at truncates the arena to the prefix [T] saved, drops every held
    checkpoint that saved a longer one, installs [T]'s root, and moves each
    surviving position by reading its record under [T]'s number: a dead position
    the rule reads live becomes live again, the stretch between its death and
    this moment recorded as a gap; a live position the rule reads dead becomes
    dead under a fresh window, or free where no surviving checkpoint could see
    the lifetime that just ended. Where the record and the truth disagree — only
    possible after a record has been dropped — the position is untracked from
    here on, which is what keeps the four sets a partition.

    Every position the move reads lies inside the prefix [T] saved, so [T] is one
    of the checkpoints that can name it: the record a prune kept for that
    audience is exactly the record this move reads.

    With every record read exactly (no record dropped) the rule's verdict is the
    truth at [T]'s number, so the two moves are made for exactly the positions
    whose true state changes, nothing is untracked, and the count of allocated
    positions less the reusable ones is the count of live ones. *)
From Stdlib Require Import Arith Lia List Bool Setoid.
Import ListNotations.
From ChampMemory Require Import ReuseInventory ReuseLiveness ReuseAccounting
  ReuseAccountingLifecycle.
Import ReuseInventory.
Import ReuseLiveness.
Import ReuseAccounting.
Import ReuseAccountingLifecycle.

Module ReuseAccountingRollback.

(** The stretch a position that stops being live has been open for closes at the
    moment of the change; every other position's history stands. *)
Definition ghost_after (st v : status) (h : list stretch) (R : nat) : list stretch :=
  match st, v with
  | SLive _ (Some _), SLive _ _ => h
  | SLive _ None, SLive _ _ => h
  | SLive open _, _ => h ++ [(open, R)]
  | _, _ => h
  end.

Lemma ghost_after_bound : forall st v h R b d,
  (forall b0 d0, In (b0, d0) h -> d0 <= R) ->
  (forall open rec, st = SLive open rec -> open <= R) ->
  In (b, d) (ghost_after st v h R) -> d <= R.
Proof. intros st v h R b d Hh Hopen Hin. unfold ghost_after in Hin.
  destruct st; try (exact (Hh b d Hin)).
  destruct rec; destruct v; try (exact (Hh b d Hin));
    (apply in_app_or in Hin as [Hin | [Heq | []]];
     [exact (Hh b d Hin) | injection Heq as Ha Hb; lia]). Qed.

Section Machine.
Variable Root : Type.
Variable reach : Root -> nat -> Prop.
Local Abbreviation ST := (state Root).
Local Abbreviation CP := (cp Root).
Local Abbreviation truly := (ReuseAccounting.truly Root).
Local Abbreviation reads := (ReuseAccounting.reads Root).
Local Abbreviation Wf := (ReuseAccounting.Wf Root).
Local Abbreviation Inv := (ReuseAccounting.Inv Root reach).
Local Abbreviation Sound := (ReuseAccounting.Sound Root).
Local Abbreviation Exact := (ReuseAccounting.Exact Root).

(** * The transition *)
(** A position the target finds alive: a dead entry hands its start forward and
    records the stretch it spent dead; one already live is untouched. *)
Definition revived (R : nat) (st v : status) : Prop :=
  (exists e f l, st = SDead e f l /\
     v = SLive R (Some (e_from e, e_gaps e ++ [(e_death e, R)])))
  \/ is_live st /\ v = st.
(** A live position the target finds dead: free when no surviving checkpoint saw
    the lifetime that ends here, else dead under a window whose lower end lies at
    or above the number that lifetime began at. *)
Definition demoted (s : ST) (T : CP) (R p : nat) (v : status) : Prop :=
  (forall c, In c (ar_held s) -> cp_len c <= cp_len T ->
     cp_len c <= p \/ cp_seq c < from_of (ar_stat s p)) /\ v = SFree
  \/ exists f l, from_of (ar_stat s p) <= f /\
       (forall c, In c (ar_held s) -> cp_len c <= cp_len T -> p < cp_len c ->
          from_of (ar_stat s p) <= cp_seq c -> f <= cp_seq c) /\
       (forall c, In c (ar_held s) -> cp_len c <= cp_len T -> p < cp_len c ->
          cp_seq c <= l) /\
       v = SDead {| e_from := from_of (ar_stat s p); e_death := R;
                    e_gaps := gaps_of (ar_stat s p) |} f l.
Definition kept (s : ST) (T : CP) (R p : nat) (v : status) : Prop :=
  ~ is_live (ar_stat s p) /\ v = ar_stat s p
  \/ is_live (ar_stat s p) /\ demoted s T R p v.
(** The four readings of one position, by the truth and by the record. *)
Definition rb_stat (s : ST) (T : CP) (R p : nat) (v : status) : Prop :=
  cp_len T <= p /\ v = SNone
  \/ p < cp_len T /\
     (truly s p (cp_seq T) /\ reads s p (cp_seq T) /\ revived R (ar_stat s p) v
      \/ truly s p (cp_seq T) /\ ~ reads s p (cp_seq T) /\
         ~ is_live (ar_stat s p) /\ v = SLive R None
      \/ ~ truly s p (cp_seq T) /\ reads s p (cp_seq T) /\ v = SDropped
      \/ ~ truly s p (cp_seq T) /\ ~ reads s p (cp_seq T) /\ kept s T R p v).
Definition rollback (T : CP) (s s' : ST) : Prop :=
  In T (ar_held s) /\ ar_time s' = ar_time s /\ ar_len s' = cp_len T /\
  ar_root s' = cp_root T /\
  (forall c, In c (ar_held s') <-> In c (ar_held s) /\ cp_len c <= cp_len T) /\
  (forall p, rb_stat s T (ar_time s) p (ar_stat s' p)) /\
  (forall p, p < cp_len T ->
     ar_hist s' p =
       ghost_after (ar_stat s p) (ar_stat s' p) (ar_hist s p) (ar_time s)) /\
  (forall p, cp_len T <= p -> ar_hist s' p = []).

(** * What the move leaves of the truth *)
Lemma the_rollback_keeps_the_truth_below_the_clock : forall s s' T p t,
  rollback T s s' -> p < cp_len T -> t < ar_time s ->
  (truly s' p t <-> truly s p t).
Proof. intros s s' T p t [_ [_ [_ [_ [_ [Hst [Hh _]]]]]]] Hp Ht.
  pose proof (Hst p) as Hcase. unfold ReuseAccounting.truly, truly_at.
  rewrite (Hh p Hp). unfold ghost_after.
  destruct Hcase as [[Hle _] | [_ [H1 | [H2 | [H3 | H4]]]]]; [exfalso; lia | | | |].
  - destruct H1 as [_ [_ [[e [f [l [Heq Hv]]]] | [Hlv Hv]]]].
    + rewrite Heq, Hv. simpl. unfold alive_open. split;
        [intros [Hx | Hx]; [exact Hx | exfalso; lia] | intros Hx; left; exact Hx].
    + rewrite Hv. destruct (ar_stat s p); simpl in Hlv |- *;
        try (destruct Hlv); destruct rec; reflexivity.
  - destruct H2 as [_ [_ [Hnl Hv]]]. rewrite Hv.
    destruct (ar_stat s p); simpl in Hnl |- *; try (destruct (Hnl I));
      (unfold alive_open; split;
       [intros [Hx | Hx]; [exact Hx | exfalso; lia] | intros Hx; left; exact Hx]).
  - destruct H3 as [_ [_ Hv]]. rewrite Hv. destruct (ar_stat s p); simpl;
      try reflexivity.
    destruct rec; symmetry; apply the_death_closes_the_open_stretch; exact Ht.
  - destruct H4 as [_ [_ [[Hnl Hv] | [Hlv Hdem]]]].
    + rewrite Hv. destruct (ar_stat s p); simpl in Hnl |- *;
        try (destruct (Hnl I)); reflexivity.
    + assert (Hv : ar_stat s' p = SFree \/
                   exists e f l, ar_stat s' p = SDead e f l)
        by (destruct Hdem as [[_ Hf] | [f [l [_ [_ [_ Hd]]]]]];
            [left; exact Hf | right; eexists; eexists; eexists; exact Hd]).
      destruct (ar_stat s p) eqn:E; simpl in Hlv; try (destruct Hlv);
        destruct Hv as [Hv | [e0 [f0 [l0 Hv]]]]; rewrite Hv; destruct rec;
        simpl; symmetry; apply the_death_closes_the_open_stretch; exact Ht. Qed.

(** * Safety is preserved *)
Theorem rollback_preserves_inv : forall T s s', Inv s -> rollback T s s' -> Inv s'.
Proof. intros T s s' HI Hrb. pose proof Hrb as
    [HT [Ht [Hl [Hr [Hheld' [Hst [Hh Hh0]]]]]]].
  pose proof HI as [Hwf [Hcap [Hlive [Hsnd Hprot]]]].
  pose proof Hwf as [Hheld [Hhist [Hsok [Habove Hbelow]]]].
  assert (Hsurv : forall c, In c (ar_held s') -> In c (ar_held s) /\ cp_len c <= cp_len T)
    by (intros c Hc; exact (proj1 (Hheld' c) Hc)).
  assert (HTlen : cp_len T <= ar_len s) by exact (proj2 (Hheld T HT)).
  assert (Hkeep : forall q t, q < cp_len T -> t < ar_time s ->
            (truly s' q t <-> truly s q t))
    by (intros q t Hq Htq;
        exact (the_rollback_keeps_the_truth_below_the_clock s s' T q t Hrb Hq Htq)).
  (** The status the move leaves is live exactly where the target found the
      position alive. *)
  assert (Hnew : forall q, is_live (ar_stat s' q) <->
                   q < cp_len T /\ truly s q (cp_seq T)).
  { intros q. destruct (Hst q) as [[Hle Hv] | [Hq Hcase]];
      [rewrite Hv; simpl; split; [intros [] | intros [Hx _]; exfalso; lia] |].
    destruct Hcase as [[Htr [_ Hrev]] | [[Htr [_ [_ Hv]]] | [[Hnt [_ Hv]] | [Hnt [_ Hk]]]]].
    - destruct Hrev as [[e [f [l [_ Hv]]]] | [Hlv Hv]]; rewrite Hv;
        [simpl; split; [intros _; exact (conj Hq Htr) | intros _; exact I]
        | split; [intros _; exact (conj Hq Htr) | intros _; exact Hlv]].
    - rewrite Hv. simpl. split; [intros _; exact (conj Hq Htr) | intros _; exact I].
    - rewrite Hv. simpl. split; [intros [] | intros [_ Hx]; destruct (Hnt Hx)].
    - assert (Hnl : ~ is_live (ar_stat s' q)).
      { destruct Hk as [[Hnl0 Hv] | [_ Hdem]]; [rewrite Hv; exact Hnl0 |].
        destruct Hdem as [[_ Hv] | [f [l [_ [_ [_ Hv]]]]]]; rewrite Hv; intros []. }
      split; [intros Hx; destruct (Hnl Hx) | intros [_ Hx]; destruct (Hnt Hx)]. }
  unfold ReuseAccounting.Inv, ReuseAccounting.Wf, ReuseAccounting.Captures,
    ReuseAccounting.LiveIsReached, ReuseAccounting.Sound, ReuseAccounting.Protected.
  rewrite Ht, Hl, Hr.
  split; [split; [| split; [| split; [| split]]] | split; [| split; [| split]]].
  - intros c Hc. destruct (Hsurv c Hc) as [Hin Hle]. exact (conj (proj1 (Hheld c Hin)) Hle).
  - intros q b d. destruct (le_lt_dec (cp_len T) q) as [Hle | Hlt];
      [rewrite (Hh0 q Hle); intros [] |].
    rewrite (Hh q Hlt). apply (ghost_after_bound (ar_stat s q) (ar_stat s' q)
      (ar_hist s q) (ar_time s) b d (Hhist q)).
    intros open rec Heq. pose proof (Hsok q) as [_ [_ Hx]]. rewrite Heq in Hx. exact Hx.
  - intros q. destruct (Hst q) as [[Hle Hv] | [Hq Hcase]];
      [rewrite Hv; split; [intros b d [] | split; simpl; [lia | exact I]] |].
    pose proof (Hsok q) as [Hg [Hf Hrest]].
    destruct Hcase as [[_ [_ Hrev]] | [[_ [_ [_ Hv]]] | [[_ [_ Hv]] | [_ [_ Hk]]]]].
    + destruct Hrev as [[e [f [l [Heq Hv]]]] | [_ Hv]]; rewrite Hv;
        [| exact (Hsok q)].
      rewrite Heq in Hg, Hf, Hrest. simpl in Hg, Hf, Hrest.
      split; [| split; simpl; [exact Hf | lia]].
      simpl. intros b d Hin. apply in_app_or in Hin as [Hin | [Heq2 | []]];
        [exact (Hg b d Hin) | injection Heq2 as <- <-; lia].
    + rewrite Hv. split; [intros b d [] | split; simpl; [lia | lia]].
    + rewrite Hv. split; [intros b d [] | split; simpl; [lia | exact I]].
    + destruct Hk as [[_ Hv] | [_ Hdem]]; [rewrite Hv; exact (Hsok q) |].
      destruct Hdem as [[_ Hv] | [f [l [_ [_ [_ Hv]]]]]]; rewrite Hv;
        [split; [intros b d [] | split; simpl; [lia | exact I]] |].
      split; [simpl; exact Hg | split; simpl; [exact Hf | lia]].
  - intros q Hq. destruct (Hst q) as [[_ Hv] | [Hlt _]]; [| exfalso; lia].
    exact (conj Hv (Hh0 q Hq)).
  - intros q Hq. destruct (Hst q) as [[Hle _] | [_ Hcase]]; [exfalso; lia |].
    assert (Hq0 : q < ar_len s) by lia.
    destruct Hcase as [[_ [_ Hrev]] | [[_ [_ [_ Hv]]] | [[_ [_ Hv]] | [_ [_ Hk]]]]].
    + destruct Hrev as [[e [f [l [_ Hv]]]] | [_ Hv]]; rewrite Hv;
        [discriminate | exact (Hbelow q Hq0)].
    + rewrite Hv. discriminate.
    + rewrite Hv. discriminate.
    + destruct Hk as [[_ Hv] | [_ Hdem]]; [rewrite Hv; exact (Hbelow q Hq0) |].
      destruct Hdem as [[_ Hv] | [f [l [_ [_ [_ Hv]]]]]]; rewrite Hv; discriminate.
  - intros c q Hc. destruct (Hsurv c Hc) as [Hin Hle].
    destruct (le_lt_dec (cp_len T) q) as [Hge | Hlt].
    + split; [intros Hrch; destruct (proj1 (Hcap c q Hin) Hrch) as [Hx _]; exfalso; lia
             | intros [Hx _]; exfalso; lia].
    + rewrite (Hkeep q (cp_seq c) Hlt (proj1 (Hheld c Hin))). exact (Hcap c q Hin).
  - intros q. rewrite (Hnew q). exact (Hcap T q HT).
  - intros c q Hc Hlen Hnd Htr. destruct (Hsurv c Hc) as [Hin Hle].
    assert (Hlt : q < cp_len T) by lia.
    rewrite (Hkeep q (cp_seq c) Hlt (proj1 (Hheld c Hin))) in Htr.
    destruct (Hst q) as [[Hge _] | [_ Hcase]]; [exfalso; lia |].
    unfold ReuseAccounting.reads in Hnd, Htr |- *.
    destruct Hcase as [[_ [_ Hrev]] | [[_ [_ [_ Hv]]] | [[_ [_ Hv]] | [_ [_ Hk]]]]].
    + destruct Hrev as [[e [f [l [Heq Hv]]]] | [_ Hv]].
      * assert (Hrd : ReuseAccounting.reads Root s q (cp_seq c))
          by (apply (Hsnd c q Hin Hlen); [rewrite Heq; discriminate | exact Htr]).
        unfold ReuseAccounting.reads in Hrd. rewrite Heq in Hrd.
        destruct Hrd as [[H1 H2] H3]. rewrite Hv. simpl. split; [exact H1 |].
        intros Hx. apply covers_app in Hx as [Hx | Hx];
          [exact (H3 Hx) | apply covers_single in Hx; lia].
      * rewrite Hv. rewrite Hv in Hnd. exact (Hsnd c q Hin Hlen Hnd Htr).
    + rewrite Hv. exact I.
    + rewrite Hv in Hnd. destruct (Hnd eq_refl).
    + destruct Hk as [[Hnl Hv] | [Hlv Hdem]].
      * rewrite Hv. rewrite Hv in Hnd. exact (Hsnd c q Hin Hlen Hnd Htr).
      * assert (Hrd : ReuseAccounting.reads Root s q (cp_seq c)).
        { apply (Hsnd c q Hin Hlen); [| exact Htr].
          destruct (ar_stat s q); simpl in Hlv; try (destruct Hlv); discriminate. }
        unfold ReuseAccounting.reads in Hrd.
        destruct Hdem as [[Hfree Hv] | [f [l [_ [_ [_ Hv]]]]]].
        { exfalso. destruct (Hfree c Hin Hle) as [Hx | Hx]; [lia |].
          destruct (ar_stat s q); simpl in Hlv, Hrd, Hx; try (destruct Hlv);
            destruct rec as [[lf gs] |]; simpl in Hrd, Hx; [lia | lia]. }
        rewrite Hv. exact (the_death_records_what_the_history_read _ _ _
          (proj1 (Hheld c Hin)) Hlv Hrd).
  - intros q e f l Heq c Hc Hrch. destruct (Hsurv c Hc) as [Hin Hle].
    destruct (Hst q) as [[Hge Hv] | [Hlt Hcase]]; [rewrite Hv in Heq; discriminate |].
    destruct Hcase as [[_ [_ Hrev]] | [[_ [_ [_ Hv]]] | [[_ [_ Hv]] | [_ [_ Hk]]]]].
    + destruct Hrev as [[e0 [f0 [l0 [_ Hv]]]] | [Hlv Hv]];
        [rewrite Hv in Heq; discriminate |].
      rewrite Hv in Heq. rewrite Heq in Hlv. destruct Hlv.
    + rewrite Hv in Heq. discriminate.
    + rewrite Hv in Heq. discriminate.
    + destruct Hk as [[_ Hv] | [Hlv Hdem]];
        [rewrite Hv in Heq; exact (Hprot q e f l Heq c Hin Hrch) |].
      destruct (proj1 (Hcap c q Hin) Hrch) as [Hlen Htr].
      assert (Hrd : ReuseAccounting.reads Root s q (cp_seq c)).
      { apply (Hsnd c q Hin Hlen); [| exact Htr].
        destruct (ar_stat s q); simpl in Hlv; try (destruct Hlv); discriminate. }
      unfold ReuseAccounting.reads in Hrd.
      destruct Hdem as [[_ Hv] | [f0 [l0 [Hf1 [Hlo [Hhi Hv]]]]]];
        [rewrite Hv in Heq; discriminate |].
      rewrite Hv in Heq. injection Heq as <- <- <-.
      split; [apply (Hlo c Hin Hle Hlen) | exact (Hhi c Hin Hle Hlen)].
      destruct (ar_stat s q); simpl in Hlv, Hrd |- *; try (destruct Hlv);
        destruct rec as [[lf gs] |]; simpl in Hrd |- *; [exact (proj1 Hrd) | lia]. Qed.

(** * Nothing is untracked, and the rule's verdict is the truth, while every
      record is read exactly *)
Definition NoDrop (s : ST) : Prop := forall p, ar_stat s p <> SDropped.
Theorem rollback_preserves_exact : forall T s s', Inv s -> Exact s -> NoDrop s ->
  rollback T s s' -> Exact s' /\ NoDrop s'.
Proof. intros T s s' HI HE HN Hrb. pose proof Hrb as
    [HT [Ht [Hl [Hr [Hheld' [Hst [Hh Hh0]]]]]]].
  pose proof HI as [Hwf [Hcap [Hlive [Hsnd Hprot]]]].
  pose proof Hwf as [Hheld [Hhist [Hsok [Habove Hbelow]]]].
  assert (Hsurv : forall c, In c (ar_held s') -> In c (ar_held s) /\ cp_len c <= cp_len T)
    by (intros c Hc; exact (proj1 (Hheld' c) Hc)).
  (** Neither disagreement can arise: a record read short of the truth means a
      dropped one, a record read past it contradicts exactness at the target. *)
  assert (Hbranch : forall q, q < cp_len T ->
            truly s q (cp_seq T) /\ reads s q (cp_seq T) /\
              revived (ar_time s) (ar_stat s q) (ar_stat s' q)
            \/ ~ truly s q (cp_seq T) /\ ~ reads s q (cp_seq T) /\
               kept s T (ar_time s) q (ar_stat s' q)).
  { intros q Hq. destruct (Hst q) as [[Hge _] | [_ Hcase]]; [exfalso; lia |].
    destruct Hcase as [H1 | [[Htr [Hnr [Hnl _]]] | [[Hnt [Hrd _]] | H4]]];
      [left; exact H1 | | | right; exact H4].
    - exfalso. apply Hnr. apply (Hsnd T q HT Hq); [| exact Htr].
      destruct (ar_stat s q) eqn:E; try discriminate. destruct (HN q E).
    - exfalso. exact (Hnt (HE T q HT Hq Hrd)). }
  assert (HND : NoDrop s').
  { intros q Hv. destruct (le_lt_dec (cp_len T) q) as [Hge | Hlt].
    - destruct (Hst q) as [[_ Hv0] | [Hx _]]; [rewrite Hv0 in Hv; discriminate
                                              | exfalso; lia].
    - destruct (Hbranch q Hlt) as [[_ [_ Hrev]] | [_ [_ Hk]]].
      + destruct Hrev as [[e [f [l [_ Hv0]]]] | [Hlv Hv0]]; rewrite Hv0 in Hv;
          [discriminate | rewrite Hv in Hlv; destruct Hlv].
      + destruct Hk as [[_ Hv0] | [_ Hdem]];
          [rewrite Hv0 in Hv; exact (HN q Hv) |].
        destruct Hdem as [[_ Hv0] | [f [l [_ [_ [_ Hv0]]]]]]; rewrite Hv0 in Hv;
          discriminate. }
  split; [| exact HND].
  unfold ReuseAccounting.Exact. intros c q Hc Hlen Hrds.
  destruct (Hsurv c Hc) as [Hin Hle]. assert (Hlt : q < cp_len T) by lia.
  rewrite (the_rollback_keeps_the_truth_below_the_clock s s' T q (cp_seq c) Hrb Hlt
             (proj1 (Hheld c Hin))).
  unfold ReuseAccounting.reads in Hrds.
  destruct (Hbranch q Hlt) as [[_ [_ Hrev]] | [_ [_ Hk]]].
  - destruct Hrev as [[e [f [l [Heq Hv]]]] | [_ Hv]].
    + rewrite Hv in Hrds. simpl in Hrds. destruct Hrds as [H1 H2].
      apply (HE c q Hin Hlen). unfold ReuseAccounting.reads. rewrite Heq.
      split; [split; [exact H1 |] |].
      * destruct (le_lt_dec (e_death e) (cp_seq c)) as [Hge | Hlt2]; [| exact Hlt2].
        exfalso. apply H2. apply covers_app. right. apply covers_single.
        split; [exact Hge | exact (proj1 (Hheld c Hin))].
      * intros Hx. apply H2. apply covers_app. left. exact Hx.
    + rewrite Hv in Hrds. exact (HE c q Hin Hlen Hrds).
  - destruct Hk as [[_ Hv] | [Hlv Hdem]].
    + rewrite Hv in Hrds. exact (HE c q Hin Hlen Hrds).
    + destruct Hdem as [[_ Hv] | [f [l [_ [_ [_ Hv]]]]]];
        [rewrite Hv in Hrds; destruct Hrds |].
      rewrite Hv in Hrds. apply (HE c q Hin Hlen). unfold ReuseAccounting.reads.
      exact (the_death_reads_no_more_than_the_history _ _ _ Hlv Hrds). Qed.

End Machine.
End ReuseAccountingRollback.
