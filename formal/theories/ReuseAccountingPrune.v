(** ReuseAccountingPrune.v — the transitions that replace one position's record:
    the two lossless prunes, and the two budget events.

    A prune may only widen the set of numbers the record is read live at, which
    is what keeps soundness; and it may not widen it at any number a checkpoint
    that can name the position carries, which is what keeps the exact reading.
    A budget event gives up the second half: a dropped record leaves the position
    untracked, a dropped history leaves it read live at every number. *)
From Stdlib Require Import Arith Lia List Bool Setoid.
Import ListNotations.
From ChampMemory Require Import ReuseInventory ReuseLiveness ReuseAccounting
  ReuseAccountingSteps.
Import ReuseInventory.
Import ReuseLiveness.
Import ReuseAccounting.
Import ReuseAccountingSteps.

Module ReuseAccountingPrune.

Section Machine.
Variable Root : Type.
Variable reach : Root -> nat -> Prop.
Local Abbreviation ST := (state Root).
Local Abbreviation CP := (cp Root).
Local Abbreviation truly := (ReuseAccounting.truly Root).
Local Abbreviation reads := (ReuseAccounting.reads Root).
Local Abbreviation Exact := (ReuseAccounting.Exact Root).
Local Abbreviation Inv := (ReuseAccounting.Inv Root reach).
Local Abbreviation audience := (ReuseAccounting.audience Root).
Local Abbreviation touch := (ReuseAccountingSteps.touch Root).
Local Abbreviation prune_gaps := (ReuseAccountingSteps.prune_gaps Root).
Local Abbreviation prune_history := (ReuseAccountingSteps.prune_history Root).
Local Abbreviation drop_record := (ReuseAccountingSteps.drop_record Root).
Local Abbreviation drop_history := (ReuseAccountingSteps.drop_history Root).
Local Abbreviation gaps_needless := (ReuseAccountingSteps.gaps_needless Root).
Local Abbreviation history_needless := (ReuseAccountingSteps.history_needless Root).

(** * The frame of a replaced status *)
(** * Preservation: the transitions that replace one status *)
Lemma touch_preserves_inv : forall p v s s', Inv s -> touch p v s s' ->
  ar_stat s p <> SNone -> v <> SNone -> stat_ok (ar_time s) v ->
  (ar_stat s p = SDropped -> v = SDropped) ->
  (is_live v <-> is_live (ar_stat s p)) ->
  (forall t, truly_at v (ar_hist s p) t <-> truly_at (ar_stat s p) (ar_hist s p) t) ->
  (v = SDropped \/ forall t, reads_at (ar_stat s p) t -> reads_at v t) ->
  (forall e f l, v = SDead e f l -> exists e0, ar_stat s p = SDead e0 f l) ->
  Inv s'.
Proof. intros p v s s' [[Hheld [Hhist [Hsok [Habove Hbelow]]]] [Hcap [Hlive [Hsnd Hprot]]]]
    [[Ht [Hl [Hr [Hh Hhs]]]] [Hp Hq]] Hold Hnew Hvok Hforever Hvlive Hvtruly Hvreads Hvdead.
  assert (Hst : forall q t, truly s' q t <-> truly s q t).
  { intros q t. unfold ReuseAccounting.truly. rewrite Hhs. destruct (Nat.eq_dec q p) as [-> | Hne];
      [rewrite Hp; exact (Hvtruly t) | rewrite (Hq q Hne); reflexivity]. }
  unfold ReuseAccounting.Inv, ReuseAccounting.Wf, ReuseAccounting.Captures, ReuseAccounting.LiveIsReached, ReuseAccounting.Sound, ReuseAccounting.Protected.
  rewrite Ht, Hl, Hr, Hh.
  split; [split; [| split; [| split; [| split]]] | split; [| split; [| split]]].
  - exact Hheld.
  - intros q b d. rewrite Hhs. exact (Hhist q b d).
  - intros q. destruct (Nat.eq_dec q p) as [-> | Hne];
      [rewrite Hp; exact Hvok | rewrite (Hq q Hne); exact (Hsok q)].
  - intros q Hq'. destruct (Nat.eq_dec q p) as [-> | Hne];
      [destruct (Hold (proj1 (Habove p Hq'))) |].
    rewrite (Hq q Hne), Hhs. exact (Habove q Hq').
  - intros q Hq'. destruct (Nat.eq_dec q p) as [-> | Hne];
      [rewrite Hp; exact Hnew | rewrite (Hq q Hne); exact (Hbelow q Hq')].
  - intros c q Hc. rewrite (Hst q (cp_seq c)). exact (Hcap c q Hc).
  - intros q. destruct (Nat.eq_dec q p) as [-> | Hne];
      [rewrite Hp, Hvlive; exact (Hlive p) | rewrite (Hq q Hne); exact (Hlive q)].
  - intros c q Hc Hlen Hnd Htr. unfold ReuseAccounting.reads. rewrite (Hst q (cp_seq c)) in Htr.
    destruct (Nat.eq_dec q p) as [-> | Hne].
    + rewrite Hp. rewrite Hp in Hnd.
      assert (Hod : ar_stat s p <> SDropped) by (intros Hx; exact (Hnd (Hforever Hx))).
      destruct Hvreads as [Hdr | Hw]; [destruct (Hnd Hdr) |].
      apply Hw. exact (Hsnd c p Hc Hlen Hod Htr).
    + rewrite (Hq q Hne). rewrite (Hq q Hne) in Hnd. exact (Hsnd c q Hc Hlen Hnd Htr).
  - intros q e f l Heq c Hc Hrch. destruct (Nat.eq_dec q p) as [-> | Hne].
    + rewrite Hp in Heq. destruct (Hvdead e f l Heq) as [e0 He0].
      exact (Hprot p e0 f l He0 c Hc Hrch).
    + rewrite (Hq q Hne) in Heq. exact (Hprot q e f l Heq c Hc Hrch). Qed.

(** * The lossless prunes and the budget events *)
(** * Preservation: forgetting a gap, and the budget events *)
Lemma touch_preserves_exact : forall p v s s', Exact s -> touch p v s s' ->
  (forall t, truly_at v (ar_hist s p) t <-> truly_at (ar_stat s p) (ar_hist s p) t) ->
  (forall c, In c (ar_held s) -> p < cp_len c ->
     reads_at v (cp_seq c) -> reads_at (ar_stat s p) (cp_seq c)) ->
  Exact s'.
Proof. intros p v s s' HE [[Ht [Hl [Hr [Hh Hhs]]]] [Hp Hq]] Hvtruly Hvreads.
  unfold ReuseAccounting.Exact. rewrite Hh. intros c q Hc Hlen Hrds.
  unfold ReuseAccounting.truly. rewrite Hhs. unfold ReuseAccounting.reads in Hrds.
  destruct (Nat.eq_dec q p) as [-> | Hne].
  - rewrite Hp. rewrite Hp in Hrds. apply (proj2 (Hvtruly (cp_seq c))).
    exact (HE c p Hc Hlen (Hvreads c Hc Hlen Hrds)).
  - rewrite (Hq q Hne). rewrite (Hq q Hne) in Hrds. exact (HE c q Hc Hlen Hrds). Qed.
Lemma in_gaps_incl : forall a b t, incl a b -> in_gaps a t -> in_gaps b t.
Proof. intros a b t Hin [x [y [Hm Hr]]]. exists x, y. exact (conj (Hin (x, y) Hm) Hr). Qed.
Lemma regaps_live : forall st gs, is_live (regaps st gs) <-> is_live st.
Proof. intros st gs. destruct st as [open [[lf gs0] |] | e f l | | |]; simpl; reflexivity. Qed.
Lemma regaps_truly : forall st gs h t, truly_at (regaps st gs) h t <-> truly_at st h t.
Proof. intros st gs h t. destruct st as [open [[lf gs0] |] | e f l | | |]; simpl;
  reflexivity. Qed.
Lemma regaps_not_none : forall st gs, st <> SNone -> regaps st gs <> SNone.
Proof. intros st gs H. destruct st as [open [[lf gs0] |] | e f l | | |]; simpl;
  try discriminate; exact H. Qed.
Lemma regaps_dropped : forall st gs, st = SDropped -> regaps st gs = SDropped.
Proof. intros st gs H. rewrite H. reflexivity. Qed.
Lemma regaps_dead : forall st gs e f l, regaps st gs = SDead e f l ->
  exists e0, st = SDead e0 f l.
Proof. intros st gs e f l H. destruct st as [open [[lf gs0] |] | e1 f1 l1 | | |];
  simpl in H; try discriminate. injection H as _ <- <-. exists e1. reflexivity. Qed.
Lemma regaps_widens : forall st gs t, incl gs (gaps_of st) ->
  reads_at st t -> reads_at (regaps st gs) t.
Proof. intros st gs t Hin Hrd.
  destruct st as [open [[lf gs0] |] | e1 f1 l1 | | |]; simpl in *; try exact Hrd;
    destruct Hrd as [H1 H2]; split;
    solve [ exact H1 | intros Hx; apply H2; exact (in_gaps_incl gs _ t Hin Hx) ]. Qed.
Lemma regaps_narrows : forall st gs t, (in_gaps (gaps_of st) t -> in_gaps gs t) ->
  reads_at (regaps st gs) t -> reads_at st t.
Proof. intros st gs t Hc Hrd.
  destruct st as [open [[lf gs0] |] | e1 f1 l1 | | |]; simpl in *; try exact Hrd;
    destruct Hrd as [H1 H2]; split; solve [ exact H1 | intros Hx; exact (H2 (Hc Hx)) ]. Qed.
Lemma regaps_stat_ok : forall st gs time, incl gs (gaps_of st) ->
  stat_ok time st -> stat_ok time (regaps st gs).
Proof. intros st gs time Hin [Hg [Hf Hr]].
  destruct st as [open [[lf gs0] |] | e1 f1 l1 | | |]; simpl in *;
    try (exact (conj Hg (conj Hf Hr)));
    (split; [intros b d Hb; exact (Hg b d (Hin (b, d) Hb)) | exact (conj Hf Hr)]). Qed.
Lemma prune_gaps_preserves_inv : forall s s', Inv s -> prune_gaps s s' -> Inv s'.
Proof. intros s s' HI [p [gs [Hne [Hincl [Hkeep Htch]]]]].
  pose proof HI as [Hwf _]. pose proof Hwf as [_ [_ [Hsok _]]].
  exact (touch_preserves_inv p _ s s' HI Htch Hne
           (regaps_not_none (ar_stat s p) gs Hne)
           (regaps_stat_ok (ar_stat s p) gs (ar_time s) Hincl (Hsok p))
           (regaps_dropped (ar_stat s p) gs)
           (regaps_live (ar_stat s p) gs)
           (fun t => regaps_truly (ar_stat s p) gs (ar_hist s p) t)
           (or_intror (fun t => regaps_widens (ar_stat s p) gs t Hincl))
           (regaps_dead (ar_stat s p) gs)). Qed.
Lemma prune_gaps_preserves_exact : forall s s', Inv s -> Exact s ->
  prune_gaps s s' -> Exact s'.
Proof. intros s s' HI HE [p [gs [Hne [Hincl [Hkeep Htch]]]]].
  exact (touch_preserves_exact p _ s s' HE Htch
           (fun t => regaps_truly (ar_stat s p) gs (ar_hist s p) t)
           (fun c Hc Hlen =>
              regaps_narrows (ar_stat s p) gs (cp_seq c) (Hkeep c (conj Hc Hlen)))). Qed.
Lemma drop_record_preserves_inv : forall s s', Inv s -> drop_record s s' -> Inv s'.
Proof. intros s s' HI [p [Hcase Htch]].
  assert (Hshape : ar_stat s p <> SNone /\ (is_live SDropped <-> is_live (ar_stat s p)) /\
            forall h t, truly_at SDropped h t <-> truly_at (ar_stat s p) h t)
    by (destruct Hcase as [[e [f [l He]]] | He]; rewrite He; simpl;
        (split; [discriminate | split; [split; intros [] | intros h t; reflexivity]])).
  destruct Hshape as [Hne [Hlv Htr]].
  refine (touch_preserves_inv p SDropped s s' HI Htch Hne ltac:(discriminate) _
            (fun _ => eq_refl) Hlv (fun t => Htr (ar_hist s p) t) (or_introl eq_refl) _).
  - split; [intros b d [] | split; simpl; [lia | exact I]].
  - intros e f l Heq. discriminate. Qed.
Lemma drop_record_preserves_exact : forall s s', Exact s -> drop_record s s' -> Exact s'.
Proof. intros s s' HE [p [Hcase Htch]].
  assert (Htr : forall h t, truly_at SDropped h t <-> truly_at (ar_stat s p) h t)
    by (destruct Hcase as [[e [f [l He]]] | He]; rewrite He; simpl;
        intros h t; reflexivity).
  exact (touch_preserves_exact p SDropped s s' HE Htch (fun t => Htr (ar_hist s p) t)
           (fun c _ _ Hx => match Hx with end)). Qed.
Lemma drop_history_preserves_inv : forall s s', Inv s -> drop_history s s' -> Inv s'.
Proof. intros s s' HI [p [open [rec [Hstp Htch]]]].
  pose proof HI as [Hwf _]. pose proof Hwf as [_ [_ [Hsok _]]].
  pose proof (Hsok p) as Hok. rewrite Hstp in Hok. destruct Hok as [_ [_ Hopen]].
  refine (touch_preserves_inv p (SLive open None) s s' HI Htch
            ltac:(rewrite Hstp; discriminate) ltac:(discriminate) _
            ltac:(rewrite Hstp; discriminate) _ _ (or_intror _) _).
  - split; [intros b d [] | split; simpl; [lia | exact Hopen]].
  - rewrite Hstp. simpl. split; intros _; exact I.
  - intros t. rewrite Hstp. simpl. reflexivity.
  - intros t _. exact I.
  - intros e f l Heq. discriminate. Qed.

Lemma prune_history_preserves_inv : forall s s', Inv s -> prune_history s s' -> Inv s'.
Proof. intros s s' HI [p [open [lf [gs [Hstp [_ Htch]]]]]].
  exact (drop_history_preserves_inv s s' HI
           (ex_intro _ p (ex_intro _ open (ex_intro _ (Some (lf, gs))
              (conj Hstp Htch))))). Qed.
Lemma prune_history_preserves_exact : forall s s', Exact s -> prune_history s s' -> Exact s'.
Proof. intros s s' HE [p [open [lf [gs [Hstp [Hread Htch]]]]]].
  apply (touch_preserves_exact p (SLive open None) s s' HE Htch).
  - intros t. rewrite Hstp. simpl. reflexivity.
  - intros c Hc Hlen _. rewrite Hstp. simpl. exact (Hread c (conj Hc Hlen)). Qed.

(** * Which gaps a prune may drop *)
(** Split the recorded gaps into the ones kept and the ones dropped: if no
    checkpoint that can name the position carries a number inside a dropped gap,
    the kept ones satisfy the prune's condition. *)
Theorem the_gaps_no_checkpoint_of_the_audience_falls_in_may_be_dropped :
  forall s p keep drop, incl keep (gaps_of (ar_stat s p)) ->
    incl (gaps_of (ar_stat s p)) (keep ++ drop) ->
    (forall c, audience s p c -> ~ in_gaps drop (cp_seq c)) ->
    gaps_needless s p keep.
Proof. intros s p keep drop Hkeep Hsplit Hmiss c Hc Hin.
  apply (in_gaps_incl _ _ (cp_seq c) Hsplit) in Hin.
  apply covers_app in Hin as [Hin | Hin];
    [exact Hin | destruct (Hmiss c Hc Hin)]. Qed.

End Machine.
End ReuseAccountingPrune.
