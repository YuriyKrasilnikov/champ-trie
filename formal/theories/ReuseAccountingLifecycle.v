(** ReuseAccountingLifecycle.v — the transitions of a position's life keep the
    invariant and the exact reading: a checkpoint registered or released, a fresh
    position, a claim of a position no held version reaches, and a death.

    A registration is the one transition that both advances the clock and adds a
    checkpoint, so it is the one that has to meet the reading at the clock: at
    the number the clock stands at a position is truly alive exactly when it is
    live, and is read live exactly then too. A death carries the live record
    forward into the entry it writes, which is why the entry reads at every
    number below the clock what the record read. *)
From Stdlib Require Import Arith Lia List Bool Setoid.
Import ListNotations.
From ChampMemory Require Import ReuseInventory ReuseLiveness ReuseAccounting
  ReuseAccountingSteps.
Import ReuseInventory.
Import ReuseLiveness.
Import ReuseAccounting.
Import ReuseAccountingSteps.

Module ReuseAccountingLifecycle.

Section Machine.
Variable Root : Type.
Variable reach : Root -> nat -> Prop.
Local Abbreviation ST := (state Root).
Local Abbreviation CP := (cp Root).
Local Abbreviation truly := (ReuseAccounting.truly Root).
Local Abbreviation reads := (ReuseAccounting.reads Root).
Local Abbreviation Wf := (ReuseAccounting.Wf Root).
Local Abbreviation Exact := (ReuseAccounting.Exact Root).
Local Abbreviation Inv := (ReuseAccounting.Inv Root reach).
Local Abbreviation the_clock_sees_the_live_positions :=
  (ReuseAccounting.the_clock_sees_the_live_positions Root).
Local Abbreviation the_clock_is_read_live_on_the_live_positions :=
  (ReuseAccounting.the_clock_is_read_live_on_the_live_positions Root).
Local Abbreviation a_claimable_position_is_reached_by_no_held_version :=
  (ReuseAccounting.a_claimable_position_is_reached_by_no_held_version Root reach).
Local Abbreviation register := (ReuseAccountingSteps.register Root).
Local Abbreviation release := (ReuseAccountingSteps.release Root).
Local Abbreviation fresh := (ReuseAccountingSteps.fresh Root reach).
Local Abbreviation claim := (ReuseAccountingSteps.claim Root reach).
Local Abbreviation die := (ReuseAccountingSteps.die Root reach).

(** * Preservation: the checkpoint line *)
Lemma stat_ok_mono : forall t t' st, t <= t' -> stat_ok t st -> stat_ok t' st.
Proof. intros t t' st Hle [Hg [Hf Hrest]].
  split; [intros b d Hin; pose proof (Hg b d Hin); lia | split; [lia |]].
  destruct st; try exact I; lia. Qed.
Lemma an_allocated_status_is_below_the_length : forall s p, Wf s ->
  ar_stat s p <> SNone -> p < ar_len s.
Proof. intros s p [_ [_ [_ [Habove _]]]] Hne.
  destruct (le_lt_dec (ar_len s) p) as [Hle | Hlt];
    [destruct (Hne (proj1 (Habove p Hle))) | exact Hlt]. Qed.
Lemma a_live_position_is_allocated : forall s p, Wf s ->
  is_live (ar_stat s p) -> p < ar_len s.
Proof. intros s p Hwf Hlv. apply (an_allocated_status_is_below_the_length s p Hwf).
  intros Hx. destruct (ar_stat s p); simpl in Hlv; try discriminate; exact Hlv. Qed.

Lemma register_preserves_inv : forall s s', Inv s -> register s s' -> Inv s'.
Proof. intros s s' HI [Ht [Hl [Hr [Hh [Hs Hhs]]]]].
  pose proof HI as [Hwf [Hcap [Hlive [Hsnd Hprot]]]].
  pose proof Hwf as [Hheld [Hhist [Hsok [Habove Hbelow]]]].
  pose proof (fun p => the_clock_sees_the_live_positions s p Hwf) as Hclock.
  pose proof (fun p => the_clock_is_read_live_on_the_live_positions s p Hwf) as Hrclock.
  assert (Hst : forall q t, truly s' q t <-> truly s q t)
    by (intros q t; unfold ReuseAccounting.truly; rewrite Hs, Hhs; reflexivity).
  assert (Hrd : forall q t, reads s' q t <-> reads s q t)
    by (intros q t; unfold ReuseAccounting.reads; rewrite Hs; reflexivity).
  unfold ReuseAccounting.Inv, ReuseAccounting.Wf, ReuseAccounting.Captures, ReuseAccounting.LiveIsReached, ReuseAccounting.Sound, ReuseAccounting.Protected.
  rewrite Ht, Hl, Hr, Hh.
  split; [split; [| split; [| split; [| split]]] | split; [| split; [| split]]].
  - intros c [<- | Hc]; simpl; [split; lia | destruct (Hheld c Hc); split; lia].
  - intros q b d. rewrite Hhs. intros Hin. pose proof (Hhist q b d Hin). lia.
  - intros q. rewrite Hs.
    exact (stat_ok_mono (ar_time s) (S (ar_time s)) _ (Nat.le_succ_diag_r _) (Hsok q)).
  - intros q Hq. rewrite Hs, Hhs. exact (Habove q Hq).
  - intros q Hq. rewrite Hs. exact (Hbelow q Hq).
  - intros c q [<- | Hc]; simpl;
      [| rewrite (Hst q (cp_seq c)); exact (Hcap c q Hc)].
    rewrite (Hst q (ar_time s)), (Hclock q). split;
      [intros Hrch; pose proof (proj1 (Hlive q) Hrch) as Hlv;
         exact (conj (a_live_position_is_allocated s q Hwf Hlv) Hlv)
      | intros [_ Hlv]; exact (proj2 (Hlive q) Hlv)].
  - intros q. rewrite Hs. exact (Hlive q).
  - intros c q [<- | Hc] Hlen Hnd Htr; rewrite Hs in Hnd.
    + rewrite (Hrd q (ar_time s)), (Hrclock q).
      rewrite (Hst q (ar_time s)), (Hclock q) in Htr. exact Htr.
    + rewrite (Hrd q (cp_seq c)). rewrite (Hst q (cp_seq c)) in Htr.
      exact (Hsnd c q Hc Hlen Hnd Htr).
  - intros q e f l Heq c [<- | Hc] Hrch; rewrite Hs in Heq;
      [| exact (Hprot q e f l Heq c Hc Hrch)].
    simpl in Hrch. pose proof (proj1 (Hlive q) Hrch) as Hlv. rewrite Heq in Hlv.
    destruct Hlv. Qed.
Lemma register_preserves_exact : forall s s', Inv s -> Exact s -> register s s' -> Exact s'.
Proof. intros s s' HI HE [Ht [Hl [Hr [Hh [Hs Hhs]]]]]. pose proof HI as [Hwf _].
  pose proof (fun p => the_clock_sees_the_live_positions s p Hwf) as Hclock.
  pose proof (fun p => the_clock_is_read_live_on_the_live_positions s p Hwf) as Hrclock.
  assert (Hst : forall q t, truly s' q t <-> truly s q t)
    by (intros q t; unfold ReuseAccounting.truly; rewrite Hs, Hhs; reflexivity).
  assert (Hrd : forall q t, reads s' q t <-> reads s q t)
    by (intros q t; unfold ReuseAccounting.reads; rewrite Hs; reflexivity).
  unfold ReuseAccounting.Exact. rewrite Hh. intros c q Hcin Hlen Hrds. destruct Hcin as [<- | Hc].
  - simpl in Hlen, Hrds |- *. rewrite (Hst q (ar_time s)), (Hclock q).
    rewrite (Hrd q (ar_time s)), (Hrclock q) in Hrds. exact Hrds.
  - rewrite (Hst q (cp_seq c)). rewrite (Hrd q (cp_seq c)) in Hrds.
    exact (HE c q Hc Hlen Hrds). Qed.
Lemma release_preserves_inv : forall s s', Inv s -> release s s' -> Inv s'.
Proof. intros s s' [Hwf [Hcap [Hlive [Hsnd Hprot]]]] [Ht [Hl [Hr [Hh [Hs Hhs]]]]].
  pose proof Hwf as [Hheld [Hhist [Hsok [Habove Hbelow]]]].
  assert (Hst : forall q t, truly s' q t <-> truly s q t)
    by (intros q t; unfold ReuseAccounting.truly; rewrite Hs, Hhs; reflexivity).
  unfold ReuseAccounting.Inv, ReuseAccounting.Wf, ReuseAccounting.Captures, ReuseAccounting.LiveIsReached, ReuseAccounting.Sound, ReuseAccounting.Protected.
  rewrite Ht, Hl, Hr.
  split; [split; [| split; [| split; [| split]]] | split; [| split; [| split]]].
  - intros c Hc. exact (Hheld c (Hh c Hc)).
  - intros q b d. rewrite Hhs. exact (Hhist q b d).
  - intros q. rewrite Hs. exact (Hsok q).
  - intros q Hq. rewrite Hs, Hhs. exact (Habove q Hq).
  - intros q Hq. rewrite Hs. exact (Hbelow q Hq).
  - intros c q Hc. rewrite (Hst q (cp_seq c)). exact (Hcap c q (Hh c Hc)).
  - intros q. rewrite Hs. exact (Hlive q).
  - intros c q Hc Hlen Hnd Htr. unfold ReuseAccounting.reads. rewrite Hs.
    rewrite (Hst q (cp_seq c)) in Htr. rewrite Hs in Hnd.
    exact (Hsnd c q (Hh c Hc) Hlen Hnd Htr).
  - intros q e f l Heq c Hc Hrch. rewrite Hs in Heq.
    exact (Hprot q e f l Heq c (Hh c Hc) Hrch). Qed.
Lemma release_preserves_exact : forall s s', Exact s -> release s s' -> Exact s'.
Proof. intros s s' HE [Ht [Hl [Hr [Hh [Hs Hhs]]]]] c q Hc Hlen Hrds.
  unfold ReuseAccounting.truly. rewrite Hs, Hhs.
  unfold ReuseAccounting.reads in Hrds. rewrite Hs in Hrds. exact (HE c q (Hh c Hc) Hlen Hrds). Qed.

(** * Preservation: a fresh position *)
Lemma fresh_preserves_inv : forall s s', Inv s -> fresh s s' -> Inv s'.
Proof. intros s s' HI [Ht [Hl [Hh [Hrch [Hp [Hq Hhs]]]]]].
  pose proof HI as [Hwf [Hcap [Hlive [Hsnd Hprot]]]].
  pose proof Hwf as [Hheld [Hhist [Hsok [Habove Hbelow]]]].
  assert (Hst : forall q t, q <> ar_len s -> (truly s' q t <-> truly s q t))
    by (intros q t Hne; unfold ReuseAccounting.truly; rewrite Hhs, (Hq q Hne); reflexivity).
  unfold ReuseAccounting.Inv, ReuseAccounting.Wf, ReuseAccounting.Captures, ReuseAccounting.LiveIsReached, ReuseAccounting.Sound, ReuseAccounting.Protected.
  rewrite Ht, Hl, Hh.
  split; [split; [| split; [| split; [| split]]] | split; [| split; [| split]]].
  - intros c Hc. destruct (Hheld c Hc). split; lia.
  - intros q b d. rewrite Hhs. exact (Hhist q b d).
  - intros q. destruct (Nat.eq_dec q (ar_len s)) as [-> | Hne];
      [rewrite Hp; split; [intros b d [] | split; simpl; lia]
      | rewrite (Hq q Hne); exact (Hsok q)].
  - intros q Hq'. assert (Hne : q <> ar_len s) by lia.
    rewrite (Hq q Hne), Hhs. apply Habove. lia.
  - intros q Hq'. destruct (Nat.eq_dec q (ar_len s)) as [-> | Hne];
      [rewrite Hp; discriminate | rewrite (Hq q Hne); apply Hbelow; lia].
  - intros c q Hc. destruct (Nat.eq_dec q (ar_len s)) as [-> | Hne];
      [| rewrite (Hst q (cp_seq c) Hne); exact (Hcap c q Hc)].
    destruct (Hheld c Hc) as [_ Hle]. split; [intros Hr | intros [Hlen _]]; exfalso;
      [destruct (proj1 (Hcap c (ar_len s) Hc) Hr) as [Hlen _] |]; lia.
  - intros q. rewrite (Hrch q). destruct (Nat.eq_dec q (ar_len s)) as [-> | Hne].
    + rewrite Hp. simpl. split; [intros _; exact I | intros _; left; reflexivity].
    + rewrite (Hq q Hne). split;
        [intros [Hx | Hx]; [destruct (Hne Hx) | exact (proj1 (Hlive q) Hx)]
        | intros Hx; right; exact (proj2 (Hlive q) Hx)].
  - intros c q Hc Hlen Hnd Htr. destruct (Nat.eq_dec q (ar_len s)) as [-> | Hne];
      [destruct (Hheld c Hc) as [_ Hle]; exfalso; lia |].
    unfold ReuseAccounting.reads. rewrite (Hq q Hne). rewrite (Hst q (cp_seq c) Hne) in Htr.
    rewrite (Hq q Hne) in Hnd. exact (Hsnd c q Hc Hlen Hnd Htr).
  - intros q e f l Heq c Hc Hrch2. destruct (Nat.eq_dec q (ar_len s)) as [-> | Hne];
      [rewrite Hp in Heq; discriminate |].
    rewrite (Hq q Hne) in Heq. exact (Hprot q e f l Heq c Hc Hrch2). Qed.
Lemma fresh_preserves_exact : forall s s', Inv s -> Exact s -> fresh s s' -> Exact s'.
Proof. intros s s' [Hwf _] HE [Ht [Hl [Hh [Hrch [Hp [Hq Hhs]]]]]].
  pose proof Hwf as [Hheld _]. unfold ReuseAccounting.Exact. rewrite Hh.
  intros c q Hc Hlen Hrds. destruct (Nat.eq_dec q (ar_len s)) as [-> | Hne];
    [destruct (Hheld c Hc) as [_ Hle]; exfalso; lia |].
  unfold ReuseAccounting.truly. rewrite Hhs, (Hq q Hne). unfold ReuseAccounting.reads in Hrds. rewrite (Hq q Hne) in Hrds.
  exact (HE c q Hc Hlen Hrds). Qed.

(** * Preservation: a claim *)
Lemma claim_preserves_inv : forall s s', Inv s -> claim s s' -> Inv s'.
Proof. intros s s' HI [p [Hcl [Ht [Hl [Hh [Hrch [Hp [Hq Hhs]]]]]]]].
  pose proof HI as [Hwf [Hcap [Hlive [Hsnd Hprot]]]].
  pose proof Hwf as [Hheld [Hhist [Hsok [Habove Hbelow]]]].
  assert (Hnl : ~ is_live (ar_stat s p)) by
    (destruct Hcl as [He | [e [f [l [He _]]]]]; rewrite He; simpl; auto).
  assert (Halloc : p < ar_len s) by
    (apply (an_allocated_status_is_below_the_length s p Hwf);
     destruct Hcl as [He | [e [f [l [He _]]]]]; rewrite He; discriminate).
  assert (Hold : forall t, t < ar_time s -> (truly s' p t <-> truly s p t)).
  { intros t Htlt. unfold ReuseAccounting.truly, truly_at. rewrite Hp, Hhs. simpl. unfold alive_open.
    destruct (ar_stat s p); simpl in Hnl; try (destruct (Hnl I));
      (split; [intros [Hx | Hx]; [exact Hx | exfalso; lia] | intros Hx; left; exact Hx]). }
  assert (Hmiss : forall c, In c (ar_held s) -> p < cp_len c -> ~ truly s p (cp_seq c)).
  { intros c Hc Hlen Htr.
    exact (a_claimable_position_is_reached_by_no_held_version s p c HI Hcl Hc
             (proj2 (Hcap c p Hc) (conj Hlen Htr))). }
  assert (Hother : forall q t, q <> p -> (truly s' q t <-> truly s q t))
    by (intros q t Hne; unfold ReuseAccounting.truly; rewrite Hhs, (Hq q Hne); reflexivity).
  unfold ReuseAccounting.Inv, ReuseAccounting.Wf, ReuseAccounting.Captures, ReuseAccounting.LiveIsReached, ReuseAccounting.Sound, ReuseAccounting.Protected.
  rewrite Ht, Hl, Hh.
  split; [split; [| split; [| split; [| split]]] | split; [| split; [| split]]].
  - exact Hheld.
  - intros q b d. rewrite Hhs. exact (Hhist q b d).
  - intros q. destruct (Nat.eq_dec q p) as [-> | Hne];
      [rewrite Hp; split; [intros b d [] | split; simpl; lia]
      | rewrite (Hq q Hne); exact (Hsok q)].
  - intros q Hq'. assert (Hne : q <> p) by lia. rewrite (Hq q Hne), Hhs.
    exact (Habove q Hq').
  - intros q Hq'. destruct (Nat.eq_dec q p) as [-> | Hne];
      [rewrite Hp; discriminate | rewrite (Hq q Hne); exact (Hbelow q Hq')].
  - intros c q Hc. destruct (Nat.eq_dec q p) as [-> | Hne];
      [rewrite (Hold (cp_seq c) (proj1 (Hheld c Hc)))
      | rewrite (Hother q (cp_seq c) Hne)]; [exact (Hcap c p Hc) | exact (Hcap c q Hc)].
  - intros q. rewrite (Hrch q). destruct (Nat.eq_dec q p) as [-> | Hne].
    + rewrite Hp. simpl. split; [intros _; exact I | intros _; left; reflexivity].
    + rewrite (Hq q Hne). split;
        [intros [Hx | Hx]; [destruct (Hne Hx) | exact (proj1 (Hlive q) Hx)]
        | intros Hx; right; exact (proj2 (Hlive q) Hx)].
  - intros c q Hc Hlen Hnd Htr. destruct (Nat.eq_dec q p) as [-> | Hne].
    + rewrite (Hold (cp_seq c) (proj1 (Hheld c Hc))) in Htr.
      destruct (Hmiss c Hc Hlen Htr).
    + unfold ReuseAccounting.reads. rewrite (Hq q Hne). rewrite (Hother q (cp_seq c) Hne) in Htr.
      rewrite (Hq q Hne) in Hnd. exact (Hsnd c q Hc Hlen Hnd Htr).
  - intros q e f l Heq c Hc Hrch2. destruct (Nat.eq_dec q p) as [-> | Hne];
      [rewrite Hp in Heq; discriminate |].
    rewrite (Hq q Hne) in Heq. exact (Hprot q e f l Heq c Hc Hrch2). Qed.
Lemma claim_preserves_exact : forall s s', Inv s -> Exact s -> claim s s' -> Exact s'.
Proof. intros s s' HI HE [p [Hcl [Ht [Hl [Hh [Hrch [Hp [Hq Hhs]]]]]]]].
  pose proof HI as [Hwf _]. pose proof Hwf as [Hheld _].
  unfold ReuseAccounting.Exact. rewrite Hh. intros c q Hc Hlen Hrds.
  destruct (Nat.eq_dec q p) as [-> | Hne].
  - exfalso. unfold ReuseAccounting.reads in Hrds. rewrite Hp in Hrds. simpl in Hrds.
    destruct Hrds as [Hge _]. destruct (Hheld c Hc) as [Hlt _]. lia.
  - unfold ReuseAccounting.truly. rewrite Hhs, (Hq q Hne). unfold ReuseAccounting.reads in Hrds.
    rewrite (Hq q Hne) in Hrds. exact (HE c q Hc Hlen Hrds). Qed.

(** * Preservation: a death *)
Lemma the_death_records_what_the_history_read :
  forall st t time, t < time -> is_live st -> reads_at st t ->
    rule_live {| e_from := from_of st; e_death := time; e_gaps := gaps_of st |} t.
Proof. intros st t time Hlt Hlv Hrd. destruct st; simpl in *; try (destruct Hlv).
  unfold rule_live; simpl; destruct rec as [[lf gs] |]; simpl in *;
    [destruct Hrd as [H1 H2]; split; [lia | exact H2]
    | split; [lia | intros Hx; destruct (covers_nil t Hx)]]. Qed.
Lemma the_death_reads_no_more_than_the_history :
  forall st t time, is_live st ->
    rule_live {| e_from := from_of st; e_death := time; e_gaps := gaps_of st |} t ->
    reads_at st t.
Proof. intros st t time Hlv Hrl. destruct st; simpl in *; try (destruct Hlv).
  unfold rule_live in Hrl; simpl in Hrl; destruct rec as [[lf gs] |]; simpl in *;
    destruct Hrl as [Hr Hg]; [split; [lia | exact Hg] | exact I]. Qed.
Lemma die_preserves_inv : forall s s', Inv s -> die s s' -> Inv s'.
Proof. intros s s' HI [p [open [rec [Hstp [Ht [Hl [Hh [Hrch [Hhp [Hho [Hq Hcase]]]]]]]]]]].
  pose proof HI as [Hwf [Hcap [Hlive [Hsnd Hprot]]]].
  pose proof Hwf as [Hheld [Hhist [Hsok [Habove Hbelow]]]].
  assert (Hlv : is_live (ar_stat s p)) by (rewrite Hstp; exact I).
  assert (Halloc : p < ar_len s) by exact (a_live_position_is_allocated s p Hwf Hlv).
  assert (Hnew : ~ is_live (ar_stat s' p) /\ ar_stat s' p <> SNone /\
                 stat_ok (ar_time s) (ar_stat s' p)).
  { destruct Hcase as [[_ Hfr] | [f [l [_ Hdd]]]].
    - rewrite Hfr. split; [intros [] | split; [discriminate |]].
      split; [intros b d [] | split; simpl; [lia | exact I]].
    - rewrite Hdd. pose proof (Hsok p) as [Hg [Hf _]].
      split; [intros [] | split; [discriminate |]].
      split; [simpl; exact Hg | split; simpl; [exact Hf | lia]]. }
  destruct Hnew as [Hnl [Hnn Hnok]].
  assert (Hold : forall t, t < ar_time s -> (truly s' p t <-> truly s p t)).
  { intros t Htlt. unfold ReuseAccounting.truly, truly_at. rewrite Hstp, Hhp. simpl.
    destruct (ar_stat s' p); simpl in Hnl; try (destruct (Hnl I));
      (symmetry; apply the_death_closes_the_open_stretch; exact Htlt). }
  assert (Hother : forall q t, q <> p -> (truly s' q t <-> truly s q t))
    by (intros q t Hne; unfold ReuseAccounting.truly; rewrite (Hho q Hne), (Hq q Hne); reflexivity).
  unfold ReuseAccounting.Inv, ReuseAccounting.Wf, ReuseAccounting.Captures, ReuseAccounting.LiveIsReached, ReuseAccounting.Sound, ReuseAccounting.Protected.
  rewrite Ht, Hl, Hh.
  split; [split; [| split; [| split; [| split]]] | split; [| split; [| split]]].
  - exact Hheld.
  - intros q b d. destruct (Nat.eq_dec q p) as [-> | Hne];
      [rewrite Hhp; intros Hin; apply in_app_or in Hin as [Hin | [Heq | []]];
        [exact (Hhist p b d Hin) | injection Heq as <- <-; lia]
      | rewrite (Hho q Hne); exact (Hhist q b d)].
  - intros q. destruct (Nat.eq_dec q p) as [-> | Hne];
      [exact Hnok | rewrite (Hq q Hne); exact (Hsok q)].
  - intros q Hq'. assert (Hne : q <> p) by lia. rewrite (Hq q Hne), (Hho q Hne).
    exact (Habove q Hq').
  - intros q Hq'. destruct (Nat.eq_dec q p) as [-> | Hne];
      [exact Hnn | rewrite (Hq q Hne); exact (Hbelow q Hq')].
  - intros c q Hc. destruct (Nat.eq_dec q p) as [-> | Hne];
      [rewrite (Hold (cp_seq c) (proj1 (Hheld c Hc)))
      | rewrite (Hother q (cp_seq c) Hne)]; [exact (Hcap c p Hc) | exact (Hcap c q Hc)].
  - intros q. rewrite (Hrch q). destruct (Nat.eq_dec q p) as [-> | Hne].
    + split; [intros [Hx _]; destruct (Hx eq_refl) | intros Hx; destruct (Hnl Hx)].
    + rewrite (Hq q Hne). split; [intros [_ Hx]; exact (proj1 (Hlive q) Hx)
        | intros Hx; exact (conj Hne (proj2 (Hlive q) Hx))].
  - intros c q Hc Hlen Hnd Htr. destruct (Nat.eq_dec q p) as [-> | Hne].
    + rewrite (Hold (cp_seq c) (proj1 (Hheld c Hc))) in Htr.
      assert (Hrd : reads s p (cp_seq c))
        by (apply (Hsnd c p Hc Hlen); [rewrite Hstp; discriminate | exact Htr]).
      unfold ReuseAccounting.reads in Hrd |- *. destruct Hcase as [[Hfree Hfr] | [f [l [_ Hdd]]]].
      * exfalso. destruct (Hfree c Hc) as [Hle | Hlt]; [lia |].
        rewrite Hstp in Hrd, Hlt. destruct rec as [[lf gs] |]; simpl in Hrd, Hlt;
          [lia | lia].
      * rewrite Hdd. apply (the_death_records_what_the_history_read _ _ _
          (proj1 (Hheld c Hc)) Hlv Hrd).
    + unfold ReuseAccounting.reads. rewrite (Hq q Hne). rewrite (Hother q (cp_seq c) Hne) in Htr.
      rewrite (Hq q Hne) in Hnd. exact (Hsnd c q Hc Hlen Hnd Htr).
  - intros q e f l Heq c Hc Hrch2. destruct (Nat.eq_dec q p) as [-> | Hne].
    + destruct Hcase as [[_ Hfr] | [f0 [l0 [[Hf1 [Hlo Hhi]] Hdd]]]];
        [rewrite Hfr in Heq; discriminate |].
      rewrite Hdd in Heq. injection Heq as <- <- <-.
      destruct (proj1 (Hcap c p Hc) Hrch2) as [Hlen Htr].
      assert (Hrd : reads s p (cp_seq c))
        by (apply (Hsnd c p Hc Hlen); [rewrite Hstp; discriminate | exact Htr]).
      split; [apply (Hlo c Hc Hlen) | exact (Hhi c Hc Hlen)].
      unfold ReuseAccounting.reads in Hrd. rewrite Hstp in Hrd |- *.
      destruct rec as [[lf gs] |]; simpl in Hrd |- *; [exact (proj1 Hrd) | lia].
    + rewrite (Hq q Hne) in Heq. exact (Hprot q e f l Heq c Hc Hrch2). Qed.
Lemma die_preserves_exact : forall s s', Inv s -> Exact s -> die s s' -> Exact s'.
Proof. intros s s' HI HE
    [p [open [rec [Hstp [Ht [Hl [Hh [Hrch [Hhp [Hho [Hq Hcase]]]]]]]]]]].
  pose proof HI as [Hwf _]. pose proof Hwf as [Hheld _].
  assert (Hlv : is_live (ar_stat s p)) by (rewrite Hstp; exact I).
  unfold ReuseAccounting.Exact. rewrite Hh. intros c q Hc Hlen Hrds.
  destruct (Nat.eq_dec q p) as [-> | Hne].
  - assert (Hrd : reads s p (cp_seq c)).
    { unfold ReuseAccounting.reads in Hrds |- *. destruct Hcase as [[_ Hfr] | [f [l [_ Hdd]]]];
        [rewrite Hfr in Hrds; destruct Hrds |].
      rewrite Hdd in Hrds.
      exact (the_death_reads_no_more_than_the_history _ _ _ Hlv Hrds). }
    pose proof (HE c p Hc Hlen Hrd) as Htr. unfold ReuseAccounting.truly, truly_at in Htr |- *.
    rewrite Hstp in Htr. rewrite Hhp.
    assert (Hnl : ~ is_live (ar_stat s' p)) by
      (destruct Hcase as [[_ Hfr] | [f [l [_ Hdd]]]];
       [rewrite Hfr | rewrite Hdd]; intros []).
    destruct (ar_stat s' p); simpl in Hnl; try (destruct (Hnl I));
      exact (proj1 (the_death_closes_the_open_stretch (ar_hist s p) open (ar_time s)
                      (cp_seq c) (proj1 (Hheld c Hc))) Htr).
  - unfold ReuseAccounting.truly. rewrite (Hho q Hne), (Hq q Hne). unfold ReuseAccounting.reads in Hrds.
    rewrite (Hq q Hne) in Hrds. exact (HE c q Hc Hlen Hrds). Qed.

End Machine.
End ReuseAccountingLifecycle.
