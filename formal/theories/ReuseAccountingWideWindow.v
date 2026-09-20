(** ReuseAccountingWideWindow.v — a death that parks a position under a window
    wider than the one the bookkeeping would compute.

    The window a death records has to bracket the number of every checkpoint that
    can name the position. The lower end may be chosen anywhere at or below those
    numbers: clamping it to the number the ending lifetime began at is one choice
    among many, and a lower end below that number is another. A window is
    admitted here as soon as its two ends bracket the audience, with no lower
    bound on its lower end.

    Such a window is the clamped one moved outwards, and moving a recorded
    window outwards changes nothing but the window: the numbers the entry is read
    live at are the entry's own business, so soundness, the exact reading and the
    truth are all untouched, while the bracketing the invariant demands only gets
    easier. The one thing a wider window does is withhold: a position the wider
    window offers for reuse was already on offer under the clamped one. *)
From Stdlib Require Import Arith Lia List Bool Setoid.
Import ListNotations.
From ChampMemory Require Import ReuseInventory ReuseLiveness ReuseAccounting
  ReuseAccountingSteps ReuseAccountingLifecycle.
Import ReuseInventory.
Import ReuseLiveness.
Import ReuseAccounting.
Import ReuseAccountingSteps.
Import ReuseAccountingLifecycle.

Module ReuseAccountingWideWindow.

Section Machine.
Variable Root : Type.
Variable reach : Root -> nat -> Prop.
Local Abbreviation ST := (state Root).
Local Abbreviation CP := (cp Root).
Local Abbreviation truly := (ReuseAccounting.truly Root).
Local Abbreviation reads := (ReuseAccounting.reads Root).
Local Abbreviation Inv := (ReuseAccounting.Inv Root reach).
Local Abbreviation Exact := (ReuseAccounting.Exact Root).
Local Abbreviation Protected := (ReuseAccounting.Protected Root reach).
Local Abbreviation unprotected := (ReuseAccounting.unprotected Root).
Local Abbreviation touch := (ReuseAccountingSteps.touch Root).
Local Abbreviation die := (ReuseAccountingSteps.die Root reach).

(** * A window with no lower bound on its lower end *)
(** The two ends bracket the number of every checkpoint that can name the
    position; the lower end is selected among the numbers at or above the start
    of the ending lifetime, but is not itself held at or above that start. *)
Definition death_window_with_no_floor (s : ST) (p f l : nat) : Prop :=
  (forall c, In c (ar_held s) -> p < cp_len c ->
     from_of (ar_stat s p) <= cp_seq c -> f <= cp_seq c) /\
  (forall c, In c (ar_held s) -> p < cp_len c -> cp_seq c <= l).
(** The window the bookkeeping computes is one of these. *)
Lemma the_clamped_window_is_a_window_with_no_floor : forall s p f l,
  death_window Root s p f l -> death_window_with_no_floor s p f l.
Proof. intros s p f l [_ [H2 H3]]. exact (conj H2 H3). Qed.
(** Clamping the lower end of such a window to the start of the ending lifetime
    gives the window the bookkeeping computes. *)
Lemma clamping_the_lower_end_gives_the_computed_window : forall s p f l,
  death_window_with_no_floor s p f l ->
  death_window Root s p (Nat.max (from_of (ar_stat s p)) f) l.
Proof. intros s p f l [Hlo Hhi].
  split; [exact (Nat.le_max_l _ _) | split; [| exact Hhi]].
  intros c Hc Hlen Hge.
  exact (Nat.max_lub _ _ _ Hge (Hlo c Hc Hlen Hge)). Qed.

(** * Moving a recorded window outwards *)
Definition widen_window (s s' : ST) : Prop :=
  exists p e f l f' l', ar_stat s p = SDead e f l /\ f' <= f /\ l <= l' /\
    touch p (SDead e f' l') s s'.
(** A wider window brackets every held version the narrower one bracketed. *)
Lemma a_wider_window_brackets_every_held_version_the_narrow_one_did :
  forall s p e f l f' l', Protected s -> ar_stat s p = SDead e f l ->
    f' <= f -> l <= l' ->
    forall c, In c (ar_held s) -> reach (cp_root c) p ->
      f' <= cp_seq c /\ cp_seq c <= l'.
Proof. intros s p e f l f' l' Hprot Hstp Hf Hl c Hc Hrch.
  destruct (Hprot p e f l Hstp c Hc Hrch). split; lia. Qed.
Lemma widen_window_preserves_inv : forall s s', Inv s -> widen_window s s' -> Inv s'.
Proof. intros s s' HI Hwide.
  pose proof HI as
    [[Hheld [Hhist [Hsok [Habove Hbelow]]]] [Hcap [Hlive [Hsnd Hprot]]]].
  destruct Hwide as
    [p [e [f [l [f' [l' [Hstp [Hf [Hl [[Ht [Hlen [Hr [Hh Hhs]]]] [Hp Hq]]]]]]]]]]].
  assert (Hst : forall q t, truly s' q t <-> truly s q t).
  { intros q t. unfold ReuseAccounting.truly. rewrite Hhs.
    destruct (Nat.eq_dec q p) as [-> | Hne];
      [rewrite Hp, Hstp; reflexivity | rewrite (Hq q Hne); reflexivity]. }
  assert (Hrd : forall q t, reads s' q t <-> reads s q t).
  { intros q t. unfold ReuseAccounting.reads.
    destruct (Nat.eq_dec q p) as [-> | Hne];
      [rewrite Hp, Hstp; reflexivity | rewrite (Hq q Hne); reflexivity]. }
  unfold ReuseAccounting.Inv, ReuseAccounting.Wf, ReuseAccounting.Captures,
    ReuseAccounting.LiveIsReached, ReuseAccounting.Sound, ReuseAccounting.Protected.
  rewrite Ht, Hlen, Hr, Hh.
  split; [split; [| split; [| split; [| split]]] | split; [| split; [| split]]].
  - exact Hheld.
  - intros q b d. rewrite Hhs. exact (Hhist q b d).
  - intros q. destruct (Nat.eq_dec q p) as [-> | Hne];
      [| rewrite (Hq q Hne); exact (Hsok q)].
    rewrite Hp. pose proof (Hsok p) as Hok. rewrite Hstp in Hok. exact Hok.
  - intros q Hq'. destruct (Nat.eq_dec q p) as [-> | Hne];
      [pose proof (proj1 (Habove p Hq')) as Hx; rewrite Hstp in Hx; discriminate |].
    rewrite (Hq q Hne), Hhs. exact (Habove q Hq').
  - intros q Hq'. destruct (Nat.eq_dec q p) as [-> | Hne];
      [rewrite Hp; discriminate | rewrite (Hq q Hne); exact (Hbelow q Hq')].
  - intros c q Hc. rewrite (Hst q (cp_seq c)). exact (Hcap c q Hc).
  - intros q. destruct (Nat.eq_dec q p) as [-> | Hne];
      [rewrite Hp | rewrite (Hq q Hne); exact (Hlive q)].
    rewrite (Hlive p), Hstp. simpl. reflexivity.
  - intros c q Hc Hq' Hnd Htr. rewrite (Hrd q (cp_seq c)).
    rewrite (Hst q (cp_seq c)) in Htr. destruct (Nat.eq_dec q p) as [-> | Hne];
      [exact (Hsnd c p Hc Hq' (ltac:(rewrite Hstp; discriminate)) Htr) |].
    rewrite (Hq q Hne) in Hnd. exact (Hsnd c q Hc Hq' Hnd Htr).
  - intros q e0 f0 l0 Heq c Hc Hrch. destruct (Nat.eq_dec q p) as [-> | Hne];
      [| rewrite (Hq q Hne) in Heq; exact (Hprot q e0 f0 l0 Heq c Hc Hrch)].
    rewrite Hp in Heq. injection Heq as <- <- <-.
    exact (a_wider_window_brackets_every_held_version_the_narrow_one_did
             s p e f l f' l' Hprot Hstp Hf Hl c Hc Hrch). Qed.
Lemma widen_window_preserves_exact : forall s s', Exact s ->
  widen_window s s' -> Exact s'.
Proof. intros s s' HE Hwide.
  destruct Hwide as
    [p [e [f [l [f' [l' [Hstp [_ [_ [[_ [_ [_ [Hh Hhs]]]] [Hp Hq]]]]]]]]]]].
  unfold ReuseAccounting.Exact. rewrite Hh. intros c q Hc Hq' Hrds.
  unfold ReuseAccounting.truly. rewrite Hhs. unfold ReuseAccounting.reads in Hrds.
  destruct (Nat.eq_dec q p) as [-> | Hne].
  - rewrite Hp in Hrds. rewrite Hp.
    pose proof (HE c p Hc Hq'
      (ltac:(unfold ReuseAccounting.reads; rewrite Hstp; exact Hrds))) as Htr.
    unfold ReuseAccounting.truly in Htr. rewrite Hstp in Htr. exact Htr.
  - rewrite (Hq q Hne) in Hrds. rewrite (Hq q Hne). exact (HE c q Hc Hq' Hrds). Qed.
(** Widening withholds and never offers: a position the wider window leaves free
    of its audience was free of it under the narrower one too. *)
Theorem a_position_a_wider_window_offers_was_offered_before : forall s s' p,
  widen_window s s' -> unprotected s' p -> unprotected s p.
Proof. intros s s' p
    [q [e [f [l [f' [l' [Hstp [Hf [Hl [[_ [_ [_ [Hh _]]]] [Hp Hq]]]]]]]]]]] Hcl.
  destruct (Nat.eq_dec p q) as [-> | Hne].
  - destruct Hcl as [Hfr | [e0 [f0 [l0 [Heq Hout]]]]];
      [rewrite Hp in Hfr; discriminate |].
    rewrite Hp in Heq. injection Heq as <- <- <-.
    right. exists e, f, l. split; [exact Hstp |].
    intros c [Hc Hlen] [Hge Hle]. apply (Hout c);
      [split; [rewrite Hh; exact Hc | exact Hlen] | split; lia].
  - destruct Hcl as [Hfr | [e0 [f0 [l0 [Heq Hout]]]]];
      [left; rewrite <- (Hq p Hne); exact Hfr |].
    right. exists e0, f0, l0. split; [rewrite <- (Hq p Hne); exact Heq |].
    intros c [Hc Hlen]. apply (Hout c). split; [rewrite Hh; exact Hc | exact Hlen]. Qed.

(** * The death the wider window records *)
Definition die_with_no_floor (s s' : ST) : Prop :=
  exists p open rec, ar_stat s p = SLive open rec /\
    ar_time s' = ar_time s /\ ar_len s' = ar_len s /\ ar_held s' = ar_held s /\
    (forall q, reach (ar_root s') q <-> q <> p /\ reach (ar_root s) q) /\
    ar_hist s' p = ar_hist s p ++ [(open, ar_time s)] /\
    (forall q, q <> p -> ar_hist s' q = ar_hist s q) /\
    (forall q, q <> p -> ar_stat s' q = ar_stat s q) /\
    (dies_free Root s p /\ ar_stat s' p = SFree
     \/ exists f l, death_window_with_no_floor s p f l /\
          ar_stat s' p = SDead {| e_from := from_of (ar_stat s p);
                                  e_death := ar_time s;
                                  e_gaps := gaps_of (ar_stat s p) |} f l).
(** The death the bookkeeping records is one of these. *)
Theorem every_death_is_a_death_with_no_floor : forall s s',
  die s s' -> die_with_no_floor s s'.
Proof. intros s s'
    [p [open [rec [Hstp [Ht [Hl [Hh [Hrch [Hhp [Hho [Hq Hcase]]]]]]]]]]].
  exists p, open, rec. split; [exact Hstp |]. split; [exact Ht |].
  split; [exact Hl |]. split; [exact Hh |]. split; [exact Hrch |].
  split; [exact Hhp |]. split; [exact Hho |]. split; [exact Hq |].
  destruct Hcase as [Hfr | [f [l [Hw Hdd]]]]; [left; exact Hfr |].
  right. exists f, l.
  exact (conj (the_clamped_window_is_a_window_with_no_floor s p f l Hw) Hdd). Qed.
(** And it is the death the bookkeeping records, its window then moved outwards. *)
Theorem a_death_with_no_floor_is_a_death_and_a_widening : forall s s',
  die_with_no_floor s s' ->
  die s s' \/ exists s0, die s s0 /\ widen_window s0 s'.
Proof. intros s s'
    [p [open [rec [Hstp [Ht [Hl [Hh [Hrch [Hhp [Hho [Hq Hcase]]]]]]]]]]].
  destruct Hcase as [Hfr | [f [l [Hw Hdd]]]].
  - left. exists p, open, rec. split; [exact Hstp |]. split; [exact Ht |].
    split; [exact Hl |]. split; [exact Hh |]. split; [exact Hrch |].
    split; [exact Hhp |]. split; [exact Hho |]. split; [exact Hq |].
    left. exact Hfr.
  - right.
    exists (with_stat Root s' p
              (SDead {| e_from := from_of (ar_stat s p);
                        e_death := ar_time s;
                        e_gaps := gaps_of (ar_stat s p) |}
                     (Nat.max (from_of (ar_stat s p)) f) l)).
    split.
    + exists p, open, rec. split; [exact Hstp |]. split; [exact Ht |].
      split; [exact Hl |]. split; [exact Hh |]. split; [exact Hrch |].
      split; [exact Hhp |]. split; [exact Hho |].
      split; [intros q Hne; rewrite (with_stat_elsewhere Root s' p _ q Hne);
                exact (Hq q Hne) |].
      right. exists (Nat.max (from_of (ar_stat s p)) f), l.
      split; [exact (clamping_the_lower_end_gives_the_computed_window s p f l Hw)
             | exact (with_stat_at Root s' p _)].
    + exists p, {| e_from := from_of (ar_stat s p); e_death := ar_time s;
                   e_gaps := gaps_of (ar_stat s p) |},
             (Nat.max (from_of (ar_stat s p)) f), l, f, l.
      split; [exact (with_stat_at Root s' p _) |].
      split; [exact (Nat.le_max_r _ _) |]. split; [exact (Nat.le_refl l) |].
      split; [exact (proj2 (with_stat_is_quiet Root s' p _)) |].
      split; [exact Hdd
             | intros q Hne; symmetry;
               exact (with_stat_elsewhere Root s' p _ q Hne)]. Qed.
Corollary a_death_with_no_floor_keeps_the_invariant : forall s s',
  Inv s -> die_with_no_floor s s' -> Inv s'.
Proof. intros s s' HI Hd.
  destruct (a_death_with_no_floor_is_a_death_and_a_widening s s' Hd)
    as [Hdie | [s0 [Hdie Hw]]];
    [exact (die_preserves_inv Root reach s s' HI Hdie)
    | exact (widen_window_preserves_inv s0 s'
               (die_preserves_inv Root reach s s0 HI Hdie) Hw)]. Qed.
Corollary a_death_with_no_floor_keeps_the_exact_reading : forall s s',
  Inv s -> Exact s -> die_with_no_floor s s' -> Exact s'.
Proof. intros s s' HI HE Hd.
  destruct (a_death_with_no_floor_is_a_death_and_a_widening s s' Hd)
    as [Hdie | [s0 [Hdie Hw]]];
    [exact (die_preserves_exact Root reach s s' HI HE Hdie)
    | exact (widen_window_preserves_exact s0 s'
               (die_preserves_exact Root reach s s0 HI HE Hdie) Hw)]. Qed.
(** The clamped death is the special case, so its preservation is the general
    statement read at a window that needs no moving. *)
Corollary the_clamped_death_keeps_the_invariant : forall s s',
  Inv s -> die s s' -> Inv s'.
Proof. intros s s' HI Hd.
  exact (a_death_with_no_floor_keeps_the_invariant s s'
           HI (every_death_is_a_death_with_no_floor s s' Hd)). Qed.
Corollary the_clamped_death_keeps_the_exact_reading : forall s s',
  Inv s -> Exact s -> die s s' -> Exact s'.
Proof. intros s s' HI HE Hd.
  exact (a_death_with_no_floor_keeps_the_exact_reading s s'
           HI HE (every_death_is_a_death_with_no_floor s s' Hd)). Qed.

End Machine.
End ReuseAccountingWideWindow.
