(** ReuseAccountingDeadGaps.v — giving up the stretches a dead entry records
    while keeping the entry.

    A dead position's entry carries the start of the content's lifetime, the
    number it died at, and the stretches of numbers it spent dead earlier. Under
    a ceiling on the bytes the bookkeeping may hold, those stretches can be
    refused while the entry itself — its start, its death and its protection
    window — is kept. The entry is then read live at every number inside its own
    stretch, including the numbers the refused stretches held.

    That only widens the reading, so soundness survives and the position stays in
    the dead set: nothing reached by a held version is handed out. What it costs
    is the exact reading: a held checkpoint whose number one of the refused
    stretches held now reads the position live although no version fixed at that
    number reaches it. The next rollback to such a checkpoint finds the record
    and the truth disagreeing and untracks the position — it leaves the three
    sets the arena hands out from and is counted as untracked. So this belongs
    with the transitions paid for in positions, not with the lossless trims.

    The machine is read here with this transition and with a death whose window
    was never clamped; the transitions of the narrower reading are all of them
    transitions of this one, so everything proved of the narrower reading stands
    unchanged. *)
From Stdlib Require Import Arith Lia List Bool Setoid.
Import ListNotations.
From ChampMemory Require Import ReuseInventory ReuseLiveness ReuseAccounting
  ReuseAccountingCount ReuseAccountingSteps ReuseAccountingLifecycle
  ReuseAccountingPrune ReuseAccountingRollback ReuseAccountingMachine
  ReuseAccountingExamples ReuseAccountingWideWindow.
Import ReuseInventory.
Import ReuseLiveness.
Import ReuseAccounting.
Import ReuseAccountingCount.
Import ReuseAccountingSteps.
Import ReuseAccountingPrune.
Import ReuseAccountingRollback.
Import ReuseAccountingMachine.
Import ReuseAccountingWideWindow.

Module ReuseAccountingDeadGaps.

Section Machine.
Variable Root : Type.
Variable reach : Root -> nat -> Prop.
Local Abbreviation ST := (state Root).
Local Abbreviation CP := (cp Root).
Local Abbreviation Inv := (ReuseAccounting.Inv Root reach).
Local Abbreviation reads := (ReuseAccounting.reads Root).
Local Abbreviation touch := (ReuseAccountingSteps.touch Root).

(** * The transition *)
(** A dead position keeps its entry, its death and its window, and gives up some
    of the stretches the entry recorded — with no condition on which. *)
Definition drop_gaps_of_dead (s s' : ST) : Prop :=
  exists p e f l gs, ar_stat s p = SDead e f l /\ incl gs (e_gaps e) /\
    touch p (regaps (ar_stat s p) gs) s s'.
(** What the position is left holding. *)
Lemma the_entry_the_drop_leaves : forall s s' p e f l gs,
  ar_stat s p = SDead e f l -> touch p (regaps (ar_stat s p) gs) s s' ->
  ar_stat s' p = SDead {| e_from := e_from e; e_death := e_death e;
                          e_gaps := gs |} f l.
Proof. intros s s' p e f l gs Hstp [_ [Hp _]]. rewrite Hp, Hstp. reflexivity. Qed.
(** The position stays dead: it is still the arena's, still reusable only under
    its window. *)
Lemma the_drop_keeps_the_position_in_the_dead_set : forall s s' p e f l gs,
  ar_stat s p = SDead e f l -> touch p (regaps (ar_stat s p) gs) s s' ->
  in_class Root reach s' p CDead.
Proof. intros s s' p e f l gs Hstp Htch. simpl.
  exists {| e_from := e_from e; e_death := e_death e; e_gaps := gs |}, f, l.
  exact (the_entry_the_drop_leaves s s' p e f l gs Hstp Htch). Qed.
(** Every number the record was read live at, it is still read live at. *)
Theorem the_drop_only_widens_what_reads_live : forall s s' p gs,
  incl gs (gaps_of (ar_stat s p)) -> touch p (regaps (ar_stat s p) gs) s s' ->
  forall q t, reads s q t -> reads s' q t.
Proof. intros s s' p gs Hincl [_ [Hp Hq]] q t Hrd.
  unfold ReuseAccounting.reads in Hrd |- *.
  destruct (Nat.eq_dec q p) as [-> | Hne];
    [rewrite Hp; exact (regaps_widens (ar_stat s p) gs t Hincl Hrd)
    | rewrite (Hq q Hne); exact Hrd]. Qed.
(** So the invariant survives it. *)
Theorem drop_gaps_of_dead_preserves_inv : forall s s',
  Inv s -> drop_gaps_of_dead s s' -> Inv s'.
Proof. intros s s' HI [p [e [f [l [gs [Hstp [Hincl Htch]]]]]]].
  pose proof HI as [Hwf _]. pose proof Hwf as [_ [_ [Hsok _]]].
  assert (Hne : ar_stat s p <> SNone) by (rewrite Hstp; discriminate).
  assert (Hincl' : incl gs (gaps_of (ar_stat s p)))
    by (rewrite Hstp; simpl; exact Hincl).
  exact (touch_preserves_inv Root reach p _ s s' HI Htch Hne
           (regaps_not_none (ar_stat s p) gs Hne)
           (regaps_stat_ok (ar_stat s p) gs (ar_time s) Hincl' (Hsok p))
           (regaps_dropped (ar_stat s p) gs)
           (regaps_live (ar_stat s p) gs)
           (fun t => regaps_truly (ar_stat s p) gs (ar_hist s p) t)
           (or_intror (fun t => regaps_widens (ar_stat s p) gs t Hincl'))
           (regaps_dead (ar_stat s p) gs)). Qed.

(** * The machine read with this transition *)
(** Every transition of the machine, the drop of a dead entry's stretches, and a
    death whose window was never clamped to the start of the ending lifetime. *)
Definition machine_step (s s' : ST) : Prop :=
  ReuseAccountingMachine.step Root reach s s' \/ drop_gaps_of_dead s s' \/
  ReuseAccountingWideWindow.die_with_no_floor Root reach s s'.
Lemma every_step_is_a_machine_step : forall s s',
  ReuseAccountingMachine.step Root reach s s' -> machine_step s s'.
Proof. intros s s' H. left. exact H. Qed.
Theorem a_machine_step_keeps_the_invariant : forall s s',
  Inv s -> machine_step s s' -> Inv s'.
Proof. intros s s' HI [H | [H | H]];
  [exact (ReuseAccountingMachine.a_step_keeps_the_invariant Root reach s s' HI H)
  | exact (drop_gaps_of_dead_preserves_inv s s' HI H)
  | exact (ReuseAccountingWideWindow.a_death_with_no_floor_keeps_the_invariant
             Root reach s s' HI H)]. Qed.
Lemma every_state_a_step_reaches_this_machine_reaches : forall s0 s,
  ReuseAccountingMachine.reachable Root (ReuseAccountingMachine.step Root reach) s0 s ->
  ReuseAccountingMachine.reachable Root machine_step s0 s.
Proof. intros s0 s Hreach. induction Hreach as [| s1 s2 _ IH Hstep];
  [exact (ReuseAccountingMachine.reachable_here Root machine_step s0)
  | exact (ReuseAccountingMachine.reachable_next Root machine_step s0 s1 s2 IH
             (every_step_is_a_machine_step s1 s2 Hstep))]. Qed.
Theorem every_state_this_machine_reaches_holds_the_invariant : forall r s,
  (forall p, ~ reach r p) ->
  ReuseAccountingMachine.reachable Root machine_step
    (ReuseAccountingMachine.initial Root r) s -> Inv s.
Proof. intros r s Hr Hreach. induction Hreach as [| s0 s1 _ IH Hstep];
  [exact (proj1 (ReuseAccountingMachine.the_empty_arena_holds_everything
                   Root reach r Hr))
  | exact (a_machine_step_keeps_the_invariant s0 s1 IH Hstep)]. Qed.
Theorem every_allocated_position_this_machine_reaches_is_in_exactly_one_class :
  forall r s p, (forall q, ~ reach r q) ->
    ReuseAccountingMachine.reachable Root machine_step
      (ReuseAccountingMachine.initial Root r) s ->
    p < ar_len s ->
    exists k, in_class Root reach s p k /\
      forall k', in_class Root reach s p k' -> k' = k.
Proof. intros r s p Hr Hreach Hp.
  exact (every_allocated_position_is_in_exactly_one_class Root reach s p
           (every_state_this_machine_reaches_holds_the_invariant r s Hr Hreach) Hp). Qed.

End Machine.
End ReuseAccountingDeadGaps.

(** * A run on which the drop breaks the exact reading and costs a position.
    The seven calls — insert; `a` = checkpoint; remove; `b` = checkpoint;
    rollback(`a`); remove; rollback(`b`) — leave one position dead at the moment
    the line stands at 2, its entry recording start 0, death 2 and the stretch
    [1, 2) it spent dead, over the history [0, 1) ∪ [2, 2). The checkpoint `b`
    saved a prefix that passes the position and carries the number 1, which that
    stretch holds: the stretch is exactly what tells the rule that `b`'s version
    does not reach the position. Giving it up leaves the entry read live at 1,
    which no version fixed at 1 justifies, and the rollback to `b` then untracks
    the position. Keeping the stretch, the same rollback leaves the position
    dead. *)
Module TheStretchOfADeadEntryGivenUp.
Import SevenCallPartitionLeak.
Definition flat_entry : entry :=
  {| e_from := 0; e_death := 2; e_gaps := [] |}.
Definition st7flat (p : nat) : status :=
  match p with 0 => SDead flat_entry 0 1 | S _ => SNone end.
Definition S7flat : state nat :=
  {| ar_time := 2; ar_len := 1; ar_root := 0; ar_held := [b; a];
     ar_stat := st7flat; ar_hist := h7 |}.
Definition st7gone (p : nat) : status :=
  match p with 0 => SDropped | S _ => SNone end.
Definition S7gone : state nat :=
  {| ar_time := 2; ar_len := 1; ar_root := 0; ar_held := [b; a];
     ar_stat := st7gone; ar_hist := h7 |}.
Ltac not_alive := intros [bb [dd [Hin Hr]]]; simpl in Hin, Hr;
  repeat (destruct Hin as [Heq | Hin]; [injection Heq as Ha Hb; lia |]); destruct Hin.

Example the_drop_of_the_recorded_stretch :
  ReuseAccountingDeadGaps.drop_gaps_of_dead nat S7 S7flat.
Proof. exists 0, entry7, 0, 1, []. split; [reflexivity |].
  split; [intros x [] |].
  split; [split; [reflexivity | split; [reflexivity | split; [reflexivity |
    split; [reflexivity | intros q; reflexivity]]]] |].
  split; [reflexivity |]. intros q Hne. destruct q as [| q];
    [destruct (Hne eq_refl) | reflexivity]. Qed.
(** The entry stands, the position is still dead, and the invariant holds. *)
Theorem the_drop_keeps_the_entry_and_the_invariant :
  ar_stat S7flat 0 = SDead flat_entry 0 1 /\
  ReuseAccountingCount.in_class nat sees S7flat 0 CDead /\
  ReuseAccounting.Inv nat sees S7flat /\
  (forall q t, ReuseAccounting.reads nat S7 q t ->
               ReuseAccounting.reads nat S7flat q t).
Proof. pose proof the_state_the_seven_calls_build_is_sound as [HI _].
  split; [reflexivity |]. split; [exists flat_entry, 0, 1; reflexivity |].
  split; [exact (ReuseAccountingDeadGaps.drop_gaps_of_dead_preserves_inv nat sees
                   S7 S7flat HI the_drop_of_the_recorded_stretch) |].
  apply (ReuseAccountingDeadGaps.the_drop_only_widens_what_reads_live nat
           S7 S7flat 0 []).
  - intros x [].
  - split; [split; [reflexivity | split; [reflexivity | split; [reflexivity |
      split; [reflexivity | intros q; reflexivity]]]] |].
    split; [reflexivity |]. intros q Hne. destruct q as [| q];
      [destruct (Hne eq_refl) | reflexivity]. Qed.
(** The exact reading is gone: the number `b` carries is read live, and no
    version fixed at it reaches the position. *)
Theorem the_drop_breaks_the_exact_reading :
  ReuseAccounting.Exact nat S7 /\ ~ ReuseAccounting.Exact nat S7flat.
Proof. pose proof the_state_the_seven_calls_build_is_sound as [_ [HE _]].
  split; [exact HE |]. intros HX.
  assert (Hrd : ReuseAccounting.reads nat S7flat 0 (cp_seq b))
    by (unfold ReuseAccounting.reads; simpl; unfold rule_live, flat_entry; simpl;
        split; [lia | intros Hx; exact (covers_nil 1 Hx)]).
  pose proof (HX b 0 (or_introl eq_refl) (ltac:(simpl; lia)) Hrd) as Htr.
  unfold ReuseAccounting.truly in Htr. simpl in Htr. revert Htr. not_alive. Qed.
(** And the rollback that follows untracks the position, where with the stretch
    kept the same rollback leaves it dead. *)
Example the_rollback_that_follows_the_drop :
  ReuseAccountingRollback.rollback nat b S7flat S7gone.
Proof. split; [left; reflexivity | split; [reflexivity | split; [reflexivity |
    split; [reflexivity | split; [| split; [| split]]]]]].
  - intros c; simpl; split; [intros H; split; [exact H |] | tauto].
    destruct H as [<- | [<- | []]]; simpl; lia.
  - intros q. destruct q as [| q]; simpl; [| left; split; [simpl; lia | reflexivity]].
    right. split; [simpl; lia |]. right. right. left.
    split; [not_alive | split; [| reflexivity]].
    unfold ReuseAccounting.reads. simpl. unfold rule_live, flat_entry. simpl.
    split; [lia | intros Hx; exact (covers_nil 1 Hx)].
  - intros q Hq. destruct q as [| q]; simpl in *; [reflexivity | lia].
  - intros q Hq. destruct q as [| q]; simpl in *; [exfalso; lia | reflexivity]. Qed.
Theorem the_drop_costs_the_position_at_the_next_rollback :
  ReuseAccountingRollback.rollback nat b S7flat S7gone /\
  ar_stat S7gone 0 = SDropped /\
  ReuseAccountingCount.in_class nat sees S7gone 0 CDropped /\
  (forall k, ReuseAccountingCount.in_class nat sees S7gone 0 k -> k = CDropped) /\
  ReuseAccounting.Inv nat sees S7gone /\
  ReuseAccountingRollback.rollback nat b S7 S7 /\
  ReuseAccountingCount.in_class nat sees S7 0 CDead.
Proof. pose proof the_drop_keeps_the_entry_and_the_invariant as [_ [_ [HI _]]].
  assert (HIg : ReuseAccounting.Inv nat sees S7gone)
    by exact (ReuseAccountingRollback.rollback_preserves_inv nat sees b S7flat
                S7gone HI the_rollback_that_follows_the_drop).
  split; [exact the_rollback_that_follows_the_drop | split; [reflexivity |]].
  destruct (ReuseAccountingCount.every_allocated_position_is_in_exactly_one_class
              nat sees S7gone 0 HIg ltac:(simpl; lia)) as [k [Hk Huniq]].
  assert (Hd : ReuseAccountingCount.in_class nat sees S7gone 0 CDropped)
    by reflexivity.
  pose proof (Huniq CDropped Hd) as Heq. rewrite <- Heq in Huniq.
  split; [exact Hd | split; [exact Huniq | split; [exact HIg |]]].
  split; [exact the_unified_rule_keeps_the_entry
         | exists entry7, 0, 1; reflexivity]. Qed.
End TheStretchOfADeadEntryGivenUp.
