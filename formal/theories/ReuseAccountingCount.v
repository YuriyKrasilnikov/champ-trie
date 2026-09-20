(** ReuseAccountingCount.v — the four sets of one arena and the count that must
    add up. Every allocated position is LIVE (the current root reaches it), DEAD,
    FREE or DROPPED, and the invariant makes that a partition: each allocated
    position lies in exactly one of the four. The count follows — the allocated
    positions are the sum of the four — and with nothing dropped the allocated
    positions less the reusable ones are exactly the live ones. *)
From Stdlib Require Import Arith Lia List Bool.
Import ListNotations.
From ChampMemory Require Import ReuseInventory ReuseLiveness ReuseAccounting.
Import ReuseInventory.
Import ReuseLiveness.
Import ReuseAccounting.

Module ReuseAccountingCount.

Section Machine.
Variable Root : Type.
Variable reach : Root -> nat -> Prop.
Local Abbreviation ST := (state Root).
Local Abbreviation Inv := (ReuseAccounting.Inv Root reach).

(** * The partition *)
Inductive slot_class : Type := CLive | CDead | CFree | CDropped.
Definition class_of (st : status) : slot_class :=
  match st with
  | SLive _ _ => CLive | SDead _ _ _ => CDead | SFree => CFree | _ => CDropped
  end.
Definition class_eqb (a b : slot_class) : bool :=
  match a, b with
  | CLive, CLive => true | CDead, CDead => true
  | CFree, CFree => true | CDropped, CDropped => true
  | _, _ => false
  end.
(** The four sets, the first of them read off the live root. *)
Definition in_class (s : ST) (p : nat) (k : slot_class) : Prop :=
  match k with
  | CLive => reach (ar_root s) p
  | CDead => exists e f l, ar_stat s p = SDead e f l
  | CFree => ar_stat s p = SFree
  | CDropped => ar_stat s p = SDropped
  end.
Theorem every_allocated_position_is_in_exactly_one_class : forall s p,
  Inv s -> p < ar_len s ->
  exists k, in_class s p k /\ forall k', in_class s p k' -> k' = k.
Proof. intros s p [[_ [_ [_ [_ Hbelow]]]] [_ [Hlive _]]] Hp.
  pose proof (Hbelow p Hp) as Hne. pose proof (Hlive p) as HL.
  destruct (ar_stat s p) eqn:E; simpl in HL.
  - exists CLive. split; [simpl; exact (proj2 HL I) |]. intros k' Hk'; destruct k'; simpl in Hk'; [reflexivity
      | destruct Hk' as [e0 [f0 [l0 H]]]; rewrite E in H; discriminate
      | rewrite E in Hk'; discriminate | rewrite E in Hk'; discriminate].
  - exists CDead. split; [simpl; exists e, f, l; exact E |].
    intros k' Hk'; destruct k'; simpl in Hk'; [destruct (proj1 HL Hk') | reflexivity
      | rewrite E in Hk'; discriminate | rewrite E in Hk'; discriminate].
  - exists CFree. split; [simpl; exact E |].
    intros k' Hk'; destruct k'; simpl in Hk'; [destruct (proj1 HL Hk')
      | destruct Hk' as [e0 [f0 [l0 H]]]; rewrite E in H; discriminate
      | reflexivity | rewrite E in Hk'; discriminate].
  - exists CDropped. split; [simpl; exact E |].
    intros k' Hk'; destruct k'; simpl in Hk'; [destruct (proj1 HL Hk')
      | destruct Hk' as [e0 [f0 [l0 H]]]; rewrite E in H; discriminate
      | rewrite E in Hk'; discriminate | reflexivity].
  - destruct (Hne eq_refl). Qed.

(** * The count *)
Definition cnt (s : ST) (k : slot_class) : nat :=
  length (filter (fun p => class_eqb (class_of (ar_stat s p)) k) (seq 0 (ar_len s))).
Lemma the_classes_split_a_list : forall (f : nat -> slot_class) (l : list nat),
  length l =
    length (filter (fun p => class_eqb (f p) CLive) l) +
    length (filter (fun p => class_eqb (f p) CDead) l) +
    length (filter (fun p => class_eqb (f p) CFree) l) +
    length (filter (fun p => class_eqb (f p) CDropped) l).
Proof. induction l as [| a l IH]; simpl; [reflexivity |];
  destruct (f a); simpl; lia. Qed.
Theorem the_allocated_positions_are_the_four_counts : forall s, Inv s ->
  ar_len s = cnt s CLive + cnt s CDead + cnt s CFree + cnt s CDropped.
Proof. intros s _. unfold cnt.
  rewrite <- (length_seq (ar_len s) 0) at 1.
  exact (the_classes_split_a_list (fun p => class_of (ar_stat s p)) (seq 0 (ar_len s))). Qed.
Lemma an_empty_filter : forall (f : nat -> bool) (l : list nat),
  (forall x, In x l -> f x = false) -> length (filter f l) = 0.
Proof. induction l as [| a l IH]; intros H; simpl; [reflexivity |].
  rewrite (H a (or_introl eq_refl)). apply IH. intros x Hx. exact (H x (or_intror Hx)). Qed.
(** With nothing dropped the count of allocated positions less the reusable ones
    is the count of live ones. *)
Theorem allocated_minus_reusable_is_live : forall s, Inv s ->
  (forall p, ar_stat s p <> SDropped) ->
  cnt s CDropped = 0 /\
  ar_len s = cnt s CLive + (cnt s CDead + cnt s CFree) /\
  ar_len s - (cnt s CDead + cnt s CFree) = cnt s CLive.
Proof. intros s HI Hno.
  assert (Hd : cnt s CDropped = 0).
  { unfold cnt. apply an_empty_filter. intros x Hx. apply in_seq in Hx.
    destruct HI as [[_ [_ [_ [_ Hbelow]]]] _]. pose proof (Hbelow x (proj2 Hx)) as Hne.
    pose proof (Hno x) as Hnd. destruct (ar_stat s x); simpl; try reflexivity;
      [destruct (Hnd eq_refl) | destruct (Hne eq_refl)]. }
  pose proof (the_allocated_positions_are_the_four_counts s HI) as Hsum.
  rewrite Hd in Hsum. split; [exact Hd | split; lia]. Qed.

End Machine.
End ReuseAccountingCount.
