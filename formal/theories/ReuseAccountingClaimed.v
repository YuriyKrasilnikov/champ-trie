(** ReuseAccountingClaimed.v — the position taken out of the sets it can be
    handed out from while the content that will go there is being prepared.

    Handing a position over is three moves, not one. The position is TAKEN: it
    leaves the free list and the dead deque, so nothing else can be given it,
    while nothing yet reaches it. Then either it is SETTLED — the content is
    built and the live trie takes it over — or it is RESTORED: the content is
    abandoned and the position goes back to the set it came from, exactly as it
    was.

    Between the take and the settlement or the restoration the position is in
    none of the four sets the arena reports. A position left there is a position
    the arena has lost: allocated, reached by nothing, not on offer, and not
    counted as untracked. The state of the arena is therefore the state of the
    bookkeeping together with the positions currently taken, and its classes are
    five, not four: allocated = live + dead + free + taken + untracked.

    The obligation this puts on the implementation is that the take is always
    answered. No transition of the arena may run between a take and its answer —
    in particular nothing whose failure could carry control away and leave the
    answer unmade, since the position is then lost for the rest of the run. *)
From Stdlib Require Import Arith Lia List Bool Setoid.
Import ListNotations.
From ChampMemory Require Import ReuseInventory ReuseLiveness ReuseAccounting
  ReuseAccountingCount ReuseAccountingSteps ReuseAccountingLifecycle
  ReuseAccountingPrune ReuseAccountingRollback ReuseAccountingMachine.
Import ReuseInventory.
Import ReuseLiveness.
Import ReuseAccounting.
Import ReuseAccountingCount.
Import ReuseAccountingSteps.
Import ReuseAccountingLifecycle.
Import ReuseAccountingMachine.

Module ReuseAccountingClaimed.

(** The bookkeeping, together with the positions currently taken. *)
Record cstate (Root : Type) := {
  c_base : state Root; c_marks : nat -> bool }.
Arguments c_base {Root}. Arguments c_marks {Root}.

Section Machine.
Variable Root : Type.
Variable reach : Root -> nat -> Prop.
Local Abbreviation ST := (state Root).
Local Abbreviation CST := (cstate Root).
Local Abbreviation CP := (cp Root).
Local Abbreviation Inv := (ReuseAccounting.Inv Root reach).
Local Abbreviation unprotected := (ReuseAccounting.unprotected Root).

Definition taken (cs : CST) (p : nat) : Prop := c_marks cs p = true.
Definition nothing_is_taken (cs : CST) : Prop := forall p, c_marks cs p = false.
Definition something_is_taken (cs : CST) : Prop := exists p, c_marks cs p = true.

(** * The five classes *)
Inductive class_with_taken : Type :=
  | KLive | KDead | KFree | KTaken | KDropped.
Definition in_class_with_taken (cs : CST) (p : nat) (k : class_with_taken) : Prop :=
  match k with
  | KLive => reach (ar_root (c_base cs)) p
  | KDead => (exists e f l, ar_stat (c_base cs) p = SDead e f l) /\ ~ taken cs p
  | KFree => ar_stat (c_base cs) p = SFree /\ ~ taken cs p
  | KTaken => taken cs p
  | KDropped => ar_stat (c_base cs) p = SDropped
  end.
Definition four_of (k : class_with_taken) : slot_class :=
  match k with
  | KLive => CLive | KDead => CDead | KFree => CFree
  | KTaken => CDropped | KDropped => CDropped
  end.
Definition five_of (k : slot_class) : class_with_taken :=
  match k with
  | CLive => KLive | CDead => KDead | CFree => KFree | CDropped => KDropped
  end.
Lemma the_four_classes_name_themselves : forall k, k <> KTaken ->
  five_of (four_of k) = k.
Proof. intros k H. destruct k; simpl; try reflexivity. destruct (H eq_refl). Qed.
Lemma a_class_the_arena_reports_is_one_of_the_four : forall cs p k, k <> KTaken ->
  in_class_with_taken cs p k -> in_class Root reach (c_base cs) p (four_of k).
Proof. intros cs p k Hne H. destruct k; simpl in H |- *;
  solve [exact H | exact (proj1 H) | destruct (Hne eq_refl)]. Qed.
Lemma an_untaken_position_keeps_its_class : forall cs p k,
  c_marks cs p = false -> in_class Root reach (c_base cs) p k ->
  in_class_with_taken cs p (five_of k).
Proof. intros cs p k Hm H. assert (Hnt : ~ taken cs p)
    by (unfold taken; rewrite Hm; discriminate).
  destruct k; simpl in H |- *;
    solve [exact H | exact (conj H Hnt)]. Qed.

(** * The invariant *)
(** The bookkeeping holds its invariant, and every position currently taken was
    one the arena could have handed out: free, or dead out of reach of every
    checkpoint that can name it. *)
Definition CInv (cs : CST) : Prop :=
  Inv (c_base cs) /\ forall p, taken cs p -> unprotected (c_base cs) p.
Lemma a_taken_position_is_allocated : forall cs p, CInv cs -> taken cs p ->
  p < ar_len (c_base cs).
Proof. intros cs p [[Hwf _] Hcl] Ht.
  apply (an_allocated_status_is_below_the_length Root (c_base cs) p Hwf).
  destruct (Hcl p Ht) as [He | [e [f [l [He _]]]]]; rewrite He; discriminate. Qed.
(** A taken position is in none of the four classes the arena reports. *)
Theorem a_taken_position_is_in_no_class_the_arena_reports : forall cs p,
  CInv cs -> taken cs p ->
  p < ar_len (c_base cs) /\ in_class_with_taken cs p KTaken /\
  (forall k, k <> KTaken -> ~ in_class_with_taken cs p k).
Proof. intros cs p HCI Ht. pose proof HCI as [HI Hcl].
  pose proof (Hcl p Ht) as Hun. pose proof HI as [_ [_ [Hlive _]]].
  split; [exact (a_taken_position_is_allocated cs p HCI Ht) |].
  split; [exact Ht |]. intros k Hne Hk. destruct k; simpl in Hk.
  - pose proof (proj1 (Hlive p) Hk) as Hlv.
    destruct Hun as [He | [e [f [l [He _]]]]]; rewrite He in Hlv; exact Hlv.
  - exact (proj2 Hk Ht).
  - exact (proj2 Hk Ht).
  - destruct (Hne eq_refl).
  - destruct Hun as [He | [e [f [l [He _]]]]]; rewrite He in Hk; discriminate. Qed.
(** Every allocated position is in exactly one of the five. *)
Theorem every_allocated_position_is_in_exactly_one_of_the_five_classes :
  forall cs p, CInv cs -> p < ar_len (c_base cs) ->
    exists k, in_class_with_taken cs p k /\
      forall k', in_class_with_taken cs p k' -> k' = k.
Proof. intros cs p HCI Hp. pose proof HCI as [HI _].
  destruct (c_marks cs p) eqn:Em.
  - destruct (a_taken_position_is_in_no_class_the_arena_reports cs p HCI Em)
      as [_ [Hk Hno]].
    exists KTaken. split; [exact Hk |]. intros k' Hk'. destruct k';
      [destruct (Hno KLive ltac:(discriminate) Hk')
      | destruct (Hno KDead ltac:(discriminate) Hk')
      | destruct (Hno KFree ltac:(discriminate) Hk')
      | reflexivity
      | destruct (Hno KDropped ltac:(discriminate) Hk')].
  - destruct (every_allocated_position_is_in_exactly_one_class Root reach
                (c_base cs) p HI Hp) as [k [Hk Huniq]].
    exists (five_of k).
    split; [exact (an_untaken_position_keeps_its_class cs p k Em Hk) |].
    assert (Hsame : forall k0, k0 <> KTaken -> in_class_with_taken cs p k0 ->
              k0 = five_of k).
    { intros k0 Hne Hk0.
      rewrite <- (Huniq (four_of k0)
        (a_class_the_arena_reports_is_one_of_the_four cs p k0 Hne Hk0)).
      exact (eq_sym (the_four_classes_name_themselves k0 Hne)). }
    intros k' Hk'. destruct k';
      [exact (Hsame KLive ltac:(discriminate) Hk')
      | exact (Hsame KDead ltac:(discriminate) Hk')
      | exact (Hsame KFree ltac:(discriminate) Hk')
      | simpl in Hk'; unfold taken in Hk'; congruence
      | exact (Hsame KDropped ltac:(discriminate) Hk')]. Qed.

(** * The count *)
Definition class_with_taken_eqb (a b : class_with_taken) : bool :=
  match a, b with
  | KLive, KLive => true | KDead, KDead => true | KFree, KFree => true
  | KTaken, KTaken => true | KDropped, KDropped => true | _, _ => false
  end.
Definition class5_of (cs : CST) (p : nat) : class_with_taken :=
  if c_marks cs p then KTaken else five_of (class_of (ar_stat (c_base cs) p)).
Definition ccnt (cs : CST) (k : class_with_taken) : nat :=
  length (filter (fun p => class_with_taken_eqb (class5_of cs p) k)
                 (seq 0 (ar_len (c_base cs)))).
Lemma the_count_names_the_class : forall cs p, CInv cs ->
  p < ar_len (c_base cs) -> in_class_with_taken cs p (class5_of cs p).
Proof. intros cs p HCI Hp. pose proof HCI as [HI _].
  pose proof HI as [[_ [_ [_ [_ Hbelow]]]] [_ [Hlive _]]].
  pose proof (Hbelow p Hp) as Hne. unfold class5_of.
  destruct (c_marks cs p) eqn:Em; [exact Em |].
  assert (Hnt : ~ taken cs p) by (unfold taken; rewrite Em; discriminate).
  destruct (ar_stat (c_base cs) p) eqn:E; simpl.
  - exact (proj2 (Hlive p) ltac:(rewrite E; exact I)).
  - exact (conj (ex_intro _ e (ex_intro _ f (ex_intro _ l E))) Hnt).
  - exact (conj E Hnt).
  - exact E.
  - destruct (Hne eq_refl). Qed.
Lemma the_five_classes_split_a_list :
  forall (f : nat -> class_with_taken) (l : list nat),
  length l =
    length (filter (fun p => class_with_taken_eqb (f p) KLive) l) +
    length (filter (fun p => class_with_taken_eqb (f p) KDead) l) +
    length (filter (fun p => class_with_taken_eqb (f p) KFree) l) +
    length (filter (fun p => class_with_taken_eqb (f p) KTaken) l) +
    length (filter (fun p => class_with_taken_eqb (f p) KDropped) l).
Proof. induction l as [| a l IH]; simpl; [reflexivity |];
  destruct (f a); simpl; lia. Qed.
(** The allocated positions are the five counts. *)
Theorem the_allocated_positions_are_the_five_counts : forall cs,
  ar_len (c_base cs) = ccnt cs KLive + ccnt cs KDead + ccnt cs KFree +
                       ccnt cs KTaken + ccnt cs KDropped.
Proof. intros cs. unfold ccnt.
  rewrite <- (length_seq (ar_len (c_base cs)) 0) at 1.
  exact (the_five_classes_split_a_list (class5_of cs)
           (seq 0 (ar_len (c_base cs)))). Qed.
Lemma no_class_of_the_bookkeeping_is_the_taken_one : forall k,
  class_with_taken_eqb (five_of k) KTaken = false.
Proof. intros k. destruct k; reflexivity. Qed.
(** While nothing is taken the four counts of the bookkeeping add up. *)
Theorem while_nothing_is_taken_the_four_counts_add_up : forall cs,
  nothing_is_taken cs -> ccnt cs KTaken = 0 /\
  ar_len (c_base cs) =
    ccnt cs KLive + ccnt cs KDead + ccnt cs KFree + ccnt cs KDropped.
Proof. intros cs Hno.
  assert (Hz : ccnt cs KTaken = 0).
  { unfold ccnt. apply an_empty_filter. intros x _. unfold class5_of.
    rewrite (Hno x). exact (no_class_of_the_bookkeeping_is_the_taken_one _). }
  pose proof (the_allocated_positions_are_the_five_counts cs) as Hsum.
  rewrite Hz in Hsum. split; [exact Hz | lia]. Qed.
Lemma a_filter_that_keeps_something_is_nonempty :
  forall (f : nat -> bool) (l : list nat) (x : nat),
  In x l -> f x = true -> 0 < length (filter f l).
Proof. induction l as [| a l IH]; intros x Hin Hf; [destruct Hin |].
  simpl. destruct (f a) eqn:Ea; simpl; [lia |].
  destruct Hin as [-> | Hin];
    [rewrite Ea in Hf; discriminate | exact (IH x Hin Hf)]. Qed.
(** And a taken position is missing from them. *)
Theorem a_taken_position_is_missing_from_the_four_counts : forall cs p,
  CInv cs -> taken cs p ->
  ccnt cs KLive + ccnt cs KDead + ccnt cs KFree + ccnt cs KDropped <
    ar_len (c_base cs).
Proof. intros cs p HCI Ht.
  assert (Hpos : 0 < ccnt cs KTaken).
  { unfold ccnt. apply (a_filter_that_keeps_something_is_nonempty _ _ p);
      [apply in_seq; split;
         [lia | simpl; exact (a_taken_position_is_allocated cs p HCI Ht)] |].
    unfold class5_of. rewrite Ht. reflexivity. }
  pose proof (the_allocated_positions_are_the_five_counts cs). lia. Qed.

(** * The three moves *)
(** The settlement writes the record the bookkeeping writes for a claim. *)
Definition settle_at (p : nat) (s s' : ST) : Prop :=
  unprotected s p /\
  ar_time s' = ar_time s /\ ar_len s' = ar_len s /\ ar_held s' = ar_held s /\
  (forall q, reach (ar_root s') q <-> q = p \/ reach (ar_root s) q) /\
  ar_stat s' p = SLive (ar_time s) (Some (ar_time s, [])) /\
  (forall q, q <> p -> ar_stat s' q = ar_stat s q) /\
  (forall q, ar_hist s' q = ar_hist s q).
Lemma a_settlement_is_the_claim_the_bookkeeping_makes : forall p s s',
  settle_at p s s' -> claim Root reach s s'.
Proof. intros p s s' H. exists p. exact H. Qed.
Lemma a_settlement_leaves_the_other_taken_positions_on_offer : forall p s s' q,
  settle_at p s s' -> q <> p -> unprotected s q -> unprotected s' q.
Proof. intros p s s' q [_ [_ [_ [Hh [_ [_ [Hq _]]]]]]] Hne
    [Hfr | [e [f [l [Heq Hout]]]]].
  - left. rewrite (Hq q Hne). exact Hfr.
  - right. exists e, f, l. split; [rewrite (Hq q Hne); exact Heq |].
    intros c [Hc Hlen]. rewrite Hh in Hc. exact (Hout c (conj Hc Hlen)). Qed.
(** The position leaves the free list and the dead deque; nothing else moves. *)
Definition take_at (p : nat) (cs cs' : CST) : Prop :=
  unprotected (c_base cs) p /\ c_marks cs p = false /\
  c_base cs' = c_base cs /\ c_marks cs' p = true /\
  (forall q, q <> p -> c_marks cs' q = c_marks cs q).
(** The position goes back exactly as it was. *)
Definition restore_at (p : nat) (cs cs' : CST) : Prop :=
  c_marks cs p = true /\ c_base cs' = c_base cs /\ c_marks cs' p = false /\
  (forall q, q <> p -> c_marks cs' q = c_marks cs q).
(** The live trie takes the position over. *)
Definition settle (p : nat) (cs cs' : CST) : Prop :=
  c_marks cs p = true /\ settle_at p (c_base cs) (c_base cs') /\
  c_marks cs' p = false /\ (forall q, q <> p -> c_marks cs' q = c_marks cs q).
(** The arena moves only while nothing is taken. *)
Definition cstep (cs cs' : CST) : Prop :=
  (exists p, take_at p cs cs') \/ (exists p, settle p cs cs') \/
  (exists p, restore_at p cs cs') \/
  (nothing_is_taken cs /\
   ReuseAccountingMachine.step Root reach (c_base cs) (c_base cs') /\
   (forall q, c_marks cs' q = c_marks cs q)).
Inductive creachable (cs0 : CST) : CST -> Prop :=
  | creachable_here : creachable cs0 cs0
  | creachable_next : forall cs cs', creachable cs0 cs -> cstep cs cs' ->
      creachable cs0 cs'.

(** * The invariant is kept *)
Theorem a_step_keeps_the_invariant : forall cs cs', CInv cs -> cstep cs cs' ->
  CInv cs'.
Proof. intros cs cs' [HI Hcl] [[p [Hun [Hm [Hb [Hp Hq]]]]]
    | [[p [Hm [Hst [Hp Hq]]]] | [[p [Hm [Hb [Hp Hq]]]] | [Hno [Hstep Hm]]]]].
  - split; [rewrite Hb; exact HI |]. intros q Hq'. rewrite Hb.
    unfold taken in Hq'. destruct (Nat.eq_dec q p) as [-> | Hne];
      [exact Hun | rewrite (Hq q Hne) in Hq'; exact (Hcl q Hq')].
  - split; [exact (claim_preserves_inv Root reach (c_base cs) (c_base cs') HI
                     (a_settlement_is_the_claim_the_bookkeeping_makes p
                        (c_base cs) (c_base cs') Hst)) |].
    intros q Hq'. unfold taken in Hq'.
    destruct (Nat.eq_dec q p) as [-> | Hne];
      [rewrite Hp in Hq'; discriminate |].
    rewrite (Hq q Hne) in Hq'.
    exact (a_settlement_leaves_the_other_taken_positions_on_offer p
             (c_base cs) (c_base cs') q Hst Hne (Hcl q Hq')).
  - split; [rewrite Hb; exact HI |]. intros q Hq'. rewrite Hb.
    unfold taken in Hq'. destruct (Nat.eq_dec q p) as [-> | Hne];
      [rewrite Hp in Hq'; discriminate
      | rewrite (Hq q Hne) in Hq'; exact (Hcl q Hq')].
  - split; [exact (ReuseAccountingMachine.a_step_keeps_the_invariant Root reach
                     (c_base cs) (c_base cs') HI Hstep) |].
    intros q Hq'. unfold taken in Hq'. rewrite (Hm q), (Hno q) in Hq'.
    discriminate. Qed.
Theorem every_state_this_machine_reaches_holds_the_invariant : forall cs0 cs,
  CInv cs0 -> creachable cs0 cs -> CInv cs.
Proof. intros cs0 cs HC Hreach. induction Hreach as [| cs1 cs2 _ IH Hstep];
  [exact HC | exact (a_step_keeps_the_invariant cs1 cs2 IH Hstep)]. Qed.

(** * The obligation *)
(** While a position is taken, the only moves left are its settlement and its
    restoration: no transition of the arena may run in between. *)
Theorem only_a_settlement_or_a_restoration_may_run_while_a_position_is_taken :
  forall cs cs', something_is_taken cs -> cstep cs cs' ->
  (exists p, take_at p cs cs') \/ (exists p, settle p cs cs') \/
  (exists p, restore_at p cs cs').
Proof. intros cs cs' [p Hp] [H | [H | [H | [Hno _]]]];
  [left; exact H | right; left; exact H | right; right; exact H |].
  rewrite (Hno p) in Hp. discriminate. Qed.
(** The arena reports every allocated position exactly while nothing is taken. *)
Theorem the_arena_reports_every_allocated_position_exactly_while_nothing_is_taken :
  forall cs, CInv cs ->
  ((forall p, p < ar_len (c_base cs) ->
      exists k, k <> KTaken /\ in_class_with_taken cs p k /\
        forall k', in_class_with_taken cs p k' -> k' = k)
   <-> nothing_is_taken cs).
Proof. intros cs HCI. split.
  - intros Hrep p. destruct (c_marks cs p) eqn:Em; [| reflexivity]. exfalso.
    destruct (a_taken_position_is_in_no_class_the_arena_reports cs p HCI Em)
      as [Hp [_ Hno]].
    destruct (Hrep p Hp) as [k [Hne [Hk _]]]. exact (Hno k Hne Hk).
  - intros Hno p Hp.
    destruct (every_allocated_position_is_in_exactly_one_of_the_five_classes
                cs p HCI Hp) as [k [Hk Huniq]].
    exists k. split; [| exact (conj Hk Huniq)]. intros ->.
    unfold in_class_with_taken, taken in Hk. rewrite (Hno p) in Hk.
    discriminate. Qed.

End Machine.
End ReuseAccountingClaimed.

(** * A run on which the answer to a take is never made. Three public calls on
    one arena — insert; remove; and the start of a second insert that takes the
    freed position — leave that position taken. It is allocated, no version
    reaches it, it is on no list the arena hands out from, and it is not counted
    as untracked: the arena has lost it. Making the answer — here the
    restoration — puts it back on the free list it came from. *)
Module TheAnswerToATakeThatIsNeverMade.
Import ReuseAccountingClaimed.
Definition sees (r p : nat) : Prop := r = 1 /\ p = 0.
Definition B0 : state nat := ReuseAccountingMachine.initial nat 0.
Definition stB1 (p : nat) : status :=
  match p with 0 => SLive 0 None | S _ => SNone end.
Definition B1 : state nat :=
  {| ar_time := 0; ar_len := 1; ar_root := 1; ar_held := [];
     ar_stat := stB1; ar_hist := fun _ => [] |}.
Definition stB2 (p : nat) : status :=
  match p with 0 => SFree | S _ => SNone end.
Definition hB2 (p : nat) : list stretch :=
  match p with 0 => [(0, 0)] | S _ => [] end.
Definition B2 : state nat :=
  {| ar_time := 0; ar_len := 1; ar_root := 0; ar_held := [];
     ar_stat := stB2; ar_hist := hB2 |}.
Definition no_marks (p : nat) : bool := false.
Definition one_mark (p : nat) : bool := match p with 0 => true | S _ => false end.
Definition C0 : cstate nat := {| c_base := B0; c_marks := no_marks |}.
Definition C1 : cstate nat := {| c_base := B1; c_marks := no_marks |}.
Definition C2 : cstate nat := {| c_base := B2; c_marks := no_marks |}.
Definition C3 : cstate nat := {| c_base := B2; c_marks := one_mark |}.

Lemma nothing_is_reached_at_the_start : forall p, ~ sees 0 p.
Proof. intros p [Hx _]. discriminate. Qed.
Example the_insert : ReuseAccountingSteps.fresh nat sees B0 B1.
Proof. split; [reflexivity | split; [reflexivity | split; [reflexivity |]]].
  split; [intros q; simpl; split;
    [intros [_ ->]; left; reflexivity
    | intros [-> | [Hx _]]; [split; reflexivity | discriminate]] |].
  split; [reflexivity |]. split; [intros q Hne; destruct q as [| q];
    [destruct (Hne eq_refl) | reflexivity] | intros q; reflexivity]. Qed.
Example the_remove : ReuseAccountingSteps.die nat sees B1 B2.
Proof. exists 0, 0, None. split; [reflexivity |].
  split; [reflexivity | split; [reflexivity | split; [reflexivity |]]].
  split; [intros q; simpl; split;
    [intros [Hx _]; discriminate | intros [Hne [_ ->]]; destruct (Hne eq_refl)] |].
  split; [reflexivity |]. split; [intros q Hne; destruct q as [| q];
    [destruct (Hne eq_refl) | reflexivity] |].
  split; [intros q Hne; destruct q as [| q];
    [destruct (Hne eq_refl) | reflexivity] |].
  left. split; [intros c [] | reflexivity]. Qed.
Example the_start_of_the_second_insert : take_at nat 0 C2 C3.
Proof. split; [left; reflexivity | split; [reflexivity |]].
  split; [reflexivity | split; [reflexivity |]].
  intros q Hne. destruct q as [| q]; [destruct (Hne eq_refl) | reflexivity]. Qed.
Example the_answer_that_puts_it_back : restore_at nat 0 C3 C2.
Proof. split; [reflexivity | split; [reflexivity | split; [reflexivity |]]].
  intros q Hne. destruct q as [| q]; [destruct (Hne eq_refl) | reflexivity]. Qed.
Example the_first_move : cstep nat sees C0 C1.
Proof. right. right. right. split; [intros q; reflexivity |].
  split; [| intros q; reflexivity].
  left. right. right. left. exact the_insert. Qed.
Example the_second_move : cstep nat sees C1 C2.
Proof. right. right. right. split; [intros q; reflexivity |].
  split; [| intros q; reflexivity].
  left. right. right. right. right. left. exact the_remove. Qed.
Example the_third_move : cstep nat sees C2 C3.
Proof. left. exists 0. exact the_start_of_the_second_insert. Qed.
Lemma the_run : creachable nat sees C0 C3.
Proof.
  apply (creachable_next nat sees C0 C2 C3); [| exact the_third_move].
  apply (creachable_next nat sees C0 C1 C2); [| exact the_second_move].
  apply (creachable_next nat sees C0 C0 C1); [| exact the_first_move].
  exact (creachable_here nat sees C0). Qed.
Theorem a_take_whose_answer_is_never_made_loses_the_position :
  CInv nat sees C0 /\ creachable nat sees C0 C3 /\ CInv nat sees C3 /\
  0 < ar_len (c_base C3) /\ ~ sees (ar_root (c_base C3)) 0 /\
  in_class_with_taken nat sees C3 0 KTaken /\
  (forall k, k <> KTaken -> ~ in_class_with_taken nat sees C3 0 k) /\
  ~ nothing_is_taken nat C3 /\
  restore_at nat 0 C3 C2 /\ nothing_is_taken nat C2 /\
  in_class_with_taken nat sees C2 0 KFree.
Proof.
  assert (HC0 : CInv nat sees C0).
  { split; [exact (proj1 (ReuseAccountingMachine.the_empty_arena_holds_everything
                            nat sees 0 nothing_is_reached_at_the_start)) |].
    intros p Hp. unfold taken in Hp. simpl in Hp. discriminate. }
  assert (HC3 : CInv nat sees C3)
    by exact (every_state_this_machine_reaches_holds_the_invariant nat sees C0 C3
                HC0 the_run).
  destruct (a_taken_position_is_in_no_class_the_arena_reports nat sees C3 0 HC3
              eq_refl) as [Hlen [Hk Hno]].
  split; [exact HC0 | split; [exact the_run | split; [exact HC3 |]]].
  split; [exact Hlen | split; [intros [Hx _]; discriminate |]].
  split; [exact Hk | split; [exact Hno |]].
  split; [intros Hall; pose proof (Hall 0) as Hx; simpl in Hx; discriminate |].
  split; [exact the_answer_that_puts_it_back |].
  split; [intros q; reflexivity | split; [reflexivity | unfold taken; simpl;
    discriminate]]. Qed.
End TheAnswerToATakeThatIsNeverMade.
