(** ReuseIndex.v — the live-history table, and the two things kept beside it as
    functions of it.

    Modelled: the table is a finite map from a stamped handle — an arena slot
    together with the generation holding it, ordered slot first — to that
    position's own starting sequence number and the stretches it spent dead.
    Beside it stand an index, the set of (starting number, handle) pairs, and a
    set of the handles carrying a stretch. Both are maintained by hand, record
    by record, as the table changes; both are also plain functions of the
    table, and the statements below are that the two readings never part
    company.

    Three operations are given here: filing a record, which first takes out
    whatever the handle already named and then either files it or, refused,
    files nothing; taking a record out; and pruning one record's stretches in
    place. The fourth, dropping every record naming a slot at or beyond a
    length, is the subject of ReuseIndexTrim.v.

    Out of scope: what the budget computes — the test that refuses a record is
    an arbitrary function of the table and the record, so every statement below
    holds whatever it reads; which records are needed and the walk that
    examines them; the arenas, the checkpoints, and the sequence numbers' own
    meaning, which enter only as the numbers a record carries. *)
From Stdlib Require Import Arith Lia List Bool Setoid Sorting.Sorted.
Import ListNotations.

Module ReuseIndex.

Section Table.

(** A stamped handle: an arena slot, and the generation holding it. *)
Local Abbreviation probe := (nat * nat)%type.
(** The order the table is kept in: slot first, generation second. *)
Definition probe_lt (p q : probe) : Prop :=
  fst p < fst q \/ (fst p = fst q /\ snd p < snd q).
Definition probe_ltb (p q : probe) : bool :=
  (fst p <? fst q) || ((fst p =? fst q) && (snd p <? snd q)).
Definition probe_eqb (p q : probe) : bool :=
  (fst p =? fst q) && (snd p =? snd q).

Lemma a_handle_test_that_holds_names_one_handle : forall p q,
  probe_eqb p q = true <-> p = q.
Proof. intros [ps pg] [qs qg]. unfold probe_eqb; cbn [fst snd]. split.
  - intros Hb. apply andb_true_iff in Hb as [Hs Hg].
    rewrite (proj1 (Nat.eqb_eq _ _) Hs), (proj1 (Nat.eqb_eq _ _) Hg). reflexivity.
  - intros Heq. injection Heq as Hs Hg. subst. rewrite !Nat.eqb_refl. reflexivity. Qed.
Lemma a_handle_equals_itself : forall p, probe_eqb p p = true.
Proof. intros p.
  exact (proj2 (a_handle_test_that_holds_names_one_handle p p) eq_refl). Qed.
Lemma a_handle_test_that_fails_names_two : forall p q,
  probe_eqb p q = false -> p <> q.
Proof. intros p q Hb Heq.
  rewrite (proj2 (a_handle_test_that_holds_names_one_handle p q) Heq) in Hb.
  discriminate. Qed.
Lemma the_order_test_reads_the_order : forall p q,
  probe_ltb p q = true <-> probe_lt p q.
Proof. intros p q. unfold probe_ltb, probe_lt. split.
  - intros Hb. apply orb_true_iff in Hb as [Hs | Hb].
    + left. exact (proj1 (Nat.ltb_lt _ _) Hs).
    + apply andb_true_iff in Hb as [He Hg]. right.
      exact (conj (proj1 (Nat.eqb_eq _ _) He) (proj1 (Nat.ltb_lt _ _) Hg)).
  - intros [Hs | [He Hg]]; apply orb_true_iff.
    + left. exact (proj2 (Nat.ltb_lt _ _) Hs).
    + right. apply andb_true_iff.
      exact (conj (proj2 (Nat.eqb_eq _ _) He) (proj2 (Nat.ltb_lt _ _) Hg)). Qed.
(** Two generations of one slot are two handles, one below the other. *)
Theorem two_generations_of_one_slot_are_two_handles : forall slot g1 g2,
  g1 <> g2 ->
  probe_eqb (slot, g1) (slot, g2) = false /\
  (g1 < g2 -> probe_lt (slot, g1) (slot, g2)) /\
  (g2 < g1 -> probe_lt (slot, g2) (slot, g1)).
Proof. intros slot g1 g2 Hne. split; [| split].
  - destruct (probe_eqb (slot, g1) (slot, g2)) eqn:Hb; [| reflexivity].
    apply a_handle_test_that_holds_names_one_handle in Hb.
    injection Hb as Hg. destruct (Hne Hg).
  - intros Hlt. right. exact (conj eq_refl Hlt).
  - intros Hlt. right. exact (conj eq_refl Hlt). Qed.

(** * The table, its index and its gapped set *)
(** One record: the handle it is keyed by, the sequence number the position has
    read as live since, and the stretches it spent dead. *)
Record record : Type := {
  rc_probe : probe;
  rc_from : nat;
  rc_gaps : list (nat * nat) }.
Local Abbreviation table := (list record).
Definition keys (t : table) : list probe := map rc_probe t.
Definition well_ordered (t : table) : Prop := StronglySorted probe_lt (keys t).
Definition carries_a_stretch (r : record) : bool :=
  match rc_gaps r with [] => false | _ :: _ => true end.
(** The index, read off the table: the pair each record contributes. *)
Definition index_of (t : table) : list (nat * probe) :=
  map (fun r => (rc_from r, rc_probe r)) t.
(** The gapped set, read off the table: the handles carrying a stretch. *)
Definition gapped_of (t : table) : list probe :=
  map rc_probe (filter carries_a_stretch t).
(** The table together with the index and the gapped set kept beside it. *)
Record state : Type := {
  st_table : table;
  st_index : list (nat * probe);
  st_gapped : list probe }.
(** Both agree with the table they stand beside. *)
Definition agrees (s : state) : Prop :=
  (forall e, In e (st_index s) <-> In e (index_of (st_table s))) /\
  (forall p, In p (st_gapped s) <-> In p (gapped_of (st_table s))).

Lemma reading_the_index_of_a_table : forall t e,
  In e (index_of t) <-> exists x, In x t /\ e = (rc_from x, rc_probe x).
Proof. intros t e. unfold index_of. split.
  - intros H. apply in_map_iff in H as [x [Hx Hin]].
    exact (ex_intro _ x (conj Hin (eq_sym Hx))).
  - intros [x [Hin Hx]]. apply in_map_iff.
    exact (ex_intro _ x (conj (eq_sym Hx) Hin)). Qed.
Lemma reading_the_gapped_set_of_a_table : forall t q,
  In q (gapped_of t) <->
  exists x, In x t /\ rc_probe x = q /\ carries_a_stretch x = true.
Proof. intros t q. unfold gapped_of. split.
  - intros H. apply in_map_iff in H as [x [Hx Hin]].
    apply filter_In in Hin as [Hin Hst].
    exact (ex_intro _ x (conj Hin (conj Hx Hst))).
  - intros [x [Hin [Hx Hst]]]. apply in_map_iff. exists x. split; [exact Hx |].
    apply filter_In. exact (conj Hin Hst). Qed.

(** * Reading and changing the table *)
Definition lookup (t : table) (p : probe) : option record :=
  find (fun r => probe_eqb (rc_probe r) p) t.
Definition table_remove (p : probe) (t : table) : table :=
  filter (fun r => negb (probe_eqb (rc_probe r) p)) t.
Fixpoint table_insert (r : record) (t : table) : table :=
  match t with
  | [] => [r]
  | x :: xs =>
      if probe_ltb (rc_probe r) (rc_probe x) then r :: x :: xs
      else if probe_eqb (rc_probe r) (rc_probe x) then r :: xs
      else x :: table_insert r xs
  end.
Definition drop_pair (e : nat * probe) (l : list (nat * probe)) : list (nat * probe) :=
  filter (fun f => negb ((fst f =? fst e) && probe_eqb (snd f) (snd e))) l.
Definition drop_handle (p : probe) (l : list probe) : list probe :=
  filter (fun q => negb (probe_eqb q p)) l.

Lemma a_lookup_that_finds_names_a_record : forall t p r,
  lookup t p = Some r -> In r t /\ rc_probe r = p.
Proof. intros t p r Hl. destruct (find_some _ _ Hl) as [Hin Hb]. split;
  [exact Hin | exact (proj1 (a_handle_test_that_holds_names_one_handle _ _) Hb)]. Qed.
Lemma a_lookup_that_finds_nothing_names_nothing : forall t p,
  lookup t p = None -> forall x, In x t -> rc_probe x <> p.
Proof. intros t p Hl x Hin Heq. pose proof (find_none _ _ Hl x Hin) as Hb.
  rewrite <- Heq, a_handle_equals_itself in Hb. discriminate. Qed.
Lemma a_handle_names_at_most_one_record : forall t x y,
  NoDup (keys t) -> In x t -> In y t -> rc_probe x = rc_probe y -> x = y.
Proof. induction t as [| z zs IH]; intros x y Hnd Hx Hy Heq; [destruct Hx |].
  unfold keys in Hnd; cbn [map] in Hnd. inversion Hnd as [| a b Hnin Hrest]; subst.
  destruct Hx as [Hx | Hx]; destruct Hy as [Hy | Hy].
  - rewrite <- Hx, <- Hy. reflexivity.
  - exfalso. apply Hnin. rewrite Hx, Heq. exact (in_map rc_probe zs y Hy).
  - exfalso. apply Hnin. rewrite Hy, <- Heq. exact (in_map rc_probe zs x Hx).
  - exact (IH x y Hrest Hx Hy Heq). Qed.
Lemma a_strictly_ordered_list_of_handles_has_no_repeats : forall l,
  StronglySorted probe_lt l -> NoDup l.
Proof. induction l as [| p ps IH]; intros Hss; [constructor |].
  apply StronglySorted_inv in Hss as [Hss Hall]. constructor; [| exact (IH Hss)].
  intros Hin. rewrite Forall_forall in Hall.
  destruct (Hall p Hin) as [Hs | [_ Hg]]; lia. Qed.
Lemma an_ordered_table_names_each_handle_once : forall t,
  well_ordered t -> NoDup (keys t).
Proof. intros t Hwo. exact (a_strictly_ordered_list_of_handles_has_no_repeats _ Hwo). Qed.
Lemma taking_a_record_out_keeps_the_table_ordered : forall p t,
  well_ordered t -> well_ordered (table_remove p t).
Proof. intros p. unfold well_ordered, keys, table_remove.
  induction t as [| x xs IH]; intros Hwo; cbn [map filter]; [constructor |].
  cbn [map] in Hwo. apply StronglySorted_inv in Hwo as [Hss Hall].
  destruct (negb (probe_eqb (rc_probe x) p)); [| exact (IH Hss)].
  cbn [map]. constructor; [exact (IH Hss) |]. rewrite Forall_forall in Hall |- *.
  intros q Hq. apply in_map_iff in Hq as [y [Hy Hin]].
  apply filter_In in Hin as [Hin _]. rewrite <- Hy.
  exact (Hall (rc_probe y) (in_map rc_probe xs y Hin)). Qed.

(** * The operations *)
(** The budget test: whatever it reads of the table and the record it is
    offered, it never reads the index or the gapped set. *)
Variable admits : table -> record -> bool.

(** Takes the record this handle names out, crediting its pair back to the
    index and its handle back to the gapped set. *)
Definition live_history_remove (p : probe) (s : state) : state :=
  match lookup (st_table s) p with
  | None => s
  | Some r =>
      {| st_table := table_remove p (st_table s);
         st_index := drop_pair (rc_from r, p) (st_index s);
         st_gapped := drop_handle p (st_gapped s) |}
  end.
(** Files a record outright: takes out whatever the handle already named, then
    files it, or, refused, files nothing. *)
Definition live_history_insert (r : record) (s : state) : state :=
  let s1 := live_history_remove (rc_probe r) s in
  if admits (st_table s1) r then
    {| st_table := table_insert r (st_table s1);
       st_index := (rc_from r, rc_probe r) :: st_index s1;
       st_gapped := if carries_a_stretch r then rc_probe r :: st_gapped s1
                    else st_gapped s1 |}
  else s1.
(** Prunes one record's stretches in place, keeping the gapped set in step:
    the handle joins it while a stretch is left and leaves it otherwise. *)
Definition prune_live_gaps (p : probe) (keep : nat * nat -> bool) (s : state) : state :=
  match lookup (st_table s) p with
  | None => s
  | Some r =>
      let r' := {| rc_probe := rc_probe r; rc_from := rc_from r;
                   rc_gaps := filter keep (rc_gaps r) |} in
      {| st_table :=
           map (fun x => if probe_eqb (rc_probe x) p then r' else x) (st_table s);
         st_index := st_index s;
         st_gapped := if carries_a_stretch r' then p :: st_gapped s
                      else drop_handle p (st_gapped s) |}
  end.

(** * Taking a record out *)
Theorem taking_a_record_out_keeps_the_index_and_the_gapped_set : forall p s,
  NoDup (keys (st_table s)) -> agrees s -> agrees (live_history_remove p s).
Proof. intros p s Hnd [Hidx Hgap]. unfold live_history_remove.
  destruct (lookup (st_table s) p) as [r |] eqn:Hl; [| exact (conj Hidx Hgap)].
  destruct (a_lookup_that_finds_names_a_record _ _ _ Hl) as [Hinr Hpr].
  assert (Hone : forall x, In x (st_table s) -> rc_probe x = p -> x = r).
  { intros x Hinx Hxp. exact (a_handle_names_at_most_one_record _ x r Hnd Hinx Hinr
      (eq_trans Hxp (eq_sym Hpr))). }
  unfold agrees. cbn [st_table st_index st_gapped]. split.
  - intros e. unfold drop_pair, table_remove.
    rewrite filter_In, Hidx, !reading_the_index_of_a_table. split.
    + intros [[x [Hinx Hx]] Hne]. exists x. split; [| exact Hx].
      apply filter_In. split; [exact Hinx |].
      destruct (probe_eqb (rc_probe x) p) eqn:Hb; [| reflexivity]. exfalso.
      rewrite (Hone x Hinx
        (proj1 (a_handle_test_that_holds_names_one_handle _ _) Hb)) in Hx.
      rewrite Hx in Hne. cbn [fst snd] in Hne.
      rewrite Hpr, Nat.eqb_refl, a_handle_equals_itself in Hne. discriminate.
    + intros [x [Hinx Hx]]. apply filter_In in Hinx as [Hinx Hb].
      apply negb_true_iff in Hb. split.
      * exact (ex_intro _ x (conj Hinx Hx)).
      * rewrite Hx. cbn [fst snd]. rewrite Hb, andb_false_r. reflexivity.
  - intros q. unfold drop_handle, table_remove.
    rewrite filter_In, Hgap, !reading_the_gapped_set_of_a_table. split.
    + intros [[x [Hinx [Hx Hst]]] Hne]. apply negb_true_iff in Hne. exists x.
      split; [| exact (conj Hx Hst)]. apply filter_In. split; [exact Hinx |].
      rewrite <- Hx in Hne. rewrite Hne. reflexivity.
    + intros [x [Hinx [Hx Hst]]]. apply filter_In in Hinx as [Hinx Hb]. split.
      * exact (ex_intro _ x (conj Hinx (conj Hx Hst))).
      * rewrite <- Hx. exact Hb. Qed.
Corollary taking_a_record_out_keeps_the_state_ordered : forall p s,
  well_ordered (st_table s) -> well_ordered (st_table (live_history_remove p s)).
Proof. intros p s Hwo. unfold live_history_remove.
  destruct (lookup (st_table s) p) as [r |]; [| exact Hwo].
  cbn [st_table]. exact (taking_a_record_out_keeps_the_table_ordered p _ Hwo). Qed.

(** * Filing a record *)
Lemma filing_a_fresh_handle_holds_exactly_one_more_record : forall r t x,
  (forall y, In y t -> rc_probe y <> rc_probe r) ->
  (In x (table_insert r t) <-> x = r \/ In x t).
Proof. intros r. induction t as [| y ys IH]; intros x Hfresh; cbn [table_insert].
  - split; [intros [H | []] | intros [H | []]]; left; exact (eq_sym H).
  - destruct (probe_ltb (rc_probe r) (rc_probe y)).
    + split; (intros [H | H]; [left; exact (eq_sym H) | right; exact H]).
    + destruct (probe_eqb (rc_probe r) (rc_probe y)) eqn:Hb.
      * exfalso. apply (Hfresh y (or_introl eq_refl)).
        exact (eq_sym (proj1 (a_handle_test_that_holds_names_one_handle _ _) Hb)).
      * pose proof (IH x (fun z Hz => Hfresh z (or_intror Hz))) as Hrest. split.
        -- intros [H | H]; [right; left; exact H |].
           destruct (proj1 Hrest H) as [H' | H'];
             [left; exact H' | right; right; exact H'].
        -- intros [H | [H | H]];
             [right; apply (proj2 Hrest); left; exact H
             | left; exact H
             | right; apply (proj2 Hrest); right; exact H]. Qed.
Theorem filing_a_record_keeps_the_index_and_the_gapped_set : forall r s,
  NoDup (keys (st_table s)) -> agrees s -> agrees (live_history_insert r s).
Proof. intros r s Hnd Hag. unfold live_history_insert.
  pose proof (taking_a_record_out_keeps_the_index_and_the_gapped_set
    (rc_probe r) s Hnd Hag) as [Hidx Hgap].
  assert (Hfresh : forall y, In y (st_table (live_history_remove (rc_probe r) s)) ->
    rc_probe y <> rc_probe r).
  { unfold live_history_remove.
    destruct (lookup (st_table s) (rc_probe r)) as [r0 |] eqn:Hl.
    - cbn [st_table]. intros y Hy. apply filter_In in Hy as [_ Hb].
      destruct (probe_eqb (rc_probe y) (rc_probe r)) eqn:Hb'; [discriminate |].
      exact (a_handle_test_that_fails_names_two _ _ Hb').
    - exact (a_lookup_that_finds_nothing_names_nothing _ _ Hl). }
  destruct (admits (st_table (live_history_remove (rc_probe r) s)) r);
    [| exact (conj Hidx Hgap)].
  unfold agrees. cbn [st_table st_index st_gapped]. split.
  - intros e. rewrite reading_the_index_of_a_table. cbn [In]. rewrite Hidx,
      reading_the_index_of_a_table. split.
    + intros [He | [x [Hinx Hx]]].
      * exists r. split; [| exact (eq_sym He)].
        apply (proj2 (filing_a_fresh_handle_holds_exactly_one_more_record r _ r Hfresh)).
        left. reflexivity.
      * exists x. split; [| exact Hx].
        apply (proj2 (filing_a_fresh_handle_holds_exactly_one_more_record r _ x Hfresh)).
        right. exact Hinx.
    + intros [x [Hinx Hx]].
      destruct (proj1 (filing_a_fresh_handle_holds_exactly_one_more_record
        r _ x Hfresh) Hinx) as [H | H].
      * left. rewrite Hx, H. reflexivity.
      * right. exact (ex_intro _ x (conj H Hx)).
  - intros q. rewrite reading_the_gapped_set_of_a_table. split.
    + intros Hq.
      assert (Hcase : q = rc_probe r /\ carries_a_stretch r = true \/
        In q (gapped_of (st_table (live_history_remove (rc_probe r) s)))).
      { destruct (carries_a_stretch r) eqn:Hst.
        - destruct Hq as [Hq | Hq];
            [left; exact (conj (eq_sym Hq) eq_refl) | right; exact (proj1 (Hgap q) Hq)].
        - right. exact (proj1 (Hgap q) Hq). }
      destruct Hcase as [[Hqr Hstr] | Hold].
      * exists r. split; [| split; [exact (eq_sym Hqr) | exact Hstr]].
        apply (proj2 (filing_a_fresh_handle_holds_exactly_one_more_record r _ r Hfresh)).
        left. reflexivity.
      * apply reading_the_gapped_set_of_a_table in Hold as [x [Hinx [Hx Hstx]]].
        exists x. split; [| split; [exact Hx | exact Hstx]].
        apply (proj2 (filing_a_fresh_handle_holds_exactly_one_more_record r _ x Hfresh)).
        right. exact Hinx.
    + intros [x [Hinx [Hx Hst]]].
      destruct (proj1 (filing_a_fresh_handle_holds_exactly_one_more_record
        r _ x Hfresh) Hinx) as [H | H].
      * rewrite H in Hst, Hx. rewrite Hst. left. exact Hx.
      * assert (Hin : In q (gapped_of (st_table (live_history_remove (rc_probe r) s)))).
        { apply reading_the_gapped_set_of_a_table.
          exact (ex_intro _ x (conj H (conj Hx Hst))). }
        apply Hgap in Hin. destruct (carries_a_stretch r);
          [right; exact Hin | exact Hin]. Qed.

(** * Pruning one record's stretches *)
Theorem pruning_a_record_keeps_the_index_and_the_gapped_set :
  forall p keep s, NoDup (keys (st_table s)) -> agrees s ->
  agrees (prune_live_gaps p keep s).
Proof. intros p keep s Hnd [Hidx Hgap]. unfold prune_live_gaps.
  destruct (lookup (st_table s) p) as [r |] eqn:Hl; [| exact (conj Hidx Hgap)].
  destruct (a_lookup_that_finds_names_a_record _ _ _ Hl) as [Hinr Hpr].
  unfold agrees. cbn [st_table st_index st_gapped].
  set (r' := {| rc_probe := rc_probe r; rc_from := rc_from r;
                rc_gaps := filter keep (rc_gaps r) |}).
  set (f := fun x => if probe_eqb (rc_probe x) p then r' else x).
  assert (Hthis : forall x, In x (st_table s) -> probe_eqb (rc_probe x) p = true ->
    x = r).
  { intros x Hinx Hb. exact (a_handle_names_at_most_one_record _ x r Hnd Hinx Hinr
      (eq_trans (proj1 (a_handle_test_that_holds_names_one_handle _ _) Hb)
        (eq_sym Hpr))). }
  assert (Hsame : forall x, In x (st_table s) ->
    (rc_from (f x), rc_probe (f x)) = (rc_from x, rc_probe x)).
  { intros x Hinx. unfold f. destruct (probe_eqb (rc_probe x) p) eqn:Hb;
      [| reflexivity]. rewrite (Hthis x Hinx Hb). reflexivity. }
  assert (Hhandle : forall x, In x (st_table s) -> rc_probe (f x) = rc_probe x).
  { intros x Hinx. pose proof (Hsame x Hinx) as H. injection H as _ H. exact H. }
  split.
  - intros e. rewrite Hidx, !reading_the_index_of_a_table. split.
    + intros [x [Hinx Hx]]. exists (f x).
      split; [exact (in_map f _ x Hinx) | rewrite (Hsame x Hinx); exact Hx].
    + intros [y [Hiny Hy]]. apply in_map_iff in Hiny as [x [Hfx Hinx]].
      exists x. split; [exact Hinx |]. rewrite Hy, <- Hfx, (Hsame x Hinx). reflexivity.
  - intros q. rewrite reading_the_gapped_set_of_a_table. split.
    + intros Hq.
      assert (Hcase : q = p /\ carries_a_stretch r' = true \/
        (In q (gapped_of (st_table s)) /\ q <> p)).
      { destruct (carries_a_stretch r') eqn:Hst.
        - destruct Hq as [Hq | Hq]; [left; exact (conj (eq_sym Hq) eq_refl) |].
          destruct (probe_eqb q p) eqn:Hb;
            [left; exact (conj (proj1 (a_handle_test_that_holds_names_one_handle _ _) Hb)
              eq_refl) |].
          right. exact (conj (proj1 (Hgap q) Hq) (a_handle_test_that_fails_names_two _ _ Hb)).
        - unfold drop_handle in Hq. apply filter_In in Hq as [Hq Hb]. right.
          destruct (probe_eqb q p) eqn:Hb'; [discriminate |].
          exact (conj (proj1 (Hgap q) Hq) (a_handle_test_that_fails_names_two _ _ Hb')). }
      destruct Hcase as [[Hqp Hstr] | [Hold Hne]].
      * exists (f r). split; [exact (in_map f _ r Hinr) |]. unfold f.
        rewrite Hpr, a_handle_equals_itself. split; [| exact Hstr].
        rewrite Hqp. exact Hpr.
      * apply reading_the_gapped_set_of_a_table in Hold as [x [Hinx [Hx Hst]]].
        exists (f x). split; [exact (in_map f _ x Hinx) |].
        split; [rewrite (Hhandle x Hinx); exact Hx |]. unfold f.
        destruct (probe_eqb (rc_probe x) p) eqn:Hb; [| exact Hst]. exfalso.
        apply Hne. rewrite <- Hx.
        exact (proj1 (a_handle_test_that_holds_names_one_handle _ _) Hb).
    + intros [y [Hiny [Hy Hst]]]. apply in_map_iff in Hiny as [x [Hfx Hinx]].
      rewrite <- Hfx in Hy, Hst. rewrite (Hhandle x Hinx) in Hy.
      unfold f in Hst. destruct (probe_eqb (rc_probe x) p) eqn:Hb.
      * rewrite Hst. left. rewrite <- Hy.
        exact (eq_sym (proj1 (a_handle_test_that_holds_names_one_handle _ _) Hb)).
      * assert (Hin : In q (gapped_of (st_table s))).
        { apply reading_the_gapped_set_of_a_table.
          exact (ex_intro _ x (conj Hinx (conj Hy Hst))). }
        apply Hgap in Hin. destruct (carries_a_stretch r'); [right; exact Hin |].
        unfold drop_handle. apply filter_In. split; [exact Hin |].
        rewrite <- Hy, Hb. reflexivity. Qed.
Corollary pruning_a_record_keeps_the_state_ordered : forall p keep s,
  well_ordered (st_table s) -> well_ordered (st_table (prune_live_gaps p keep s)).
Proof. intros p keep s Hwo. unfold prune_live_gaps.
  destruct (lookup (st_table s) p) as [r |] eqn:Hl; [| exact Hwo].
  cbn [st_table]. unfold well_ordered, keys in Hwo |- *. rewrite map_map.
  rewrite (map_ext (fun x => rc_probe (if probe_eqb (rc_probe x) p
    then {| rc_probe := rc_probe r; rc_from := rc_from r;
            rc_gaps := filter keep (rc_gaps r) |} else x)) rc_probe).
  - exact Hwo.
  - intros x. destruct (probe_eqb (rc_probe x) p) eqn:Hb; [| reflexivity].
    cbn [rc_probe]. rewrite (proj1 (a_handle_test_that_holds_names_one_handle _ _) Hb).
    exact (proj2 (a_lookup_that_finds_names_a_record _ _ _ Hl)). Qed.

End Table.

End ReuseIndex.
