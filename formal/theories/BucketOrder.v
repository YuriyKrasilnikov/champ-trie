(** BucketOrder.v — what a full-hash collision bucket holds, as a sequence of
    inserts leaves it.

    Modelled: an entry is a pair of an identity — what equality compares — and
    a representation, which is everything else the entry carries, the
    identity's own stored form and the value together. A bucket is the list of
    entries stored under one route hash, in stored order. One insert replaces
    the entry at the position of an equal identity, representation and all, and
    appends when the bucket holds no such entry; a sequence of inserts is the
    left fold of that step over a list of entries.

    Two derived operations stand for the preparation an arriving batch goes
    through before it reaches a bucket: the collapse of a batch to one entry
    per identity, at the position of the identity's first occurrence and
    carrying the entry of its last, and the merge of a duplicate-free run of
    candidates into a bucket already stored — each stored position replaced by
    its candidate, the candidates matching no stored position appended in
    order. The merge is given twice: once as the list it yields, once as the
    walk that pulls each match to the front of the candidates, which is the
    form the partition into overwrites and additions takes.

    Out of scope: the fragment tree and the node shapes, the aggregate hash,
    the arenas and the checkpoints, and every failure path — no operation here
    can fail. The route hash, the ordering of a batch across buckets and the
    construction and extension paths are the subject of BucketOrderPaths.v. *)
From Stdlib Require Import Arith Lia List Bool.
Import ListNotations.

Module BucketOrder.

Section Bucket.

Variable K : Type.
Variable R : Type.
Variable eqK : K -> K -> bool.
Hypothesis eqK_spec : forall a b : K, reflect (a = b) (eqK a b).

(** An entry: the identity equality compares, and the representation carried
    beside it. *)
Local Abbreviation entry := (K * R)%type.
(** The identities a list of entries carries, in order. *)
Definition idents (l : list entry) : list K := map fst l.
(** Whether an entry carries the identity [k]. *)
Definition has_ident (k : K) (e : entry) : bool := eqK (fst e) k.

(** * Reading the equality test *)
Lemma an_equality_test_that_holds_names_one_identity :
  forall a b : K, eqK a b = true <-> a = b.
Proof. intros a b. destruct (eqK_spec a b) as [Heq | Hne]; split;
  [ intros _; exact Heq | intros _; reflexivity
  | discriminate | intros Heq; destruct (Hne Heq) ]. Qed.
Definition ident_eq_dec : forall a b : K, {a = b} + {a <> b}.
Proof. intros a b. destruct (eqK_spec a b) as [H | H];
  [left; exact H | right; exact H]. Defined.
Lemma an_identity_equals_itself : forall a : K, eqK a a = true.
Proof. intros a.
  exact (proj2 (an_equality_test_that_holds_names_one_identity a a) eq_refl). Qed.
Lemma the_equality_test_reads_the_same_both_ways :
  forall a b : K, eqK a b = eqK b a.
Proof. intros a b. destruct (eqK a b) eqn:Hab; destruct (eqK b a) eqn:Hba;
  try reflexivity.
  - rewrite (proj1 (an_equality_test_that_holds_names_one_identity a b) Hab),
      an_identity_equals_itself in Hba. discriminate.
  - rewrite (proj1 (an_equality_test_that_holds_names_one_identity b a) Hba),
      an_identity_equals_itself in Hab. discriminate. Qed.
Lemma an_entry_that_tests_equal_carries_the_identity :
  forall k e, has_ident k e = true -> fst e = k.
Proof. intros k e H.
  exact (proj1 (an_equality_test_that_holds_names_one_identity _ _) H). Qed.

(** * Identities across a filter *)
Lemma an_identity_of_a_filtered_list_is_one_of_the_list : forall f l k,
  In k (idents (filter f l)) -> In k (idents l).
Proof. intros f l k Hin. unfold idents in *. apply in_map_iff in Hin as [x [Hx Hin]].
  apply filter_In in Hin as [Hin _]. apply in_map_iff.
  exact (ex_intro _ x (conj Hx Hin)). Qed.
Lemma the_identities_of_a_filtered_list_stay_distinct : forall f l,
  NoDup (idents l) -> NoDup (idents (filter f l)).
Proof. intros f. induction l as [| x xs IH]; intros Hnd; simpl; [constructor |].
  unfold idents in Hnd; simpl in Hnd. inversion Hnd as [| a b Hnin Hrest]; subst.
  destruct (f x); [| exact (IH Hrest)]. unfold idents; simpl. constructor;
  [intros Hin; exact (Hnin (an_identity_of_a_filtered_list_is_one_of_the_list f xs _ Hin))
  | exact (IH Hrest)]. Qed.
Lemma appending_a_new_identity_keeps_them_distinct : forall (u : list K) (a : K),
  NoDup u -> ~ In a u -> NoDup (u ++ [a]).
Proof. induction u as [| z zs IH]; intros a Hnd Hnin; simpl.
  - constructor; [intros [] | constructor].
  - inversion Hnd as [| w ws Hz Hrest]; subst. constructor.
    + intros Hin. apply in_app_or in Hin as [Hin | [Hin | []]];
      [exact (Hz Hin) | exact (Hnin (or_introl (eq_sym Hin)))].
    + exact (IH a Hrest (fun H => Hnin (or_intror H))). Qed.
Lemma a_list_without_the_identity_is_its_own_filter : forall k l,
  ~ In k (idents l) -> filter (fun x => negb (has_ident k x)) l = l.
Proof. intros k. induction l as [| x xs IH]; intros Hnin; simpl; [reflexivity |].
  destruct (has_ident k x) eqn:Hx; simpl.
  - destruct (Hnin (or_introl (an_entry_that_tests_equal_carries_the_identity k x Hx))).
  - f_equal. exact (IH (fun H => Hnin (or_intror H))). Qed.
Lemma a_test_that_keeps_everything_filters_nothing_out : forall (f : entry -> bool) l,
  (forall x, f x = true) -> filter f l = l.
Proof. intros f l Hf. induction l as [| x xs IH]; simpl; [reflexivity |].
  rewrite (Hf x). f_equal. exact IH. Qed.

(** * One insert, and a sequence of them *)
(** Replaces the entry at the position of an equal identity, representation and
    all; appends when the bucket holds no such entry. *)
Fixpoint ins (l : list entry) (e : entry) : list entry :=
  match l with
  | [] => [e]
  | x :: xs => if eqK (fst x) (fst e) then e :: xs else x :: ins xs e
  end.
(** The inserts of [b], in order, into [base]. *)
Definition insert_loop (base b : list entry) : list entry := fold_left ins b base.

Lemma an_insert_of_a_new_identity_appends : forall l e,
  ~ In (fst e) (idents l) -> ins l e = l ++ [e].
Proof. induction l as [| y ys IH]; intros e Hnin; simpl; [reflexivity |].
  destruct (eqK (fst y) (fst e)) eqn:Hy.
  - destruct (Hnin (or_introl
      (proj1 (an_equality_test_that_holds_names_one_identity _ _) Hy))).
  - f_equal. exact (IH e (fun H => Hnin (or_intror H))). Qed.
Lemma an_insert_replaces_the_only_entry_of_its_identity : forall l1 x l2 e,
  ~ In (fst e) (idents l1) -> fst x = fst e ->
  ins (l1 ++ x :: l2) e = l1 ++ e :: l2.
Proof. induction l1 as [| y ys IH]; intros x l2 e Hnin Hx; simpl.
  - rewrite Hx, an_identity_equals_itself. reflexivity.
  - destruct (eqK (fst y) (fst e)) eqn:Hy.
    + destruct (Hnin (or_introl
        (proj1 (an_equality_test_that_holds_names_one_identity _ _) Hy))).
    + f_equal. exact (IH x l2 e (fun H => Hnin (or_intror H)) Hx). Qed.
Lemma an_insert_of_a_present_identity_lands_in_the_first_part : forall l1 l2 e,
  In (fst e) (idents l1) -> ins (l1 ++ l2) e = ins l1 e ++ l2.
Proof. induction l1 as [| y ys IH]; intros l2 e Hin; simpl in Hin |- *;
  [destruct Hin |].
  destruct (eqK (fst y) (fst e)) eqn:Hy; simpl; [reflexivity |]. f_equal. apply IH.
  destruct Hin as [Heq | Hin]; [| exact Hin].
  rewrite Heq, an_identity_equals_itself in Hy. discriminate. Qed.
Lemma an_insert_of_a_new_identity_lands_in_the_second_part : forall l1 l2 e,
  ~ In (fst e) (idents l1) -> ins (l1 ++ l2) e = l1 ++ ins l2 e.
Proof. induction l1 as [| y ys IH]; intros l2 e Hnin; simpl; [reflexivity |].
  destruct (eqK (fst y) (fst e)) eqn:Hy.
  - destruct (Hnin (or_introl
      (proj1 (an_equality_test_that_holds_names_one_identity _ _) Hy))).
  - f_equal. exact (IH l2 e (fun H => Hnin (or_intror H))). Qed.
Lemma the_lookup_of_a_longer_list : forall k x l,
  find (has_ident k) (x :: l) = if eqK (fst x) k then Some x else find (has_ident k) l.
Proof. intros k x l. simpl. unfold has_ident. reflexivity. Qed.
Lemma a_lookup_after_an_insert : forall l e k,
  find (has_ident k) (ins l e) =
    if eqK (fst e) k then Some e else find (has_ident k) l.
Proof. induction l as [| x xs IH]; intros e k; cbn [ins].
  - rewrite the_lookup_of_a_longer_list. reflexivity.
  - destruct (eqK (fst x) (fst e)) eqn:Hx; rewrite !the_lookup_of_a_longer_list.
    + destruct (eqK (fst e) k) eqn:Hk; [reflexivity |].
      rewrite (proj1 (an_equality_test_that_holds_names_one_identity _ _) Hx), Hk.
      reflexivity.
    + rewrite (IH e k). destruct (eqK (fst x) k) eqn:Hxk;
        destruct (eqK (fst e) k) eqn:Hk; try reflexivity.
      rewrite (proj1 (an_equality_test_that_holds_names_one_identity _ _) Hxk),
        <- (proj1 (an_equality_test_that_holds_names_one_identity _ _) Hk),
        an_identity_equals_itself in Hx. discriminate. Qed.
Lemma an_insert_of_a_present_identity_keeps_the_identities : forall l e,
  In (fst e) (idents l) -> idents (ins l e) = idents l.
Proof. induction l as [| y ys IH]; intros e Hin; simpl in Hin |- *;
  [destruct Hin |].
  destruct (eqK (fst y) (fst e)) eqn:Hy; unfold idents; simpl.
  - rewrite (proj1 (an_equality_test_that_holds_names_one_identity _ _) Hy).
    reflexivity.
  - f_equal. apply IH. destruct Hin as [Heq | Hin]; [| exact Hin].
    rewrite Heq, an_identity_equals_itself in Hy. discriminate. Qed.
Lemma an_insert_keeps_the_identities_distinct : forall l e,
  NoDup (idents l) -> NoDup (idents (ins l e)).
Proof. intros l e Hnd.
  destruct (in_dec ident_eq_dec (fst e) (idents l)) as [Hin | Hnin].
  - rewrite (an_insert_of_a_present_identity_keeps_the_identities l e Hin). exact Hnd.
  - rewrite (an_insert_of_a_new_identity_appends l e Hnin). unfold idents.
    rewrite map_app. simpl.
    exact (appending_a_new_identity_keeps_them_distinct (idents l) (fst e) Hnd Hnin). Qed.
Lemma an_insert_loop_keeps_the_identities_distinct : forall b base,
  NoDup (idents base) -> NoDup (idents (insert_loop base b)).
Proof. unfold insert_loop. induction b as [| e es IH]; intros base Hnd; simpl;
  [exact Hnd | exact (IH (ins base e) (an_insert_keeps_the_identities_distinct base e Hnd))]. Qed.

(** * The collapse of a batch *)
(** The entries of [b] at the positions where their identity first occurs. *)
Fixpoint first_entries (b : list entry) : list entry :=
  match b with
  | [] => []
  | e :: xs => e :: filter (fun x => negb (eqK (fst x) (fst e))) (first_entries xs)
  end.
(** The entry of the last occurrence of [e]'s identity in [b], and [e] itself
    when that identity does not occur in [b] at all. *)
Definition last_entry_of (b : list entry) (e : entry) : entry :=
  match find (has_ident (fst e)) (rev b) with Some x => x | None => e end.
(** Each identity of [b] once, at the position of its first occurrence,
    carrying the entry of its last. *)
Definition collapse (b : list entry) : list entry :=
  map (last_entry_of b) (first_entries b).

Lemma the_last_entry_of_an_identity_carries_it : forall b x,
  fst (last_entry_of b x) = fst x.
Proof. intros b x. unfold last_entry_of.
  destruct (find (has_ident (fst x)) (rev b)) as [y |] eqn:Hf; [| reflexivity].
  exact (an_entry_that_tests_equal_carries_the_identity _ _ (proj2 (find_some _ _ Hf))). Qed.
Lemma the_first_entries_carry_the_identities_of_the_batch : forall b k,
  In k (idents (first_entries b)) <-> In k (idents b).
Proof. induction b as [| y ys IH]; intros k; simpl; [reflexivity |].
  unfold idents in *; simpl. split.
  - intros [Heq | Hin]; [left; exact Heq |]. right. apply (proj1 (IH k)).
    exact (an_identity_of_a_filtered_list_is_one_of_the_list _ _ k Hin).
  - intros [Heq | Hin]; [left; exact Heq |]. destruct (eqK k (fst y)) eqn:Hk.
    + left. exact (eq_sym (proj1 (an_equality_test_that_holds_names_one_identity _ _) Hk)).
    + right. apply (proj2 (IH k)) in Hin. apply in_map_iff in Hin as [x [Hx Hin]].
      apply in_map_iff. exists x. split; [exact Hx |]. apply filter_In.
      split; [exact Hin | rewrite Hx, Hk; reflexivity]. Qed.
Lemma the_first_entries_carry_each_identity_once : forall b,
  NoDup (idents (first_entries b)).
Proof. induction b as [| y ys IH]; simpl; [constructor |].
  unfold idents; simpl. constructor.
  - intros Hin. apply in_map_iff in Hin as [x [Hx Hin]].
    apply filter_In in Hin as [_ Hne]. rewrite Hx, an_identity_equals_itself in Hne.
    discriminate.
  - exact (the_identities_of_a_filtered_list_stay_distinct _ (first_entries ys) IH). Qed.
Lemma an_arrival_of_a_new_identity_extends_the_first_entries : forall b e,
  ~ In (fst e) (idents b) -> first_entries (b ++ [e]) = first_entries b ++ [e].
Proof. induction b as [| y ys IH]; intros e Hnin; simpl.
  - reflexivity.
  - rewrite (IH e (fun H => Hnin (or_intror H))), filter_app. simpl.
    rewrite the_equality_test_reads_the_same_both_ways.
    destruct (eqK (fst y) (fst e)) eqn:Hy; simpl.
    + destruct (Hnin (or_introl
        (proj1 (an_equality_test_that_holds_names_one_identity _ _) Hy))).
    + reflexivity. Qed.
Lemma an_arrival_of_a_present_identity_leaves_the_first_entries : forall b e,
  In (fst e) (idents b) -> first_entries (b ++ [e]) = first_entries b.
Proof. induction b as [| y ys IH]; intros e Hin; simpl in Hin |- *;
  [destruct Hin |].
  destruct (in_dec ident_eq_dec (fst e) (idents ys)) as [Hin' | Hnin'].
  - rewrite (IH e Hin'). reflexivity.
  - destruct Hin as [Heq | Hin]; [| destruct (Hnin' Hin)].
    rewrite (an_arrival_of_a_new_identity_extends_the_first_entries ys e Hnin'),
      filter_app. simpl. rewrite Heq, an_identity_equals_itself. simpl.
    rewrite app_nil_r. reflexivity. Qed.
Lemma the_last_entry_after_one_more_arrival : forall b e x,
  last_entry_of (b ++ [e]) x = if eqK (fst e) (fst x) then e else last_entry_of b x.
Proof. intros b e x. unfold last_entry_of. rewrite rev_app_distr. simpl.
  unfold has_ident at 1; simpl. destruct (eqK (fst e) (fst x)); reflexivity. Qed.
Lemma the_collapsed_positions_carry_the_identities_they_stand_for : forall b u,
  idents (map (last_entry_of b) u) = idents u.
Proof. intros b u. unfold idents. rewrite map_map.
  apply map_ext. intros x. exact (the_last_entry_of_an_identity_carries_it b x). Qed.
Lemma the_collapsed_identities_are_the_first_occurrences : forall b,
  idents (collapse b) = idents (first_entries b).
Proof. intros b. unfold collapse.
  exact (the_collapsed_positions_carry_the_identities_they_stand_for b (first_entries b)). Qed.

(** * The collapse is the insert loop *)
(** One more arrival collapses exactly as one more insert: an identity already
    present keeps its position and takes the new representation, a new one is
    appended. *)
Theorem collapsing_one_more_arrival_is_one_more_insert : forall b e,
  collapse (b ++ [e]) = ins (collapse b) e.
Proof. intros b e. unfold collapse.
  assert (Hkeep : forall u : list entry, ~ In (fst e) (idents u) ->
    map (last_entry_of (b ++ [e])) u = map (last_entry_of b) u).
  { intros u Hu. apply map_ext_in. intros x Hx.
    rewrite (the_last_entry_after_one_more_arrival b e x).
    destruct (eqK (fst e) (fst x)) eqn:Hex; [| reflexivity]. exfalso. apply Hu.
    rewrite (proj1 (an_equality_test_that_holds_names_one_identity _ _) Hex).
    unfold idents. apply in_map_iff. exact (ex_intro _ x (conj eq_refl Hx)). }
  destruct (in_dec ident_eq_dec (fst e) (idents b)) as [Hin | Hnin].
  - rewrite (an_arrival_of_a_present_identity_leaves_the_first_entries b e Hin).
    assert (Hfe : In (fst e) (idents (first_entries b)))
      by exact (proj2 (the_first_entries_carry_the_identities_of_the_batch b (fst e)) Hin).
    unfold idents in Hfe. apply in_map_iff in Hfe as [x0 [Hx0 Hinx]].
    apply in_split in Hinx as [p [q Hsplit]].
    assert (Hnd : NoDup (idents (first_entries b)))
      by exact (the_first_entries_carry_each_identity_once b).
    rewrite Hsplit in Hnd. unfold idents in Hnd. rewrite map_app in Hnd. simpl in Hnd.
    assert (Hnp : ~ In (fst e) (idents p)).
    { intros H. rewrite <- Hx0 in H.
      exact (NoDup_remove_2 _ _ _ Hnd (in_or_app _ _ _ (or_introl H))). }
    assert (Hnq : ~ In (fst e) (idents q)).
    { intros H. rewrite <- Hx0 in H.
      exact (NoDup_remove_2 _ _ _ Hnd (in_or_app _ _ _ (or_intror H))). }
    rewrite Hsplit, !map_app. cbn [map].
    rewrite (Hkeep p Hnp), (Hkeep q Hnq),
      (the_last_entry_after_one_more_arrival b e x0), Hx0, an_identity_equals_itself,
      (an_insert_replaces_the_only_entry_of_its_identity
        (map (last_entry_of b) p) (last_entry_of b x0) (map (last_entry_of b) q) e).
    + reflexivity.
    + rewrite (the_collapsed_positions_carry_the_identities_they_stand_for b p). exact Hnp.
    + rewrite (the_last_entry_of_an_identity_carries_it b x0). exact Hx0.
  - assert (Hnf : ~ In (fst e) (idents (first_entries b)))
      by exact (fun H => Hnin
        (proj1 (the_first_entries_carry_the_identities_of_the_batch b (fst e)) H)).
    rewrite (an_arrival_of_a_new_identity_extends_the_first_entries b e Hnin),
      map_app. cbn [map].
    rewrite (the_last_entry_after_one_more_arrival b e e), an_identity_equals_itself,
      (Hkeep (first_entries b) Hnf),
      (an_insert_of_a_new_identity_appends (map (last_entry_of b) (first_entries b)) e).
    + reflexivity.
    + rewrite (the_collapsed_positions_carry_the_identities_they_stand_for b
        (first_entries b)). exact Hnf. Qed.
Lemma collapsing_nothing_yields_nothing : collapse [] = [].
Proof. reflexivity. Qed.
Theorem collapsing_is_the_insert_loop_from_nothing : forall b,
  collapse b = insert_loop [] b.
Proof. unfold insert_loop. induction b using rev_ind; [reflexivity |].
  rewrite fold_left_app. simpl. rewrite <- IHb.
  exact (collapsing_one_more_arrival_is_one_more_insert b x). Qed.
Theorem the_collapsed_batch_carries_each_identity_once : forall b,
  NoDup (idents (collapse b)).
Proof. intros b. rewrite the_collapsed_identities_are_the_first_occurrences.
  exact (the_first_entries_carry_each_identity_once b). Qed.
Theorem a_collapsed_entry_is_the_last_occurrence_of_its_identity : forall b k,
  find (has_ident k) (collapse b) = find (has_ident k) (rev b).
Proof. intros b. induction b using rev_ind; intros k; [reflexivity |].
  rewrite (collapsing_one_more_arrival_is_one_more_insert b x),
    (a_lookup_after_an_insert (collapse b) x k), rev_app_distr. simpl.
  unfold has_ident at 2; simpl.
  destruct (eqK (fst x) k); [reflexivity | exact (IHb k)]. Qed.
Lemma a_batch_of_distinct_identities_collapses_to_itself : forall b,
  NoDup (idents b) -> collapse b = b.
Proof. induction b using rev_ind; intros Hnd; [reflexivity |].
  unfold idents in Hnd. rewrite map_app in Hnd. simpl in Hnd.
  assert (Hnb : NoDup (idents b)).
  { unfold idents. rewrite <- (app_nil_r (map fst b)).
    exact (NoDup_remove_1 _ _ _ Hnd). }
  assert (Hnin : ~ In (fst x) (idents b)).
  { intros H. apply (NoDup_remove_2 _ _ _ Hnd). apply in_or_app. left. exact H. }
  rewrite (collapsing_one_more_arrival_is_one_more_insert b x), (IHb Hnb).
  exact (an_insert_of_a_new_identity_appends b x Hnin). Qed.

(** * Merging a duplicate-free run of candidates into a stored bucket *)
(** The candidate that overwrites a stored entry, and the stored entry itself
    when no candidate matches it. *)
Definition match_for (c : list entry) (o : entry) : entry :=
  match find (has_ident (fst o)) c with Some x => x | None => o end.
(** Whether the bucket holds no entry of this candidate's identity. *)
Definition absent_from (base : list entry) (e : entry) : bool :=
  negb (existsb (has_ident (fst e)) base).
(** Each stored position replaced by its candidate, then the candidates
    matching no stored position, in their own order. *)
Definition merge (base c : list entry) : list entry :=
  map (match_for c) base ++ filter (absent_from base) c.

Lemma the_match_for_a_stored_entry_carries_its_identity : forall c o,
  fst (match_for c o) = fst o.
Proof. intros c o. unfold match_for.
  destruct (find (has_ident (fst o)) c) as [y |] eqn:Hf; [| reflexivity].
  exact (an_entry_that_tests_equal_carries_the_identity _ _ (proj2 (find_some _ _ Hf))). Qed.
Lemma the_merged_positions_carry_the_stored_identities : forall c base,
  idents (map (match_for c) base) = idents base.
Proof. intros c base. unfold idents. rewrite map_map.
  apply map_ext. intros o. exact (the_match_for_a_stored_entry_carries_its_identity c o). Qed.
Lemma the_absence_test_reads_only_the_identity : forall base x e,
  fst x = fst e -> absent_from base x = absent_from base e.
Proof. intros base x e H. unfold absent_from. rewrite H. reflexivity. Qed.
Lemma a_candidate_of_a_stored_identity_is_not_absent : forall base e,
  In (fst e) (idents base) -> absent_from base e = false.
Proof. intros base e Hin. unfold absent_from, idents in *.
  apply in_map_iff in Hin as [o [Ho Hino]]. rewrite (proj2 (existsb_exists _ _)).
  - reflexivity.
  - exists o. split; [exact Hino |]. unfold has_ident. rewrite Ho.
    exact (an_identity_equals_itself (fst e)). Qed.
Lemma a_candidate_of_a_new_identity_is_absent : forall base e,
  ~ In (fst e) (idents base) -> absent_from base e = true.
Proof. intros base e Hnin. unfold absent_from.
  destruct (existsb (has_ident (fst e)) base) eqn:He; [| reflexivity].
  apply existsb_exists in He as [o [Hino Ho]]. exfalso. apply Hnin.
  unfold idents. apply in_map_iff. exists o. split;
  [exact (an_entry_that_tests_equal_carries_the_identity _ _ Ho) | exact Hino]. Qed.
Lemma merging_nothing_leaves_the_bucket : forall base, merge base [] = base.
Proof. intros base. unfold merge. simpl. rewrite app_nil_r.
  induction base as [| o os IH]; simpl; [reflexivity |].
  unfold match_for at 1; simpl. f_equal. exact IH. Qed.
Lemma filtering_out_an_overwriting_candidate : forall base c e,
  absent_from base e = false ->
  filter (absent_from base) (ins c e) = filter (absent_from base) c.
Proof. intros base c e He. induction c as [| x xs IH]; simpl; [rewrite He; reflexivity |].
  destruct (eqK (fst x) (fst e)) eqn:Hx; simpl.
  - rewrite He, (the_absence_test_reads_only_the_identity base x e
      (proj1 (an_equality_test_that_holds_names_one_identity _ _) Hx)), He. reflexivity.
  - destruct (absent_from base x); [rewrite IH; reflexivity | exact IH]. Qed.
Lemma filtering_after_an_insert_of_an_absent_candidate : forall base c e,
  absent_from base e = true ->
  filter (absent_from base) (ins c e) = ins (filter (absent_from base) c) e.
Proof. intros base c e He. induction c as [| x xs IH]; simpl;
  [rewrite He; reflexivity |].
  destruct (eqK (fst x) (fst e)) eqn:Hx; simpl.
  - rewrite He, (the_absence_test_reads_only_the_identity base x e
      (proj1 (an_equality_test_that_holds_names_one_identity _ _) Hx)), He. simpl.
    rewrite Hx. reflexivity.
  - destruct (absent_from base x); [| exact IH]. simpl. rewrite Hx, IH. reflexivity. Qed.

(** One more candidate merges exactly as one more insert. *)
Theorem merging_one_more_candidate_is_one_more_insert : forall base c e,
  NoDup (idents base) -> merge base (ins c e) = ins (merge base c) e.
Proof. intros base c e Hnd. unfold merge.
  assert (Hkeep : forall u : list entry, ~ In (fst e) (idents u) ->
    map (match_for (ins c e)) u = map (match_for c) u).
  { intros u Hu. apply map_ext_in. intros x Hx. unfold match_for.
    rewrite (a_lookup_after_an_insert c e (fst x)).
    destruct (eqK (fst e) (fst x)) eqn:Hex; [| reflexivity]. exfalso. apply Hu.
    rewrite (proj1 (an_equality_test_that_holds_names_one_identity _ _) Hex).
    unfold idents. apply in_map_iff. exact (ex_intro _ x (conj eq_refl Hx)). }
  destruct (in_dec ident_eq_dec (fst e) (idents base)) as [Hin | Hnin].
  - assert (Hmapin : In (fst e) (idents (map (match_for c) base)))
      by (rewrite (the_merged_positions_carry_the_stored_identities c base); exact Hin).
    rewrite (filtering_out_an_overwriting_candidate base c e
      (a_candidate_of_a_stored_identity_is_not_absent base e Hin)),
      (an_insert_of_a_present_identity_lands_in_the_first_part
        (map (match_for c) base) (filter (absent_from base) c) e Hmapin).
    f_equal. assert (Hfe := Hin). unfold idents in Hfe.
    apply in_map_iff in Hfe as [o0 [Ho0 Hino]]. apply in_split in Hino as [p [q Hsplit]].
    rewrite Hsplit in Hnd. unfold idents in Hnd. rewrite map_app in Hnd. cbn [map] in Hnd.
    assert (Hnp : ~ In (fst e) (idents p)).
    { intros H. unfold idents in H. rewrite <- Ho0 in H.
      exact (NoDup_remove_2 _ _ _ Hnd (in_or_app _ _ _ (or_introl H))). }
    assert (Hnq : ~ In (fst e) (idents q)).
    { intros H. unfold idents in H. rewrite <- Ho0 in H.
      exact (NoDup_remove_2 _ _ _ Hnd (in_or_app _ _ _ (or_intror H))). }
    assert (Hmid : match_for (ins c e) o0 = e).
    { unfold match_for. rewrite (a_lookup_after_an_insert c e (fst o0)), Ho0,
        an_identity_equals_itself. reflexivity. }
    rewrite Hsplit, !map_app. cbn [map].
    rewrite (Hkeep p Hnp), (Hkeep q Hnq), Hmid,
      (an_insert_replaces_the_only_entry_of_its_identity
        (map (match_for c) p) (match_for c o0) (map (match_for c) q) e).
    + reflexivity.
    + rewrite (the_merged_positions_carry_the_stored_identities c p). exact Hnp.
    + rewrite (the_match_for_a_stored_entry_carries_its_identity c o0). exact Ho0.
  - rewrite (Hkeep base Hnin),
      (filtering_after_an_insert_of_an_absent_candidate base c e
        (a_candidate_of_a_new_identity_is_absent base e Hnin)),
      (an_insert_of_a_new_identity_lands_in_the_second_part
        (map (match_for c) base) (filter (absent_from base) c) e).
    + reflexivity.
    + rewrite (the_merged_positions_carry_the_stored_identities c base). exact Hnin. Qed.

(** * Two phases read as the loop *)
(** Collapsing a batch and merging the result into a bucket of distinct
    identities leaves exactly what inserting the batch entry by entry leaves. *)
Theorem merging_a_collapsed_batch_is_the_insert_loop : forall base b,
  NoDup (idents base) -> merge base (collapse b) = insert_loop base b.
Proof. intros base b Hnd. unfold insert_loop. induction b using rev_ind.
  - cbn [fold_left]. rewrite collapsing_nothing_yields_nothing.
    exact (merging_nothing_leaves_the_bucket base).
  - rewrite fold_left_app. cbn [fold_left]. rewrite <- IHb,
      (collapsing_one_more_arrival_is_one_more_insert b x).
    exact (merging_one_more_candidate_is_one_more_insert base (collapse b) x Hnd). Qed.
(** A whole-map rebuild: preparing a duplicate-free seed followed by the
    arriving pairs, by first position and last representation, is the sequence
    of inserts of those pairs over the seed. *)
Theorem preparing_a_seeded_batch_is_the_insert_loop : forall seed incoming,
  NoDup (idents seed) -> collapse (seed ++ incoming) = insert_loop seed incoming.
Proof. intros seed incoming Hnd.
  assert (Hseed : fold_left ins seed [] = seed).
  { pose proof (collapsing_is_the_insert_loop_from_nothing seed) as Hs.
    unfold insert_loop in Hs. rewrite <- Hs.
    exact (a_batch_of_distinct_identities_collapses_to_itself seed Hnd). }
  rewrite (collapsing_is_the_insert_loop_from_nothing (seed ++ incoming)).
  unfold insert_loop. rewrite fold_left_app, Hseed. reflexivity. Qed.

End Bucket.

End BucketOrder.
