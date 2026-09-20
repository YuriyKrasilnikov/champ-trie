(** BucketOrderPaths.v — every path that fills a full-hash collision bucket
    leaves it as the sequence of inserts leaves it.

    Modelled: entries and the insert loop of BucketOrder.v, together with a
    route hash carrying each identity to a hash value, a decidable equality on
    hash values and a strict total order on them standing for the order the
    trie places them in. A map is observed as the family of its buckets: for
    each hash value, the entries whose identity routes to it, in stored order.
    An ordering of a batch is specified, not implemented: a permutation of the
    entries paired with their arrival positions, sorted under the route hash
    with the arrival position breaking its ties, read back as entries.

    The paths: a bucket already stored met by a prepared run of candidates, a
    position holding nothing, and a position holding one entry that the batch
    splits. The walk that pulls each match to the front of the candidates is
    given here too, with the partition it produces.

    Out of scope: the fragment tree and the node shapes, the aggregate hash,
    the arenas and the checkpoints, and every failure path — no operation here
    can fail. Ways of filling a bucket that do not agree with the sequence of
    inserts are the subject of BucketOrderVariants.v. *)
From Stdlib Require Import Arith Lia List Bool Permutation Sorting.Sorted.
Import ListNotations.
From ChampMemory Require Import BucketOrder.

Module BucketOrderPaths.

Section Paths.

Variable K : Type.
Variable R : Type.
Variable eqK : K -> K -> bool.
Hypothesis eqK_spec : forall a b : K, reflect (a = b) (eqK a b).
Variable Hash : Type.
Variable route : K -> Hash.
Variable eqH : Hash -> Hash -> bool.
Hypothesis eqH_spec : forall a b : Hash, reflect (a = b) (eqH a b).
Variable before : Hash -> Hash -> Prop.
Hypothesis before_trans : forall a b c, before a b -> before b c -> before a c.
Hypothesis before_irrefl : forall a, ~ before a a.

Local Abbreviation entry := (K * R)%type.
Local Abbreviation idents := (BucketOrder.idents K R).
Local Abbreviation has_ident := (BucketOrder.has_ident K R eqK).
Local Abbreviation ins := (BucketOrder.ins K R eqK).
Local Abbreviation insert_loop := (BucketOrder.insert_loop K R eqK).
Local Abbreviation collapse := (BucketOrder.collapse K R eqK).
Local Abbreviation merge := (BucketOrder.merge K R eqK).
Local Abbreviation match_for := (BucketOrder.match_for K R eqK).
Local Abbreviation absent_from := (BucketOrder.absent_from K R eqK).

(** * List facts the paths rest on *)
Lemma a_permutation_survives_a_filter : forall (A : Type) (f : A -> bool) l l',
  Permutation l l' -> Permutation (filter f l) (filter f l').
Proof. intros A f l l' Hp. induction Hp; simpl.
  - constructor.
  - destruct (f x); [constructor; exact IHHp | exact IHHp].
  - destruct (f x); destruct (f y); try apply perm_swap; apply Permutation_refl.
  - exact (perm_trans IHHp1 IHHp2). Qed.
Lemma a_sorted_list_stays_sorted_under_a_filter :
  forall (A : Type) (Rl : A -> A -> Prop) (f : A -> bool) l,
  StronglySorted Rl l -> StronglySorted Rl (filter f l).
Proof. intros A Rl f. induction l as [| a t IH]; intros Hss; simpl; [constructor |].
  apply StronglySorted_inv in Hss as [Hss Hall]. destruct (f a); [| exact (IH Hss)].
  constructor; [exact (IH Hss) |]. rewrite Forall_forall in Hall |- *.
  intros v Hv. apply filter_In in Hv as [Hv _]. exact (Hall v Hv). Qed.
Lemma a_strictly_sorted_permutation_of_a_list_is_unique :
  forall (A : Type) (Rl : A -> A -> Prop),
  (forall a b c, Rl a b -> Rl b c -> Rl a c) -> (forall a, ~ Rl a a) ->
  forall l1 l2, Permutation l1 l2 ->
    StronglySorted Rl l1 -> StronglySorted Rl l2 -> l1 = l2.
Proof. intros A Rl Htr Hir. induction l1 as [| a t1 IH]; intros l2 Hp Hs1 Hs2.
  - exact (eq_sym (Permutation_nil Hp)).
  - destruct l2 as [| b t2];
      [destruct (Permutation_nil_cons (Permutation_sym Hp)) |].
    apply StronglySorted_inv in Hs1 as [Hs1 Hall1].
    apply StronglySorted_inv in Hs2 as [Hs2 Hall2].
    assert (Hab : a = b).
    { destruct (Permutation_in a Hp (in_eq a t1)) as [Heq | Hin2];
        [exact (eq_sym Heq) |].
      destruct (Permutation_in b (Permutation_sym Hp) (in_eq b t2)) as [Heq | Hin1];
        [exact Heq |].
      rewrite Forall_forall in Hall1, Hall2.
      destruct (Hir a (Htr a b a (Hall1 b Hin1) (Hall2 a Hin2))). }
    subst b. f_equal. exact (IH t2 (Permutation_cons_inv Hp) Hs1 Hs2). Qed.
Lemma reading_the_first_components_of_a_filter :
  forall (A B : Type) (p : A -> bool) (l : list (A * B)),
  map fst (filter (fun u => p (fst u)) l) = filter p (map fst l).
Proof. intros A B p. induction l as [| u t IH]; simpl; [reflexivity |].
  destruct (p (fst u)); simpl; [f_equal |]; exact IH. Qed.

(** * The buckets a map is observed as *)
(** Whether an entry's identity routes to this hash value. *)
Definition in_class (x : Hash) (e : entry) : bool := eqH (route (fst e)) x.
(** The entries routing to one hash value, in their order. *)
Definition bucket (x : Hash) (l : list entry) : list entry := filter (in_class x) l.

Lemma an_entry_of_a_class_routes_there : forall x e,
  in_class x e = true -> route (fst e) = x.
Proof. intros x e Hc. unfold in_class in Hc.
  destruct (eqH_spec (route (fst e)) x) as [Heq | Hne];
  [exact Heq | discriminate]. Qed.
Lemma entries_of_one_identity_share_a_class : forall x e1 e2,
  fst e1 = fst e2 -> in_class x e1 = in_class x e2.
Proof. intros x e1 e2 Hid. unfold in_class. rewrite Hid. reflexivity. Qed.
Lemma an_empty_batch_has_an_empty_bucket : forall x, bucket x [] = [].
Proof. reflexivity. Qed.
Lemma a_bucket_of_distinct_identities_keeps_them_distinct : forall x l,
  NoDup (idents l) -> NoDup (idents (bucket x l)).
Proof. intros x l Hnd.
  exact (BucketOrder.the_identities_of_a_filtered_list_stay_distinct
    K R (in_class x) l Hnd). Qed.

(** * The classes do not interfere *)
Lemma the_bucket_of_one_more_arrival : forall x e l,
  bucket x (e :: l) = if in_class x e then e :: bucket x l else bucket x l.
Proof. intros x e l. unfold bucket. cbn [filter].
  destruct (in_class x e); reflexivity. Qed.
Lemma the_bucket_of_an_insert_is_the_insert_into_the_bucket : forall x l e,
  bucket x (ins l e) =
    if in_class x e then ins (bucket x l) e else bucket x l.
Proof. intros x. induction l as [| y ys IH]; intros e; cbn [BucketOrder.ins].
  - unfold bucket. cbn [filter]. destruct (in_class x e); reflexivity.
  - destruct (eqK (fst y) (fst e)) eqn:Hy.
    + assert (Hcls : in_class x y = in_class x e).
      { apply entries_of_one_identity_share_a_class.
        exact (proj1 (BucketOrder.an_equality_test_that_holds_names_one_identity
          K eqK eqK_spec _ _) Hy). }
      unfold bucket; cbn [filter]; rewrite Hcls.
      destruct (in_class x e); cbn [BucketOrder.ins]; [rewrite Hy |]; reflexivity.
    + unfold bucket in *; cbn [filter]. rewrite IH.
      destruct (in_class x y); destruct (in_class x e);
        cbn [BucketOrder.ins]; try rewrite Hy; reflexivity. Qed.
(** For every hash value, the bucket of a sequence of inserts is the sequence
    of inserts of that class's own entries over that class's own bucket. *)
Theorem the_bucket_of_an_insert_loop_is_the_insert_loop_of_the_bucket :
  forall x b base,
  bucket x (insert_loop base b) = insert_loop (bucket x base) (bucket x b).
Proof. intros x. unfold BucketOrder.insert_loop.
  induction b as [| e es IH]; intros base; cbn [fold_left]; [reflexivity |].
  rewrite (IH (ins base e)), the_bucket_of_an_insert_is_the_insert_into_the_bucket,
    the_bucket_of_one_more_arrival.
  destruct (in_class x e); cbn [fold_left]; reflexivity. Qed.
Corollary the_bucket_of_a_collapsed_batch_is_the_collapse_of_the_bucket :
  forall x b, bucket x (collapse b) = collapse (bucket x b).
Proof. intros x b.
  rewrite (BucketOrder.collapsing_is_the_insert_loop_from_nothing K R eqK eqK_spec b),
    (the_bucket_of_an_insert_loop_is_the_insert_loop_of_the_bucket x b []),
    an_empty_batch_has_an_empty_bucket.
  exact (eq_sym (BucketOrder.collapsing_is_the_insert_loop_from_nothing K R eqK
    eqK_spec (bucket x b))). Qed.

(** * Ordering a batch by route hash, ties in arrival order *)
(** The batch with each entry's arrival position beside it. *)
Definition with_arrivals (b : list entry) : list (entry * nat) :=
  combine b (seq 0 (length b)).
(** The packed key's strict order: the route hash first, the arrival position
    breaking its ties. *)
Definition packed_before (u v : entry * nat) : Prop :=
  before (route (fst (fst u))) (route (fst (fst v))) \/
  (route (fst (fst u)) = route (fst (fst v)) /\ snd u < snd v).
(** An ordering of the batch: a permutation of the packed keys sorted under
    that order, read back as entries. *)
Definition orders_the_batch (b out : list entry) : Prop :=
  exists t, Permutation (with_arrivals b) t /\ Sorted packed_before t /\
    out = map fst t.

Lemma the_packed_order_is_transitive : forall u v w,
  packed_before u v -> packed_before v w -> packed_before u w.
Proof. intros u v w [H1 | [H1 H1']] [H2 | [H2 H2']]; unfold packed_before.
  - left. exact (before_trans _ _ _ H1 H2).
  - left. rewrite <- H2. exact H1.
  - left. rewrite H1. exact H2.
  - right. split; [rewrite H1; exact H2 | lia]. Qed.
Lemma the_packed_order_is_irreflexive : forall u, ~ packed_before u u.
Proof. intros u [H | [_ H]]; [exact (before_irrefl _ H) | lia]. Qed.
Lemma the_packed_order_within_one_class_is_the_arrival_order : forall x u v,
  in_class x (fst u) = true -> in_class x (fst v) = true ->
  packed_before u v -> snd u < snd v.
Proof. intros x u v Hu Hv Hp. unfold packed_before in Hp.
  rewrite (an_entry_of_a_class_routes_there x (fst u) Hu),
    (an_entry_of_a_class_routes_there x (fst v) Hv) in Hp.
  destruct Hp as [H | [_ H]]; [destruct (before_irrefl x H) | exact H]. Qed.
Lemma a_class_run_of_an_ordering_is_sorted_by_arrival : forall x t,
  StronglySorted packed_before t ->
  StronglySorted (fun u v : entry * nat => snd u < snd v)
    (filter (fun u => in_class x (fst u)) t).
Proof. intros x. induction t as [| a t IH]; intros Hss; simpl; [constructor |].
  apply StronglySorted_inv in Hss as [Hss Hall].
  destruct (in_class x (fst a)) eqn:Ha; [| exact (IH Hss)].
  constructor; [exact (IH Hss) |]. rewrite Forall_forall in Hall |- *.
  intros v Hv. apply filter_In in Hv as [Hin Hv].
  exact (the_packed_order_within_one_class_is_the_arrival_order x a v Ha Hv
    (Hall v Hin)). Qed.
Lemma the_arrivals_read_back_as_the_batch : forall b, map fst (with_arrivals b) = b.
Proof. intros b. unfold with_arrivals.
  assert (Hgen : forall (l : list entry) (n : nat),
    map fst (combine l (seq n (length l))) = l).
  { induction l as [| y ys IH]; intros n; simpl; [reflexivity | f_equal; exact (IH (S n))]. }
  exact (Hgen b 0). Qed.
Lemma the_arrivals_climb : forall b,
  StronglySorted (fun u v : entry * nat => snd u < snd v) (with_arrivals b).
Proof. intros b. unfold with_arrivals.
  assert (Hgen : forall (l : list entry) (n : nat),
    StronglySorted (fun u v : entry * nat => snd u < snd v)
      (combine l (seq n (length l)))).
  { induction l as [| y ys IH]; intros n; simpl; [constructor |].
    constructor; [exact (IH (S n)) |]. apply Forall_forall. intros v Hv.
    destruct v as [ev iv]. cbn [snd]. apply in_combine_r in Hv.
    apply in_seq in Hv. lia. }
  exact (Hgen b 0). Qed.

(** Any permutation of the packed keys that is sorted under their strict order
    is the one arrival-stable ordering: a strictly sorted permutation of
    pairwise distinct keys is unique, so a sort that is free to move tied items
    past each other still cannot, once the arrival position is packed into the
    key it sorts. *)
Theorem two_permutations_sorted_by_the_packed_key_are_the_same : forall b t1 t2,
  Permutation (with_arrivals b) t1 -> Sorted packed_before t1 ->
  Permutation (with_arrivals b) t2 -> Sorted packed_before t2 -> t1 = t2.
Proof. intros b t1 t2 Hp1 Hs1 Hp2 Hs2.
  exact (a_strictly_sorted_permutation_of_a_list_is_unique _ packed_before
    the_packed_order_is_transitive the_packed_order_is_irreflexive t1 t2
    (perm_trans (Permutation_sym Hp1) Hp2)
    (Sorted_StronglySorted the_packed_order_is_transitive Hs1)
    (Sorted_StronglySorted the_packed_order_is_transitive Hs2)). Qed.
Corollary an_ordering_of_a_batch_is_unique : forall b out1 out2,
  orders_the_batch b out1 -> orders_the_batch b out2 -> out1 = out2.
Proof. intros b out1 out2 [t1 [Hp1 [Hs1 He1]]] [t2 [Hp2 [Hs2 He2]]].
  rewrite He1, He2,
    (two_permutations_sorted_by_the_packed_key_are_the_same b t1 t2 Hp1 Hs1 Hp2 Hs2).
  reflexivity. Qed.
(** Sorting by the route hash alone does not determine the order: as soon as
    two entries share a hash value, both orders of them are sorted by it. *)
Example sorting_by_the_route_hash_alone_leaves_two_orders : forall e1 e2 : entry,
  route (fst e1) = route (fst e2) -> e1 <> e2 ->
  Sorted (fun a b => ~ before (route (fst b)) (route (fst a))) [e1; e2] /\
  Sorted (fun a b => ~ before (route (fst b)) (route (fst a))) [e2; e1] /\
  Permutation [e1; e2] [e2; e1] /\ [e1; e2] <> [e2; e1].
Proof. intros e1 e2 Hr Hne. split; [| split; [| split]].
  - constructor; [constructor; [constructor | constructor] |].
    constructor. rewrite Hr. exact (before_irrefl _).
  - constructor; [constructor; [constructor | constructor] |].
    constructor. rewrite Hr. exact (before_irrefl _).
  - apply perm_swap.
  - intros Hcontra. injection Hcontra. intros _ Heq. exact (Hne Heq). Qed.

(** Every entry of one class keeps, in the ordered batch, the place it had
    among the entries of that class as the batch arrived. *)
Theorem the_class_run_of_an_ordered_batch_is_its_arrival_order : forall b out x,
  orders_the_batch b out -> bucket x out = bucket x b.
Proof. intros b out x [t [Hp [Hs He]]].
  assert (Hfilter : filter (fun u => in_class x (fst u)) t =
    filter (fun u => in_class x (fst u)) (with_arrivals b)).
  { apply (a_strictly_sorted_permutation_of_a_list_is_unique _
      (fun u v : entry * nat => snd u < snd v)
      (fun a b0 c H1 H2 => Nat.lt_trans _ _ _ H1 H2) (fun a => Nat.lt_irrefl (snd a))).
    - exact (a_permutation_survives_a_filter _ _ t (with_arrivals b)
        (Permutation_sym Hp)).
    - exact (a_class_run_of_an_ordering_is_sorted_by_arrival x t
        (Sorted_StronglySorted the_packed_order_is_transitive Hs)).
    - exact (a_sorted_list_stays_sorted_under_a_filter _ _ _ (with_arrivals b)
        (the_arrivals_climb b)). }
  unfold bucket. rewrite He, <- (reading_the_first_components_of_a_filter _ _
    (in_class x) t), Hfilter, (reading_the_first_components_of_a_filter _ _
    (in_class x) (with_arrivals b)), the_arrivals_read_back_as_the_batch.
  reflexivity. Qed.

(** * Every path leaves the bucket the loop leaves *)
(** Ordering a batch, collapsing it and merging the class's own run into the
    class's own bucket yields exactly the bucket a sequence of inserts of the
    batch leaves. *)
Theorem the_prepared_bucket_is_the_bucket_the_insert_loop_leaves :
  forall base b out x, NoDup (idents base) -> orders_the_batch b out ->
  merge (bucket x base) (bucket x (collapse out)) = bucket x (insert_loop base b).
Proof. intros base b out x Hnd Hord.
  rewrite the_bucket_of_a_collapsed_batch_is_the_collapse_of_the_bucket,
    (the_class_run_of_an_ordered_batch_is_its_arrival_order b out x Hord),
    (BucketOrder.merging_a_collapsed_batch_is_the_insert_loop K R eqK eqK_spec
      (bucket x base) (bucket x b) (a_bucket_of_distinct_identities_keeps_them_distinct
        x base Hnd)).
  exact (eq_sym (the_bucket_of_an_insert_loop_is_the_insert_loop_of_the_bucket
    x b base)). Qed.
Lemma merging_into_an_empty_bucket_keeps_the_candidates : forall c, merge [] c = c.
Proof. intros c. unfold BucketOrder.merge. cbn [map app].
  apply BucketOrder.a_test_that_keeps_everything_filters_nothing_out.
  intros z. exact (BucketOrder.a_candidate_of_a_new_identity_is_absent K R eqK
    eqK_spec [] z (fun H => H)). Qed.
(** A position that held nothing: the bucket is the class's own collapsed
    run. *)
Corollary a_position_that_held_nothing_takes_the_collapsed_run :
  forall base b out x, NoDup (idents base) -> orders_the_batch b out ->
  bucket x base = [] -> bucket x (insert_loop base b) = bucket x (collapse out).
Proof. intros base b out x Hnd Hord Hempty.
  rewrite <- (the_prepared_bucket_is_the_bucket_the_insert_loop_leaves
    base b out x Hnd Hord), Hempty.
  exact (merging_into_an_empty_bucket_keeps_the_candidates _). Qed.
(** A position that held one entry: that entry stays in front of every
    incoming key it collides with, carrying the new representation when the
    batch names it. *)
Corollary a_position_that_held_one_entry_keeps_it_in_front :
  forall base b out x o, NoDup (idents base) -> orders_the_batch b out ->
  bucket x base = [o] ->
  bucket x (insert_loop base b) =
    match_for (bucket x (collapse out)) o
      :: filter (absent_from [o]) (bucket x (collapse out)).
Proof. intros base b out x o Hnd Hord Hone.
  rewrite <- (the_prepared_bucket_is_the_bucket_the_insert_loop_leaves
    base b out x Hnd Hord), Hone. reflexivity. Qed.

(** * The walk that pulls each match to the front of the candidates *)
(** Takes the first candidate of identity [k] out, leaving the rest in their
    own order. *)
Fixpoint pull (k : K) (c : list entry) : option (entry * list entry) :=
  match c with
  | [] => None
  | x :: xs =>
      if has_ident k x then Some (x, xs)
      else match pull k xs with
           | Some (y, ys) => Some (y, x :: ys)
           | None => None
           end
  end.
(** Walks the stored positions in order, pulling each one's candidate to the
    front: the matches in stored-position order, and what is left of the
    candidates. *)
Fixpoint partition_matches (base c : list entry) : list entry * list entry :=
  match base with
  | [] => ([], c)
  | o :: os =>
      match pull (fst o) c with
      | Some (m, c') => let p := partition_matches os c' in (m :: fst p, snd p)
      | None => partition_matches os c
      end
  end.

Lemma pulling_nothing_means_the_identity_is_absent : forall c k,
  pull k c = None -> ~ In k (idents c).
Proof. induction c as [| x xs IH]; intros k Hp; simpl; [intros [] |].
  cbn [pull] in Hp. destruct (has_ident k x) eqn:Hx; [discriminate |].
  destruct (pull k xs) as [[y ys] |] eqn:Hxs; [discriminate |].
  intros [Heq | Hin]; [| exact (IH k Hxs Hin)].
  unfold BucketOrder.has_ident in Hx. rewrite Heq,
    (BucketOrder.an_identity_equals_itself K eqK eqK_spec) in Hx. discriminate. Qed.
Lemma pulling_a_match_takes_out_the_only_entry_of_its_identity : forall c k m c',
  NoDup (idents c) -> pull k c = Some (m, c') ->
  find (has_ident k) c = Some m /\
  c' = filter (fun x => negb (has_ident k x)) c.
Proof. induction c as [| x xs IH]; intros k m c' Hnd Hp; [discriminate |].
  cbn [pull] in Hp. unfold idents in Hnd; cbn [map] in Hnd.
  inversion Hnd as [| z zs Hnin Hrest]; subst.
  destruct (has_ident k x) eqn:Hx.
  - injection Hp as Hm Hc'. rewrite <- Hm, <- Hc'.
    rewrite (BucketOrder.an_entry_that_tests_equal_carries_the_identity
      K R eqK eqK_spec k x Hx) in Hnin. split.
    + rewrite (BucketOrder.the_lookup_of_a_longer_list K R eqK k x xs).
      unfold BucketOrder.has_ident in Hx. rewrite Hx. reflexivity.
    + cbn [filter]. rewrite Hx. cbn [negb].
      exact (eq_sym (BucketOrder.a_list_without_the_identity_is_its_own_filter
        K R eqK eqK_spec k xs Hnin)).
  - destruct (pull k xs) as [[y ys] |] eqn:Hxs; [| discriminate].
    injection Hp as Hm Hc'. rewrite <- Hm, <- Hc'.
    destruct (IH k y ys Hrest Hxs) as [Hfind Hfilter]. split.
    + rewrite (BucketOrder.the_lookup_of_a_longer_list K R eqK k x xs).
      unfold BucketOrder.has_ident in Hx. rewrite Hx. exact Hfind.
    + cbn [filter]. rewrite Hx. cbn [negb]. f_equal. exact Hfilter. Qed.
Lemma the_absence_from_a_longer_bucket : forall o os e,
  absent_from (o :: os) e = negb (has_ident (fst o) e) && absent_from os e.
Proof. intros o os e. unfold BucketOrder.absent_from, BucketOrder.has_ident.
  cbn [existsb].
  rewrite (BucketOrder.the_equality_test_reads_the_same_both_ways K eqK eqK_spec
    (fst o) (fst e)).
  destruct (eqK (fst e) (fst o)); reflexivity. Qed.
Lemma a_candidate_list_without_one_identity_answers_the_same : forall k k0 c,
  k <> k0 ->
  find (has_ident k) (filter (fun x => negb (has_ident k0 x)) c) =
  find (has_ident k) c.
Proof. intros k k0. induction c as [| x xs IH]; intros Hne; [reflexivity |].
  cbn [filter]. destruct (has_ident k0 x) eqn:Hx0; cbn [negb].
  - rewrite (BucketOrder.the_lookup_of_a_longer_list K R eqK k x xs), IH;
      [| exact Hne].
    destruct (eqK (fst x) k) eqn:Hxk; [| reflexivity]. exfalso. apply Hne.
    rewrite <- (BucketOrder.an_entry_that_tests_equal_carries_the_identity
      K R eqK eqK_spec k x Hxk).
    exact (BucketOrder.an_entry_that_tests_equal_carries_the_identity
      K R eqK eqK_spec k0 x Hx0).
  - rewrite !(BucketOrder.the_lookup_of_a_longer_list K R eqK k x).
    destruct (eqK (fst x) k); [reflexivity | exact (IH Hne)]. Qed.

(** What is left of the candidates after the walk is exactly the candidates
    the bucket does not already hold, in the order they arrived in. *)
Theorem the_remainder_of_the_walk_is_the_candidates_the_bucket_lacks :
  forall base c, NoDup (idents base) -> NoDup (idents c) ->
  snd (partition_matches base c) = filter (absent_from base) c.
Proof. induction base as [| o os IH]; intros c Hnb Hnc; cbn [partition_matches].
  - cbn [snd]. exact (eq_sym
      (BucketOrder.a_test_that_keeps_everything_filters_nothing_out K R _ c
        (fun z => BucketOrder.a_candidate_of_a_new_identity_is_absent K R eqK
          eqK_spec [] z (fun H => H)))).
  - unfold idents in Hnb; cbn [map] in Hnb.
    inversion Hnb as [| z zs Hnin Hrest]; subst.
    assert (Hsplit : forall (u : list entry),
      filter (absent_from (o :: os)) u =
      filter (absent_from os) (filter (fun x => negb (has_ident (fst o) x)) u)).
    { induction u as [| y ys IHu]; cbn [filter]; [reflexivity |].
      rewrite (the_absence_from_a_longer_bucket o os y).
      destruct (negb (has_ident (fst o) y)) eqn:Hy; cbn [andb filter].
      - destruct (absent_from os y); [f_equal |]; exact IHu.
      - exact IHu. }
    destruct (pull (fst o) c) as [[m c'] |] eqn:Hp; cbn [snd].
    + destruct (pulling_a_match_takes_out_the_only_entry_of_its_identity
        c (fst o) m c' Hnc Hp) as [_ Hc'].
      assert (Hnc' : NoDup (idents c')).
      { rewrite Hc'. exact (BucketOrder.the_identities_of_a_filtered_list_stay_distinct
          K R _ c Hnc). }
      rewrite (IH c' Hrest Hnc'), Hsplit, Hc'. reflexivity.
    + rewrite (IH c Hrest Hnc), Hsplit,
        (BucketOrder.a_list_without_the_identity_is_its_own_filter K R eqK eqK_spec
          (fst o) c (pulling_nothing_means_the_identity_is_absent c (fst o) Hp)).
      reflexivity. Qed.
Lemma the_search_and_the_test_agree : forall (f : entry -> bool) l,
  existsb f l = match find f l with Some _ => true | None => false end.
Proof. intros f. induction l as [| x xs IH]; cbn [existsb find]; [reflexivity |].
  destruct (f x); [reflexivity | exact IH]. Qed.
(** The matches come out in stored-position order: the walk yields the
    candidate of every stored position the batch names, in that position's own
    order. *)
Theorem the_matches_come_out_in_stored_position_order : forall base c,
  NoDup (idents base) -> NoDup (idents c) ->
  fst (partition_matches base c) =
    map (match_for c) (filter (fun o => negb (absent_from c o)) base).
Proof. induction base as [| o os IH]; intros c Hnb Hnc; cbn [partition_matches];
  [reflexivity |].
  unfold idents in Hnb; cbn [map] in Hnb.
  inversion Hnb as [| z zs Hnin Hrest]; subst.
  assert (Hother : forall o' : entry, In o' os -> fst o' <> fst o).
  { intros o' Hin Heq. apply Hnin. rewrite <- Heq. exact (in_map fst os o' Hin). }
  destruct (pull (fst o) c) as [[m c'] |] eqn:Hp; cbn [fst filter].
  - destruct (pulling_a_match_takes_out_the_only_entry_of_its_identity
      c (fst o) m c' Hnc Hp) as [Hfind Hc'].
    assert (Hnc' : NoDup (idents c')).
    { rewrite Hc'. exact (BucketOrder.the_identities_of_a_filtered_list_stay_distinct
        K R _ c Hnc). }
    assert (Hsame : forall o' : entry, In o' os ->
      find (has_ident (fst o')) c' = find (has_ident (fst o')) c).
    { intros o' Hin. rewrite Hc'.
      exact (a_candidate_list_without_one_identity_answers_the_same
        (fst o') (fst o) c (Hother o' Hin)). }
    assert (Hpresent : negb (absent_from c o) = true).
    { unfold BucketOrder.absent_from. rewrite the_search_and_the_test_agree, Hfind.
      reflexivity. }
    assert (Hm : match_for c o = m).
    { unfold BucketOrder.match_for. rewrite Hfind. reflexivity. }
    rewrite Hpresent. cbn [map]. rewrite Hm. f_equal.
    rewrite (IH c' Hrest Hnc'),
      (filter_ext_in (fun o' => negb (absent_from c' o'))
        (fun o' => negb (absent_from c o')) os).
    + apply map_ext_in. intros o' Hin. apply filter_In in Hin as [Hin _].
      unfold BucketOrder.match_for. rewrite (Hsame o' Hin). reflexivity.
    + intros o' Hin. unfold BucketOrder.absent_from.
      rewrite !the_search_and_the_test_agree, (Hsame o' Hin). reflexivity.
  - assert (Habsent : negb (absent_from c o) = false).
    { unfold BucketOrder.absent_from. rewrite the_search_and_the_test_agree.
      destruct (find (has_ident (fst o)) c) as [y |] eqn:Hf; [| reflexivity].
      exfalso. apply (pulling_nothing_means_the_identity_is_absent c (fst o) Hp).
      unfold idents.
      rewrite <- (BucketOrder.an_entry_that_tests_equal_carries_the_identity
        K R eqK eqK_spec (fst o) y (proj2 (find_some _ _ Hf))).
      exact (in_map fst c y (proj1 (find_some _ _ Hf))). }
    rewrite Habsent. exact (IH c Hrest Hnc). Qed.
(** The whole block the walk rebuilds — every stored position replaced by its
    candidate, then the remainder — is the merge. *)
Corollary the_block_the_walk_rebuilds_is_the_merge : forall base c,
  NoDup (idents base) -> NoDup (idents c) ->
  map (match_for c) base ++ snd (partition_matches base c) = merge base c.
Proof. intros base c Hnb Hnc. unfold BucketOrder.merge.
  rewrite (the_remainder_of_the_walk_is_the_candidates_the_bucket_lacks
    base c Hnb Hnc). reflexivity. Qed.

End Paths.

(** * The readings the ordering asks for are satisfiable *)
(** Hash values as plain numbers, their equality as a decidable test, and the
    trie order as the strict order on numbers. *)
Module HashValuesAsNumbers.
Example the_equality_of_two_hash_values_decides :
  forall a b : nat, reflect (a = b) (Nat.eqb a b).
Proof. exact Nat.eqb_spec. Qed.
Example the_trie_order_on_numbers_is_a_strict_order :
  (forall a b c : nat, a < b -> b < c -> a < c) /\ (forall a : nat, ~ a < a).
Proof. split; [intros a b c Hab Hbc; lia | intros a Ha; lia]. Qed.
End HashValuesAsNumbers.

End BucketOrderPaths.
