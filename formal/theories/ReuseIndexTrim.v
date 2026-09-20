(** ReuseIndexTrim.v — dropping every live-history record that names a slot at
    or beyond a length.

    Modelled: the table, the index and the gapped set of ReuseIndex.v, and the
    walk that takes the largest handle out while that handle's slot is at or
    beyond the length. Because the table is kept in handle order and a handle
    is ordered slot first, the records naming a slot at or beyond a length are
    exactly a suffix of it, so the walk stops at the first handle below the
    length and what it leaves is exactly the records below it. The walk is
    given a step count, and every statement about it is read at a count at
    least as large as the table it starts from.

    Out of scope: everything ReuseIndex.v puts out of scope, and the
    truncation this run of the walk accompanies — the length enters only as a
    number the slots are compared against. *)
From Stdlib Require Import Arith Lia List Bool Setoid Sorting.Sorted.
Import ListNotations.
From ChampMemory Require Import ReuseIndex.
Import ReuseIndex.

Module ReuseIndexTrim.

(** * The walk *)
(** The largest handle the table holds. *)
Definition last_key (t : list record) : option (nat * nat) :=
  match rev t with [] => None | r :: _ => Some (rc_probe r) end.
(** Whether a record names a slot below the length. *)
Definition below (len : nat) (r : record) : bool := fst (rc_probe r) <? len.
(** Takes the largest handle out while its slot is at or beyond [len]. *)
Fixpoint drop_live_above (len steps : nat) (s : state) : state :=
  match steps with
  | 0 => s
  | S steps' =>
      match last_key (st_table s) with
      | Some p =>
          if len <=? fst p then drop_live_above len steps' (live_history_remove p s)
          else s
      | None => s
      end
  end.
Definition drop_above (len : nat) (s : state) : state :=
  drop_live_above len (length (st_table s)) s.

(** * Filters that keep everything or nothing *)
Lemma a_test_that_fails_everywhere_keeps_nothing :
  forall (A : Type) (f : A -> bool) (l : list A),
  (forall x, In x l -> f x = false) -> filter f l = [].
Proof. intros A f. induction l as [| x xs IH]; intros Hf; cbn [filter];
  [reflexivity |]. rewrite (Hf x (or_introl eq_refl)).
  exact (IH (fun y Hy => Hf y (or_intror Hy))). Qed.
Lemma a_test_that_holds_everywhere_keeps_everything :
  forall (A : Type) (f : A -> bool) (l : list A),
  (forall x, In x l -> f x = true) -> filter f l = l.
Proof. intros A f. induction l as [| x xs IH]; intros Hf; cbn [filter];
  [reflexivity |]. rewrite (Hf x (or_introl eq_refl)). f_equal.
  exact (IH (fun y Hy => Hf y (or_intror Hy))). Qed.

(** * The largest handle *)
Lemma a_table_with_no_largest_handle_is_empty : forall t,
  last_key t = None -> t = [].
Proof. intros t Hlk. unfold last_key in Hlk.
  destruct (rev t) as [| r rest] eqn:Hrev; [| discriminate].
  rewrite <- (rev_involutive t), Hrev. reflexivity. Qed.
Lemma the_largest_handle_names_a_record : forall t p,
  last_key t = Some p -> exists r, In r t /\ rc_probe r = p.
Proof. intros t p Hlk. unfold last_key in Hlk.
  destruct (rev t) as [| rl rest] eqn:Hrev; [discriminate |].
  injection Hlk as Hp. exists rl. split; [| exact Hp].
  apply (proj2 (in_rev t rl)). rewrite Hrev. left. reflexivity. Qed.
Lemma a_sorted_list_puts_its_last_element_above_the_rest :
  forall (A : Type) (Rl : A -> A -> Prop) (l : list A) (a : A),
  StronglySorted Rl (l ++ [a]) -> Forall (fun x => Rl x a) l.
Proof. intros A Rl. induction l as [| x xs IH]; intros a Hss; [constructor |].
  cbn [app] in Hss. apply StronglySorted_inv in Hss as [Hss Hall].
  constructor; [| exact (IH a Hss)]. rewrite Forall_forall in Hall.
  exact (Hall a (in_or_app xs [a] a (or_intror (in_eq a [])))). Qed.
Lemma the_largest_handle_names_the_largest_slot : forall t p,
  well_ordered t -> last_key t = Some p ->
  forall r, In r t -> fst (rc_probe r) <= fst p.
Proof. intros t p Hwo Hlk r Hin. unfold last_key in Hlk.
  destruct (rev t) as [| rl rest] eqn:Hrev; [discriminate |].
  injection Hlk as Hp.
  assert (Ht : t = rev rest ++ [rl]).
  { rewrite <- (rev_involutive t), Hrev. reflexivity. }
  rewrite Ht in Hin, Hwo. unfold well_ordered, keys in Hwo.
  rewrite map_app in Hwo. cbn [map] in Hwo.
  pose proof (a_sorted_list_puts_its_last_element_above_the_rest _ _ _ _ Hwo) as Hall.
  rewrite Forall_forall in Hall.
  apply in_app_or in Hin as [Hin | [Hin | []]].
  - destruct (Hall (rc_probe r) (in_map rc_probe _ r Hin)) as [H | [H _]];
      rewrite <- Hp; lia.
  - rewrite <- Hin, <- Hp. lia. Qed.

(** * The records at or beyond a length are a suffix *)
(** Under the handle order the table is kept in, every record naming a slot
    below the length comes before every record naming a slot at or beyond
    it. *)
Theorem the_records_at_or_beyond_a_length_are_a_suffix_of_the_table :
  forall t len, well_ordered t ->
  t = filter (below len) t ++ filter (fun r => negb (below len r)) t.
Proof. unfold well_ordered, keys. induction t as [| x xs IH]; intros len Hwo;
  cbn [filter]; [reflexivity |].
  cbn [map] in Hwo. apply StronglySorted_inv in Hwo as [Hss Hall].
  destruct (below len x) eqn:Hx; cbn [negb].
  - cbn [app]. f_equal. exact (IH len Hss).
  - assert (Hrest : forall y, In y xs -> below len y = false).
    { intros y Hin. rewrite Forall_forall in Hall.
      unfold below in Hx |- *. apply Nat.ltb_ge in Hx. apply Nat.ltb_ge.
      destruct (Hall (rc_probe y) (in_map rc_probe xs y Hin)) as [H | [H _]]; lia. }
    rewrite (a_test_that_fails_everywhere_keeps_nothing _ _ xs Hrest),
      (a_test_that_holds_everywhere_keeps_everything _ (fun r => negb (below len r)) xs).
    + reflexivity.
    + intros y Hin. rewrite (Hrest y Hin). reflexivity. Qed.

(** * The walk removes exactly them *)
Lemma taking_a_high_handle_out_leaves_the_records_below_a_length :
  forall len p t, len <= fst p ->
  filter (below len) (table_remove p t) = filter (below len) t.
Proof. intros len p. unfold table_remove.
  induction t as [| x xs IH]; intros Hge; cbn [filter]; [reflexivity |].
  destruct (probe_eqb (rc_probe x) p) eqn:Hb; cbn [negb].
  - rewrite (IH Hge).
    assert (Hx : below len x = false).
    { unfold below. apply Nat.ltb_ge.
      rewrite (proj1 (a_handle_test_that_holds_names_one_handle _ _) Hb). exact Hge. }
    rewrite Hx. reflexivity.
  - cbn [filter]. destruct (below len x); [cbn [filter]; f_equal |]; exact (IH Hge). Qed.
Lemma taking_a_named_handle_out_shortens_the_table : forall p t,
  (exists r, In r t /\ rc_probe r = p) -> length (table_remove p t) < length t.
Proof. intros p. unfold table_remove.
  induction t as [| x xs IH]; intros [r [Hin Hp]]; [destruct Hin |].
  cbn [filter]. destruct (probe_eqb (rc_probe x) p) eqn:Hb; cbn [negb].
  - cbn [length]. pose proof (filter_length_le
      (fun y => negb (probe_eqb (rc_probe y) p)) xs). lia.
  - cbn [filter length]. destruct Hin as [Hin | Hin].
    + exfalso. rewrite Hin, Hp, a_handle_equals_itself in Hb. discriminate.
    + pose proof (IH (ex_intro _ r (conj Hin Hp))). lia. Qed.
Lemma taking_a_named_handle_out_reaches_the_table : forall p s,
  (exists r, In r (st_table s) /\ rc_probe r = p) ->
  st_table (live_history_remove p s) = table_remove p (st_table s).
Proof. intros p s [r [Hin Hp]]. unfold live_history_remove.
  destruct (lookup (st_table s) p) as [r0 |] eqn:Hl; [reflexivity |].
  destruct (a_lookup_that_finds_nothing_names_nothing _ _ Hl r Hin Hp). Qed.

(** Given at least as many steps as the table has records, the walk leaves
    exactly the records naming a slot below the length. *)
Theorem the_walk_leaves_exactly_the_records_below_the_length :
  forall steps len s, length (st_table s) <= steps -> well_ordered (st_table s) ->
  st_table (drop_live_above len steps s) = filter (below len) (st_table s).
Proof. induction steps as [| steps' IH]; intros len s Hlen Hwo;
  cbn [drop_live_above].
  - destruct (st_table s) as [| x xs] eqn:Ht; [reflexivity |].
    cbn [length] in Hlen. lia.
  - destruct (last_key (st_table s)) as [p |] eqn:Hlk.
    + destruct (len <=? fst p) eqn:Hge.
      * apply Nat.leb_le in Hge.
        pose proof (the_largest_handle_names_a_record _ _ Hlk) as Hex.
        pose proof (taking_a_named_handle_out_reaches_the_table p s Hex) as Hrm.
        rewrite (IH len (live_history_remove p s)), Hrm.
        -- exact (taking_a_high_handle_out_leaves_the_records_below_a_length
             len p (st_table s) Hge).
        -- rewrite Hrm.
           pose proof (taking_a_named_handle_out_shortens_the_table p (st_table s) Hex).
           lia.
        -- exact (taking_a_record_out_keeps_the_state_ordered p s Hwo).
      * apply Nat.leb_gt in Hge. symmetry.
        apply a_test_that_holds_everywhere_keeps_everything. intros x Hin.
        unfold below. apply Nat.ltb_lt.
        pose proof (the_largest_handle_names_the_largest_slot _ _ Hwo Hlk x Hin). lia.
    + rewrite (a_table_with_no_largest_handle_is_empty _ Hlk). reflexivity. Qed.
Corollary dropping_above_a_length_keeps_exactly_the_records_below_it :
  forall len s, well_ordered (st_table s) ->
  st_table (drop_above len s) = filter (below len) (st_table s).
Proof. intros len s Hwo. unfold drop_above.
  exact (the_walk_leaves_exactly_the_records_below_the_length _ len s
    (Nat.le_refl _) Hwo). Qed.

(** * The walk keeps both readings together *)
Theorem the_walk_keeps_the_index_and_the_gapped_set : forall steps len s,
  well_ordered (st_table s) -> agrees s -> agrees (drop_live_above len steps s).
Proof. induction steps as [| steps' IH]; intros len s Hwo Hag;
  cbn [drop_live_above]; [exact Hag |].
  destruct (last_key (st_table s)) as [p |]; [| exact Hag].
  destruct (len <=? fst p); [| exact Hag].
  apply (IH len (live_history_remove p s)).
  - exact (taking_a_record_out_keeps_the_state_ordered p s Hwo).
  - exact (taking_a_record_out_keeps_the_index_and_the_gapped_set p s
      (an_ordered_table_names_each_handle_once _ Hwo) Hag). Qed.
Corollary dropping_above_a_length_keeps_the_index_and_the_gapped_set :
  forall len s, well_ordered (st_table s) -> agrees s -> agrees (drop_above len s).
Proof. intros len s Hwo Hag. unfold drop_above.
  exact (the_walk_keeps_the_index_and_the_gapped_set _ len s Hwo Hag). Qed.
Corollary the_walk_keeps_the_table_ordered : forall steps len s,
  well_ordered (st_table s) -> well_ordered (st_table (drop_live_above len steps s)).
Proof. induction steps as [| steps' IH]; intros len s Hwo; cbn [drop_live_above];
  [exact Hwo |].
  destruct (last_key (st_table s)) as [p |]; [| exact Hwo].
  destruct (len <=? fst p); [| exact Hwo].
  exact (IH len (live_history_remove p s)
    (taking_a_record_out_keeps_the_state_ordered p s Hwo)). Qed.

(** * One slot, two generations *)
(** A table holding the same slot under two generations, with a record for a
    lower slot below them. *)
Module TwoGenerationsOfOneSlot.

Definition low : record := {| rc_probe := (1, 0); rc_from := 5; rc_gaps := [] |}.
Definition older : record := {| rc_probe := (4, 0); rc_from := 7; rc_gaps := [] |}.
Definition newer : record := {| rc_probe := (4, 1); rc_from := 9; rc_gaps := [(2, 3)] |}.
Definition t : list record := [low; older; newer].
Definition s : state :=
  {| st_table := t; st_index := index_of t; st_gapped := gapped_of t |}.

Example the_table_is_kept_in_handle_order : well_ordered t.
Proof. unfold well_ordered, keys, t, low, older, newer. cbn [map rc_probe].
  apply SSorted_cons.
  - apply SSorted_cons.
    + apply SSorted_cons; [apply SSorted_nil | apply Forall_nil].
    + apply Forall_cons; [| apply Forall_nil]. right. cbn [fst snd].
      split; [reflexivity | lia].
  - apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]];
      left; cbn [fst]; lia. Qed.
Example the_two_generations_are_two_keys :
  keys t = [(1, 0); (4, 0); (4, 1)] /\ NoDup (keys t).
Proof. split; [vm_compute; reflexivity |].
  exact (an_ordered_table_names_each_handle_once t the_table_is_kept_in_handle_order). Qed.
Example both_generations_carry_their_own_index_entry :
  index_of t = [(5, (1, 0)); (7, (4, 0)); (9, (4, 1))].
Proof. vm_compute. reflexivity. Qed.
Example the_gapped_set_names_the_generation_carrying_a_stretch :
  gapped_of t = [(4, 1)].
Proof. vm_compute. reflexivity. Qed.
Example the_state_reads_both_ways : agrees s.
Proof. split; intros e; reflexivity. Qed.
(** A length of 4 takes both generations of slot 4 out and leaves the record
    for slot 1. *)
Example dropping_above_the_slot_takes_both_generations_out :
  st_table (drop_above 4 s) = [low].
Proof. rewrite (dropping_above_a_length_keeps_exactly_the_records_below_it 4 s
    the_table_is_kept_in_handle_order). vm_compute. reflexivity. Qed.
Example dropping_above_the_slot_keeps_both_readings : agrees (drop_above 4 s).
Proof. exact (dropping_above_a_length_keeps_the_index_and_the_gapped_set 4 s
  the_table_is_kept_in_handle_order the_state_reads_both_ways). Qed.

End TwoGenerationsOfOneSlot.

End ReuseIndexTrim.
