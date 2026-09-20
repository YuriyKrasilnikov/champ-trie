(** BucketOrderVariants.v — ways of collapsing and merging beside the plain
    ones: one that skips a search it can already answer and is still the
    collapse, and three that are not the sequence of inserts.

    Modelled: beside the entries, the insert step and the merge of
    BucketOrder.v, four variants of the same work.

    The first collapses a batch while leaving some of its items uncompared:
    the caller marks the items whose identities it already knows to be
    pairwise distinct — a whole map's live entries seeding a rebuild — and
    each marked item is kept without being searched for among the entries
    already kept. It equals the plain collapse exactly when no marked item's
    identity occurs earlier in the batch, which a seed of pairwise distinct
    identities supplies; a seed carrying one identity twice does not, and the
    shortcut then keeps both occurrences.

    The other three do not agree with the sequence of inserts. One keeps a
    repeated identity at the position of its last occurrence rather than at
    its first. One takes a matched candidate out of the candidate list by
    moving the last candidate into its place rather than by closing the gap.
    One puts the entry already stored after the incoming keys rather than
    ahead of the ones it ties with. Each of the four is applied, on a concrete
    batch of numbers, beside what the plain operation leaves, and the two
    results are computed and compared.

    Out of scope: everything BucketOrder.v puts out of scope, and the route
    hash itself — every entry of every batch below belongs to one bucket. *)
From Stdlib Require Import Arith List Bool.
Import ListNotations.
From ChampMemory Require Import BucketOrder.

Module BucketOrderVariants.

(** * A collapse that skips the search for the items it already knows apart *)
Section Shortcut.

Variable K : Type.
Variable R : Type.
Variable eqK : K -> K -> bool.
Hypothesis eqK_spec : forall a b : K, reflect (a = b) (eqK a b).
Variable skip : (K * R)%type -> bool.

Local Abbreviation entry := (K * R)%type.
Local Abbreviation idents := (BucketOrder.idents K R).
Local Abbreviation ins := (BucketOrder.ins K R eqK).
Local Abbreviation collapse := (BucketOrder.collapse K R eqK).

(** One step that may skip the search: a marked item is kept without being
    compared with the entries kept so far. *)
Definition ins_skipping (l : list entry) (e : entry) : list entry :=
  if skip e then l ++ [e] else ins l e.
Definition collapse_skipping (b : list entry) : list entry :=
  fold_left ins_skipping b [].
(** Every marked item of [b] carries an identity none of the items before it
    carries, [seen] holding the identities of the items before [b] itself. *)
Fixpoint every_skipped_identity_is_new (seen : list K) (b : list entry) : Prop :=
  match b with
  | [] => True
  | e :: rest =>
      (skip e = true -> ~ In (fst e) seen) /\
      every_skipped_identity_is_new (fst e :: seen) rest
  end.

Lemma the_identities_seen_so_far_are_read_as_a_set : forall b s1 s2,
  (forall k, In k s1 <-> In k s2) ->
  every_skipped_identity_is_new s1 b -> every_skipped_identity_is_new s2 b.
Proof. induction b as [| e rest IH]; intros s1 s2 Hiff H; [exact I |].
  destruct H as [Hnew Hrest]. split.
  - intros Hskip Hin. exact (Hnew Hskip (proj2 (Hiff (fst e)) Hin)).
  - apply (IH (fst e :: s1) (fst e :: s2)); [| exact Hrest]. intros k. split;
      (intros [Heq | Hin]; [left; exact Heq | right]);
      [exact (proj1 (Hiff k) Hin) | exact (proj2 (Hiff k) Hin)]. Qed.
Lemma the_identities_after_an_insert_are_the_earlier_ones_and_its_own :
  forall l e k, In k (idents (ins l e)) <-> In k (fst e :: idents l).
Proof. intros l e k.
  destruct (in_dec (BucketOrder.ident_eq_dec K eqK eqK_spec) (fst e) (idents l))
    as [Hin | Hnin].
  - rewrite (BucketOrder.an_insert_of_a_present_identity_keeps_the_identities
      K R eqK eqK_spec l e Hin). split;
      [intros H; right; exact H |].
    intros [Heq | H]; [rewrite <- Heq; exact Hin | exact H].
  - rewrite (BucketOrder.an_insert_of_a_new_identity_appends K R eqK eqK_spec
      l e Hnin). unfold BucketOrder.idents. rewrite map_app. cbn [map]. split.
    + intros H. apply in_app_or in H as [H | [H | []]];
        [right; exact H | left; exact H].
    + intros [Heq | H]; apply in_or_app;
        [right; left; exact Heq | left; exact H]. Qed.
(** Wherever the pass starts, skipping only identities that are new to it
    leaves what the plain pass leaves. *)
Lemma a_skipped_search_for_a_new_identity_changes_nothing : forall b acc,
  every_skipped_identity_is_new (idents acc) b ->
  fold_left ins_skipping b acc = fold_left ins b acc.
Proof. induction b as [| e rest IH]; intros acc H; cbn [fold_left]; [reflexivity |].
  destruct H as [Hnew Hrest].
  assert (Hstep : ins_skipping acc e = ins acc e).
  { unfold ins_skipping. destruct (skip e) eqn:Hs; [| reflexivity].
    exact (eq_sym (BucketOrder.an_insert_of_a_new_identity_appends K R eqK eqK_spec
      acc e (Hnew eq_refl))). }
  rewrite Hstep. apply IH.
  apply (the_identities_seen_so_far_are_read_as_a_set rest (fst e :: idents acc));
    [| exact Hrest].
  intros k. split;
    [exact (proj2 (the_identities_after_an_insert_are_the_earlier_ones_and_its_own
      acc e k))
    | exact (proj1 (the_identities_after_an_insert_are_the_earlier_ones_and_its_own
      acc e k))]. Qed.
Theorem a_search_skipped_only_for_new_identities_is_the_collapse : forall b,
  every_skipped_identity_is_new [] b -> collapse_skipping b = collapse b.
Proof. intros b H. unfold collapse_skipping.
  rewrite (a_skipped_search_for_a_new_identity_changes_nothing b [] H).
  exact (eq_sym (BucketOrder.collapsing_is_the_insert_loop_from_nothing
    K R eqK eqK_spec b)). Qed.

(** The hypothesis a seed supplies. *)
Lemma an_unmarked_run_skips_no_search : forall b seen,
  (forall e, In e b -> skip e = false) -> every_skipped_identity_is_new seen b.
Proof. induction b as [| e rest IH]; intros seen Hno; [exact I |]. split.
  - intros Hs. rewrite (Hno e (or_introl eq_refl)) in Hs. discriminate.
  - exact (IH (fst e :: seen) (fun x Hx => Hno x (or_intror Hx))). Qed.
Lemma a_seed_of_distinct_identities_carries_only_new_ones :
  forall seed incoming seen, NoDup (idents seed) ->
  (forall k, In k seen -> ~ In k (idents seed)) ->
  (forall e, In e incoming -> skip e = false) ->
  every_skipped_identity_is_new seen (seed ++ incoming).
Proof. induction seed as [| z zs IH]; intros incoming seen Hnd Hseen Hno; cbn [app].
  - exact (an_unmarked_run_skips_no_search incoming seen Hno).
  - unfold BucketOrder.idents in Hnd; cbn [map] in Hnd.
    inversion Hnd as [| a l Hnin Hrest]; subst. split.
    + intros _ Hin. exact (Hseen (fst z) Hin (or_introl eq_refl)).
    + apply (IH incoming (fst z :: seen) Hrest); [| exact Hno].
      intros k [Heq | Hin] Hk;
        [rewrite <- Heq in Hk; exact (Hnin Hk)
        | exact (Hseen k Hin (or_intror Hk))]. Qed.
(** A seed whose identities are pairwise distinct — a whole map's live
    entries — lets every one of them be kept without a search, and the
    shortcut still leaves the collapse. *)
Theorem skipping_the_search_among_a_distinct_seed_is_the_collapse :
  forall seed incoming, NoDup (idents seed) ->
  (forall e, In e incoming -> skip e = false) ->
  collapse_skipping (seed ++ incoming) = collapse (seed ++ incoming).
Proof. intros seed incoming Hnd Hno.
  apply a_search_skipped_only_for_new_identities_is_the_collapse.
  apply (a_seed_of_distinct_identities_carries_only_new_ones seed incoming []);
    [exact Hnd | intros k [] | exact Hno]. Qed.

End Shortcut.

Section Variants.

Variable K : Type.
Variable R : Type.
Variable eqK : K -> K -> bool.

Local Abbreviation entry := (K * R)%type.
Local Abbreviation has_ident := (BucketOrder.has_ident K R eqK).
Local Abbreviation match_for := (BucketOrder.match_for K R eqK).

(** * Keeping a repeated identity at its last position *)
(** Each identity once, at the position of its last occurrence. *)
Fixpoint last_positions (b : list entry) : list entry :=
  match b with
  | [] => []
  | e :: xs =>
      if existsb (has_ident (fst e)) xs then last_positions xs
      else e :: last_positions xs
  end.

(** * Taking a match out by moving the last candidate into its place *)
(** Takes the first candidate of identity [k] out, putting the last candidate
    where it stood. *)
Definition swap_pull (k : K) (c : list entry) : option (entry * list entry) :=
  match find (has_ident k) c, rev c with
  | Some m, z :: zs =>
      Some (m, map (fun x => if has_ident k x then z else x) (rev zs))
  | _, _ => None
  end.
(** Walks the stored positions in order, taking each one's candidate out that
    way. *)
Fixpoint partition_by_swapping (base c : list entry) : list entry * list entry :=
  match base with
  | [] => ([], c)
  | o :: os =>
      match swap_pull (fst o) c with
      | Some (m, c') => let p := partition_by_swapping os c' in (m :: fst p, snd p)
      | None => partition_by_swapping os c
      end
  end.
(** Every stored position replaced by its candidate, then what that walk left
    of the candidates. *)
Definition merge_by_swapping (base c : list entry) : list entry :=
  map (match_for c) base ++ snd (partition_by_swapping base c).

(** * Putting the entry already stored after the incoming keys *)
Definition the_stored_entry_last (o : entry) (c : list entry) : list entry :=
  c ++ [o].

End Variants.

(** * Three batches, computed *)
(** Identities and representations are plain numbers here, which is what it
    takes to tell two representations of one identity apart. *)
Module BucketsThatDiffer.

Local Abbreviation entry := (nat * nat)%type.
Definition loop (base b : list entry) : list entry :=
  BucketOrder.insert_loop nat nat Nat.eqb base b.
Definition merge (base c : list entry) : list entry :=
  BucketOrder.merge nat nat Nat.eqb base c.
Definition kept_at_the_last_position (b : list entry) : list entry :=
  last_positions nat nat Nat.eqb b.
Definition merged_by_swapping (base c : list entry) : list entry :=
  merge_by_swapping nat nat Nat.eqb base c.
Definition stored_entry_last (o : entry) (c : list entry) : list entry :=
  the_stored_entry_last nat nat o c.
(** Everything marked as already known apart. *)
Definition everything_is_seeded (e : entry) : bool := true.
Definition collapsed_with_the_search_skipped (b : list entry) : list entry :=
  collapse_skipping nat nat Nat.eqb everything_is_seeded b.
Definition collapsed (b : list entry) : list entry :=
  BucketOrder.collapse nat nat Nat.eqb b.

(** Two identities already stored, each carrying the representation 1. *)
Definition stored_a : entry := (0, 1).
Definition stored_b : entry := (1, 1).
(** The batch's own entries: a second representation of the stored identity
    [0], one repeated identity [2] and one identity [3]. *)
Definition arriving_a : entry := (0, 9).
Definition arriving_c : entry := (2, 2).
Definition arriving_d : entry := (3, 3).
Definition first_c : entry := (2, 20).
Definition second_c : entry := (2, 21).
Definition only_d : entry := (3, 30).

(** One identity, two representations, both marked as already known apart:
    the shortcut keeps both occurrences where the collapse keeps one. *)
Definition seeded_once : entry := (0, 1).
Definition seeded_again : entry := (0, 2).
Example a_seed_with_a_repeated_identity_keeps_both_occurrences :
  collapsed_with_the_search_skipped [seeded_once; seeded_again]
    = [seeded_once; seeded_again] /\
  collapsed [seeded_once; seeded_again] = [seeded_again] /\
  collapsed_with_the_search_skipped [seeded_once; seeded_again]
    <> collapsed [seeded_once; seeded_again].
Proof. split; [vm_compute; reflexivity |]. split; [vm_compute; reflexivity |].
  vm_compute. intros Hc. discriminate. Qed.

(** A repeated identity kept at its last position comes out behind an identity
    that arrived after its own first occurrence; the loop keeps it in front. *)
Example keeping_a_repeat_at_its_last_position_is_not_the_loop :
  kept_at_the_last_position [first_c; only_d; second_c] = [only_d; second_c] /\
  loop [] [first_c; only_d; second_c] = [second_c; only_d] /\
  kept_at_the_last_position [first_c; only_d; second_c]
    <> loop [] [first_c; only_d; second_c].
Proof. split; [vm_compute; reflexivity |]. split; [vm_compute; reflexivity |].
  vm_compute. intros Hc. discriminate. Qed.

(** Moving the last candidate into a match's place reverses the two candidates
    the bucket does not already hold; the loop appends them in arrival
    order. *)
Example taking_a_match_out_by_moving_the_last_candidate_in_is_not_the_loop :
  merged_by_swapping [stored_a; stored_b] [arriving_a; arriving_c; arriving_d]
    = [arriving_a; stored_b; arriving_d; arriving_c] /\
  merge [stored_a; stored_b] [arriving_a; arriving_c; arriving_d]
    = [arriving_a; stored_b; arriving_c; arriving_d] /\
  loop [stored_a; stored_b] [arriving_a; arriving_c; arriving_d]
    = [arriving_a; stored_b; arriving_c; arriving_d] /\
  merged_by_swapping [stored_a; stored_b] [arriving_a; arriving_c; arriving_d]
    <> loop [stored_a; stored_b] [arriving_a; arriving_c; arriving_d].
Proof. split; [vm_compute; reflexivity |]. split; [vm_compute; reflexivity |].
  split; [vm_compute; reflexivity |]. vm_compute. intros Hc. discriminate. Qed.

(** An entry already stored, put after the incoming keys, comes out last; the
    loop leaves it in front of every key that arrives after it. *)
Example putting_the_stored_entry_after_the_incoming_keys_is_not_the_loop :
  stored_entry_last stored_a [arriving_c; arriving_d]
    = [arriving_c; arriving_d; stored_a] /\
  loop [stored_a] [arriving_c; arriving_d]
    = [stored_a; arriving_c; arriving_d] /\
  stored_entry_last stored_a [arriving_c; arriving_d]
    <> loop [stored_a] [arriving_c; arriving_d].
Proof. split; [vm_compute; reflexivity |]. split; [vm_compute; reflexivity |].
  vm_compute. intros Hc. discriminate. Qed.

End BucketsThatDiffer.

End BucketOrderVariants.
