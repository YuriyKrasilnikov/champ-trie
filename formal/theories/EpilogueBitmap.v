(** EpilogueBitmap.v -- public resource contracts.

    [resource] separates the entry buffer's reserved bytes from every other
    scratch buffer governed by MemoryPolicy. Debt is in destruction order:
    its head is the entry physical VecDeque::pop_back removes next. A drain
    removes that head before its destructor can interrupt.

    Bitmap statements count only reservation requests at reserve_for calls,
    indexed by observed arena capacities. They do not identify those requests
    with GlobalAlloc realloc events or constrain an allocator's returned
    capacity beyond covering the requested word count.

    Source obligations: src/arena/plan.rs:405-424 retains or frees the two scratch
    groups; src/arena.rs:435-438 pops debt before Drop; src/arena/plan.rs:37-76 defines
    64-bit words and MIN_WORDS = 4; :206,220,236 reserve for three arenas;
    safe-bump/src/arena.rs:177 exposes Vec capacity.

    Out of scope: Rust control-flow coverage, aliasing, Hash/Drop execution,
    unwinding, allocator internals, and a capacity doubling factor.
*)

From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.

Module EpilogueBitmap.

(** * Cleanup and retained scratch *)

Definition debt := list nat.

Record resource := {
  rs_debt : debt;
  rs_entry_bytes : nat;
  rs_other_bytes : nat
}.

Definition governed_bytes (r : resource) : nat :=
  rs_entry_bytes r + rs_other_bytes r.

(** The first [n] attempts, including an attempt whose destructor panics,
    have already popped their values. *)
Definition drain_steps (n : nat) (r : resource) : resource :=
  {| rs_debt := skipn n (rs_debt r);
     rs_entry_bytes := rs_entry_bytes r;
     rs_other_bytes := rs_other_bytes r |}.

Definition drained_values (n : nat) (r : resource) : debt := firstn n (rs_debt r).

Lemma drain_partition : forall n r,
  drained_values n r ++ rs_debt (drain_steps n r) = rs_debt r.
Proof. intros n r; unfold drained_values, drain_steps; apply firstn_skipn. Qed.

Theorem interrupted_drain_resumes_without_replay : forall n m r,
  drain_steps m (drain_steps n r) = drain_steps (n + m) r.
Proof.
  intros n m [d e o]; unfold drain_steps; simpl.
  rewrite skipn_skipn, Nat.add_comm.
  reflexivity.
Qed.

Theorem drain_never_changes_reserved_capacities : forall n r,
  rs_entry_bytes (drain_steps n r) = rs_entry_bytes r /\
  rs_other_bytes (drain_steps n r) = rs_other_bytes r.
Proof. intros n [d e o]; simpl; auto. Qed.

(** The actual retention branch: at or below the ceiling every governed
    buffer remains; above it all other buffers go away, and the entry buffer
    remains exactly while a cleanup debt still occupies it. *)
Definition retain (ceiling : nat) (r : resource) : resource :=
  if governed_bytes r <=? ceiling then r else
  match rs_debt r with
  | [] => {| rs_debt := []; rs_entry_bytes := 0; rs_other_bytes := 0 |}
  | d :: ds => {| rs_debt := d :: ds;
                  rs_entry_bytes := rs_entry_bytes r;
                  rs_other_bytes := 0 |}
  end.

Theorem retention_le_ceiling_keeps_everything : forall ceiling r,
  governed_bytes r <= ceiling -> retain ceiling r = r.
Proof.
  intros ceiling r H.
  unfold retain.
  assert (Htest : ((governed_bytes r <=? ceiling) = true)) by
    (apply Nat.leb_le; exact H).
  rewrite Htest. reflexivity.
Qed.

Theorem retention_above_ceiling_with_debt_keeps_only_entry : forall ceiling d ds entry other,
  ceiling < entry + other ->
  retain ceiling {| rs_debt := d :: ds; rs_entry_bytes := entry; rs_other_bytes := other |} =
  {| rs_debt := d :: ds; rs_entry_bytes := entry; rs_other_bytes := 0 |}.
Proof.
  intros ceiling d ds entry other H.
  unfold retain, governed_bytes.
  cbn.
  assert (Htest : (entry + other <=? ceiling) = false) by (apply Nat.leb_gt; lia).
  rewrite Htest. reflexivity.
Qed.

Theorem retention_above_ceiling_empty_debt_frees_all : forall ceiling entry other,
  ceiling < entry + other ->
  retain ceiling {| rs_debt := []; rs_entry_bytes := entry; rs_other_bytes := other |} =
  {| rs_debt := []; rs_entry_bytes := 0; rs_other_bytes := 0 |}.
Proof.
  intros ceiling entry other H.
  unfold retain, governed_bytes.
  cbn.
  assert (Htest : (entry + other <=? ceiling) = false) by (apply Nat.leb_gt; lia).
  rewrite Htest. reflexivity.
Qed.

Theorem retention_preserves_debt : forall ceiling r,
  rs_debt (retain ceiling r) = rs_debt r.
Proof.
  intros ceiling [d entry other]; destruct d as [|x d];
    unfold retain, governed_bytes; cbn;
    destruct ((entry + other) <=? ceiling); reflexivity.
Qed.

(** A successful mutation drains all pending debt before applying the same
    retention branch as every ordinary successful exit. *)
Definition successful_epilogue (ceiling : nat) (r : resource) : resource :=
  retain ceiling (drain_steps (length (rs_debt r)) r).

Lemma full_drain_is_empty : forall r,
  rs_debt (drain_steps (length (rs_debt r)) r) = [].
Proof. intros [d e o]; simpl; apply skipn_all. Qed.

Theorem successful_epilogue_has_no_debt : forall ceiling r,
  rs_debt (successful_epilogue ceiling r) = [].
Proof.
  intros ceiling r. unfold successful_epilogue.
  rewrite retention_preserves_debt, full_drain_is_empty. reflexivity.
Qed.

Theorem successful_epilogue_is_within_ceiling : forall ceiling r,
  governed_bytes (successful_epilogue ceiling r) <= ceiling.
Proof.
  intros ceiling [d entry other]; unfold successful_epilogue, drain_steps, retain,
    governed_bytes; simpl.
  rewrite skipn_all. simpl.
  destruct ((entry + other) <=? ceiling) eqn:H.
  - apply Nat.leb_le; exact H.
  - simpl. apply Nat.le_0_l.
Qed.

Theorem successful_epilogue_zero_ceiling_frees_governed_scratch : forall r,
  governed_bytes (successful_epilogue 0 r) = 0.
Proof.
  intro r.
  pose proof (successful_epilogue_is_within_ceiling 0 r) as H.
  unfold governed_bytes in H |- *.
  apply Nat.le_antisymm; [exact H | apply Nat.le_0_l].
Qed.

(** Executed forms of the rejected earlier abstraction: five-byte ceiling
    cannot retain ten bytes with empty debt; with debt, only entry bytes stay. *)
Example empty_debt_5_10_resets_all :
  retain 5 {| rs_debt := []; rs_entry_bytes := 0; rs_other_bytes := 10 |} =
  {| rs_debt := []; rs_entry_bytes := 0; rs_other_bytes := 0 |}.
Proof. vm_compute; reflexivity. Qed.

Example debt_5_10_keeps_entry_only :
  retain 5 {| rs_debt := [7]; rs_entry_bytes := 10; rs_other_bytes := 10 |} =
  {| rs_debt := [7]; rs_entry_bytes := 10; rs_other_bytes := 0 |}.
Proof. vm_compute; reflexivity. Qed.

(** * Capacity-rounded bitmap reservations *)

Definition BITS_PER_WORD : nat := 64.
Definition MIN_WORDS : nat := 4.
Definition words_needed (reserved : nat) : nat := (reserved + 63) / BITS_PER_WORD.
Definition words_for (reserved : nat) : nat := Nat.max MIN_WORDS (words_needed reserved).

Lemma words_for_has_minimum : forall reserved, MIN_WORDS <= words_for reserved.
Proof. intro reserved; unfold words_for; apply Nat.le_max_l. Qed.

Lemma words_needed_covers_reserved : forall reserved,
  reserved <= BITS_PER_WORD * words_needed reserved.
Proof.
  intro reserved; unfold words_needed; cbv [BITS_PER_WORD].
  pose proof (Nat.div_mod_eq (reserved + 63) 64) as Hdiv.
  pose proof (Nat.mod_upper_bound (reserved + 63) 64 ltac:(lia)) as Hmod.
  assert (Hrem : (reserved + 63) mod 64 <= 63) by lia.
  nia.
Qed.

Theorem words_for_covers_reserved : forall reserved,
  reserved <= BITS_PER_WORD * words_for reserved.
Proof.
  intro reserved. eapply Nat.le_trans; [apply words_needed_covers_reserved |].
  unfold BITS_PER_WORD, words_for; apply Nat.mul_le_mono_l; apply Nat.le_max_r.
Qed.

(** The returned word capacity can over-allocate, but it must cover the
    requested target. No equality or allocator policy is assumed. *)
Definition returned_capacity_covers_request (observed returned : nat) : Prop :=
  words_for observed <= returned.

(** reserve_for requests growth exactly when its current bitmap word capacity
    is below the target for the observed arena capacity. *)
Definition request_needed (previous_words observed : nat) : bool :=
  previous_words <? words_for observed.

Lemma unchanged_observation_needs_no_request : forall observed returned,
  returned_capacity_covers_request observed returned ->
  request_needed returned observed = false.
Proof.
  intros observed returned H.
  unfold request_needed. apply Nat.ltb_ge. exact H.
Qed.

(** This derives, rather than assumes, the strict-capacity condition used by
    the trace bound. It is instantiated only after the caller has preserved
    the prior returned bitmap capacity and observed monotone arena capacity. *)
Lemma request_needed_requires_strict_capacity_increase :
  forall previous observed previous_words,
    previous <= observed ->
    returned_capacity_covers_request previous previous_words ->
    request_needed previous_words observed = true ->
    previous < observed.
Proof.
  intros previous observed previous_words Hmono Hcovered Hrequest.
  destruct (Nat.lt_ge_cases previous observed) as [Hlt | Hnot]; [exact Hlt |].
  assert (Heq : previous = observed) by lia. subst observed.
  pose proof (unchanged_observation_needs_no_request previous previous_words Hcovered) as Hnone.
  rewrite Hnone in Hrequest. discriminate.
Qed.

(** One bool records whether reserve_for had to request growth. The first
    reserve_for call may request once; later calls may request only after a
    strict observed arena-capacity increase. *)
Fixpoint true_count (events : list bool) : nat :=
  match events with
  | [] => 0
  | b :: events' => (if b then 1 else 0) + true_count events'
  end.

Fixpoint strict_increases_from (previous : nat) (observed : list nat) : nat :=
  match observed with
  | [] => 0
  | c :: observed' => (if previous <? c then 1 else 0) + strict_increases_from c observed'
  end.

Record reservation_step (previous observed previous_words returned : nat)
    (requested : bool) : Prop := {
  step_observed_monotone : previous <= observed;
  step_prior_return_covers : returned_capacity_covers_request previous previous_words;
  step_request_matches_reserve_for : requested = request_needed previous_words observed;
  step_return_covers_request : returned_capacity_covers_request observed returned;
  step_no_request_keeps_word_capacity : requested = false -> returned = previous_words
}.

Inductive request_trace : nat -> option nat -> list nat -> list bool -> Prop :=
  | request_trace_nil : forall words previous, request_trace words previous [] []
  | request_trace_first : forall words c observed returned requested events,
      requested = request_needed words c ->
      returned_capacity_covers_request c returned ->
      request_trace returned (Some c) observed events ->
      request_trace words None (c :: observed) (requested :: events)
  | request_trace_next : forall words previous c observed returned requested events,
      reservation_step previous c words returned requested ->
      request_trace returned (Some c) observed events ->
      request_trace words (Some previous) (c :: observed) (requested :: events).

(** The returned word capacity is threaded into the next transition; an
    over-allocation of 999 therefore cannot be replaced by a smaller value. *)
Example retained_999_blocks_request_at_513 :
  request_needed 999 513 = false.
Proof. vm_compute; reflexivity. Qed.

Lemma strict_increases_at_most_length : forall previous observed,
  strict_increases_from previous observed <= length observed.
Proof.
  intros previous observed; revert previous.
  induction observed as [|c observed IH]; intros previous; simpl; [lia |].
  destruct (previous <? c); simpl; specialize (IH c); lia.
Qed.

(** Count logical requests only, never universal allocator realloc events. *)
Theorem request_count_bounded_by_first_and_capacity_increases :
  forall words previous observed events,
    request_trace words previous observed events ->
    true_count events <=
      match previous with
      | None => length observed
      | Some p => strict_increases_from p observed
      end.
Proof.
  intros words previous observed events Htrace.
  induction Htrace as [words previous | words c observed returned requested events Hmatch Hcover Htail IH |
      words previous c observed returned requested events Hstep Htail IH].
  - simpl; lia.
  - simpl. destruct requested; simpl;
      pose proof (strict_increases_at_most_length c observed) as Hbound; lia.
  - simpl. destruct requested; simpl.
    + assert (Hlt : previous < c).
      { apply request_needed_requires_strict_capacity_increase with words;
          [exact (step_observed_monotone _ _ _ _ _ Hstep)
          | exact (step_prior_return_covers _ _ _ _ _ Hstep)
          | rewrite <- (step_request_matches_reserve_for _ _ _ _ _ Hstep); reflexivity]. }
      assert (Htest : (previous <? c) = true) by (apply Nat.ltb_lt; exact Hlt).
      rewrite Htest. simpl. lia.
    + destruct (previous <? c); simpl; lia.
Qed.

(** With an initial observation, one activation request plus one per strict
    increase is an upper bound. *)
Corollary first_activation_and_growth_bound : forall first observed events,
  forall words, request_trace words None (first :: observed) events ->
  true_count events <= 1 + strict_increases_from first observed.
Proof.
  intros first observed events words H.
  inversion H; subst.
  simpl. repeat match goal with
    | |- context[if ?b then _ else _] => destruct b
    end; simpl.
  - match goal with
    | Htail : request_trace ?w (Some ?c) ?obs ?tail |- _ =>
        pose proof
          (request_count_bounded_by_first_and_capacity_increases
             w (Some c) obs tail Htail) as Hbound; lia
    end.
  - match goal with
    | Htail : request_trace ?w (Some ?c) ?obs ?tail |- _ =>
        pose proof
          (request_count_bounded_by_first_and_capacity_increases
             w (Some c) obs tail Htail) as Hbound; lia
    end.
Qed.

End EpilogueBitmap.
