(** Budget.v — chunked journal budget accounting.

    This file covers the journal's *size*, not its content (Journal.v
    covers that), against the admission rule
    "LogicalJournal(t) + plan size <= alpha * CurrentBase(t)". A [chunk]
    (base, size) is one admitted operation's contribution to the journal:
    [size] bytes admitted when CurrentBase was [base]. [AdmissionAnchor],
    the maximum CurrentBase at admission among chunks still in the journal, is
    the maximum base over chunks still present; [LogicalJournal] is
    the sum of sizes still present. α is represented as the fraction
    alpha_num/alpha_den (both fixed parameters) to avoid a rationals
    library: "size ≤ α·base" is [alpha_den * size <= alpha_num * base].

    Modelling choices (see NOTES.md for the full list):
    - CurrentLive and CurrentBase themselves (§6.7's other four
      quantities) are not modelled: this file only needs "the base
      recorded at each admission", which is exactly a [chunk]'s first
      component, supplied as a hypothesis at each [Admit] event, not
      computed from arena state. The Example below supplies a
      separate, independent [CurrentLive] number by hand, exactly as
      the remark does, to contrast it with the proved bound.
    - A journal is a plain list of chunks; which chunks leave the
      journal is modelled by the two events [ReleaseOldest] (drops the
      head) and [DiscardNewest] (drops the last, matching a rollback
      truncating the tail). Only whole chunks are gained or lost — no
      half-chunk byte accounting — matching this model's segmented
      chunk representation.
    - The admission check ([event_ok] on [Admit]) is stated against
      the *plain* running total of the current journal. CurrentBase
      is a hypothesis supplied at the call site
      ([base] itself), not derived here.
    - The model does not compare the memory of the marker-based and
      length-only variants. *)

From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.

Module Budget.

Section Budget.

(** α = alpha_num / alpha_den; "size <= α*base" reads
    [alpha_den * size <= alpha_num * base]. *)
Variable alpha_num alpha_den : nat.

(** One admitted operation's surviving contribution: the base recorded
    at admission, and its size. *)
Definition chunk := (nat * nat)%type.

Definition sum_sizes (J : list chunk) : nat := fold_right (fun c acc => snd c + acc) 0 J.
Definition max_bases (J : list chunk) : nat := fold_right (fun c acc => max (fst c) acc) 0 J.

(** [select mask J] keeps exactly the elements of [J] whose matching
    [mask] bit is [true] — an arbitrary retained sub-list, used only to
    strengthen the induction below (§4a's own statement only needs the
    [mask = repeat true (length J)] instance, keeping everything: see
    [all_retained_ok_whole]). *)
Fixpoint select (mask : list bool) (l : list chunk) : list chunk :=
  match mask, l with
  | b :: mask', x :: l' => if b then x :: select mask' l' else select mask' l'
  | _, _ => nil
  end.

Lemma select_nil_r : forall mask, select mask (@nil chunk) = nil.
Proof. intros mask; destruct mask; reflexivity. Qed.

Lemma select_nil_l : forall l, select nil l = nil.
Proof. intros l; destruct l; reflexivity. Qed.

Lemma sum_sizes_app : forall l1 l2, sum_sizes (l1 ++ l2) = sum_sizes l1 + sum_sizes l2.
Proof. induction l1 as [|c l1 IH]; intros l2; simpl; [reflexivity | rewrite IH; lia]. Qed.

Lemma max_bases_app : forall l1 l2, max_bases (l1 ++ l2) = max (max_bases l1) (max_bases l2).
Proof. induction l1 as [|c l1 IH]; intros l2; simpl; [reflexivity | rewrite IH; lia]. Qed.

Lemma sum_sizes_singleton : forall base size, sum_sizes ((base, size) :: nil) = size.
Proof. intros; simpl; lia. Qed.

Lemma max_bases_singleton : forall base size, max_bases ((base, size) :: nil) = base.
Proof. intros; simpl; lia. Qed.

Lemma select_sum_le : forall mask l, sum_sizes (select mask l) <= sum_sizes l.
Proof.
  induction mask as [|b mask IH]; intros l.
  - rewrite select_nil_l. simpl. lia.
  - destruct l as [|y l'].
    + rewrite select_nil_r. simpl. lia.
    + simpl. destruct b.
      * simpl. specialize (IH l'). lia.
      * specialize (IH l'). simpl. lia.
Qed.

Lemma select_app :
  forall mask0 b J x,
    length mask0 = length J ->
    select (mask0 ++ b :: nil) (J ++ x :: nil) =
    if b then select mask0 J ++ x :: nil else select mask0 J.
Proof.
  induction mask0 as [|b0 mask0 IH]; intros b J x Hlen.
  - destruct J as [|y J']; simpl in Hlen; try discriminate.
    simpl. destruct b; reflexivity.
  - destruct J as [|y J']; simpl in Hlen; try discriminate.
    simpl.
    rewrite (IH b J' x) by lia.
    destruct b0, b; reflexivity.
Qed.

(** The invariant: every retained sub-list of [J] (selected by any mask
    of matching length) already respects the budget on its own. The
    "for every sub-list" strengthening is exactly what makes the
    induction below go through regardless of which chunks a future
    [ReleaseOldest]/[DiscardNewest] removes; §4a itself is the [mask]
    that keeps everything (below). *)
Definition all_retained_ok (J : list chunk) : Prop :=
  forall mask, length mask = length J ->
    alpha_den * sum_sizes (select mask J) <= alpha_num * max_bases (select mask J).

Lemma sum_sizes_select_full_mask_true :
  forall J, select (repeat true (length J)) J = J.
Proof.
  induction J as [|x J IH]; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

(** §4a itself: the whole journal respects the budget against the
    anchor (the maximum base over everything still retained). *)
Lemma all_retained_ok_whole :
  forall J, all_retained_ok J -> alpha_den * sum_sizes J <= alpha_num * max_bases J.
Proof.
  intros J H.
  specialize (H (repeat true (length J)) (repeat_length _ _)).
  rewrite sum_sizes_select_full_mask_true in H.
  exact H.
Qed.

(** Releasing the oldest chunk (head) preserves the invariant: every
    retained sub-list of the tail was already a retained sub-list of
    the whole. *)
Lemma all_retained_ok_drop_first :
  forall x J, all_retained_ok (x :: J) -> all_retained_ok J.
Proof.
  intros x J H mask Hlen.
  specialize (H (false :: mask)).
  simpl in H.
  apply H. simpl. lia.
Qed.

(** Discarding the newest chunk (tail, e.g. a rollback truncating the
    most recent operation's records) preserves the invariant likewise. *)
Lemma all_retained_ok_drop_last :
  forall J x, all_retained_ok (J ++ x :: nil) -> all_retained_ok J.
Proof.
  intros J x H mask Hlen.
  specialize (H (mask ++ false :: nil)).
  rewrite select_app in H by exact Hlen.
  apply H.
  rewrite !length_app. simpl. lia.
Qed.

(** Admitting a new chunk preserves the invariant, given the admission
    check ("journal + plan <= alpha*base", §4): every retained
    sub-list either omits the new chunk (already covered by the old
    invariant) or ends with it, in which case its total is bounded by
    the check itself (using only that the omitted part's size can only
    be less than the *whole* journal's size at admission time). *)
Lemma all_retained_ok_admit :
  forall J base size,
    all_retained_ok J ->
    alpha_den * (sum_sizes J + size) <= alpha_num * base ->
    all_retained_ok (J ++ (base, size) :: nil).
Proof.
  intros J base size Hok Hcheck mask Hlen.
  assert (Hne : mask <> nil).
  { intros ->. simpl in Hlen. rewrite length_app in Hlen. simpl in Hlen. lia. }
  destruct (exists_last Hne) as [mask0 [b Heq]].
  subst mask.
  assert (Hlen0 : length mask0 = length J).
  { rewrite length_app in Hlen. simpl in Hlen.
    rewrite length_app in Hlen. simpl in Hlen. lia. }
  rewrite select_app by exact Hlen0.
  destruct b.
  - rewrite sum_sizes_app, max_bases_app, sum_sizes_singleton, max_bases_singleton.
    assert (Hsum_le : sum_sizes (select mask0 J) <= sum_sizes J) by (apply select_sum_le).
    assert (Hmono : alpha_num * base <= alpha_num * Init.Nat.max (max_bases (select mask0 J)) base).
    { apply Nat.mul_le_mono_l. apply Nat.le_max_r. }
    assert (Hsum_mul : alpha_den * (sum_sizes (select mask0 J) + size) <= alpha_den * (sum_sizes J + size)).
    { apply Nat.mul_le_mono_l. lia. }
    lia.
  - apply Hok. exact Hlen0.
Qed.

(** * The trace-level theorem. *)

(** One event on the journal: admit a new chunk (subject to the
    admission check), release the oldest chunk, or discard the newest
    one. *)
Inductive event :=
  | Admit (base size : nat)
  | ReleaseOldest
  | DiscardNewest.

Definition step (J : list chunk) (e : event) : list chunk :=
  match e with
  | Admit base size => J ++ (base, size) :: nil
  | ReleaseOldest => tl J
  | DiscardNewest => removelast J
  end.

Definition run (J0 : list chunk) (trace : list event) : list chunk :=
  fold_left step trace J0.

Lemma run_cons : forall J0 e trace, run J0 (e :: trace) = run (step J0 e) trace.
Proof. reflexivity. Qed.

(** The admission check is the only side condition; releasing or
    discarding a chunk is always allowed (removing from an empty
    journal is a no-op, [tl]/[removelast] on [nil] being [nil]). *)
Definition event_ok (J : list chunk) (e : event) : Prop :=
  match e with
  | Admit base size => alpha_den * (sum_sizes J + size) <= alpha_num * base
  | _ => True
  end.

(** The trace-level side condition: [event_ok] checked against
    whatever the journal actually is *at that point* — an admission's
    check depends on the journal accumulated so far, exactly like
    Arena.v's and Journal.v's per-step disciplines. *)
Fixpoint trace_ok (J : list chunk) (trace : list event) : Prop :=
  match trace with
  | [] => True
  | e :: rest => event_ok J e /\ trace_ok (step J e) rest
  end.

Lemma all_retained_ok_nil : all_retained_ok nil.
Proof. intros mask Hlen. destruct mask; [| simpl in Hlen; discriminate]. simpl. lia. Qed.

Lemma all_retained_ok_tl : forall J, all_retained_ok J -> all_retained_ok (tl J).
Proof.
  intros J H. destruct J as [|x J'].
  - exact H.
  - simpl. exact (all_retained_ok_drop_first x J' H).
Qed.

Lemma all_retained_ok_removelast : forall J, all_retained_ok J -> all_retained_ok (removelast J).
Proof.
  intros J H. destruct J as [|x J'].
  - exact H.
  - assert (Hne : x :: J' <> nil) by discriminate.
    destruct (exists_last Hne) as [l' [a Heq]].
    rewrite Heq, removelast_last.
    rewrite Heq in H.
    exact (all_retained_ok_drop_last l' a H).
Qed.

Theorem run_preserves_all_retained_ok :
  forall trace J0,
    all_retained_ok J0 ->
    trace_ok J0 trace ->
    all_retained_ok (run J0 trace).
Proof.
  induction trace as [|e trace IH]; intros J0 Hok Htrace.
  - exact Hok.
  - simpl in Htrace. destruct Htrace as [He Hrest].
    rewrite run_cons.
    apply IH.
    + destruct e as [base size| |]; simpl in *.
      * exact (all_retained_ok_admit J0 base size Hok He).
      * exact (all_retained_ok_tl J0 Hok).
      * exact (all_retained_ok_removelast J0 Hok).
    + exact Hrest.
Qed.

(** Theorem 4a (§4): for any valid trace starting from an empty
    journal, the resulting journal's bytes never exceed α times the
    admission anchor — the maximum CurrentBase recorded among the
    admissions still contributing to it. *)
Theorem journal_le_alpha_anchor :
  forall trace,
    trace_ok nil trace ->
    alpha_den * sum_sizes (run nil trace) <= alpha_num * max_bases (run nil trace).
Proof.
  intros trace Htrace.
  apply all_retained_ok_whole.
  apply run_preserves_all_retained_ok.
  - apply all_retained_ok_nil.
  - exact Htrace.
Qed.

End Budget.

End Budget.

(** * Example (§4, "долг бюджета" / budget debt, the shrink scenario):
    the journal can legitimately exceed α·CurrentLive while still
    respecting α·AdmissionAnchor.

    α = 1/2 (alpha_num := 1, alpha_den := 2). Live structural bytes
    start at 1000; c0 is created there; the map shrinks to 100 live
    bytes; c1 is created; 400 bytes of journal are then admitted, all
    while CurrentBase is still 1000 (c0, the oldest valid checkpoint,
    keeps CurrentBase pinned at the live size recorded at its own
    creation: "CurrentBase(t) is the maximum of current live bytes and the live
    bytes recorded at the oldest valid checkpoint"; that admission is
    the sole event of the trace below, [Admit 1000 400]). c0 is then
    released (dropping CurrentLive-tracking's pin on it), so the
    *current* live-based bound would use 100 — but the admission
    anchor remembers the 1000 under which those 400 bytes were
    actually admitted (c0's release is not, itself, an event that
    discards any journal chunk: the 400 bytes are still needed to roll
    back to c1, whose own marker they postdate — see NOTES.md). *)
Module BudgetShrinkExample.

Definition trace : list (@Budget.event) := Budget.Admit 1000 400 :: nil.

Example trace_is_admissible : Budget.trace_ok 1 2 nil trace.
Proof. vm_compute. lia. Qed.

Definition final : list Budget.chunk := Budget.run nil trace.

Example logical_journal_is_400 : Budget.sum_sizes final = 400.
Proof. vm_compute. reflexivity. Qed.

Example admission_anchor_is_1000 : Budget.max_bases final = 1000.
Proof. vm_compute. reflexivity. Qed.

(** The naive bound against *current* live bytes (100, after the
    shrink and c0's release) is violated: 400 > (1/2)*100. *)
Example journal_exceeds_alpha_times_current_live :
  ~ (2 * Budget.sum_sizes final <= 1 * 100).
Proof. vm_compute. lia. Qed.

(** The proved bound against the admission anchor (1000, the base
    under which those bytes were actually admitted) still holds:
    400 <= (1/2)*1000. *)
Example journal_within_alpha_times_anchor :
  2 * Budget.sum_sizes final <= 1 * Budget.max_bases final.
Proof. vm_compute. lia. Qed.

Theorem shrink_scenario_debt_relative_to_live_not_anchor :
  ~ (2 * Budget.sum_sizes final <= 1 * 100) /\
  2 * Budget.sum_sizes final <= 1 * Budget.max_bases final.
Proof.
  split; [exact journal_exceeds_alpha_times_current_live | exact journal_within_alpha_times_anchor].
Qed.

End BudgetShrinkExample.
