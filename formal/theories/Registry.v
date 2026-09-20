(** Registry.v — a checkpoint descriptor registry with length-only pruning.

    Each descriptor records three arena lengths and a monotone pruned flag.
    This file uses no journal marker; Journal.v formalizes the separate
    marker-based extension. An
    entry stands for one registered checkpoint's own recorded lengths;
    pruning stands for the effect applying some other (target)
    checkpoint has on every other registry entry.

    Modelling choices (see also NOTES.md):
    - The three arena lengths are bundled in one [lengths] record
      (fields [len_N], [len_C], [len_E]) both for a registry entry and
      for the target being applied, mirroring Frontier.v's
      [map_checkpoint] but kept separate here since Registry.v reasons
      about many entries in one list, not about one checkpoint's arena
      traces.
    - Pruning is modelled as monotone: an entry's [e_pruned] flag can
      only ever be set, never cleared, by [prune_by_lengths] (matching
      Arena.v's Lemma 0 permanence at the single-arena level: once a
      checkpoint is invalidated it never becomes valid again).
    - "Valid by arenas" for Theorem 2(a) is phrased, as Arena.v already
      does, as validity against the single truncation event each arena
      undergoes when the target is applied — see
      [entry_valid_after_rollback] and [single_truncate_valid_iff]
      below, which ties that plain length comparison back to
      [Arena.checkpoint_valid].
    - Theorem 2(d) is mechanised as a comparison between two concrete
      truncation orders acting on three lengths in sequence, since the
      only two arenas without a user [Drop] are N and C (§2(d): "в N и
      C пользовательского Drop нет"), and E's own stamp-fix always
      precedes any element [Drop] there, so the only externally
      observable interruption point for a given order is the one right
      after the arena that has user-visible release code (E) has had
      its stamp fixed. [apply_NCE_upto]/[apply_NEC_upto] compute the
      three arenas' lengths after the first [k] steps of that order
      have been carried out; the physical, element-by-element release
      inside E is not modelled separately (see NOTES.md) because it
      does not change any arena's *length*-based validity, only how
      much memory has been reclaimed so far. *)

From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From Stdlib Require Import List.
Import ListNotations.
From ChampMemory Require Import Arena.

Module Registry.

(** The three recorded arena lengths of one checkpoint (target or
    registry entry), matching Frontier.v's three-arena split. *)
Record lengths := {
  len_N : nat;
  len_C : nat;
  len_E : nat
}.

Record entry := {
  e_seq : nat;
  e_lengths : lengths;
  e_pruned : bool
}.

(** Whether [e]'s recorded lengths exceed the target [T] in some arena
    — the condition under which applying [T] prunes [e] (§2: "длина
    строго больше соответствующей в T"). *)
Definition entry_exceeds (T : lengths) (e : entry) : bool :=
  (T.(len_N) <? e.(e_lengths).(len_N)) ||
  (T.(len_C) <? e.(e_lengths).(len_C)) ||
  (T.(len_E) <? e.(e_lengths).(len_E)).

(** Applying target [T] to one entry: pruning is monotone — an entry
    already pruned stays pruned regardless of how it compares to [T]
    (Arena.v's Lemma 0 permanence, lifted to the registry). *)
Definition prune_entry (T : lengths) (e : entry) : entry :=
  {| e_seq := e.(e_seq);
     e_lengths := e.(e_lengths);
     e_pruned := e.(e_pruned) || entry_exceeds T e |}.

Definition prune_registry (T : lengths) (entries : list entry) : list entry :=
  map (prune_entry T) entries.

Lemma prune_entry_monotone :
  forall T e, e.(e_pruned) = true -> (prune_entry T e).(e_pruned) = true.
Proof.
  intros T e Hpruned.
  unfold prune_entry; simpl.
  rewrite Hpruned; reflexivity.
Qed.

(** * Theorem 2(a): after a completed rollback, not pruned iff valid.

    "Valid by arenas" for one entry against target [T]: each arena's
    recorded length does not exceed [T]'s — i.e. the single truncation
    to [T] that a completed application performs leaves this entry's
    length untouched in every arena (Arena.v, [checkpoint_valid_event]
    on one [Truncate] event). *)
Definition entry_valid_after_rollback (T : lengths) (e : entry) : Prop :=
  e.(e_lengths).(len_N) <= T.(len_N) /\
  e.(e_lengths).(len_C) <= T.(len_C) /\
  e.(e_lengths).(len_E) <= T.(len_E).

(** The tie-in to Arena.v: surviving a single truncation-to-[target]
    event, for one arena, is exactly the plain length comparison used
    above. *)
Lemma single_truncate_valid_iff :
  forall (Value : Type) (len target : nat),
    Arena.checkpoint_valid (Value := Value) len (Arena.Truncate target :: nil) <->
    len <= target.
Proof.
  intros Value len target.
  unfold Arena.checkpoint_valid.
  split.
  - intros H; inversion H as [| e' t' He _ ]; subst; exact He.
  - intros H; constructor; [exact H | constructor].
Qed.

(** A freshly-pruned entry (starting from [e_pruned = false], so this
    is exactly the outcome of one completed rollback to [T] starting
    from an as-yet-unpruned registry, matching §2(a)'s "после
    нормального завершения применения") is, afterwards, not pruned
    exactly when it is valid against [T] in every arena. *)
Theorem prune_correct_iff_valid :
  forall T e,
    e.(e_pruned) = false ->
    (prune_entry T e).(e_pruned) = false <-> entry_valid_after_rollback T e.
Proof.
  intros T e Hstart.
  unfold prune_entry, entry_valid_after_rollback, entry_exceeds; simpl.
  rewrite Hstart; simpl.
  rewrite !orb_false_iff, !Nat.ltb_ge.
  tauto.
Qed.

(** * Theorem 2(d): truncation order and safety under interruption.

    Only arena E carries a user [Drop] (§2(d)); N and C are truncated
    unconditionally, with nothing that could pause between "decided"
    and "done". Given the order in which the three arenas are
    truncated, [apply_*_upto k T L] computes the three arenas' lengths
    after the first [k] steps of that order, starting from the
    pre-rollback lengths [L] and truncating each processed arena to
    [T]'s corresponding component. *)

Definition apply_NCE_upto (k : nat) (T L : lengths) : lengths :=
  match k with
  | 0 => L
  | 1 => {| len_N := T.(len_N); len_C := L.(len_C); len_E := L.(len_E) |}
  | 2 => {| len_N := T.(len_N); len_C := T.(len_C); len_E := L.(len_E) |}
  | _ => T
  end.

Definition apply_NEC_upto (k : nat) (T L : lengths) : lengths :=
  match k with
  | 0 => L
  | 1 => {| len_N := T.(len_N); len_C := L.(len_C); len_E := L.(len_E) |}
  | 2 => {| len_N := T.(len_N); len_C := L.(len_C); len_E := T.(len_E) |}
  | _ => T
  end.

Definition entry_valid_given_current (cur : lengths) (e_len : lengths) : Prop :=
  e_len.(len_N) <= cur.(len_N) /\
  e_len.(len_C) <= cur.(len_C) /\
  e_len.(len_E) <= cur.(len_E).

(** Well-formedness of the starting point: the target never exceeds
    the pre-rollback (live) lengths — truncation only shrinks. *)
Definition target_below_live (T L : lengths) : Prop :=
  T.(len_N) <= L.(len_N) /\ T.(len_C) <= L.(len_C) /\ T.(len_E) <= L.(len_E).

(** For order N -> C -> E, the only interruption point an E-[Drop]
    panic can produce is the one right after E's own step — arena E is
    last, so both N and C are unconditionally done first, and E's
    stamp-fix (step 3 here) always precedes its element release. At
    that point (k = 3, i.e. [T] fully applied) every pruned entry
    (one that exceeds [T] in some arena) is invalid against the
    current lengths in that very arena. This recovers Theorem 2(a) via
    the order-aware computation, rather than assuming it. *)
Theorem order_NCE_safe_at_the_only_reachable_interruption :
  forall T L r,
    target_below_live T L ->
    entry_exceeds T {| e_seq := 0; e_lengths := r; e_pruned := false |} = true ->
    ~ entry_valid_given_current (apply_NCE_upto 3 T L) r.
Proof.
  intros T L r _ Hexceeds Hvalid.
  unfold entry_exceeds in Hexceeds; simpl in Hexceeds.
  unfold apply_NCE_upto in Hvalid.
  destruct Hvalid as [HN [HC HE]].
  apply orb_true_iff in Hexceeds as [Hexceeds | Hexceeds];
    [apply orb_true_iff in Hexceeds as [Hexceeds | Hexceeds] | idtac];
    apply Nat.ltb_lt in Hexceeds; lia.
Qed.

(** Negative Example (§2(d)): with the wrong order N -> E -> C, the
    interruption point reachable by a panic during E's release is
    k = 2 (N and E already at target, C untouched — E is processed
    *before* C in this order, so a panic in E's release can occur
    before C is ever truncated). There, a pruned entry can remain
    valid against every arena's *current* length: C has not shrunk
    yet, so an entry whose only excess is in C is still, at this
    moment, indistinguishable from a genuinely valid one — exactly
    "фронт ниже валидной точки" for the wrong order. *)
Module OrderNECFailsExample.

Definition T : lengths := {| len_N := 5; len_C := 10; len_E := 7 |}.
Definition L : lengths := {| len_N := 5; len_C := 50; len_E := 7 |}.
Definition r : lengths := {| len_N := 5; len_C := 20; len_E := 7 |}.

Example target_below_live_holds : target_below_live T L.
Proof. unfold target_below_live, T, L; simpl; lia. Qed.

Example r_is_pruned_by_T :
  entry_exceeds T {| e_seq := 0; e_lengths := r; e_pruned := false |} = true.
Proof. vm_compute. reflexivity. Qed.

(** At the reachable interruption point of the wrong order (k = 2: N
    and E done, C still at its old, live length), [r] is nonetheless
    fully valid against the current lengths — the invariant Theorem
    2(d) guarantees for the correct order fails here. *)
Example r_valid_at_interrupted_NEC :
  entry_valid_given_current (apply_NEC_upto 2 T L) r.
Proof. vm_compute. repeat split; lia. Qed.

Theorem order_NEC_breaks_theorem_2d :
  entry_exceeds T {| e_seq := 0; e_lengths := r; e_pruned := false |} = true /\
  entry_valid_given_current (apply_NEC_upto 2 T L) r.
Proof. split; [exact r_is_pruned_by_T | exact r_valid_at_interrupted_NEC]. Qed.

End OrderNECFailsExample.

(** * Example (target-validation scenario): pruning before the target check
    leaves a valid checkpoint below the frontier.

    c100, c200 (with a live clone) created in sequence; rolling back to
    c100 prunes c200 by length. A new branch then grows past c200's old
    length up to c300, itself valid and not pruned. Attempting to apply
    the (already pruned, but still-held) clone of c200 *without* first
    checking that c200 itself is a valid target would prune-by-
    length using c200's own lengths as the new target — which prunes
    c300 too, even though c300 remains genuinely valid — and recomputes
    the front below c300's length. Checking the target first (c200 is already
    pruned) rejects the application outright, leaving the registry, and
    the front, untouched and correct. *)
Module R0ScenarioExample.

Definition c100 : lengths := {| len_N := 100; len_C := 100; len_E := 100 |}.
Definition c200 : lengths := {| len_N := 200; len_C := 200; len_E := 200 |}.
Definition c300 : lengths := {| len_N := 300; len_C := 300; len_E := 300 |}.

Definition e100 : entry := {| e_seq := 1; e_lengths := c100; e_pruned := false |}.
Definition e200 : entry := {| e_seq := 2; e_lengths := c200; e_pruned := false |}.
Definition e300 : entry := {| e_seq := 3; e_lengths := c300; e_pruned := false |}.

(** Front of one arena (all three lengths agree in this example) over
    the not-pruned entries of a registry snapshot; 0 if none. *)
Definition front (entries : list entry) : nat :=
  fold_right
    (fun e acc => if e.(e_pruned) then acc else max e.(e_lengths).(len_N) acc)
    0 entries.

Definition registry0 : list entry := [e100; e200].

(** Step 1: rollback to c100 prunes c200 (200 > 100). *)
Definition registry1 : list entry := prune_registry c100 registry0.

Example registry1_prunes_e200 :
  registry1 = [e100; {| e_seq := 2; e_lengths := c200; e_pruned := true |}].
Proof. vm_compute. reflexivity. Qed.

(** Step 2: a new branch grows past 200 up to c300 (registered fresh,
    not pruned: nothing has truncated below 300 on this branch). *)
Definition registry2 : list entry := registry1 ++ [e300].

Example registry2_front_is_300 : front registry2 = 300.
Proof. vm_compute. reflexivity. Qed.

(** Step 3a (WRONG: prune-by-length using c200 as target, without validating
    check that c200 is itself still a valid, not-pruned target) prunes
    c300 too and drops the front below its (still genuinely valid)
    length. *)
Definition registry3_bad : list entry := prune_registry c200 registry2.

Example registry3_bad_prunes_c300_too :
  (nth 2 registry3_bad e100).(e_pruned) = true.
Proof. vm_compute. reflexivity. Qed.

Example registry3_bad_front_drops_below_c300 : front registry3_bad < 300.
Proof. vm_compute. lia. Qed.

(** Step 3b (CORRECT: target validation first) rejects the application because c200's
    own registry entry is already pruned; the registry (and its front)
    are left untouched, still correctly reporting c300 as the front. *)
Definition r0_check_target_c200 (entries : list entry) : bool :=
  match find (fun e => Nat.eqb e.(e_seq) 2) entries with
  | Some e => negb e.(e_pruned)
  | None => false
  end.

Example r0_rejects_the_pruned_target : r0_check_target_c200 registry2 = false.
Proof. vm_compute. reflexivity. Qed.

Example registry_after_r0_rejection_keeps_c300_as_front :
  front registry2 = 300.
Proof. exact registry2_front_is_300. Qed.

Theorem r0_prevents_the_frontier_bug :
  r0_check_target_c200 registry2 = false /\
  front registry2 = 300 /\
  front registry3_bad < 300.
Proof.
  split; [| split].
  - exact r0_rejects_the_pruned_target.
  - exact registry2_front_is_300.
  - exact registry3_bad_front_drops_below_c300.
Qed.

End R0ScenarioExample.

(** * Suffix pruning.

    The implementation keeps the held, undiscarded records in a list in
    registration order and, on a rollback, marks records from the newest
    end while their lengths exceed the target, stopping at the first that
    does not. Among simultaneously valid checkpoints lengths never decrease
    with creation time (the single-arena permanence consequence), so on such a
    list the walk marks exactly the records the full predicate prune
    marks. The list is taken newest-first here, as the walk sees it. *)

Definition lens_le (a b : lengths) : Prop :=
  a.(len_N) <= b.(len_N) /\ a.(len_C) <= b.(len_C) /\ a.(len_E) <= b.(len_E).

(** Newest-first: every record's lengths are at least the next one's. *)
Inductive newest_first : list entry -> Prop :=
| newest_first_nil : newest_first nil
| newest_first_one : forall e, newest_first (e :: nil)
| newest_first_cons : forall a b rest,
    lens_le b.(e_lengths) a.(e_lengths) ->
    newest_first (b :: rest) ->
    newest_first (a :: b :: rest).

(** The walk of the implementation: prune while the lengths exceed the
    target, keep the rest untouched. *)
Fixpoint prune_from_newest (T : lengths) (l : list entry) : list entry :=
  match l with
  | nil => nil
  | e :: rest =>
      if entry_exceeds T e
      then prune_entry T e :: prune_from_newest T rest
      else e :: rest
  end.

Lemma lens_le_trans :
  forall a b c, lens_le a b -> lens_le b c -> lens_le a c.
Proof.
  unfold lens_le; intros a b c [? [? ?]] [? [? ?]]; repeat split; lia.
Qed.

Lemma not_exceeds_below :
  forall T a b,
    lens_le a.(e_lengths) b.(e_lengths) ->
    entry_exceeds T b = false ->
    entry_exceeds T a = false.
Proof.
  unfold entry_exceeds, lens_le.
  intros T a b [HN [HC HE]] Hb.
  rewrite !orb_false_iff, !Nat.ltb_ge in *.
  destruct Hb as [[? ?] ?]; repeat split; lia.
Qed.

Lemma newest_first_bounds :
  forall e rest,
    newest_first (e :: rest) ->
    Forall (fun x => lens_le x.(e_lengths) e.(e_lengths)) rest.
Proof.
  intros e rest H.
  remember (e :: rest) as l eqn:Hl.
  revert e rest Hl.
  induction H as [| e' | a b rest' Hab Hrest IH]; intros e rest Hl.
  - discriminate.
  - injection Hl as He Hr; subst; constructor.
  - injection Hl as He Hr; subst.
    constructor; [exact Hab |].
    specialize (IH b rest' eq_refl).
    eapply Forall_impl; [| exact IH].
    intros x Hx; exact (lens_le_trans _ _ _ Hx Hab).
Qed.

Lemma prune_entry_untouched :
  forall T e,
    e.(e_pruned) = false ->
    entry_exceeds T e = false ->
    prune_entry T e = e.
Proof.
  intros T e Hp Hx.
  unfold prune_entry; rewrite Hp, Hx; simpl.
  destruct e; simpl in *; subst; reflexivity.
Qed.

Lemma newest_first_tail :
  forall e rest, newest_first (e :: rest) -> newest_first rest.
Proof.
  intros e rest H; inversion H; subst; [constructor | assumption].
Qed.

(** Records at most as long as an unexceeding one are untouched by the
    predicate prune. *)
Lemma untouched_below :
  forall T e rest,
    entry_exceeds T e = false ->
    Forall (fun x => lens_le x.(e_lengths) e.(e_lengths)) rest ->
    Forall (fun x => x.(e_pruned) = false) rest ->
    map (prune_entry T) rest = rest.
Proof.
  intros T e rest Hx.
  induction rest as [| x rest' IH]; intros Hb Hp; [reflexivity |].
  inversion Hb as [| ? ? Hxe Hb']; subst.
  inversion Hp as [| ? ? Hxp Hp']; subst.
  simpl; f_equal.
  - apply prune_entry_untouched; [exact Hxp | exact (not_exceeds_below T x e Hxe Hx)].
  - apply IH; assumption.
Qed.

(** On a newest-first list of undiscarded records, the walk equals the
    full predicate prune of every record. *)
Theorem prune_suffix_equiv :
  forall T l,
    newest_first l ->
    Forall (fun e => e.(e_pruned) = false) l ->
    prune_from_newest T l = prune_registry T l.
Proof.
  intros T l Hsorted Hunpruned.
  induction l as [| e rest IH]; [reflexivity |].
  simpl.
  destruct (entry_exceeds T e) eqn:Hx.
  - f_equal.
    apply IH; [eapply newest_first_tail; exact Hsorted | inversion Hunpruned; assumption].
  - inversion Hunpruned as [| ? ? He Hrest]; subst.
    rewrite (prune_entry_untouched T e He Hx).
    f_equal.
    symmetry.
    exact (untouched_below T e rest Hx (newest_first_bounds e rest Hsorted) Hrest).
Qed.

End Registry.
