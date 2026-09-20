(** Journal.v — marker-based rollback for one arena.

    The model is a metadata undo journal for one arena (N or C; it is
    not used for E), with checkpoint markers and a marker-based prune rule.
    A [journal_record] is one undo entry (arena slot, old value) carrying
    an absolute marker. The journal coordinates are never renumbered when
    its head is released. [combined_event] distinguishes a plain
    [Arena.event] (including a fresh-copy write) from a [CLoggedWrite],
    an undo-logged write below the frontier.

    Modelling choices (see NOTES.md for the full list):
    - One arena only; the composition of N and C into one map
      checkpoint is the same three-way product Frontier.v already
      mechanises for the length-only case, not repeated here.
    - A checkpoint's marker m(c) is the journal's tail coordinate at its
      creation (the journal covers [head, tail)); it is passed as the
      plain [nat] parameter [target]. A rollback to c sets tail back to
      m(c), so coordinates are reused by the next branch; the Example at
      the end shows that neither the tail count nor a record's marker
      distinguishes the new branch from the discarded one — the registry's
      irreversible prune does.
    - No intermediate application (rollback) is modelled *within* the
      future trace: this file proves the base case of Theorem 3 (one
      eventual rollback to [target], replaying the journal accumulated
      since the checkpoint's creation, with no nested prior rollback in
      between). a full extension handles nested applications by an
      induction on "which records remain in J" through each
      intermediate application (§3, the two head/tail bullet points);
      composing that induction with the one proved here is left as a
      direct but unmechanised extension (see NOTES.md).
    - [combined_trace_wf] plays the role of "the journal's [old] field
      is always the value truly overwritten" (an implementation
      invariant of a correct journal, not a fact about arbitrary
      traces); it is a hypothesis of the theorem, not something proved
      about a lower-level operational semantics. *)

From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.
From ChampMemory Require Import Arena.

Module Journal.

Section Journal.

Variable Value : Type.

(** One undo record: which slot of the (one, implicit) arena, and the
    value that was there before this write; [jr_marker] is its absolute
    position in the never-renumbered history of appended records. *)
Record journal_record := {
  jr_marker : nat;
  jr_slot : nat;
  jr_old : Value
}.

(** An at-or-above-frontier write, or a fresh-copy write, is a plain
    arena event; a below-frontier logged write is [CLoggedWrite]: it
    writes [new] into [slot] and records [old] under marker [marker]. *)
Inductive combined_event :=
  | CArenaEvent (e : Arena.event Value)
  | CLoggedWrite (marker : nat) (slot : nat) (old new : Value).

Record combined_state := {
  cs_arena : Arena.state Value;
  cs_journal : list journal_record
}.

Definition combined_step (cs : combined_state) (ev : combined_event) : combined_state :=
  match ev with
  | CArenaEvent ae =>
      {| cs_arena := Arena.step cs.(cs_arena) ae; cs_journal := cs.(cs_journal) |}
  | CLoggedWrite m slot old new =>
      {| cs_arena := Arena.step cs.(cs_arena) (Arena.Write slot new);
         cs_journal := cs.(cs_journal) ++ ({| jr_marker := m; jr_slot := slot; jr_old := old |} :: nil) |}
  end.

Definition combined_run (cs0 : combined_state) (trace : list combined_event) : combined_state :=
  fold_left combined_step trace cs0.

Lemma combined_run_cons :
  forall cs0 ev trace, combined_run cs0 (ev :: trace) = combined_run (combined_step cs0 ev) trace.
Proof. intros; reflexivity. Qed.

(** Replay backward, undoing every record whose marker is at
    or above [target] — exactly the records added after the checkpoint
    with marker [target] was created (§3: "добавляет (A,x,old) в
    позицию ≥ m(c)"). *)
Definition replay_to (target : nat) (records : list journal_record) (arena : Arena.state Value) : Arena.state Value :=
  fold_right
    (fun r acc => if target <=? r.(jr_marker) then Arena.step acc (Arena.Write r.(jr_slot) r.(jr_old)) else acc)
    arena records.

(* Stated separately from [replay_to] and proved by [reflexivity] alone
   (no [simpl]), so that [Arena.step] stays folded here: [simpl] would
   otherwise unfold it eagerly and defeat later rewrites that pattern-
   match on [Arena.step _ (Arena.Write _ _)]. *)
Lemma replay_to_cons :
  forall target r records arena,
    replay_to target (r :: records) arena =
    if target <=? r.(jr_marker)
    then Arena.step (replay_to target records arena) (Arena.Write r.(jr_slot) r.(jr_old))
    else replay_to target records arena.
Proof. reflexivity. Qed.

(** Truncate the journal's logical tail to [target], keeping
    exactly the records that predate it. *)
Definition truncate_journal_tail (target : nat) (records : list journal_record) : list journal_record :=
  filter (fun r => r.(jr_marker) <? target) records.

(** Per-event discipline relative to one checkpoint of arena length
    [ell] and marker [target]: a plain event targets a slot at or above [ell] (or
    is an [Append], or a [Truncate] not below [ell]); a logged write's marker is at
    or above [target] (it was added after the checkpoint). *)
Definition event_ok (ell target : nat) (ev : combined_event) : Prop :=
  match ev with
  | CArenaEvent ae => Arena.event_writes_at_or_above ell ae /\ Arena.checkpoint_valid_event ell ae
  | CLoggedWrite m _ _ _ => target <= m
  end.

(** The journal's [old] field is always the value truly at [slot] just
    before the write — the well-formedness a correct journal maintains. *)
Fixpoint combined_trace_wf (cs : combined_state) (trace : list combined_event) : Prop :=
  match trace with
  | [] => True
  | CArenaEvent _ as ev :: rest => combined_trace_wf (combined_step cs ev) rest
  | CLoggedWrite _ slot old _ as ev :: rest =>
      nth_error cs.(cs_arena) slot = Some old /\ combined_trace_wf (combined_step cs ev) rest
  end.

(** * Local arithmetic on [Arena.step]/[Write], reused throughout. *)

Lemma arena_write_preserves_length :
  forall (A : Arena.state Value) x v, length (Arena.step A (Arena.Write x v)) = length A.
Proof.
  intros A x v.
  unfold Arena.step.
  destruct (x <? length A) eqn:Hx.
  - apply Nat.ltb_lt in Hx.
    rewrite length_app, length_app, length_firstn, length_cons, length_nil, length_skipn.
    rewrite Nat.min_l by lia. lia.
  - reflexivity.
Qed.

Lemma arena_step_write_in_range :
  forall (A : Arena.state Value) x v,
    x < length A -> Arena.step A (Arena.Write x v) = firstn x A ++ v :: skipn (S x) A.
Proof.
  intros A x v Hx.
  unfold Arena.step.
  assert (Hb : (x <? length A) = true) by (apply Nat.ltb_lt; exact Hx).
  rewrite Hb. reflexivity.
Qed.

(** Writing back the value already there is a no-op. *)
Lemma write_back_same_value_noop :
  forall (A : Arena.state Value) slot old,
    nth_error A slot = Some old -> Arena.step A (Arena.Write slot old) = A.
Proof.
  intros A slot old Hold.
  assert (Hlt : slot < length A) by (apply nth_error_Some; rewrite Hold; discriminate).
  rewrite (arena_step_write_in_range A slot old Hlt).
  apply firstn_skipn_middle. exact Hold.
Qed.

(** Writing [new] then immediately [old] to the same in-range slot is
    the same as writing [old] directly: the intermediate [new] leaves
    no trace. *)
Lemma write_then_undo_cancels :
  forall (A : Arena.state Value) slot old new,
    slot < length A ->
    Arena.step (Arena.step A (Arena.Write slot new)) (Arena.Write slot old) = Arena.step A (Arena.Write slot old).
Proof.
  intros A slot old new Hlt.
  rewrite (arena_step_write_in_range A slot new Hlt).
  set (A' := firstn slot A ++ new :: skipn (S slot) A).
  assert (Hlen : length A' = length A).
  { unfold A'. rewrite length_app, length_firstn, length_cons, length_skipn.
    rewrite Nat.min_l by lia. lia. }
  assert (Hlt' : slot < length A') by lia.
  rewrite (arena_step_write_in_range A' slot old Hlt').
  assert (Hfirst : firstn slot A' = firstn slot A).
  { unfold A'. rewrite Arena.firstn_app_le by (rewrite length_firstn; lia).
    rewrite firstn_firstn, Nat.min_id. reflexivity. }
  assert (Hrest : skipn (S slot) A' = skipn (S slot) A).
  { unfold A'. rewrite skipn_app, length_firstn, Nat.min_l by lia.
    rewrite skipn_all2 by (rewrite length_firstn; lia).
    replace (S slot - slot) with 1 by lia.
    reflexivity. }
  rewrite Hfirst, Hrest.
  rewrite (arena_step_write_in_range A slot old Hlt).
  reflexivity.
Qed.

(** The prefix [0, ell) of the result of one [Write] depends only on
    the prefix [0, ell) of the arena it is applied to (not on anything
    beyond index [ell]). This is the key "locality" fact behind
    commuting a replay sequence past an arena-only event above [ell]. *)
Lemma step_write_prefix_depends_only_on_prefix :
  forall ell (A A' : Arena.state Value) x v,
    ell <= length A -> ell <= length A' ->
    firstn ell A = firstn ell A' ->
    firstn ell (Arena.step A (Arena.Write x v)) = firstn ell (Arena.step A' (Arena.Write x v)).
Proof.
  intros ell A A' x v HlenA HlenA' Heq.
  unfold Arena.step.
  destruct (x <? ell) eqn:Hxell.
  - apply Nat.ltb_lt in Hxell.
    assert (HxA : x < length A) by lia.
    assert (HxA' : x < length A') by lia.
    assert (HxAb : (x <? length A) = true) by (apply Nat.ltb_lt; exact HxA).
    assert (HxA'b : (x <? length A') = true) by (apply Nat.ltb_lt; exact HxA').
    rewrite HxAb, HxA'b.
    rewrite !firstn_app, !length_firstn, !length_cons, !length_nil.
    rewrite (Nat.min_l x (length A)) by lia.
    rewrite (Nat.min_l x (length A')) by lia.
    rewrite (firstn_firstn A ell x), (firstn_firstn A' ell x).
    rewrite (Nat.min_r ell x) by lia.
    assert (Hsingleton : forall n, 1 <= n -> firstn n (v :: nil) = v :: nil).
    { intros n Hn. destruct n as [|n]; [lia|]. simpl. rewrite firstn_nil. reflexivity. }
    rewrite !(Hsingleton (ell - x)) by lia.
    assert (Hpx : firstn x A = firstn x A').
    { transitivity (firstn x (firstn ell A)).
      - rewrite firstn_firstn, Nat.min_l by lia. reflexivity.
      - rewrite Heq, firstn_firstn, Nat.min_l by lia. reflexivity. }
    assert (Hskip : firstn (ell - x - 1) (skipn (S x) A) = firstn (ell - x - 1) (skipn (S x) A')).
    { rewrite (firstn_skipn_comm (ell - x - 1) (S x) A).
      rewrite (firstn_skipn_comm (ell - x - 1) (S x) A').
      replace (S x + (ell - x - 1)) with ell by lia.
      rewrite Heq. reflexivity. }
    rewrite Hpx, Hskip.
    reflexivity.
  - apply Nat.ltb_ge in Hxell.
    destruct (x <? length A) eqn:HA; destruct (x <? length A') eqn:HA'.
    + apply Nat.ltb_lt in HA, HA'.
      rewrite (Arena.firstn_app_le (firstn x A)) by (rewrite length_firstn; lia).
      rewrite (Arena.firstn_app_le (firstn x A')) by (rewrite length_firstn; lia).
      rewrite firstn_firstn, firstn_firstn, (Nat.min_l ell x) by lia.
      exact Heq.
    + apply Nat.ltb_lt in HA. apply Nat.ltb_ge in HA'.
      rewrite (Arena.firstn_app_le (firstn x A)) by (rewrite length_firstn; lia).
      rewrite firstn_firstn, (Nat.min_l ell x) by lia.
      exact Heq.
    + apply Nat.ltb_ge in HA. apply Nat.ltb_lt in HA'.
      rewrite (Arena.firstn_app_le (firstn x A')) by (rewrite length_firstn; lia).
      rewrite firstn_firstn, (Nat.min_l ell x) by lia.
      exact Heq.
    + exact Heq.
Qed.

(** * Replaying a fixed record list. *)

Lemma replay_to_preserves_length :
  forall target records (arena : Arena.state Value),
    length (replay_to target records arena) = length arena.
Proof.
  intros target records.
  induction records as [|r records IH]; intros arena.
  - reflexivity.
  - rewrite replay_to_cons.
    destruct (target <=? r.(jr_marker)) eqn:Hcond; cbn iota.
    + rewrite arena_write_preserves_length. apply IH.
    + apply IH.
Qed.

(** Replaying a fixed record list commutes, on the prefix [0, ell),
    with an arena-only event that only touches slots at or above [ell]
    (or is an [Append], or a [Truncate] not below [ell]). *)
Lemma replay_to_prefix_commutes_with_safe_step :
  forall ell target records (A : Arena.state Value) ae,
    ell <= length A ->
    Arena.event_writes_at_or_above ell ae ->
    Arena.checkpoint_valid_event ell ae ->
    firstn ell (replay_to target records (Arena.step A ae)) = firstn ell (replay_to target records A).
Proof.
  intros ell target records.
  induction records as [|r records IH]; intros A ae Hlen Hwrite Hvalid.
  - apply Arena.step_preserves_prefix; assumption.
  - rewrite !replay_to_cons.
    destruct (target <=? r.(jr_marker)) eqn:Hcond; cbn iota.
    + apply step_write_prefix_depends_only_on_prefix.
      * rewrite replay_to_preserves_length. apply (Arena.step_length_lower_bound ell A ae Hlen Hvalid).
      * rewrite replay_to_preserves_length. exact Hlen.
      * apply IH; assumption.
    + apply IH; assumption.
Qed.

Lemma replay_to_app_singleton :
  forall target records r (arena : Arena.state Value),
    replay_to target (records ++ r :: nil) arena =
    replay_to target records
      (if target <=? r.(jr_marker) then Arena.step arena (Arena.Write r.(jr_slot) r.(jr_old)) else arena).
Proof.
  intros target records r arena.
  unfold replay_to.
  rewrite fold_right_app.
  reflexivity.
Qed.

(** A record list all of whose markers predate [target] replays to a
    no-op: none of them are undone, matching "the prefix of J up to
    [target] belongs to the checkpoint and is left alone" (§3). *)
Lemma replay_to_noop_when_all_below_target :
  forall target records (arena : Arena.state Value),
    Forall (fun r => r.(jr_marker) < target) records ->
    replay_to target records arena = arena.
Proof.
  intros target records.
  induction records as [|r records IH]; intros arena Hall.
  - reflexivity.
  - inversion Hall as [| r' records' Hr Hrest ]; subst.
    rewrite replay_to_cons.
    assert (Hcond : (target <=? r.(jr_marker)) = false) by (apply Nat.leb_gt; exact Hr).
    rewrite Hcond. cbn iota.
    apply IH. exact Hrest.
Qed.

(** * Theorem 3: replay restores the prefix. *)

(** The invariant carried through the trace: replaying the state's
    current journal from its current arena still recovers [s0]'s
    prefix [0, ell). *)
Definition invariant (ell target : nat) (s0 : Arena.state Value) (cs : combined_state) : Prop :=
  ell <= length cs.(cs_arena) /\
  firstn ell (replay_to target cs.(cs_journal) cs.(cs_arena)) = firstn ell s0.

Lemma event_ok_arena_predicates :
  forall ell target ae,
    event_ok ell target (CArenaEvent ae) ->
    Arena.event_writes_at_or_above ell ae /\ Arena.checkpoint_valid_event ell ae.
Proof. intros ell target ae Hok; exact Hok. Qed.

(* Stated and proved by [reflexivity] alone (full conversion checking,
   which — unlike [simpl]/[cbn] mid-proof — never leaves the goal in an
   inconvenient partially-unfolded shape) so that the two branches of
   [combined_step_preserves_invariant] below can [rewrite] against an
   exact, controlled syntactic form instead of whatever a tactic's
   reduction heuristics happen to produce. *)
Lemma invariant_after_CArenaEvent :
  forall ell target s0 cs ae,
    invariant ell target s0 (combined_step cs (CArenaEvent ae)) =
    (ell <= length (Arena.step cs.(cs_arena) ae) /\
     firstn ell (replay_to target cs.(cs_journal) (Arena.step cs.(cs_arena) ae)) = firstn ell s0).
Proof. reflexivity. Qed.

Lemma invariant_after_CLoggedWrite :
  forall ell target s0 cs m slot old new,
    invariant ell target s0 (combined_step cs (CLoggedWrite m slot old new)) =
    (ell <= length (Arena.step cs.(cs_arena) (Arena.Write slot new)) /\
     firstn ell (replay_to target
                   (cs.(cs_journal) ++ {| jr_marker := m; jr_slot := slot; jr_old := old |} :: nil)
                   (Arena.step cs.(cs_arena) (Arena.Write slot new)))
     = firstn ell s0).
Proof. reflexivity. Qed.

Lemma combined_step_preserves_invariant :
  forall ell target s0 cs ev,
    invariant ell target s0 cs ->
    event_ok ell target ev ->
    (match ev with CLoggedWrite _ slot old _ => nth_error cs.(cs_arena) slot = Some old | _ => True end) ->
    invariant ell target s0 (combined_step cs ev).
Proof.
  intros ell target s0 cs ev [Hlen Hpref] Hok Hwf.
  destruct ev as [ae | m slot old new].
  - destruct (event_ok_arena_predicates ell target ae Hok) as [Hwrite Hvalid].
    rewrite (invariant_after_CArenaEvent ell target s0 cs ae). split.
    + apply (Arena.step_length_lower_bound ell cs.(cs_arena) ae Hlen Hvalid).
    + rewrite (replay_to_prefix_commutes_with_safe_step ell target cs.(cs_journal) cs.(cs_arena) ae Hlen Hwrite Hvalid).
      exact Hpref.
  - simpl in Hok, Hwf.
    assert (Hslt : slot < length cs.(cs_arena)) by (apply nth_error_Some; rewrite Hwf; discriminate).
    rewrite (invariant_after_CLoggedWrite ell target s0 cs m slot old new). split.
    + rewrite arena_write_preserves_length. exact Hlen.
    + rewrite (replay_to_app_singleton target cs.(cs_journal)
                 {| jr_marker := m; jr_slot := slot; jr_old := old |} (Arena.step cs.(cs_arena) (Arena.Write slot new))).
      cbn [jr_marker jr_slot jr_old].
      assert (Hcond : (target <=? m) = true) by (apply Nat.leb_le; exact Hok).
      rewrite Hcond. cbn iota.
      rewrite (write_then_undo_cancels cs.(cs_arena) slot old new Hslt).
      rewrite (write_back_same_value_noop cs.(cs_arena) slot old Hwf).
      exact Hpref.
Qed.

Lemma invariant_preserved_by_trace :
  forall ell target s0 trace cs,
    invariant ell target s0 cs ->
    Forall (event_ok ell target) trace ->
    combined_trace_wf cs trace ->
    invariant ell target s0 (combined_run cs trace).
Proof.
  intros ell target s0 trace.
  induction trace as [|ev trace IH]; intros cs Hinv Hok Hwf.
  - exact Hinv.
  - inversion Hok as [| ev' trace' Hok_ev Hok_rest Heqtr ]; subst.
    rewrite combined_run_cons.
    apply IH.
    + apply combined_step_preserves_invariant.
      * exact Hinv.
      * exact Hok_ev.
      * destruct ev as [ae | m slot old new]; simpl in Hwf; try exact I; tauto.
    + exact Hok_rest.
    + destruct ev as [ae | m slot old new]; simpl in Hwf; [exact Hwf | tauto].
Qed.

(** Theorem 3 (§3): for a checkpoint of arena length [ell] = [length s0]
    and marker [target] (the journal's size at its creation, so every
    record predating it has marker [< target], [Hjs0]), if every event
    since its creation obeys the write-class discipline ([Hok]) and the
    journal's recorded [old] values are accurate ([Hwf]), then replaying
    the journal accumulated by the end of the trace, backward to
    [target], restores exactly the prefix [0, ell) the arena had at the
    checkpoint's creation. *)
Theorem rollback_restores_prefix :
  forall (s0 : Arena.state Value) (js0 : list journal_record) (target : nat) (trace : list combined_event),
    Forall (fun r => r.(jr_marker) < target) js0 ->
    Forall (event_ok (length s0) target) trace ->
    combined_trace_wf {| cs_arena := s0; cs_journal := js0 |} trace ->
    let final := combined_run {| cs_arena := s0; cs_journal := js0 |} trace in
    firstn (length s0) (replay_to target final.(cs_journal) final.(cs_arena)) = firstn (length s0) s0.
Proof.
  intros s0 js0 target trace Hjs0 Hok Hwf.
  assert (Hinv0 : invariant (length s0) target s0 {| cs_arena := s0; cs_journal := js0 |}).
  { split.
    - apply Nat.le_refl.
    - simpl. rewrite (replay_to_noop_when_all_below_target target js0 s0 Hjs0). reflexivity. }
  destruct (invariant_preserved_by_trace (length s0) target s0 trace
              {| cs_arena := s0; cs_journal := js0 |} Hinv0 Hok Hwf) as [_ Hfinal].
  exact Hfinal.
Qed.

End Journal.

Arguments journal_record {Value}.
Arguments jr_marker {Value}.
Arguments jr_slot {Value}.
Arguments jr_old {Value}.
Arguments combined_event {Value}.
Arguments combined_state {Value}.
Arguments cs_arena {Value}.
Arguments cs_journal {Value}.
Arguments CArenaEvent {Value}.
Arguments CLoggedWrite {Value}.
Arguments combined_step {Value}.
Arguments combined_run {Value}.
Arguments replay_to {Value}.
Arguments truncate_journal_tail {Value}.
Arguments event_ok {Value}.
Arguments combined_trace_wf {Value}.
Arguments rollback_restores_prefix {Value}.

End Journal.
