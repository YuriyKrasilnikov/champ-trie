(** Arena.v — single-arena checkpoint validity and irreversible truncation.

    Stands for: a single arena A (one of N/C/E in the specification): an
    append-only vector of values, with in-place overwrite of an already
    allocated slot and truncation (the effect, on this one arena, of
    applying/rolling back to a checkpoint). "Точка арены" (an arena
    checkpoint) stands for the length ℓ recorded at its creation; its
    validity is Lemma 0 of §0: "применение точки с длиной ℓ' < ℓ_A(c)
    делает c невалидной навсегда" (applying/truncating to a length below
    a checkpoint's length invalidates it forever), together with the
    "монотонность" half — a checkpoint valid at a later time was already
    valid at every earlier time in between.

    Modelling choices (see also NOTES.md):
    - Time is represented positionally: "the state at time t" means "the
      arena after replaying the first t events of the trace since some
      reference point." There is no wall-clock; only trace order matters,
      matching the specification's own use of "момент" as a position in
      a sequence of arena operations.
    - The per-slot tail stamp of §0 ("штамп хвоста слота ℓ−1") is not
      modelled as a separate field. Instead, [checkpoint_valid] directly
      encodes its semantic effect: a checkpoint is valid against a trace
      exactly when no [Truncate] event in that trace ever dropped the
      arena below the checkpoint's length. This is equivalent to the
      stamp discipline (a slot's stamp only changes when it is dropped by
      a truncation and something is later placed above it), and is the
      simplification this development makes.
    - Frames and allocator overflow are out of scope: [Append] and
      in-range [Write] always succeed; there is no failure/panic case.
    - [Write] outside the current length is modelled as a no-op rather
      than as an error. Every lemma about [Write] below is stated for the
      in-range case via the [event_writes_at_or_above] side condition and
      an explicit range hypothesis where needed; the real API's
      precondition "x < length" is a hypothesis the caller must supply,
      not a fact this file needs to enforce operationally.
*)

From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.

Module Arena.

Section Arena.

(** The arena carries values of an abstract type; nothing here inspects
    a value's identity or requires it to be comparable, so no equality
    parameter is needed at this layer (decidable equality on values is
    introduced where a later file actually compares recorded content,
    e.g. Journal.v). *)
Variable Value : Type.

(** One event applied to the arena. [Append] models bump allocation at
    the end; [Write] models an in-place overwrite of an already
    allocated slot; [Truncate] models discarding a suffix, the effect an
    applied/rolled-back checkpoint has on this arena. *)
Inductive event :=
  | Append (v : Value)
  | Write (slot : nat) (v : Value)
  | Truncate (len : nat).

Definition state := list Value.

(** A single step. An out-of-range [Write] is a modelling no-op: real
    callers only ever issue writes with [slot < length state] (the
    specification's "write x v (x < length)"), and every theorem below
    that concerns [Write] carries that fact as an explicit hypothesis
    rather than relying on this no-op branch. *)
Definition step (s : state) (e : event) : state :=
  match e with
  | Append v => s ++ (v :: nil)
  | Write x v =>
      if x <? length s
      then firstn x s ++ (v :: nil) ++ skipn (S x) s
      else s
  | Truncate len => firstn len s
  end.

Definition run (s0 : state) (trace : list event) : state :=
  fold_left step trace s0.

Lemma run_nil : forall s0, run s0 [] = s0.
Proof. intros s0; reflexivity. Qed.

Lemma run_cons : forall s0 e trace, run s0 (e :: trace) = run (step s0 e) trace.
Proof. intros s0 e trace; reflexivity. Qed.

Lemma run_app : forall s0 t1 t2, run s0 (t1 ++ t2) = run (run s0 t1) t2.
Proof. intros s0 t1 t2; unfold run; apply fold_left_app. Qed.

(** A checkpoint stands for the arena length recorded at its creation
    (§0: "точка арены = (владелец, длина ℓ, штамп хвоста слота ℓ−1)";
    the owner is fixed to this one arena in this single-arena file, and
    the tail stamp is folded into [checkpoint_valid] below). *)
Definition checkpoint := nat.

(** Whether one event, on its own, is compatible with a checkpoint of
    length [c] remaining valid — i.e. it is not a truncation below [c]. *)
Definition checkpoint_valid_event (c : checkpoint) (e : event) : Prop :=
  match e with
  | Truncate len => c <= len
  | _ => True
  end.

(** A checkpoint of length [c] is valid against a trace of events that
    happened since its creation exactly when none of those events
    truncated the arena below [c] (§0, Lemma 0). *)
Definition checkpoint_valid (c : checkpoint) (trace : list event) : Prop :=
  Forall (checkpoint_valid_event c) trace.

Lemma checkpoint_valid_cons : forall c e trace,
  checkpoint_valid c (e :: trace) <->
  checkpoint_valid_event c e /\ checkpoint_valid c trace.
Proof.
  intros c e trace; unfold checkpoint_valid; split.
  - intros H; inversion H; auto.
  - intros [He Ht]; constructor; assumption.
Qed.

Lemma checkpoint_valid_app : forall c t1 t2,
  checkpoint_valid c (t1 ++ t2) <-> checkpoint_valid c t1 /\ checkpoint_valid c t2.
Proof. intros c t1 t2; unfold checkpoint_valid; apply Forall_app. Qed.

(** Backward monotonicity (§0, Lemma 0: "среди одновременно валидных
    точек длины не убывают..."/"валидна и в t1"): a checkpoint valid
    against a trace is valid against every prefix of that trace, i.e.
    against the trace as it stood at any earlier moment. *)
Theorem checkpoint_valid_prefix : forall c trace k,
  checkpoint_valid c trace -> checkpoint_valid c (firstn k trace).
Proof.
  intros c trace.
  induction trace as [|e trace IH]; intros k Hvalid.
  - destruct k; simpl; constructor.
  - destruct k as [|k]; simpl.
    + constructor.
    + apply checkpoint_valid_cons in Hvalid as [He Ht].
      constructor; [exact He | apply IH; exact Ht].
Qed.

(** Lemma 0 (§0, "необратимость"): once a trace prefix contains a
    truncation below [c], every extension of that prefix stays invalid
    forever — invalidity cannot be undone by further events. *)
Theorem truncation_below_invalidates_forever :
  forall c t1 t2,
    ~ checkpoint_valid c t1 ->
    ~ checkpoint_valid c (t1 ++ t2).
Proof.
  intros c t1 t2 Hbad Hvalid.
  apply checkpoint_valid_app in Hvalid as [Hvalid1 _].
  exact (Hbad Hvalid1).
Qed.

(** The lemma in the form the specification states it: a truncation to [len]
    invalidates, forever, every checkpoint whose recorded length is
    strictly greater than [len] (§0, Lemma 0, restated as "truncation
    below l invalidates every checkpoint with length > l permanently"). *)
Theorem truncate_invalidates_checkpoints_above :
  forall len c t2,
    len < c ->
    ~ checkpoint_valid c (Truncate len :: t2).
Proof.
  intros len c t2 Hlt.
  apply (truncation_below_invalidates_forever c [Truncate len] t2).
  intros Hvalid.
  apply checkpoint_valid_cons in Hvalid as [Hevent _].
  simpl in Hevent.
  lia.
Qed.

(** One step never drops the arena below [c] as long as [c] was already
    a lower bound on the length and the event is compatible with [c]
    remaining valid. *)
Lemma step_length_lower_bound :
  forall c s e,
    c <= length s ->
    checkpoint_valid_event c e ->
    c <= length (step s e).
Proof.
  intros c s e Hlen Hevent.
  unfold step.
  destruct e as [v | x v | len].
  - rewrite length_app; simpl; lia.
  - destruct (x <? length s) eqn:Hcmp.
    + apply Nat.ltb_lt in Hcmp.
      rewrite length_app, length_app, length_firstn, length_skipn.
      simpl length.
      rewrite Nat.min_l by lia.
      lia.
    + exact Hlen.
  - simpl in Hevent.
    rewrite length_firstn.
    lia.
Qed.

(** While a checkpoint stays valid, the arena never drops below its
    recorded length. *)
Theorem run_length_lower_bound :
  forall c trace s0,
    c <= length s0 ->
    checkpoint_valid c trace ->
    c <= length (run s0 trace).
Proof.
  intros c trace.
  induction trace as [|e trace IH]; intros s0 Hlen Hvalid.
  - exact Hlen.
  - apply checkpoint_valid_cons in Hvalid as [He Ht].
    rewrite run_cons.
    apply IH.
    + apply (step_length_lower_bound c s0 e Hlen He).
    + exact Ht.
Qed.

(** Whether a [Write] event, on its own, targets a slot at or above a
    given bound. This stands for the frontier discipline of Theorem 1
    ("структурная запись в слот x ... удовлетворяет x ≥ F_A(t)")
    specialised to one fixed bound; Frontier.v derives, for a specific
    checkpoint, that the dynamic bound F_A(t) is always at least that
    checkpoint's own recorded length, and reduces to this notion. *)
Definition event_writes_at_or_above (c : nat) (e : event) : Prop :=
  match e with
  | Write x _ => c <= x
  | _ => True
  end.

Lemma firstn_app_le :
  forall {A : Type} (l1 l2 : list A) n,
    n <= length l1 -> firstn n (l1 ++ l2) = firstn n l1.
Proof.
  intros A l1.
  induction l1 as [|a l1 IH]; intros l2 n Hn; simpl in *.
  - assert (n = 0) as -> by lia. reflexivity.
  - destruct n as [|n]; simpl.
    + reflexivity.
    + f_equal. apply IH. lia.
Qed.

(** One step preserves the prefix [0, c) of the arena, provided the
    checkpoint stays valid through this step (no truncation below [c])
    and, if the step is a write, it targets a slot at or above [c]. *)
Lemma step_preserves_prefix :
  forall c s e,
    c <= length s ->
    event_writes_at_or_above c e ->
    checkpoint_valid_event c e ->
    firstn c (step s e) = firstn c s.
Proof.
  intros c s e Hlen Hwrite Htrunc.
  unfold step.
  destruct e as [v | x v | len].
  - apply firstn_app_le; lia.
  - simpl in Hwrite.
    destruct (x <? length s) eqn:Hcmp.
    + apply Nat.ltb_lt in Hcmp.
      assert (Hcx : c <= length (firstn x s)).
      { rewrite length_firstn, Nat.min_l by lia. exact Hwrite. }
      rewrite firstn_app_le by exact Hcx.
      rewrite firstn_firstn.
      rewrite Nat.min_l by exact Hwrite.
      reflexivity.
    + reflexivity.
  - simpl in Htrunc.
    rewrite firstn_firstn.
    rewrite Nat.min_l by exact Htrunc.
    reflexivity.
Qed.

(** The key reusable fact behind Theorem 1 (§1): if a checkpoint of
    length [c] stays valid across a trace, and every write in that
    trace targets a slot at or above [c], then the prefix [0, c) of the
    arena at the end of the trace equals the prefix at the start — the
    structural content the checkpoint recorded is untouched. *)
Theorem frontier_discipline_preserves_prefix :
  forall c trace s0,
    c <= length s0 ->
    checkpoint_valid c trace ->
    Forall (event_writes_at_or_above c) trace ->
    firstn c (run s0 trace) = firstn c s0.
Proof.
  intros c trace.
  induction trace as [|e trace IH]; intros s0 Hlen Hvalid Hwrites.
  - reflexivity.
  - apply checkpoint_valid_cons in Hvalid as [Hve Hvt].
    inversion Hwrites as [| e' t' Hwe Hwt Heq]; subst.
    rewrite run_cons.
    rewrite (IH (step s0 e) (step_length_lower_bound c s0 e Hlen Hve) Hvt Hwt).
    apply step_preserves_prefix; assumption.
Qed.

End Arena.

(* [Value] is made implicit on every definition where it is recoverable
   from another argument (a state, an event, or a bound already tied to
   one). [state] and [event] are themselves the only source of that
   information when used as bare types, so their own [Value] stays
   explicit; everywhere else it is elided. *)
Arguments Append {Value}.
Arguments Write {Value}.
Arguments Truncate {Value}.
Arguments step {Value}.
Arguments run {Value}.
Arguments checkpoint_valid_event {Value}.
Arguments checkpoint_valid {Value}.
Arguments event_writes_at_or_above {Value}.
Arguments run_nil {Value}.
Arguments run_cons {Value}.
Arguments run_app {Value}.
Arguments checkpoint_valid_cons {Value}.
Arguments checkpoint_valid_app {Value}.
Arguments checkpoint_valid_prefix {Value}.
Arguments truncation_below_invalidates_forever {Value}.
Arguments truncate_invalidates_checkpoints_above {Value}.
Arguments step_length_lower_bound {Value}.
Arguments run_length_lower_bound {Value}.
Arguments step_preserves_prefix {Value}.
Arguments frontier_discipline_preserves_prefix {Value}.

End Arena.
