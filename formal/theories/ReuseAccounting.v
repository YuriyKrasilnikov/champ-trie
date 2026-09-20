(** ReuseAccounting.v — the status of one position of one arena, and the
    invariant the bookkeeping keeps. One global sequence line: a checkpoint
    registered at a number captures the state at that number. A position is
    LIVE — part of the trie the current root reaches, carrying at most a history
    (the number its current lifetime began at and the stretches of numbers it
    spent dead before it) — or DEAD under a protection window, or FREE, or
    DROPPED: untracked from here on, and counted as such.

    Beside the recorded data each position carries its true history: the
    stretches of numbers during which a version fixed at that number reaches it,
    one per lifetime of the content sitting there, closed stretches in the ghost
    list and the current one open from the number the lifetime began at. The
    recorded data is read by [reads_at]: a live position with a history is read
    live at the numbers at or after its start that no recorded gap holds, one
    without a history at every number, a dead position by [rule_live].

    The two readings meet at the numbers of the held checkpoints: [Sound] says
    every number a held checkpoint carries at which the position was truly alive
    is read live — what keeps a claim from handing out a position some held
    version reaches — and [Exact] the converse, which is what makes a rollback
    move exactly the positions whose true state changes. Only a budget drop of a
    live position's history breaks [Exact]; nothing breaks [Sound].

    Both quantify over the checkpoints that can name the position — those whose
    saved length passes it — which is the audience the records are kept for. *)
From Stdlib Require Import Arith Lia List Bool Setoid.
Import ListNotations.
From ChampMemory Require Import ReuseInventory ReuseLiveness.
Import ReuseInventory.
Import ReuseLiveness.

Module ReuseAccounting.

(** * The status of one position *)
Inductive status : Type :=
  | SLive (open : nat) (rec : option (nat * list stretch))
  | SDead (e : entry) (f l : nat)
  | SFree
  | SDropped
  | SNone.

Definition is_live (st : status) : Prop :=
  match st with SLive _ _ => True | _ => False end.
(** The gaps the record holds, the number its lifetime is recorded from. *)
Definition gaps_of (st : status) : list stretch :=
  match st with
  | SLive _ (Some (_, gs)) => gs
  | SDead e _ _ => e_gaps e
  | _ => []
  end.
Definition from_of (st : status) : nat :=
  match st with
  | SLive _ (Some (lf, _)) => lf
  | SDead e _ _ => e_from e
  | _ => 0
  end.
Definition regaps (st : status) (gs : list stretch) : status :=
  match st with
  | SLive open (Some (lf, _)) => SLive open (Some (lf, gs))
  | SDead e f l =>
      SDead {| e_from := e_from e; e_death := e_death e; e_gaps := gs |} f l
  | _ => st
  end.
(** The rule: what the recorded data says about a number. *)
Definition reads_at (st : status) (t : nat) : Prop :=
  match st with
  | SLive _ None => True
  | SLive _ (Some (lf, gs)) => lf <= t /\ ~ in_gaps gs t
  | SDead e _ _ => rule_live e t
  | _ => False
  end.
(** The truth: a live position's stretch is open from the number it began at. *)
Definition truly_at (st : status) (h : list stretch) (t : nat) : Prop :=
  match st with SLive open _ => alive_open h open t | _ => alive h t end.
(** Nothing recorded lies at or beyond the clock. *)
Definition stat_ok (time : nat) (st : status) : Prop :=
  (forall b d, In (b, d) (gaps_of st) -> d <= time) /\ from_of st <= time /\
  match st with
  | SLive open _ => open <= time
  | SDead e _ _ => e_death e <= time
  | _ => True
  end.

Record state (Root : Type) := {
  ar_time : nat; ar_len : nat; ar_root : Root; ar_held : list (cp Root);
  ar_stat : nat -> status; ar_hist : nat -> list stretch }.
Arguments ar_time {Root}. Arguments ar_len {Root}. Arguments ar_root {Root}.
Arguments ar_held {Root}. Arguments ar_stat {Root}. Arguments ar_hist {Root}.

Section Machine.
Variable Root : Type.
Variable reach : Root -> nat -> Prop.
Local Abbreviation ST := (state Root).
Local Abbreviation CP := (cp Root).

Definition truly (s : ST) (p t : nat) : Prop :=
  truly_at (ar_stat s p) (ar_hist s p) t.
Definition reads (s : ST) (p t : nat) : Prop := reads_at (ar_stat s p) t.

(** * The invariant *)
(** Shape: a held checkpoint was registered in the past over a prefix of the
    arena, nothing recorded or ghosted lies beyond the clock, and a position is
    allocated exactly when it has a status. *)
Definition Wf (s : ST) : Prop :=
  (forall c, In c (ar_held s) -> cp_seq c < ar_time s /\ cp_len c <= ar_len s) /\
  (forall p b d, In (b, d) (ar_hist s p) -> d <= ar_time s) /\
  (forall p, stat_ok (ar_time s) (ar_stat s p)) /\
  (forall p, ar_len s <= p -> ar_stat s p = SNone /\ ar_hist s p = []) /\
  (forall p, p < ar_len s -> ar_stat s p <> SNone).
(** The capture principle: a checkpoint's root reaches a position exactly when
    the position lay inside the prefix it saved and was truly alive at the
    number it was registered at. *)
Definition Captures (s : ST) : Prop :=
  forall c p, In c (ar_held s) ->
    (reach (cp_root c) p <-> p < cp_len c /\ truly s p (cp_seq c)).
(** The current root reaches exactly the positions whose stretch is open. *)
Definition LiveIsReached (s : ST) : Prop :=
  forall p, reach (ar_root s) p <-> is_live (ar_stat s p).
(** Every number a held checkpoint carries at which the position was alive is
    read as live — unless the position is untracked, never to be handed out. *)
Definition Sound (s : ST) : Prop :=
  forall c p, In c (ar_held s) -> p < cp_len c -> ar_stat s p <> SDropped ->
    truly s p (cp_seq c) -> reads s p (cp_seq c).
(** … and no other number a held checkpoint carries is read as live. *)
Definition Exact (s : ST) : Prop :=
  forall c p, In c (ar_held s) -> p < cp_len c ->
    reads s p (cp_seq c) -> truly s p (cp_seq c).
(** A dead position's window brackets the number of every held version that
    reaches it. *)
Definition Protected (s : ST) : Prop :=
  forall p e f l, ar_stat s p = SDead e f l ->
    forall c, In c (ar_held s) -> reach (cp_root c) p ->
      f <= cp_seq c /\ cp_seq c <= l.
Definition Inv (s : ST) : Prop :=
  Wf s /\ Captures s /\ LiveIsReached s /\ Sound s /\ Protected s.

(** * Reading the clock *)
Lemma nothing_is_alive_at_the_clock : forall h t,
  (forall b d, In (b, d) h -> d <= t) -> ~ alive h t.
Proof. intros h t Hc [b [d [Hin Hr]]]. pose proof (Hc b d Hin). lia. Qed.
Lemma the_clock_sees_the_live_positions : forall s p, Wf s ->
  (truly s p (ar_time s) <-> is_live (ar_stat s p)).
Proof. intros s p [_ [Hh [Hsok _]]]. unfold truly, truly_at.
  pose proof (Hsok p) as Hok. destruct (ar_stat s p) eqn:E; simpl in *;
    try (split; [intros Ha; destruct (nothing_is_alive_at_the_clock _ _ (Hh p) Ha)
                | intros []]).
  split; [intros _; exact I | intros _; right; exact (proj2 (proj2 Hok))]. Qed.
Lemma the_clock_is_read_live_on_the_live_positions : forall s p, Wf s ->
  (reads s p (ar_time s) <-> is_live (ar_stat s p)).
Proof. intros s p [_ [_ [Hsok _]]]. unfold reads, reads_at.
  pose proof (Hsok p) as Hok. destruct (ar_stat s p) eqn:E; simpl in *.
  - destruct rec as [[lf gs] |]; [| split; intros; exact I].
    destruct Hok as [Hg [Hf _]]. simpl in Hg, Hf.
    split; [intros _; exact I | intros _; split; [exact Hf |]].
    intros [b [d [Hin Hr]]]. pose proof (Hg b d Hin). lia.
  - destruct Hok as [_ [_ Hd]]. split; [intros [[_ Hlt] _]; lia | intros []].
  - split; intros []. - split; intros []. - split; intros []. Qed.

(** * Safety *)
Theorem no_dead_or_free_position_is_reached_by_the_live_root : forall s p,
  Inv s -> (exists e f l, ar_stat s p = SDead e f l) \/ ar_stat s p = SFree ->
  ~ reach (ar_root s) p.
Proof. intros s p [_ [_ [Hlive _]]] Hcase Hr. apply Hlive in Hr.
  destruct Hcase as [[e [f [l Heq]]] | Heq]; rewrite Heq in Hr; exact Hr. Qed.
Theorem every_held_checkpoint_reaching_a_dead_position_lies_in_its_window :
  forall s p e f l c, Inv s -> ar_stat s p = SDead e f l -> In c (ar_held s) ->
    reach (cp_root c) p -> f <= cp_seq c /\ cp_seq c <= l.
Proof. intros s p e f l c [_ [_ [_ [_ Hprot]]]] Heq Hc Hr.
  exact (Hprot p e f l Heq c Hc Hr). Qed.
(** The recorded entry of a dead position is read live at the number of every
    held checkpoint that reaches it: the conclusion a prune needs, from the
    invariant rather than as an assumption about the entry. *)
Theorem the_rule_reads_live_every_held_checkpoint_that_reaches_a_dead_position :
  forall s p e f l c, Inv s -> ar_stat s p = SDead e f l -> In c (ar_held s) ->
    reach (cp_root c) p -> rule_live e (cp_seq c).
Proof. intros s p e f l c [_ [Hcap [_ [Hsnd _]]]] Heq Hc Hr.
  destruct (proj1 (Hcap c p Hc) Hr) as [Hlen Ht].
  pose proof (Hsnd c p Hc Hlen (ltac:(rewrite Heq; discriminate)) Ht) as Hrd.
  unfold reads in Hrd. rewrite Heq in Hrd. exact Hrd. Qed.
(** * The audience of a position *)
(** The held checkpoints that can name a position: those whose saved length
    passes it. A checkpoint outside the audience reaches the position under no
    reading, and a rollback to it truncates the position away. *)
Definition audience (s : ST) (p : nat) (c : CP) : Prop :=
  In c (ar_held s) /\ p < cp_len c.
Lemma a_checkpoint_that_reaches_a_position_is_in_its_audience : forall s p c,
  Captures s -> In c (ar_held s) -> reach (cp_root c) p -> audience s p c.
Proof. intros s p c Hcap Hc Hr.
  exact (conj Hc (proj1 (proj1 (Hcap c p Hc) Hr))). Qed.

(** A position offered for reuse — free, or dead under a window holding the
    number of no checkpoint in its audience — is reached by no held version. *)
Definition unprotected (s : ST) (p : nat) : Prop :=
  ar_stat s p = SFree \/
  exists e f l, ar_stat s p = SDead e f l /\
    forall c, audience s p c -> ~ (f <= cp_seq c /\ cp_seq c <= l).
(** The same test taken over every held checkpoint, whatever its saved length. *)
Definition unprotected_everywhere (s : ST) (p : nat) : Prop :=
  ar_stat s p = SFree \/
  exists e f l, ar_stat s p = SDead e f l /\
    forall c, In c (ar_held s) -> ~ (f <= cp_seq c /\ cp_seq c <= l).
Lemma a_position_free_of_every_checkpoint_is_free_of_its_audience : forall s p,
  unprotected_everywhere s p -> unprotected s p.
Proof. intros s p [Heq | [e [f [l [Heq Hout]]]]]; [left; exact Heq |].
  right. exists e, f, l. exact (conj Heq (fun c Hc => Hout c (proj1 Hc))). Qed.
Theorem a_claimable_position_is_reached_by_no_held_version :
  forall s p c, Inv s -> unprotected s p -> In c (ar_held s) ->
    ~ reach (cp_root c) p.
Proof. intros s p c HI Hcl Hc Hr. pose proof HI as [_ [Hcap [_ [Hsnd _]]]].
  destruct (proj1 (Hcap c p Hc) Hr) as [Hlen Ht].
  destruct Hcl as [Heq | [e [f [l [Heq Hout]]]]].
  - pose proof (Hsnd c p Hc Hlen (ltac:(rewrite Heq; discriminate)) Ht) as Hrd.
    unfold reads in Hrd. rewrite Heq in Hrd. exact Hrd.
  - exact (Hout c (conj Hc Hlen)
             (every_held_checkpoint_reaching_a_dead_position_lies_in_its_window
                s p e f l c HI Heq Hc Hr)). Qed.

End Machine.
End ReuseAccounting.
