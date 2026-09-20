(** ReuseLiveness.v — which rollback targets a dead entry must be read as live
    under, and the rule that reads them. One position, one sequence line: a
    checkpoint registered at a number captures the state at that number, so
    whether the version it restores reaches the position depends only on where
    that number falls in the position's own history — the stretches [b, d)
    during which the position was part of the live trie, one per lifetime of
    the content sitting there. An entry records the start of the content's
    first stretch, the latest death, and the stretches of numbers between an
    earlier death and the revival that found the content live again; the rule
    reads the position as live under a target when the entry's own stretch
    holds the target and no recorded gap does, and an entry read as live is
    discarded — the position is live again, not a candidate for reuse.
    An entry is SOUND for a history when every number the rule reads as dead
    or absent is truly outside every alive stretch: the numbers the rule reads
    as live are a superset of the true ones below the recorded death. The
    entry a first death records is sound; a revival and the death after it
    keep soundness; so does forgetting a gap, which only widens the set read
    as live. Under a sound entry the rule discards every entry the restored
    root reaches, so a prune keeping exactly the entries the rule reads as
    dead leaves no candidate that root reaches. Reading "death after the
    target" as "live under the target" does not: seven public calls build a
    history on which it discards an entry naming a position the target finds
    dead, and nothing tracks the slot afterwards. Where no gap was forgotten
    the two sets are equal, so the rule itself loses no slot. *)
From Stdlib Require Import Arith Lia List Bool.
Import ListNotations.
From ChampMemory Require Import ReuseInventory.
Import ReuseInventory.

Module ReuseLiveness.

(** * The true history of one position *)
(** One lifetime of the content at a position, as the numbers it spans: the
    position is part of the live trie from [b] until [d]. *)
Definition stretch := (nat * nat)%type.
(** The numbers a list of stretches covers. *)
Definition covers (l : list stretch) (t : nat) : Prop :=
  exists b d, In (b, d) l /\ b <= t < d.
(** A version fixed at a number the history covers reaches the position. *)
Definition alive (h : list stretch) (t : nat) : Prop := covers h t.
Lemma covers_nil : forall t, ~ covers [] t.
Proof. intros t [b [d [[] _]]]. Qed.
Lemma covers_cons : forall b d l t, covers ((b, d) :: l) t <-> b <= t < d \/ covers l t.
Proof. intros b d l t. split.
  - intros [b' [d' [[Heq | Hin] Hr]]];
      [injection Heq as -> ->; left; exact Hr | right; exists b', d'; auto].
  - intros [Hr | [b' [d' [Hin Hr]]]];
      [exists b, d; split; [left; reflexivity | exact Hr]
      | exists b', d'; split; [right; exact Hin | exact Hr]]. Qed.
Lemma covers_single : forall b d t, covers [(b, d)] t <-> b <= t < d.
Proof. intros b d t. rewrite covers_cons. split; [intros [H | H];
  [exact H | destruct (covers_nil t H)] | intros H; left; exact H]. Qed.
Lemma covers_app : forall l k t, covers (l ++ k) t <-> covers l t \/ covers k t.
Proof. intros l k t. split.
  - intros [b [d [Hin Hr]]]. apply in_app_or in Hin as [Hin | Hin];
      [left | right]; exists b, d; split; assumption.
  - intros [[b [d [Hin Hr]]] | [b [d [Hin Hr]]]]; exists b, d;
      split; solve [apply in_or_app; auto | exact Hr]. Qed.
(** Chronological order: every stretch is nonempty and ends at or before the
    next one begins. *)
Fixpoint chain (start : nat) (h : list stretch) : Prop :=
  match h with
  | [] => True
  | (b, d) :: r => start <= b /\ b < d /\ chain d r
  end.
Definition hist_ok (h : list stretch) : Prop := chain 0 h.
Lemma chain_lower : forall h s b d, chain s h -> In (b, d) h -> s <= b /\ b < d.
Proof. induction h as [| [b0 d0] r IH]; intros s b d Hc Hin; [destruct Hin |].
  destruct Hc as [Hs [Hbd Hr]]. destruct Hin as [Heq | Hin];
    [injection Heq as -> ->; lia | destruct (IH d0 b d Hr Hin); lia]. Qed.
Lemma chain_app : forall h s v d', chain s h -> s <= v ->
  (forall b d, In (b, d) h -> d <= v) -> v < d' -> chain s (h ++ [(v, d')]).
Proof. induction h as [| [b0 d0] r IH]; intros s v d' Hc Hsv Hup Hlt; simpl; [split;
    [exact Hsv | split; [exact Hlt | exact I]] |].
  destruct Hc as [H1 [H2 H3]]. split; [exact H1 | split; [exact H2 |]].
  apply (IH d0 v d' H3); [apply (Hup b0 d0); left; reflexivity
    | intros b d Hin; apply (Hup b d); right; exact Hin | exact Hlt]. Qed.
(** A position still live carries an open stretch; the death that closes it at
    [d] leaves the two readings agreeing below [d]. *)
Definition alive_open (h : list stretch) (b t : nat) : Prop := alive h t \/ b <= t.
Lemma the_death_closes_the_open_stretch : forall h b d t, t < d ->
  (alive_open h b t <-> alive (h ++ [(b, d)]) t).
Proof. intros h b d t Ht. unfold alive_open, alive. rewrite covers_app. split;
  [intros [H | H]; [left; exact H | right; apply covers_single; lia]
  | intros [H | H]; [left; exact H | right; apply covers_single in H; lia]]. Qed.

(** * What a dead entry records, and the rule that reads it *)
(** The start of the content's current lifetime, the latest death, and the
    stretches spanning an earlier death and the revival that closed it. *)
Record entry := { e_from : nat; e_death : nat; e_gaps : list stretch }.
Definition in_gaps (gs : list stretch) (t : nat) : Prop := covers gs t.
(** The rule: the position is live under [t] exactly when the entry's own stretch
    holds [t] and no recorded gap does. An entry read as live is discarded; one
    read as dead stays a candidate for reuse. *)
Definition rule_live (e : entry) (t : nat) : Prop :=
  e_from e <= t < e_death e /\ ~ in_gaps (e_gaps e) t.
Definition entry_ok (e : entry) : Prop :=
  e_from e <= e_death e /\ forall b d, In (b, d) (e_gaps e) -> d <= e_death e.
(** The same rule as a decision, which is how it is taken. *)
Definition gaps_hit (gs : list stretch) (t : nat) : bool :=
  existsb (fun g => (fst g <=? t) && (t <? snd g)) gs.
Definition live_under (e : entry) (t : nat) : bool :=
  (e_from e <=? t) && (t <? e_death e) && negb (gaps_hit (e_gaps e) t).
Lemma gaps_hit_iff : forall gs t, gaps_hit gs t = true <-> in_gaps gs t.
Proof. intros gs t. unfold gaps_hit, in_gaps, covers. rewrite existsb_exists. split.
  - intros [[b d] [Hin Hb]]. apply andb_true_iff in Hb as [H1 H2]. simpl in *.
    exists b, d. split; [exact Hin
      | split; [apply Nat.leb_le | apply Nat.ltb_lt]; assumption].
  - intros [b [d [Hin Hr]]]. exists (b, d). split; [exact Hin |]. simpl.
    apply andb_true_iff. split; [apply Nat.leb_le | apply Nat.ltb_lt]; lia. Qed.
Lemma live_under_iff : forall e t, live_under e t = true <-> rule_live e t.
Proof. intros e t. unfold live_under, rule_live. split.
  - intros H. apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
    apply Nat.leb_le in H1. apply Nat.ltb_lt in H2. apply negb_true_iff in H3.
    split; [lia |]. intros Hg. apply gaps_hit_iff in Hg. rewrite H3 in Hg. discriminate.
  - intros [H1 H3]. apply andb_true_iff. split;
      [apply andb_true_iff; split; [apply Nat.leb_le | apply Nat.ltb_lt]; lia
      | apply negb_true_iff, not_true_iff_false; intros Hg;
        exact (H3 (proj1 (gaps_hit_iff (e_gaps e) t) Hg))]. Qed.
Lemma rule_live_dec : forall e t, {rule_live e t} + {~ rule_live e t}.
Proof. intros e t. destruct (live_under e t) eqn:E;
  [left; apply live_under_iff, E
  | right; intros H; apply live_under_iff in H; rewrite E in H; discriminate]. Qed.

(** * Soundness of a recorded entry *)
(** The rule reads as live a superset of the true numbers below the death. *)
Definition sound (h : list stretch) (e : entry) : Prop :=
  forall t, t < e_death e -> alive h t -> rule_live e t.
(** The converse inclusion: the rule reads no number as live that is not. *)
Definition complete (h : list stretch) (e : entry) : Prop :=
  forall t, rule_live e t -> alive h t.
(** The entry names the position's latest death: nothing is alive after it. *)
Definition current (h : list stretch) (e : entry) : Prop :=
  forall t, e_death e <= t -> ~ alive h t.
Lemma soundness_reads_as_no_live_number_called_dead : forall h e,
  sound h e <-> forall t, t < e_death e -> ~ rule_live e t -> ~ alive h t.
Proof. intros h e. split; [intros Hs t Ht Hk Ha; exact (Hk (Hs t Ht Ha)) |].
  intros H t Ht Ha. destruct (rule_live_dec e t) as [Hl | Hk];
    [exact Hl | destruct (H t Ht Hk Ha)]. Qed.
Lemma the_history_ends_at_the_recorded_death : forall h e b d,
  hist_ok h -> current h e -> In (b, d) h -> d <= e_death e.
Proof. intros h e b d Hh Hcur Hin. destruct (chain_lower h 0 b d Hh Hin) as [_ Hbd].
  destruct (le_lt_dec d (e_death e)) as [H | H]; [exact H | exfalso].
  destruct (le_lt_dec b (e_death e)) as [Hb | Hb];
    [apply (Hcur (e_death e)) | apply (Hcur b)]; try lia;
    exists b, d; (split; [exact Hin | lia]). Qed.

(** * The entry a first death records *)
Definition first_record (b d : nat) : entry :=
  {| e_from := b; e_death := d; e_gaps := [] |}.
Theorem the_entry_recorded_at_a_first_death_is_sound : forall b d, b < d ->
  entry_ok (first_record b d) /\ sound [(b, d)] (first_record b d) /\
  complete [(b, d)] (first_record b d) /\ current [(b, d)] (first_record b d).
Proof. intros b d Hbd.
  split; [split; simpl; [lia | intros b' d' []] | split; [| split]].
  - intros t Ht Ha. apply covers_single in Ha. split; simpl; [lia | apply covers_nil].
  - intros t [Ht _]. simpl in Ht. apply covers_single. exact Ht.
  - intros t Ht Ha. apply covers_single in Ha. simpl in Ht. lia. Qed.
(** A position whose recorded start was dropped defaults to the whole line below
    the death, with no gap: the widest reading, and sound for any history. *)
Theorem the_default_record_is_sound : forall h d,
  sound h {| e_from := 0; e_death := d; e_gaps := [] |}.
Proof. intros h d t Ht Ha. simpl in Ht. split; simpl; [lia | apply covers_nil]. Qed.

(** * A revival and the death that follows it *)
(** The rollback that reads the entry as live discards it and carries the entry's
    own start forward; the lifetime it just closed becomes a gap, ending at the
    number the revival read. *)
Definition revived_record (e : entry) (v d' : nat) : entry :=
  {| e_from := e_from e; e_death := d';
     e_gaps := e_gaps e ++ [(e_death e, v)] |}.
(** The stretch between the death and the revival is truly dead, before and after
    the revival. *)
Lemma the_recorded_gap_is_truly_dead : forall h e v t,
  current h e -> e_death e <= t < v -> ~ alive h t.
Proof. intros h e v t Hcur Ht. apply Hcur. lia. Qed.
Lemma the_recorded_gap_stays_dead_after_the_revival : forall h e v d' t,
  current h e -> e_death e <= t < v -> ~ alive (h ++ [(v, d')]) t.
Proof. intros h e v d' t Hcur Ht Ha. apply covers_app in Ha as [Ha | Ha];
  [exact (Hcur t (proj1 Ht) Ha) | apply covers_single in Ha; lia]. Qed.
Theorem a_revival_and_the_next_death_preserve_soundness :
  forall h e v d', hist_ok h -> entry_ok e -> sound h e -> current h e ->
    e_death e <= v -> v < d' ->
    hist_ok (h ++ [(v, d')]) /\ entry_ok (revived_record e v d') /\
    sound (h ++ [(v, d')]) (revived_record e v d') /\
    current (h ++ [(v, d')]) (revived_record e v d').
Proof. intros h e v d' Hh [Hfd Hgp] Hs Hcur Hv Hd.
  assert (Hup : forall b dd, In (b, dd) h -> dd <= v) by (intros b dd Hin;
    pose proof (the_history_ends_at_the_recorded_death h e b dd Hh Hcur Hin); lia).
  split; [apply (chain_app h 0 v d' Hh); [lia | exact Hup | exact Hd]
         | split; [| split]].
  - split; simpl; [lia |]. intros b dd Hin.
    apply in_app_or in Hin as [Hin | [Heq | []]];
      [pose proof (Hgp b dd Hin); lia | injection Heq as <- <-; lia].
  - intros t Ht Ha. simpl in Ht. apply covers_app in Ha as [Ha | Ha].
    + assert (Hlt : t < e_death e) by (destruct (le_lt_dec (e_death e) t)
        as [Hle | Hlt]; [destruct (Hcur t Hle Ha) | exact Hlt]).
      destruct (Hs t Hlt Ha) as [Hrange Hgaps]. split; simpl; [lia |]. intros Hin.
      apply covers_app in Hin as [Hin | Hin];
        [exact (Hgaps Hin) | apply covers_single in Hin; lia].
    + apply covers_single in Ha. split; simpl; [lia |].
      intros Hin. apply covers_app in Hin as [Hin | Hin];
        [destruct Hin as [b [dd [Hin Hr]]]; pose proof (Hgp b dd Hin); lia
        | apply covers_single in Hin; lia].
  - intros t Ht Ha. simpl in Ht. apply covers_app in Ha as [Ha | Ha];
      [apply (Hcur t); [lia | exact Ha] | apply covers_single in Ha; lia]. Qed.

(** * Forgetting a gap *)
(** One entry reads at least as many numbers as live as another. *)
Definition widens (e e' : entry) : Prop := forall t, rule_live e t -> rule_live e' t.
Lemma widening_preserves_soundness : forall h e e', e_death e' = e_death e ->
  widens e e' -> sound h e -> sound h e'.
Proof. intros h e e' Hdeath Hw Hs t Ht Ha. apply Hw, (Hs t);
  [rewrite <- Hdeath; exact Ht | exact Ha]. Qed.
Definition forget (e : entry) (gs : list stretch) : entry :=
  {| e_from := e_from e; e_death := e_death e; e_gaps := gs |}.
Lemma forgetting_a_gap_grows_the_set_read_as_live : forall e gs,
  incl gs (e_gaps e) -> widens e (forget e gs).
Proof. intros e gs Hincl t [Hrange Hgaps]. split; simpl; [exact Hrange |].
  intros [b [d [Hin Hr]]]. apply Hgaps. exists b, d.
  split; [exact (Hincl (b, d) Hin) | exact Hr]. Qed.
Theorem forgetting_a_gap_preserves_soundness : forall h e gs,
  incl gs (e_gaps e) -> sound h e -> sound h (forget e gs).
Proof. intros h e gs Hincl Hs. exact (widening_preserves_soundness h e (forget e gs)
  eq_refl (forgetting_a_gap_grows_the_set_read_as_live e gs Hincl) Hs). Qed.
Corollary forgetting_the_oldest_gap_preserves_soundness : forall h e g gs,
  e_gaps e = g :: gs -> sound h e -> sound h (forget e gs).
Proof. intros h e g gs Heq Hs. apply (forgetting_a_gap_preserves_soundness h e gs);
  [rewrite Heq; intros x Hx; right; exact Hx | exact Hs]. Qed.
Lemma a_lower_start_grows_the_set_read_as_live : forall e f, f <= e_from e ->
  widens e {| e_from := f; e_death := e_death e; e_gaps := e_gaps e |}.
Proof. intros e f Hf t [Hrange Hgaps]. split; simpl; [lia | exact Hgaps]. Qed.

(** * The entry a whole history records, and what it reads *)
Fixpoint gaps_from (d : nat) (h : list stretch) : list stretch :=
  match h with [] => [] | (b, d') :: r => (d, b) :: gaps_from d' r end.
Fixpoint death_from (d : nat) (h : list stretch) : nat :=
  match h with [] => d | (_, d') :: r => death_from d' r end.
Definition record (b d : nat) (r : list stretch) : entry :=
  {| e_from := b; e_death := death_from d r; e_gaps := gaps_from d r |}.
Lemma death_from_ge : forall r d, chain d r -> d <= death_from d r.
Proof. induction r as [| [b1 d1] r' IH]; intros d Hc; simpl; [lia |]; destruct Hc
  as [H1 [H2 H3]]; pose proof (IH d1 H3); lia. Qed.
Lemma gaps_from_lower : forall r d b' d',
  chain d r -> In (b', d') (gaps_from d r) -> d <= b'.
Proof. induction r as [| [b1 d1] r' IH]; intros d b' d'' Hc Hin; [destruct Hin |].
  destruct Hc as [H1 [H2 H3]]. destruct Hin as [Heq | Hin];
    [injection Heq as -> ->; lia | pose proof (IH d1 b' d'' H3 Hin); lia]. Qed.
Lemma gaps_from_length : forall r d, length (gaps_from d r) = length r.
Proof. induction r as [| [b1 d1] r' IH]; intros d; simpl; [| rewrite IH]; reflexivity. Qed.
(** The revival's carry-forward is exactly the record of the longer history. *)
Lemma death_from_app : forall r d v d', death_from d (r ++ [(v, d')]) = d'.
Proof. induction r as [| [b1 d1] r' IH]; intros d v d'; simpl; [reflexivity | apply IH]. Qed.
Lemma gaps_from_app : forall r d v d',
  gaps_from d (r ++ [(v, d')]) = gaps_from d r ++ [(death_from d r, v)].
Proof. induction r as [| [b1 d1] r' IH]; intros d v d'; simpl;
  [| rewrite (IH d1 v d')]; reflexivity. Qed.
Theorem the_next_death_records_the_closed_form : forall b d r v d',
  record b d (r ++ [(v, d')]) = revived_record (record b d r) v d'.
Proof. intros b d r v d'. unfold record, revived_record; simpl.
  rewrite death_from_app, gaps_from_app. reflexivity. Qed.
(** With every gap kept, the rule reads exactly the numbers the history covers. *)
Theorem the_record_of_a_history_reads_exactly_its_alive_numbers :
  forall r b d, b < d -> chain d r ->
    forall t, rule_live (record b d r) t <-> alive ((b, d) :: r) t.
Proof. induction r as [| [b1 d1] r' IH]; intros b d Hbd Hc t.
  - unfold alive. rewrite covers_single. split; [intros [Hr _]; exact Hr
      | intros Hr; split; simpl; [exact Hr | apply covers_nil]].
  - destruct Hc as [Hdb1 [Hb1d1 Hc']].
    pose proof (IH b1 d1 Hb1d1 Hc' t) as Hih.
    pose proof (death_from_ge r' d1 Hc') as Hend.
    unfold alive in *. rewrite covers_cons. unfold rule_live, record in *; simpl in *.
    split.
    + intros [Hrange Hgaps].
      assert (Hg1 : ~ (d <= t < b1)) by
        (intros Hx; apply Hgaps, covers_cons; left; exact Hx).
      assert (Hg2 : ~ covers (gaps_from d1 r') t) by
        (intros Hx; apply Hgaps, covers_cons; right; exact Hx).
      destruct (le_lt_dec d t) as [Hdt | Hdt]; [| left; lia].
      right. apply Hih. split; [lia | exact Hg2].
    + intros [Hleft | Hright].
      * split; [lia |]. intros Hin. apply covers_cons in Hin as [Hx | Hx]; [lia |].
        destruct Hx as [b' [d'' [Hin Hr]]].
        pose proof (gaps_from_lower r' d1 b' d'' Hc' Hin). lia.
      * apply Hih in Hright as [Hrange Hgaps]. split; [lia |].
        intros Hin. apply covers_cons in Hin as [Hx | Hx];
          [lia | exact (Hgaps Hx)]. Qed.
(** Stretches an entry keeps at once. *) Definition dead_gap_slots := 2.
Corollary with_no_gap_forgotten_the_rule_is_exact : forall r b d,
  b < d -> chain d r -> length r <= dead_gap_slots ->
  length (e_gaps (record b d r)) <= dead_gap_slots /\
  (forall t, rule_live (record b d r) t <-> alive ((b, d) :: r) t) /\
  sound ((b, d) :: r) (record b d r) /\ complete ((b, d) :: r) (record b d r).
Proof. intros r b d Hbd Hc Hlen. pose proof
    (the_record_of_a_history_reads_exactly_its_alive_numbers r b d Hbd Hc) as Hexact.
  split; [simpl; rewrite gaps_from_length; exact Hlen | split; [exact Hexact |]].
  split; [intros t _ Ha | intros t Hl]; apply Hexact; assumption. Qed.

(** * The rule against the versions a rollback can restore *)
Section Checkpoints.
(** A version is a root, and all that matters of a root is which positions it
    reaches; a root is fixed when its checkpoint is registered. *)
Variable Root : Type.
Variable reach : Root -> nat -> Prop.
(** The true history of each position. *)
Variable hist : nat -> list stretch.
(** A checkpoint registered at a number captures the state at that number: its
    root reaches a position only if that number lies in an alive stretch of it. *)
Hypothesis a_checkpoint_reaches_a_position_only_while_it_was_alive :
  forall (c : cp Root) (p : nat), reach (cp_root c) p -> alive (hist p) (cp_seq c).
(** No version fixed inside a gap reaches the position: the content was dead from
    the death that opens the gap until the revival that closes it. *)
Lemma no_checkpoint_registered_inside_a_gap_reaches_the_position :
  forall (c : cp Root) (p : nat) (e : entry) (v : nat), current (hist p) e ->
    e_death e <= cp_seq c < v -> ~ reach (cp_root c) p.
Proof. intros c p e v Hcur Hseq Hr. exact (the_recorded_gap_is_truly_dead (hist p)
  e v (cp_seq c) Hcur Hseq (a_checkpoint_reaches_a_position_only_while_it_was_alive
    c p Hr)). Qed.
(** Under a sound entry the rule keeps no entry the restored root reaches. *)
Theorem the_rule_discards_every_entry_the_restored_root_reaches :
  forall (p : nat) (e : entry) (c : cp Root),
    sound (hist p) e -> current (hist p) e -> reach (cp_root c) p ->
    rule_live e (cp_seq c).
Proof. intros p e c Hs Hcur Hr. pose proof
    (a_checkpoint_reaches_a_position_only_while_it_was_alive c p Hr) as Ha.
  destruct (le_lt_dec (e_death e) (cp_seq c)) as [Hle | Hlt];
    [destruct (Hcur (cp_seq c) Hle Ha) | exact (Hs (cp_seq c) Hlt Ha)]. Qed.
Corollary an_entry_the_rule_keeps_is_unreached_by_the_restored_root :
  forall (p : nat) (e : entry) (T : cp Root), sound (hist p) e ->
    current (hist p) e -> ~ rule_live e (cp_seq T) -> ~ reach (cp_root T) p.
Proof. intros p e T Hs Hcur Hk Hr. exact (Hk
  (the_rule_discards_every_entry_the_restored_root_reaches p e T Hs Hcur Hr)). Qed.

(** The liveness data recorded beside each dead entry. *)
Variable rec : dead_block -> entry.
Hypothesis every_dead_entry_is_sound_and_current :
  forall d, sound (hist (d_pos d)) (rec d) /\ current (hist (d_pos d)) (rec d).
Hypothesis the_recorded_death_is_the_entry_death :
  forall d, e_death (rec d) = d_death d.
(** The prune with one premise replaced: where [rollback_prune] keeps the dead
    entries with [d_death d <= cp_seq T], this keeps the entries the rule reads
    as not live under the target. *)
Definition prune_by_the_rule (T : cp Root) (s s' : state Root) : Prop :=
  In T (st_held s) /\ st_len s' = cp_len T /\ st_root s' = cp_root T /\
  (forall c, In c (st_held s') <-> In c (st_held s) /\ cp_len c <= cp_len T) /\
  st_free s' = st_free s /\
  (forall d, In d (st_dead s') <-> In d (st_dead s) /\ ~ rule_live (rec d) (cp_seq T)) /\
  st_journal s' = st_journal s /\ st_next s' = st_next s.
(** The replaced premise is the weaker one: the rule keeps every entry the old
    premise kept. *)
Lemma the_rule_keeps_every_entry_the_death_number_kept : forall d target,
  d_death d <= target -> ~ rule_live (rec d) target.
Proof. intros d target Hle [Hrange _].
  rewrite (the_recorded_death_is_the_entry_death d) in Hrange. lia. Qed.
Theorem the_repaired_prune_keeps_every_entry_the_old_prune_kept :
  forall T s s1 s2, rollback_prune Root T s s1 -> prune_by_the_rule T s s2 ->
    incl (st_dead s1) (st_dead s2).
Proof. intros T s s1 s2 [_ [_ [_ [_ [_ [Hold _]]]]]] [_ [_ [_ [_ [_ [Hnew _]]]]]] d Hd.
  destruct (proj1 (Hold d) Hd) as [Hin Hdeath]. apply Hnew.
  exact (conj Hin (the_rule_keeps_every_entry_the_death_number_kept d (cp_seq T) Hdeath)). Qed.
(** No candidate position the prune leaves is reached by the root the rollback
    installs — the unreached half of a dead entry's clause, at that root. *)
Theorem the_prune_leaves_no_candidate_the_restored_root_reaches :
  forall T s s', prune_by_the_rule T s s' ->
    forall d, In d (st_dead s') -> ~ reach (cp_root T) (d_pos d).
Proof. intros T s s' [_ [_ [_ [_ [_ [Hnew _]]]]]] d Hd.
  destruct (proj1 (Hnew d) Hd) as [_ Hkept].
  destruct (every_dead_entry_is_sound_and_current d) as [Hs Hcur]. exact
    (an_entry_the_rule_keeps_is_unreached_by_the_restored_root (d_pos d) (rec d) T
      Hs Hcur Hkept). Qed.
Corollary the_kept_entries_meet_the_dead_clause_against_the_restored_root :
  forall T s s' d, prune_by_the_rule T s s' -> In d (st_dead s') ->
    d_last d < d_death d ->
    (forall c, In c (st_held s') -> reach (cp_root c) (d_pos d) ->
       d_first d <= cp_seq c /\ cp_seq c <= d_last d) ->
    dead_ok_wrt Root reach (cp_root T) s' d.
Proof. intros T s s' d Hp Hd Hlast Hwin. split;
  [exact (the_prune_leaves_no_candidate_the_restored_root_reaches T s s' Hp d Hd)
  | exact (conj Hlast Hwin)]. Qed.
End Checkpoints.
End ReuseLiveness.

(** * The rule that reads a death number alone, on the history seven public
    calls build. One position and one sequence line. The insert allocates the
    position, live from the start of the line; the checkpoint `a` is registered
    at 0 while it is live; the remove kills it, and the death carries the number
    the line stood at, 1; the checkpoint `b` is registered at 1, while the
    position is dead. The rollback to `a` finds 0 inside the position's own
    stretch and takes it back, opening a second lifetime and recording the
    stretch [1, 2) — the death, and the number the line stood at when the
    revival read it — as a gap. No checkpoint is registered during that second
    lifetime, so it covers no number at all; the second remove kills the
    position again at 2, and the entry records start 0, death 2 and that one
    gap. The rollback to `b` names 1: the position is dead there, and the
    version `b` restores cannot reach it. Reading "death after the target" as
    "live under the target" discards the entry all the same — nothing tracks
    the slot afterwards — while the rule reading the gap keeps it. *)
Module SevenCallLeak.
Import ReuseLiveness.
Definition a_seq := 0. Definition first_death := 1. Definition b_seq := 1.
Definition revival := 2. Definition second_death := 2.
Definition leak_hist : list stretch := [(a_seq, first_death)].
Definition leak_entry : entry :=
  {| e_from := a_seq; e_death := second_death; e_gaps := [(first_death, revival)] |}.
(** The rule that reads the death number alone. *)
Definition old_rule_live (e : entry) (target : nat) : Prop := target < e_death e.
Theorem the_history_and_the_entry_are_well_formed :
  hist_ok leak_hist /\ entry_ok leak_entry /\ sound leak_hist leak_entry /\
  complete leak_hist leak_entry /\ current leak_hist leak_entry.
Proof. unfold hist_ok, leak_hist, leak_entry, a_seq, first_death, revival,
    second_death. split; [simpl; split; [lia | split; [lia | exact I]] |].
  split; [split; simpl; [lia | intros b d [Heq | []]; injection Heq as <- <-; lia]
         | split; [| split]].
  - intros t Ht Ha. apply covers_single in Ha. simpl in Ht. split; simpl; [lia |].
    intros Hg. apply covers_single in Hg. lia.
  - intros t [Ht Hg]. simpl in Ht. apply covers_single.
    destruct (le_lt_dec 1 t) as [Hle | Hlt]; [destruct Hg; apply covers_single |]; lia.
  - intros t Ht Ha. apply covers_single in Ha. simpl in Ht. lia. Qed.
Theorem the_old_rule_discards_an_entry_the_target_finds_dead :
  old_rule_live leak_entry b_seq /\ ~ alive leak_hist b_seq.
Proof. unfold old_rule_live, leak_hist, leak_entry, a_seq, b_seq, first_death,
    second_death. split; [simpl; lia | intros Ha; apply covers_single in Ha; lia]. Qed.
Theorem the_rule_reading_the_gap_keeps_it : ~ rule_live leak_entry b_seq.
Proof. unfold leak_entry, b_seq, first_death, revival. intros [_ Hg]. apply Hg.
  simpl. apply covers_single. lia. Qed.
(** The slot the old rule discards is reached by no version a rollback to the
    target can restore: the discard loses it rather than handing it out. *)
Theorem the_discarded_slot_is_reached_by_no_restorable_version :
  forall (Root : Type) (reach : Root -> nat -> Prop) (hist : nat -> list stretch)
    (p : nat) (T : cp Root),
    (forall (c : cp Root) (q : nat), reach (cp_root c) q -> alive (hist q) (cp_seq c)) ->
    hist p = leak_hist -> cp_seq T = b_seq ->
    old_rule_live leak_entry (cp_seq T) /\ ~ rule_live leak_entry (cp_seq T) /\
    ~ reach (cp_root T) p.
Proof. intros Root reach hist p T Hcap Hp Hseq. rewrite Hseq.
  split; [exact (proj1 the_old_rule_discards_an_entry_the_target_finds_dead)
  | split; [exact the_rule_reading_the_gap_keeps_it |]].
  intros Hr. pose proof (Hcap T p Hr) as Ha. rewrite Hp, Hseq in Ha.
  exact (proj2 the_old_rule_discards_an_entry_the_target_finds_dead Ha). Qed.
End SevenCallLeak.
