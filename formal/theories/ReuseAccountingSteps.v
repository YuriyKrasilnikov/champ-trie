(** ReuseAccountingSteps.v — the transitions of the accounting machine, and the
    side conditions under which a record may be trimmed without loss.

    A record about a position is kept for the checkpoints that can name it: the
    held ones whose saved length passes the position. A trim is lossless when
    those checkpoints read the position the same afterwards — nothing is said
    about the checkpoints that cannot name it, and nothing needs to be: a
    rollback to one of them truncates the position away. The conditions read
    against every held checkpoint whatever its saved length are the stronger
    ones, and imply these.

    The audience of a record only ever loses members, save for a checkpoint
    registered at the number the clock stands at — which lies at or above the
    number a recorded lifetime began at and above every recorded gap, and so
    reads the record exactly as the bookkeeping already decided. An answer of
    "still needed" therefore stays true, and a stale one is at worst
    conservative. *)
From Stdlib Require Import Arith Lia List Bool Setoid.
Import ListNotations.
From ChampMemory Require Import ReuseInventory ReuseLiveness ReuseAccounting.
Import ReuseInventory.
Import ReuseLiveness.
Import ReuseAccounting.

Module ReuseAccountingSteps.

Section Machine.
Variable Root : Type.
Variable reach : Root -> nat -> Prop.
Local Abbreviation ST := (state Root).
Local Abbreviation CP := (cp Root).
Local Abbreviation Wf := (ReuseAccounting.Wf Root).
Local Abbreviation audience := (ReuseAccounting.audience Root).
Local Abbreviation unprotected := (ReuseAccounting.unprotected Root).

(** * What a record is kept for *)
(** A live position's record may go when every checkpoint in the position's
    audience reads it live without consulting the record: the lifetime began at
    or before the number each carries, and no recorded gap holds one. *)
Definition history_needless (s : ST) (p lf : nat) (gs : list stretch) : Prop :=
  forall c, audience s p c -> lf <= cp_seq c /\ ~ in_gaps gs (cp_seq c).
(** A set of gaps may replace the recorded one when it holds every number the
    audience carries that the recorded one holds — in particular when the gaps
    dropped hold none of those numbers. *)
Definition gaps_needless (s : ST) (p : nat) (gs : list stretch) : Prop :=
  forall c, audience s p c ->
    in_gaps (gaps_of (ar_stat s p)) (cp_seq c) -> in_gaps gs (cp_seq c).

(** * Transitions *)
(** The fields ordinary bookkeeping leaves alone. *)
Definition quiet (s s' : ST) : Prop :=
  ar_time s' = ar_time s /\ ar_len s' = ar_len s /\ ar_root s' = ar_root s /\
  ar_held s' = ar_held s /\ (forall q, ar_hist s' q = ar_hist s q).
(** One position's status replaced, everything else standing. *)
Definition touch (p : nat) (v : status) (s s' : ST) : Prop :=
  quiet s s' /\ ar_stat s' p = v /\ (forall q, q <> p -> ar_stat s' q = ar_stat s q).
(** A checkpoint registered over the live version at the current number. *)
Definition register (s s' : ST) : Prop :=
  ar_time s' = S (ar_time s) /\ ar_len s' = ar_len s /\ ar_root s' = ar_root s /\
  ar_held s' =
    {| cp_seq := ar_time s; cp_len := ar_len s; cp_root := ar_root s |} :: ar_held s /\
  (forall q, ar_stat s' q = ar_stat s q) /\ (forall q, ar_hist s' q = ar_hist s q).
Definition release (s s' : ST) : Prop :=
  ar_time s' = ar_time s /\ ar_len s' = ar_len s /\ ar_root s' = ar_root s /\
  incl (ar_held s') (ar_held s) /\
  (forall q, ar_stat s' q = ar_stat s q) /\ (forall q, ar_hist s' q = ar_hist s q).
(** A fresh position: beyond the prefix every earlier checkpoint saved, live
    from the current number, with no history to record. *)
Definition fresh (s s' : ST) : Prop :=
  ar_time s' = ar_time s /\ ar_len s' = S (ar_len s) /\ ar_held s' = ar_held s /\
  (forall q, reach (ar_root s') q <-> q = ar_len s \/ reach (ar_root s) q) /\
  ar_stat s' (ar_len s) = SLive (ar_time s) None /\
  (forall q, q <> ar_len s -> ar_stat s' q = ar_stat s q) /\
  (forall q, ar_hist s' q = ar_hist s q).
(** A free or unprotected dead position claimed and settled at the current
    number: live from it, with no gaps. *)
Definition claim (s s' : ST) : Prop :=
  exists p, unprotected s p /\
    ar_time s' = ar_time s /\ ar_len s' = ar_len s /\ ar_held s' = ar_held s /\
    (forall q, reach (ar_root s') q <-> q = p \/ reach (ar_root s) q) /\
    ar_stat s' p = SLive (ar_time s) (Some (ar_time s, [])) /\
    (forall q, q <> p -> ar_stat s' q = ar_stat s q) /\
    (forall q, ar_hist s' q = ar_hist s q).
(** The death of a live position at the current number: free when no held
    checkpoint saw its lifetime, else dead under a window bracketing every held
    checkpoint, its lower end at or above the number the lifetime began at. *)
Definition dies_free (s : ST) (p : nat) : Prop :=
  forall c, In c (ar_held s) -> cp_len c <= p \/ cp_seq c < from_of (ar_stat s p).
(** The window a death records, against an explicit floor: its ends bracket the
    number of every checkpoint that can name the position — the lower one lying
    at or above the floor, and selected among the checkpoints carrying a number
    at or above the floor. *)
Definition death_window_from (s : ST) (p floor f l : nat) : Prop :=
  floor <= f /\
  (forall c, In c (ar_held s) -> p < cp_len c ->
     floor <= cp_seq c -> f <= cp_seq c) /\
  (forall c, In c (ar_held s) -> p < cp_len c -> cp_seq c <= l).
(** The floor the bookkeeping uses is the number the recorded lifetime began at. *)
Definition death_window (s : ST) (p f l : nat) : Prop :=
  death_window_from s p (from_of (ar_stat s p)) f l.
(** The window whose upper end is the newest held number, whatever its saved
    length, is one of these. *)
Definition death_window_everywhere (s : ST) (p f l : nat) : Prop :=
  from_of (ar_stat s p) <= f /\
  (forall c, In c (ar_held s) -> p < cp_len c ->
     from_of (ar_stat s p) <= cp_seq c -> f <= cp_seq c) /\
  (forall c, In c (ar_held s) -> cp_seq c <= l).
Lemma a_window_reaching_every_held_number_is_a_death_window : forall s p f l,
  death_window_everywhere s p f l -> death_window s p f l.
Proof. intros s p f l [H1 [H2 H3]].
  exact (conj H1 (conj H2 (fun c Hc _ => H3 c Hc))). Qed.
Definition die (s s' : ST) : Prop :=
  exists p open rec, ar_stat s p = SLive open rec /\
    ar_time s' = ar_time s /\ ar_len s' = ar_len s /\ ar_held s' = ar_held s /\
    (forall q, reach (ar_root s') q <-> q <> p /\ reach (ar_root s) q) /\
    ar_hist s' p = ar_hist s p ++ [(open, ar_time s)] /\
    (forall q, q <> p -> ar_hist s' q = ar_hist s q) /\
    (forall q, q <> p -> ar_stat s' q = ar_stat s q) /\
    (dies_free s p /\ ar_stat s' p = SFree
     \/ exists f l, death_window s p f l /\
          ar_stat s' p = SDead {| e_from := from_of (ar_stat s p);
                                  e_death := ar_time s;
                                  e_gaps := gaps_of (ar_stat s p) |} f l).
(** A gap holding the number of no checkpoint in the position's audience may be
    forgotten. *)
Definition prune_gaps (s s' : ST) : Prop :=
  exists p gs, ar_stat s p <> SNone /\ incl gs (gaps_of (ar_stat s p)) /\
    gaps_needless s p gs /\ touch p (regaps (ar_stat s p) gs) s s'.
(** The budget events: a dead or free position's record dropped, the position
    untracked from here on; a live position's history dropped, the position read
    live at every number from here on. *)
Definition drop_record (s s' : ST) : Prop :=
  exists p, ((exists e f l, ar_stat s p = SDead e f l) \/ ar_stat s p = SFree) /\
    touch p SDropped s s'.
Definition drop_history (s s' : ST) : Prop :=
  exists p open rec, ar_stat s p = SLive open rec /\ touch p (SLive open None) s s'.
(** A live position's history that every checkpoint in its audience reads live
    may go without loss: the rule answers the same at every number they carry. *)
Definition prune_history (s s' : ST) : Prop :=
  exists p open lf gs, ar_stat s p = SLive open (Some (lf, gs)) /\
    history_needless s p lf gs /\ touch p (SLive open None) s s'.


(** * The same conditions read against every held checkpoint *)
(** The oldest number any held checkpoint carries. *)
Definition oldest_held (s : ST) (m : nat) : Prop :=
  forall c, In c (ar_held s) -> m <= cp_seq c.
(** The record is kept from a number at or below the oldest held one, and no held
    number lies in a gap. *)
Definition history_needless_everywhere (s : ST) (m lf : nat)
                                       (gs : list stretch) : Prop :=
  oldest_held s m /\ lf <= m /\
  (forall c, In c (ar_held s) -> ~ in_gaps gs (cp_seq c)).
Definition gaps_needless_everywhere (s : ST) (p : nat)
                                    (gs : list stretch) : Prop :=
  forall c, In c (ar_held s) ->
    in_gaps (gaps_of (ar_stat s p)) (cp_seq c) -> in_gaps gs (cp_seq c).
Lemma a_record_needless_everywhere_is_needless_for_the_audience :
  forall s p m lf gs, history_needless_everywhere s m lf gs ->
    history_needless s p lf gs.
Proof. intros s p m lf gs [Hm [Hlf Hg]] c [Hc _].
  split; [exact (Nat.le_trans _ _ _ Hlf (Hm c Hc)) | exact (Hg c Hc)]. Qed.
Lemma gaps_needless_everywhere_are_needless_for_the_audience :
  forall s p gs, gaps_needless_everywhere s p gs -> gaps_needless s p gs.
Proof. intros s p gs H c [Hc _]. exact (H c Hc). Qed.

(** * The audience only ever loses members *)
(** A step that brings in no checkpoint able to name the position keeps the
    answer. *)
Lemma a_shrinking_audience_keeps_a_needless_record : forall s s' p lf gs,
  (forall c, audience s' p c -> audience s p c) ->
  history_needless s p lf gs -> history_needless s' p lf gs.
Proof. intros s s' p lf gs Hsub Hne c Hc. exact (Hne c (Hsub c Hc)). Qed.
(** The number the clock stands at lies at or above the start of a recorded
    lifetime and above every recorded gap. *)
Lemma the_clock_is_above_a_recorded_history : forall s p open lf gs, Wf s ->
  ar_stat s p = SLive open (Some (lf, gs)) ->
  lf <= ar_time s /\ ~ in_gaps gs (ar_time s).
Proof. intros s p open lf gs [_ [_ [Hsok _]]] Hstp.
  pose proof (Hsok p) as Hok. rewrite Hstp in Hok. destruct Hok as [Hg [Hf _]].
  simpl in Hg, Hf. split; [exact Hf |].
  intros [b [d [Hin Hr]]]. pose proof (Hg b d Hin). lia. Qed.
(** A registration is the one step that adds a checkpoint to an audience, and the
    one it adds reads the record as the bookkeeping already decided. *)
Theorem the_audience_condition_survives_a_registration :
  forall s s' p open lf gs, Wf s -> ar_stat s p = SLive open (Some (lf, gs)) ->
    register s s' -> history_needless s p lf gs -> history_needless s' p lf gs.
Proof. intros s s' p open lf gs Hwf Hstp [Ht [Hl [Hr [Hh [Hs Hhs]]]]] Hne c [Hc Hlen].
  rewrite Hh in Hc. destruct Hc as [<- | Hc]; [| exact (Hne c (conj Hc Hlen))].
  simpl. exact (the_clock_is_above_a_recorded_history s p open lf gs Hwf Hstp). Qed.
Theorem the_audience_condition_survives_a_release :
  forall s s' p lf gs, release s s' ->
    history_needless s p lf gs -> history_needless s' p lf gs.
Proof. intros s s' p lf gs [_ [_ [_ [Hh _]]]] Hne.
  exact (a_shrinking_audience_keeps_a_needless_record s s' p lf gs
           (fun c Hc => conj (Hh c (proj1 Hc)) (proj2 Hc)) Hne). Qed.

(** * The floor of a needless record selects no protector away *)
(** Every checkpoint in the audience already carries a number at or above the
    start of the recorded lifetime, so selecting protectors from that start
    selects the same checkpoints as selecting them from nothing. *)
Theorem the_floor_of_a_needless_record_removes_no_protector :
  forall s p open lf gs f, ar_stat s p = SLive open (Some (lf, gs)) ->
    history_needless s p lf gs ->
    ((forall c, In c (ar_held s) -> p < cp_len c -> lf <= cp_seq c -> f <= cp_seq c)
     <-> (forall c, In c (ar_held s) -> p < cp_len c -> f <= cp_seq c)).
Proof. intros s p open lf gs f Hstp Hne. split.
  - intros H c Hc Hlen. exact (H c Hc Hlen (proj1 (Hne c (conj Hc Hlen)))).
  - intros H c Hc Hlen _. exact (H c Hc Hlen). Qed.
(** So the window computed with that start as the floor is the window computed
    with no floor at all. *)
Corollary the_window_of_a_needless_record_needs_no_floor :
  forall s p open lf gs f l, ar_stat s p = SLive open (Some (lf, gs)) ->
    history_needless s p lf gs -> lf <= f ->
    (death_window s p f l <-> death_window_from s p 0 f l).
Proof. intros s p open lf gs f l Hstp Hne Hlf.
  unfold death_window, death_window_from. rewrite Hstp. simpl.
  split; intros [H1 [H2 H3]]; (split; [lia | split; [| exact H3]]).
  - intros c Hc Hlen _.
    exact (proj1 (the_floor_of_a_needless_record_removes_no_protector
                    s p open lf gs f Hstp Hne) H2 c Hc Hlen).
  - intros c Hc Hlen _. exact (H2 c Hc Hlen (Nat.le_0_l _)). Qed.
(** And once the record is gone the window is the one the record would have
    given: dropping it moves no protection. *)
Corollary the_window_is_the_same_once_the_record_is_gone :
  forall s s' p open lf gs f l, ar_stat s p = SLive open (Some (lf, gs)) ->
    history_needless s p lf gs -> lf <= f ->
    ar_held s' = ar_held s -> ar_stat s' p = SLive open None ->
    (death_window s p f l <-> death_window s' p f l).
Proof. intros s s' p open lf gs f l Hstp Hne Hlf Hh Hstp'.
  rewrite (the_window_of_a_needless_record_needs_no_floor s p open lf gs f l
             Hstp Hne Hlf).
  unfold death_window, death_window_from. rewrite Hstp', Hh. simpl. reflexivity. Qed.

(** * One position's status replaced *)
(** The state a two-step move passes through: the same arena with one position's
    status read differently. *)
Definition with_stat (s : ST) (p : nat) (v : status) : ST :=
  {| ar_time := ar_time s; ar_len := ar_len s; ar_root := ar_root s;
     ar_held := ar_held s;
     ar_stat := fun q => if Nat.eq_dec q p then v else ar_stat s q;
     ar_hist := ar_hist s |}.
Lemma with_stat_at : forall s p v, ar_stat (with_stat s p v) p = v.
Proof. intros s p v. simpl. destruct (Nat.eq_dec p p) as [_ | Hne];
  [reflexivity | destruct (Hne eq_refl)]. Qed.
Lemma with_stat_elsewhere : forall s p v q, q <> p ->
  ar_stat (with_stat s p v) q = ar_stat s q.
Proof. intros s p v q Hne. simpl. destruct (Nat.eq_dec q p) as [Heq | _];
  [destruct (Hne Heq) | reflexivity]. Qed.
Lemma with_stat_is_quiet : forall s p v,
  quiet s (with_stat s p v) /\ quiet (with_stat s p v) s.
Proof. intros s p v. split;
  (split; [reflexivity | split; [reflexivity | split; [reflexivity |
    split; [reflexivity | intros q; reflexivity]]]]). Qed.

(** * The verdict at a later death is the same without the record *)
(** A death is free exactly when no held checkpoint can name the position, with
    the record or without it: a record that may go carries a start at or below
    the number of every checkpoint that can name the position, so the test that
    reads the start decides nothing the audience did not already decide. *)
Theorem a_needless_record_does_not_decide_a_free_death :
  forall s s' p open lf gs, ar_stat s p = SLive open (Some (lf, gs)) ->
    history_needless s p lf gs -> ar_held s' = ar_held s ->
    ar_stat s' p = SLive open None ->
    (dies_free s p <-> dies_free s' p).
Proof. intros s s' p open lf gs Hstp Hne Hh Hstp'.
  unfold dies_free. rewrite Hstp, Hstp', Hh. simpl. split.
  - intros H c Hc. destruct (le_lt_dec (cp_len c) p) as [Hle | Hlt];
      [left; exact Hle |].
    destruct (H c Hc) as [Hle | Hbelow]; [left; exact Hle |].
    exfalso. pose proof (proj1 (Hne c (conj Hc Hlt))). lia.
  - intros H c Hc. destruct (H c Hc) as [Hle | Hbelow];
      [left; exact Hle | exfalso; lia]. Qed.

End Machine.
End ReuseAccountingSteps.
