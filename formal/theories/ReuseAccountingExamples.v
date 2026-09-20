(** ReuseAccountingExamples.v — two runs of one arena on which an earlier
    discarding rule leaves a position allocated, reached by nothing and in none
    of the four sets, with no record dropped. Both run on one arena and one
    position, with a root naming the one position its version reaches. The rule
    that reads the recorded gaps keeps the position in the dead set in both. *)
From Stdlib Require Import Arith Lia List Bool Setoid.
Import ListNotations.
From ChampMemory Require Import ReuseInventory ReuseLiveness ReuseAccounting
  ReuseAccountingCount ReuseAccountingSteps ReuseAccountingRollback
  ReuseAccountingMachine.
Import ReuseInventory.
Import ReuseLiveness.
Import ReuseAccounting.
Import ReuseAccountingCount.
Import ReuseAccountingSteps.
Import ReuseAccountingRollback.
Import ReuseAccountingMachine.

(** * The rule that discards a dead entry whose death lies after the target.
    One arena, one position, a root naming the one position its version reaches:
    root 1 reaches position 0, root 0 nothing. Seven public calls — insert; `a` =
    checkpoint; remove; `b` = checkpoint; rollback(`a`); remove; rollback(`b`) —
    leave the position dead at the moment the line stands at 2, its entry
    recording start 0, death 2 and the stretch [1, 2) it spent dead between the
    first death and the revival, over the history [0, 1) ∪ [2, 2). The version
    `b` restores does not reach the position: 1 lies in the recorded gap. The
    unified rule reads the gap and keeps the entry; discarding it because the
    death lies after the target leaves the position allocated, unreached and in
    none of the four sets, with no record dropped. *)
Module SevenCallPartitionLeak.
Definition sees (r p : nat) : Prop := r = 1 /\ p = 0.
Definition a : cp nat := {| cp_seq := 0; cp_len := 1; cp_root := 1 |}.
Definition b : cp nat := {| cp_seq := 1; cp_len := 1; cp_root := 0 |}.
Definition entry7 : entry := {| e_from := 0; e_death := 2; e_gaps := [(1, 2)] |}.
Definition st7 (p : nat) : status :=
  match p with 0 => SDead entry7 0 1 | S _ => SNone end.
Definition h7 (p : nat) : list stretch :=
  match p with 0 => [(0, 1); (2, 2)] | S _ => [] end.
Definition S7 : state nat :=
  {| ar_time := 2; ar_len := 1; ar_root := 0; ar_held := [b; a];
     ar_stat := st7; ar_hist := h7 |}.
(** The state the discard leaves: the entry gone, the position taken for part of
    the live trie again. *)
Definition st7bad (p : nat) : status :=
  match p with 0 => SLive 2 None | S _ => SNone end.
Definition S7bad : state nat :=
  {| ar_time := 2; ar_len := 1; ar_root := 0; ar_held := [b; a];
     ar_stat := st7bad; ar_hist := h7 |}.
Ltac no_alive := intros [bb [dd [Hin Hr]]]; simpl in Hin, Hr;
  repeat (destruct Hin as [Heq | Hin]; [injection Heq as Ha Hb; lia |]); destruct Hin.
Example the_state_the_seven_calls_build_is_sound :
  ReuseAccounting.Inv nat sees S7 /\ ReuseAccounting.Exact nat S7 /\
  ReuseAccountingRollback.NoDrop nat S7.
Proof. split; [split; [| split; [| split; [| split]]] | split].
  - split; [| split; [| split; [| split]]].
    + intros c [<- | [<- | []]]; simpl; split; lia.
    + intros q bb dd. destruct q as [| q]; simpl; [| intros []].
      intros [Heq | [Heq | []]]; injection Heq as <- <-; lia.
    + intros q. destruct q as [| q]; simpl;
        [split; [intros bb dd [Heq | []]; injection Heq as <- <-; lia |]
        | split; [intros bb dd [] |]]; split; simpl; lia.
    + intros q Hq. destruct q as [| q]; simpl in *; [lia | split; reflexivity].
    + intros q Hq. destruct q as [| q]; simpl in *; [discriminate | lia].
  - intros c q [<- | [<- | []]]; simpl.
    + split; [intros [Hx _]; discriminate |]. intros [Hq Htr].
      destruct q as [| q]; simpl in *; [| lia]. exfalso. revert Htr. no_alive.
    + split; [intros [_ ->]; split; [lia | exists 0, 1; simpl; split; [auto | lia]] |].
      intros [Hq _]. destruct q as [| q]; simpl in *; [split; reflexivity | lia].
  - intros q. destruct q as [| q]; simpl;
      split; solve [intros [Hx _]; discriminate | intros [] | intros Hx; destruct Hx].
  - intros c q [<- | [<- | []]] Hq Hnd Htr; destruct q as [| q]; simpl in *;
      try lia; unfold ReuseAccounting.reads; simpl; unfold rule_live, entry7; simpl.
    + exfalso. revert Htr. no_alive.
    + split; [lia | no_alive].
  - intros q e f l Heq c [<- | [<- | []]] Hrch; destruct q as [| q]; simpl in *;
      try discriminate; try (destruct Hrch as [Hx _]; discriminate).
    injection Heq as <- <- <-. simpl. split; lia.
  - intros c q [<- | [<- | []]] Hq Hrds; destruct q as [| q]; simpl in *; try lia;
      unfold ReuseAccounting.reads in Hrds; simpl in Hrds.
    + exfalso. destruct Hrds as [_ Hg]. apply Hg. exists 1, 2. simpl. split; [auto | lia].
    + exists 0, 1. simpl. split; [auto | lia].
  - intros q. destruct q as [| q]; simpl; discriminate. Qed.
(** The rollback to `b` under the unified rule: the position stays dead. *)
Example the_unified_rule_keeps_the_entry : ReuseAccountingRollback.rollback nat b S7 S7.
Proof. split; [left; reflexivity | split; [reflexivity | split; [reflexivity |
    split; [reflexivity | split; [| split; [| split]]]]]].
  - intros c; simpl; split; [intros H; split; [exact H |] | tauto].
    destruct H as [<- | [<- | []]]; simpl; lia.
  - intros q. destruct q as [| q]; simpl; [| left; split; [simpl; lia | reflexivity]].
    right. split; [simpl; lia |]. right. right. right.
    split; [no_alive | split; [| left; split; [intros [] | reflexivity]]].
    intros Hrd. unfold ReuseAccounting.reads in Hrd. simpl in Hrd.
    destruct Hrd as [_ Hg]. apply Hg. exists 1, 2. simpl. split; [auto | lia].
  - intros q Hq. destruct q as [| q]; simpl in *; [reflexivity | lia].
  - intros q Hq. destruct q as [| q]; simpl in *; [exfalso; lia | reflexivity]. Qed.
Theorem the_unified_rule_keeps_the_position_in_the_dead_set :
  ReuseAccounting.Inv nat sees S7 /\ ReuseAccountingRollback.rollback nat b S7 S7 /\
  ReuseAccounting.Inv nat sees S7 /\ ReuseAccountingCount.in_class nat sees S7 0 CDead /\
  (forall k, ReuseAccountingCount.in_class nat sees S7 0 k -> k = CDead).
Proof. pose proof the_state_the_seven_calls_build_is_sound as [HI _].
  split; [exact HI | split; [exact the_unified_rule_keeps_the_entry | split; [exact HI |]]].
  destruct (ReuseAccountingCount.every_allocated_position_is_in_exactly_one_class nat sees
    S7 0 HI ltac:(simpl; lia)) as [k [Hk Huniq]].
  assert (Hd : ReuseAccountingCount.in_class nat sees S7 0 CDead)
    by (simpl; exists entry7, 0, 1; reflexivity).
  pose proof (Huniq CDead Hd) as Heq. rewrite <- Heq in Huniq.
  split; [exact Hd | exact Huniq]. Qed.
(** The rule that reads the death number alone fires at the same rollback. *)
Definition old_discard (T : cp nat) (e : entry) : Prop := cp_seq T < e_death e.
Theorem the_old_discard_rule_leaves_the_position_in_no_set :
  old_discard b entry7 /\ ~ rule_live entry7 (cp_seq b) /\
  0 < ar_len S7bad /\ ~ sees (ar_root S7bad) 0 /\
  (forall k, ~ ReuseAccountingCount.in_class nat sees S7bad 0 k) /\
  ~ ReuseAccounting.Inv nat sees S7bad.
Proof. split; [unfold old_discard; simpl; lia | split; [| split; [simpl; lia | split]]].
  - intros [_ Hg]. apply Hg. exists 1, 2. simpl. split; [auto | lia].
  - intros [Hx _]. discriminate.
  - split.
    + intros k Hk. destruct k; simpl in Hk;
        solve [ destruct Hk as [Hx _]; discriminate
              | destruct Hk as [e [f [l H]]]; discriminate | discriminate ].
    + intros [_ [_ [Hlive _]]].
    destruct (proj2 (Hlive 0) ltac:(simpl; exact I)) as [Hx _]. discriminate. Qed.
(** The gap those calls record is needed, and the prune that forgets gaps refuses
    to drop it: the checkpoint `b` can name the position and carries the number
    the gap holds. *)
Theorem the_recorded_gap_is_needed_by_the_audience :
  ReuseAccounting.audience nat S7 0 b /\
  in_gaps (gaps_of (ar_stat S7 0)) (cp_seq b) /\
  ~ ReuseAccountingSteps.gaps_needless nat S7 0 [].
Proof.
  assert (Haud : ReuseAccounting.audience nat S7 0 b)
    by (split; [left; reflexivity | simpl; lia]).
  assert (Hin : in_gaps (gaps_of (ar_stat S7 0)) (cp_seq b))
    by (exists 1, 2; simpl; split; [auto | lia]).
  split; [exact Haud | split; [exact Hin |]].
  intros H. exact (covers_nil (cp_seq b) (H b Haud Hin)). Qed.
End SevenCallPartitionLeak.

(** * The rule that redoes a reuse when the target lies inside the window the
    undo parked it under. The same arena and the same roots; nine public calls —
    insert(1); remove(1); `u` = checkpoint; insert(2); `c1` = checkpoint;
    remove(2); `c2` = checkpoint; rollback(`u`); rollback(`c2`). The position is
    allocated at 0 and dies at once with nothing held, so it is free; the reuse
    at 1 makes it live again, `c1` is registered while it is live, the second
    remove kills it at 2 under the window [1, 1], and `c2` is registered at 2
    while it is dead. The rollback to `u` prunes nothing — every checkpoint saved
    the same length — and leaves the entry standing: 0 lies below its start. Its
    history is [0, 0) ∪ [1, 2): the version `c2` restores does not reach the
    position, since 2 is the number the second death recorded. The undo of the
    old design parks the position under a window anchored at the reuse and
    reaching the newest held number, [1, 2], and redoes the reuse for any target
    inside it — `c2`'s number 2 is — handing the position back as part of a live
    trie that does not reach it, in none of the four sets, with no record
    dropped. *)
Module NineCallRedoLeak.
Definition sees (r p : nat) : Prop := r = 1 /\ p = 0.
Definition u : cp nat := {| cp_seq := 0; cp_len := 1; cp_root := 0 |}.
Definition c1 : cp nat := {| cp_seq := 1; cp_len := 1; cp_root := 1 |}.
Definition c2 : cp nat := {| cp_seq := 2; cp_len := 1; cp_root := 0 |}.
Definition entry9 : entry := {| e_from := 1; e_death := 2; e_gaps := [] |}.
Definition st9 (p : nat) : status :=
  match p with 0 => SDead entry9 1 1 | S _ => SNone end.
Definition h9 (p : nat) : list stretch :=
  match p with 0 => [(0, 0); (1, 2)] | S _ => [] end.
Definition S9 : state nat :=
  {| ar_time := 3; ar_len := 1; ar_root := 0; ar_held := [c2; c1; u];
     ar_stat := st9; ar_hist := h9 |}.
Definition st9bad (p : nat) : status :=
  match p with 0 => SLive 3 None | S _ => SNone end.
Definition S9bad : state nat :=
  {| ar_time := 3; ar_len := 1; ar_root := 0; ar_held := [c2; c1; u];
     ar_stat := st9bad; ar_hist := h9 |}.
Ltac no_alive := intros [bb [dd [Hin Hr]]]; simpl in Hin, Hr;
  repeat (destruct Hin as [Heq | Hin]; [injection Heq as Ha Hb; lia |]); destruct Hin.
Example the_state_the_nine_calls_build_is_sound :
  ReuseAccounting.Inv nat sees S9 /\ ReuseAccounting.Exact nat S9 /\
  ReuseAccountingRollback.NoDrop nat S9.
Proof. split; [split; [| split; [| split; [| split]]] | split].
  - split; [| split; [| split; [| split]]].
    + intros c [<- | [<- | [<- | []]]]; simpl; split; lia.
    + intros q bb dd. destruct q as [| q]; simpl; [| intros []].
      intros [Heq | [Heq | []]]; injection Heq as <- <-; lia.
    + intros q. destruct q as [| q]; simpl;
        [split; [intros bb dd [] |] | split; [intros bb dd [] |]]; split; simpl; lia.
    + intros q Hq. destruct q as [| q]; simpl in *; [lia | split; reflexivity].
    + intros q Hq. destruct q as [| q]; simpl in *; [discriminate | lia].
  - intros c q [<- | [<- | [<- | []]]]; simpl.
    + split; [intros [Hx _]; discriminate |]. intros [Hq Htr].
      destruct q as [| q]; simpl in *; [| lia]. exfalso. revert Htr. no_alive.
    + split; [intros [_ ->]; split; [lia | exists 1, 2; simpl; split; [auto | lia]] |].
      intros [Hq _]. destruct q as [| q]; simpl in *; [split; reflexivity | lia].
    + split; [intros [Hx _]; discriminate |]. intros [Hq Htr].
      destruct q as [| q]; simpl in *; [| lia]. exfalso. revert Htr. no_alive.
  - intros q. destruct q as [| q]; simpl;
      split; solve [intros [Hx _]; discriminate | intros [] | intros Hx; destruct Hx].
  - intros c q [<- | [<- | [<- | []]]] Hq Hnd Htr; destruct q as [| q]; simpl in *;
      try lia; unfold ReuseAccounting.reads; simpl; unfold rule_live, entry9; simpl.
    + exfalso. revert Htr. no_alive.
    + split; [lia | no_alive].
    + exfalso. revert Htr. no_alive.
  - intros q e f l Heq c [<- | [<- | [<- | []]]] Hrch; destruct q as [| q]; simpl in *;
      try discriminate; try (destruct Hrch as [Hx _]; discriminate).
    injection Heq as <- <- <-. simpl. split; lia.
  - intros c q [<- | [<- | [<- | []]]] Hq Hrds; destruct q as [| q]; simpl in *;
      try lia; unfold ReuseAccounting.reads in Hrds; simpl in Hrds;
      unfold rule_live, entry9 in Hrds; simpl in Hrds;
      try (exfalso; destruct Hrds as [[Hx1 Hx2] _]; lia).
    exists 1, 2. simpl. split; [auto | lia].
  - intros q. destruct q as [| q]; simpl; discriminate. Qed.
Example the_unified_rule_keeps_the_entry : ReuseAccountingRollback.rollback nat c2 S9 S9.
Proof. split; [left; reflexivity | split; [reflexivity | split; [reflexivity |
    split; [reflexivity | split; [| split; [| split]]]]]].
  - intros c; simpl; split; [intros H; split; [exact H |] | tauto].
    destruct H as [<- | [<- | [<- | []]]]; simpl; lia.
  - intros q. destruct q as [| q]; simpl; [| left; split; [simpl; lia | reflexivity]].
    right. split; [simpl; lia |]. right. right. right.
    split; [no_alive | split; [| left; split; [intros [] | reflexivity]]].
    intros Hrd. unfold ReuseAccounting.reads in Hrd. simpl in Hrd.
    unfold rule_live, entry9 in Hrd. simpl in Hrd. destruct Hrd as [[_ Hx] _]. lia.
  - intros q Hq. destruct q as [| q]; simpl in *; [reflexivity | lia].
  - intros q Hq. destruct q as [| q]; simpl in *; [exfalso; lia | reflexivity]. Qed.
Theorem the_unified_rule_keeps_the_position_in_the_dead_set :
  ReuseAccounting.Inv nat sees S9 /\ ReuseAccountingRollback.rollback nat c2 S9 S9 /\
  ReuseAccountingCount.in_class nat sees S9 0 CDead /\
  (forall k, ReuseAccountingCount.in_class nat sees S9 0 k -> k = CDead).
Proof. pose proof the_state_the_nine_calls_build_is_sound as [HI _].
  split; [exact HI | split; [exact the_unified_rule_keeps_the_entry |]].
  destruct (ReuseAccountingCount.every_allocated_position_is_in_exactly_one_class nat sees
    S9 0 HI ltac:(simpl; lia)) as [k [Hk Huniq]].
  assert (Hd : ReuseAccountingCount.in_class nat sees S9 0 CDead)
    by (simpl; exists entry9, 1, 1; reflexivity).
  pose proof (Huniq CDead Hd) as Heq. rewrite <- Heq in Huniq.
  split; [exact Hd | exact Huniq]. Qed.
(** The window the undo parks the position under, and the rule that redoes a
    reuse for any target inside it. *)
Definition parked_first := 1. Definition parked_last := 2. Definition reuse_seq := 1.
Definition old_redo (T : cp nat) : Prop := parked_first <= cp_seq T <= parked_last.
Definition old_redo_by_number (T : cp nat) : Prop := reuse_seq <= cp_seq T.
Theorem the_old_redo_rule_leaves_the_position_in_no_set :
  old_redo c2 /\ old_redo_by_number c2 /\ ~ rule_live entry9 (cp_seq c2) /\
  0 < ar_len S9bad /\ ~ sees (ar_root S9bad) 0 /\
  (forall k, ~ ReuseAccountingCount.in_class nat sees S9bad 0 k) /\
  ~ ReuseAccounting.Inv nat sees S9bad.
Proof. split; [unfold old_redo, parked_first, parked_last; simpl; lia |].
  split; [unfold old_redo_by_number, reuse_seq; simpl; lia |].
  split; [intros [[_ Hx] _]; simpl in Hx; lia |].
  split; [simpl; lia | split; [intros [Hx _]; discriminate | split]].
  - intros k Hk. destruct k; simpl in Hk;
      solve [ destruct Hk as [Hx _]; discriminate
            | destruct Hk as [e [f [l H]]]; discriminate | discriminate ].
  - intros [_ [_ [Hlive _]]].
    destruct (proj2 (Hlive 0) ltac:(simpl; exact I)) as [Hx _]. discriminate. Qed.
End NineCallRedoLeak.

(** * A checkpoint taken before the position existed. Four public calls — `a` =
    checkpoint on an empty map; insert; remove; insert — leave one position, live
    from the number the second insert ran at, and one held checkpoint, taken when
    the map was empty and so carrying a saved length of 0. No held checkpoint's
    saved length passes the position, so the position's record is read by nobody
    and may go. The same condition read against every held checkpoint fails for
    every floor: the only held number lies below the number the lifetime began
    at. *)
Module FourCallPruneWitness.
Definition sees (r p : nat) : Prop := r = 1 /\ p = 0.
Definition a : cp nat := {| cp_seq := 0; cp_len := 0; cp_root := 0 |}.
Definition st4 (p : nat) : status :=
  match p with 0 => SLive 1 (Some (1, [])) | S _ => SNone end.
Definition S4 : state nat :=
  {| ar_time := 2; ar_len := 1; ar_root := 1; ar_held := [a];
     ar_stat := st4; ar_hist := fun _ => [] |}.
Example the_state_the_four_calls_build_is_sound :
  ReuseAccounting.Inv nat sees S4 /\ ReuseAccounting.Exact nat S4 /\
  ReuseAccountingRollback.NoDrop nat S4.
Proof. split; [split; [| split; [| split; [| split]]] | split].
  - split; [| split; [| split; [| split]]].
    + intros c [<- | []]; simpl; split; lia.
    + intros q bb dd [].
    + intros q. destruct q as [| q]; simpl;
        (split; [intros bb dd [] | split; simpl; lia]).
    + intros q Hq. destruct q as [| q]; simpl in *; [lia | split; reflexivity].
    + intros q Hq. destruct q as [| q]; simpl in *; [discriminate | lia].
  - intros c q [<- | []]; simpl.
    split; [intros [Hx _]; discriminate | intros [Hx _]; lia].
  - intros q. destruct q as [| q]; simpl;
      [split; [intros _; exact I | intros _; split; reflexivity]
      | split; [intros [_ Hx]; discriminate | intros []]].
  - intros c q [<- | []] Hq. simpl in Hq. lia.
  - intros q e f l Heq. destruct q as [| q]; simpl in Heq; discriminate.
  - intros c q [<- | []] Hq. simpl in Hq. lia.
  - intros q. destruct q as [| q]; simpl; discriminate. Qed.
(** The record may go for the checkpoints that can name the position, and may not
    go under the condition read against every held checkpoint. *)
Theorem the_audience_lets_the_record_go_where_every_checkpoint_would_not :
  ReuseAccountingSteps.history_needless nat S4 0 1 [] /\
  (forall m, ~ ReuseAccountingSteps.history_needless_everywhere nat S4 m 1 []) /\
  exists s', ReuseAccountingSteps.prune_history nat S4 s' /\
    ar_stat s' 0 = SLive 1 None /\
    ReuseAccounting.Inv nat sees s' /\ ReuseAccounting.Exact nat s' /\
    ReuseAccountingRollback.NoDrop nat s'.
Proof. pose proof the_state_the_four_calls_build_is_sound as [HI [HE HN]].
  split; [intros c [[<- | []] Hlen]; simpl in Hlen; lia |].
  split; [intros m [Hm [Hlf _]]; pose proof (Hm a (or_introl eq_refl)) as Hx;
          simpl in Hx; lia |].
  assert (Hstep : ReuseAccountingSteps.prune_history nat S4
                    (with_stat nat S4 0 (SLive 1 None))).
  { exists 0, 1, 1, []. split; [reflexivity |].
    split; [intros c [[<- | []] Hlen]; simpl in Hlen; lia |].
    split; [exact (proj1 (with_stat_is_quiet nat S4 0 _)) |].
    split; [exact (with_stat_at nat S4 0 _) |].
    intros q Hne. exact (with_stat_elsewhere nat S4 0 _ q Hne). }
  exists (with_stat nat S4 0 (SLive 1 None)).
  split; [exact Hstep |]. split; [exact (with_stat_at nat S4 0 _) |].
  exact (a_budget_free_step_keeps_everything nat sees S4 _ HI HE HN
           (or_intror (or_intror (or_intror (or_intror (or_intror
              (or_intror (or_introl Hstep)))))))). Qed.
End FourCallPruneWitness.
