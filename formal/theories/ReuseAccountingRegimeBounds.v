(** ReuseAccountingRegimeBounds.v — how short a run into a regime can be, the
    regimes that no run reaches, and the statement that nothing is left
    unsettled.

    Three lower bounds are proved. A checkpoint that carries a number above
    another one's costs two steps before the rollback that reads it, so a
    rollback that leaves a newer checkpoint of the same saved length standing
    needs three steps. A recorded stretch costs five, so the revival that writes
    one needs five, and a move that reads a number inside a stretch already
    recorded needs six.

    One combination the transitions allow turns out to be unreachable, and the
    reason is a property of every run: a held checkpoint whose saved length stops
    at or before a position carries a number below every stretch that position's
    record holds. Such a checkpoint was registered while the arena was that
    short, so the position was not allocated then, and nothing the position later
    records reaches back that far. The gap trim's condition read against the
    checkpoints that can name the position therefore holds exactly when the
    condition read against every held checkpoint does — unlike the trim of a
    whole record, where the first is strictly weaker. *)
From Stdlib Require Import Arith Lia List Bool.
Import ListNotations.
From ChampMemory Require Import ReuseInventory ReuseLiveness ReuseAccounting
  ReuseAccountingCount ReuseAccountingSteps ReuseAccountingLifecycle
  ReuseAccountingPrune ReuseAccountingRollback ReuseAccountingMachine
  ReuseAccountingRegimes ReuseAccountingRegimeList ReuseAccountingRegimeRuns
  ReuseAccountingRegimeRollback.
Import ReuseInventory.
Import ReuseLiveness.
Import ReuseAccounting.
Import ReuseAccountingSteps.
Import ReuseAccountingRollback.
Import ReuseAccountingRegimes.
Import ReuseAccountingRegimeList.
Import ReuseAccountingRegimeRuns.
Import ReuseAccountingRegimeRollback.

Module ReuseAccountingRegimeBounds.

(** * Two checkpoints cost two steps *)
Lemma a_second_checkpoint_costs_two_steps : forall k s c, reaches_in k s ->
  In c (ar_held s) -> 1 <= cp_seq c -> 2 <= k.
Proof. intros k s c Hr Hc Hge.
  pose proof (the_invariant_holds_along_every_run k s Hr) as [[Hheld _] _].
  pose proof (proj1 (Hheld c Hc)).
  pose proof (the_clock_and_the_length_are_paid_for k s Hr). lia. Qed.
Theorem regime_RollbackOldestWithSibling_needs_at_least : forall n,
  Within n RollbackOldestWithSibling -> 3 <= n.
Proof. intros n H. destruct H as [k [s [s' [Hk [Hr [Hst He]]]]]].
  destruct He as [T [Hrb [_ [c [Hc [Hlt _]]]]]].
  destruct Hrb as [_ [_ [_ [_ [Hheld' _]]]]].
  pose proof (a_second_checkpoint_costs_two_steps k s c Hr
    (proj1 (proj1 (Hheld' c) Hc)) (ltac:(lia))). lia. Qed.
Theorem regime_RollbackMiddleWithSibling_needs_at_least : forall n,
  Within n RollbackMiddleWithSibling -> 3 <= n.
Proof. intros n H. destruct H as [k [s [s' [Hk [Hr [Hst He]]]]]].
  destruct He as [T [Hrb [_ [c [Hc [Hlt _]]]]]].
  destruct Hrb as [_ [_ [_ [_ [Hheld' _]]]]].
  pose proof (a_second_checkpoint_costs_two_steps k s c Hr
    (proj1 (proj1 (Hheld' c) Hc)) (ltac:(lia))). lia. Qed.

(** * A recorded stretch costs five steps, and reading one costs six *)
Theorem regime_RevivedWithRecordAndStretch_needs_at_least : forall n,
  Within n RevivedWithRecordAndStretch -> 5 <= n.
Proof. intros n H. destruct H as [k [s [s' [Hk [Hr [Hst He]]]]]].
  destruct He as [T [p [e [f [l [_ [_ [_ [Hv Hdd]]]]]]]]].
  assert (Hgap : has_open_gap s').
  { exists p, (e_death e), (ar_time s). split; [| exact Hdd].
    rewrite Hv. simpl. apply in_or_app. right. left. reflexivity. }
  pose proof (a_recorded_stretch_costs_five_steps (S k) s'
    (ri_next k s s' Hr Hst) Hgap). lia. Qed.
Theorem regime_KeptTargetInsideStretch_needs_at_least : forall n,
  Within n KeptTargetInsideStretch -> 6 <= n.
Proof. intros n H. destruct H as [k [s [s' [Hk [Hr [Hst He]]]]]].
  destruct He as [T [p [e [f [l [_ [_ [Hstp [_ Hgaps]]]]]]]]].
  destruct Hgaps as [b [d [Hin Hrng]]].
  assert (Hgap : has_open_gap s)
    by (exists p, b, d; rewrite Hstp; simpl; split; [exact Hin | lia]).
  pose proof (a_recorded_stretch_costs_five_steps k s Hr Hgap). lia. Qed.
Theorem regime_DemotedByStretch_needs_at_least : forall n,
  Within n DemotedByStretch -> 6 <= n.
Proof. intros n H. destruct H as [k [s [s' [Hk [Hr [Hst He]]]]]].
  destruct He as [T [p [open [lf [gs [_ [_ [Hstp [_ [_ [_ Hgaps]]]]]]]]]]].
  destruct Hgaps as [b [d [Hin Hrng]]].
  assert (Hgap : has_open_gap s)
    by (exists p, b, d; rewrite Hstp; simpl; split; [exact Hin | lia]).
  pose proof (a_recorded_stretch_costs_five_steps k s Hr Hgap). lia. Qed.

(** * A short held checkpoint predates everything a position records *)
Definition status_predates (c : CP) (v : status) : Prop :=
  (forall b d, In (b, d) (gaps_of v) -> cp_seq c < b) /\
  (forall e f l, v = SDead e f l -> cp_seq c < e_death e).
Definition ShortHeldPredates (s : ST) : Prop :=
  forall p c, In c (ar_held s) -> cp_len c <= p -> status_predates c (ar_stat s p).
Lemma predates_gapless : forall c v, gaps_of v = [] ->
  (forall e f l, v <> SDead e f l) -> status_predates c v.
Proof. intros c v Hg Hnd. split;
  [intros b d Hin; rewrite Hg in Hin; destruct Hin
  | intros e f l Heq; destruct (Hnd e f l Heq)]. Qed.
Lemma predates_none : forall c, status_predates c SNone.
Proof. intros c. apply predates_gapless; [reflexivity | intros e f l H; discriminate]. Qed.
Lemma predates_free : forall c, status_predates c SFree.
Proof. intros c. apply predates_gapless; [reflexivity | intros e f l H; discriminate]. Qed.
Lemma predates_dropped : forall c, status_predates c SDropped.
Proof. intros c. apply predates_gapless; [reflexivity | intros e f l H; discriminate]. Qed.
Lemma predates_live_bare : forall c open, status_predates c (SLive open None).
Proof. intros c open. apply predates_gapless;
  [reflexivity | intros e f l H; discriminate]. Qed.
Lemma predates_live_nil : forall c open lf,
  status_predates c (SLive open (Some (lf, []))).
Proof. intros c open lf. apply predates_gapless;
  [reflexivity | intros e f l H; discriminate]. Qed.
Lemma predates_fresh_death : forall c st f l time, cp_seq c < time ->
  (forall b d, In (b, d) (gaps_of st) -> cp_seq c < b) ->
  status_predates c
    (SDead {| e_from := from_of st; e_death := time; e_gaps := gaps_of st |} f l).
Proof. intros c st f l time Hlt Hg. split; [simpl; exact Hg |].
  intros e0 f0 l0 Heq. injection Heq as <- _ _. simpl. exact Hlt. Qed.
Lemma predates_regaps : forall c st gs, incl gs (gaps_of st) ->
  status_predates c st -> status_predates c (regaps st gs).
Proof. intros c st gs Hincl [Hg Hd].
  destruct st as [open [[lf gs0] |] | e f l | | |]; simpl in *;
    try (exact (conj Hg Hd)).
  - split; [intros b d Hin; exact (Hg b d (Hincl (b, d) Hin))
          | intros e f l H; discriminate].
  - split; [intros b d Hin; exact (Hg b d (Hincl (b, d) Hin)) |].
    intros e0 f0 l0 Heq. injection Heq as <- _ _. simpl.
    exact (Hd e f l eq_refl). Qed.
Lemma predates_revival : forall c e f l R,
  status_predates c (SDead e f l) ->
  status_predates c (SLive R (Some (e_from e, e_gaps e ++ [(e_death e, R)]))).
Proof. intros c e f l R [Hg Hd]. split; [| intros e0 f0 l0 H; discriminate].
  simpl. intros b d Hin. apply in_app_or in Hin as [Hin | [Heq | []]];
    [exact (Hg b d Hin) | injection Heq as <- <-; exact (Hd e f l eq_refl)]. Qed.

Theorem every_run_keeps_the_short_held_checkpoints_behind : forall n s,
  reaches_in n s -> ShortHeldPredates s.
Proof. intros n s H. induction H as [| n s0 s1 H0 IH Hstep].
  - intros p c Hc Hlen. destruct Hc.
  - pose proof (the_invariant_holds_along_every_run n s0 H0) as HI.
    pose proof HI as [[Hheld [_ [_ [Habove _]]]] _].
    intros p c Hc Hlen.
    destruct Hstep as [[Hx | [Hx | [Hx | [Hx | [Hx | [Hx | [Hx | [T Hx]]]]]]]]
                      | [Hx | Hx]].
    + destruct Hx as [_ [Hl [_ [Hh [Hs _]]]]]. rewrite Hh in Hc. rewrite (Hs p).
      destruct Hc as [Heq | Hc]; [| exact (IH p c Hc Hlen)].
      rewrite <- Heq in Hlen. simpl in Hlen.
      rewrite (proj1 (Habove p Hlen)). exact (predates_none c).
    + destruct Hx as [_ [_ [_ [Hh [Hs _]]]]]. rewrite (Hs p).
      exact (IH p c (Hh c Hc) Hlen).
    + destruct Hx as [_ [_ [Hh [_ [Hp [Hq _]]]]]]. rewrite Hh in Hc.
      destruct (Nat.eq_dec p (ar_len s0)) as [-> | Hne];
        [rewrite Hp; exact (predates_live_bare c (ar_time s0))
        | rewrite (Hq p Hne); exact (IH p c Hc Hlen)].
    + destruct Hx as [q [_ [_ [_ [Hh [_ [Hp [Hq _]]]]]]]]. rewrite Hh in Hc.
      destruct (Nat.eq_dec p q) as [-> | Hne];
        [rewrite Hp; exact (predates_live_nil c (ar_time s0) (ar_time s0))
        | rewrite (Hq p Hne); exact (IH p c Hc Hlen)].
    + destruct Hx as [q [open [rec [_ [_ [_ [Hh [_ [_ [_ [Hq Hcase]]]]]]]]]]].
      rewrite Hh in Hc. destruct (Nat.eq_dec p q) as [-> | Hne];
        [| rewrite (Hq p Hne); exact (IH p c Hc Hlen)].
      destruct Hcase as [[_ Hv] | [f [l [_ Hv]]]]; rewrite Hv;
        [exact (predates_free c) |].
      exact (predates_fresh_death c (ar_stat s0 q) f l (ar_time s0)
               (proj1 (Hheld c Hc)) (proj1 (IH q c Hc Hlen))).
    + destruct Hx as [q [gs [_ [Hincl [_ [[_ [_ [_ [Hh _]]]] [Hp Hq]]]]]]].
      rewrite Hh in Hc. destruct (Nat.eq_dec p q) as [-> | Hne];
        [| rewrite (Hq p Hne); exact (IH p c Hc Hlen)].
      rewrite Hp. exact (predates_regaps c (ar_stat s0 q) gs Hincl (IH q c Hc Hlen)).
    + destruct Hx as [q [open [lf [gs [_ [_ [[_ [_ [_ [Hh _]]]] [Hp Hq]]]]]]]].
      rewrite Hh in Hc. destruct (Nat.eq_dec p q) as [-> | Hne];
        [rewrite Hp; exact (predates_live_bare c open)
        | rewrite (Hq p Hne); exact (IH p c Hc Hlen)].
    + destruct Hx as [HT [Ht [_ [_ [Hheld' [Hst _]]]]]].
      destruct (proj1 (Hheld' c) Hc) as [Hc0 Hle].
      destruct (Hst p) as [[_ Hv] | [_ Hbr]]; [rewrite Hv; exact (predates_none c) |].
      destruct Hbr as [[_ [_ Hrev]] | [[_ [_ [_ Hv]]] | [[_ [_ Hv]] | [_ [_ Hk]]]]].
      * destruct Hrev as [[e [f [l [Heq Hv]]]] | [_ Hv]]; rewrite Hv;
          [| exact (IH p c Hc0 Hlen)].
        apply (predates_revival c e f l (ar_time s0)).
        rewrite <- Heq. exact (IH p c Hc0 Hlen).
      * rewrite Hv. exact (predates_live_bare c (ar_time s0)).
      * rewrite Hv. exact (predates_dropped c).
      * destruct Hk as [[_ Hv] | [_ Hdem]];
          [rewrite Hv; exact (IH p c Hc0 Hlen) |].
        destruct Hdem as [[_ Hv] | [f [l [_ [_ [_ Hv]]]]]]; rewrite Hv;
          [exact (predates_free c) |].
        exact (predates_fresh_death c (ar_stat s0 p) f l (ar_time s0)
                 (proj1 (Hheld c Hc0)) (proj1 (IH p c Hc0 Hlen))).
    + destruct Hx as [q [_ [[_ [_ [_ [Hh _]]]] [Hp Hq]]]]. rewrite Hh in Hc.
      destruct (Nat.eq_dec p q) as [-> | Hne];
        [rewrite Hp; exact (predates_dropped c)
        | rewrite (Hq p Hne); exact (IH p c Hc Hlen)].
    + destruct Hx as [q [open [rec [_ [[_ [_ [_ [Hh _]]]] [Hp Hq]]]]]].
      rewrite Hh in Hc. destruct (Nat.eq_dec p q) as [-> | Hne];
        [rewrite Hp; exact (predates_live_bare c open)
        | rewrite (Hq p Hne); exact (IH p c Hc Hlen)]. Qed.

(** So no held checkpoint outside a position's audience carries a number inside
    a stretch that position's record holds … *)
Theorem no_checkpoint_outside_the_audience_lies_in_a_recorded_stretch :
  forall n s p c, reaches_in n s -> In c (ar_held s) -> cp_len c <= p ->
    ~ in_gaps (gaps_of (ar_stat s p)) (cp_seq c).
Proof. intros n s p c Hr Hc Hlen [b [d [Hin Hrng]]].
  pose proof (proj1 (every_run_keeps_the_short_held_checkpoints_behind n s Hr p c
                       Hc Hlen) b d Hin). lia. Qed.
(** … so the gap trim's two conditions are the same condition. *)
Theorem the_two_gap_conditions_agree_along_every_run : forall n s p gs,
  reaches_in n s -> ReuseAccountingSteps.gaps_needless Ver s p gs ->
  ReuseAccountingSteps.gaps_needless_everywhere Ver s p gs.
Proof. intros n s p gs Hr Hne c Hc Hin.
  destruct (le_lt_dec (cp_len c) p) as [Hle | Hlt];
    [destruct (no_checkpoint_outside_the_audience_lies_in_a_recorded_stretch
                 n s p c Hr Hc Hle Hin)
    | exact (Hne c (conj Hc Hlt) Hin)]. Qed.
Theorem regime_PruneGapsAudienceOnly_is_unreachable : forall n,
  ~ Within n PruneGapsAudienceOnly.
Proof. intros n [k [s [s' [_ [Hr [_ [_ [p [gs [_ [Hne Hnot]]]]]]]]]]].
  exact (Hnot (the_two_gap_conditions_agree_along_every_run k s p gs Hr Hne)). Qed.

(** * The regimes no run reaches *)
Theorem regime_RegisterNotNewest_is_unreachable : forall n,
  ~ Within n RegisterNotNewest.
Proof. intros n [k [s [s' [_ [Hr [_ He]]]]]].
  exact (ReuseAccountingRegimeList.regime_RegisterNotNewest_is_unreachable Ver sees
           s s' (proj1 (the_invariant_holds_along_every_run k s Hr)) He). Qed.
Theorem regime_RollbackNewestWithSibling_is_unreachable : forall n,
  ~ Within n RollbackNewestWithSibling.
Proof. intros n [k [s [s' [_ [_ [_ He]]]]]].
  exact (ReuseAccountingRegimeList.regime_RollbackNewestWithSibling_is_unreachable
           Ver sees s s' He). Qed.
Theorem regime_DemotedWithoutRecord_is_unreachable : forall n,
  ~ Within n DemotedWithoutRecord.
Proof. intros n [k [s [s' [_ [_ [_ He]]]]]].
  exact (ReuseAccountingRegimeList.regime_DemotedWithoutRecord_is_unreachable
           Ver sees s s' He). Qed.
(** And the two that a run reaches only after a record has been given up. *)
Theorem regime_RevivedDroppedPosition_needs_a_budget_event : forall n s s',
  reaches_in n s -> ReuseAccountingRollback.NoDrop Ver s -> Step s s' ->
  ~ Enters RevivedDroppedPosition s s'.
Proof. intros n s s' _ HN _.
  exact (ReuseAccountingRegimeList.regime_RevivedDroppedPosition_needs_a_dropped_record
           Ver sees s s' HN). Qed.
Theorem regime_UntrackedByDroppedHistory_needs_a_budget_event : forall n s s',
  reaches_in n s -> ReuseAccounting.Exact Ver s -> Step s s' ->
  ~ Enters UntrackedByDroppedHistory s s'.
Proof. intros n s s' _ HE _.
  exact (ReuseAccountingRegimeList.regime_UntrackedByDroppedHistory_needs_a_dropped_history
           Ver sees s s' HE). Qed.

(** * Nothing is left unsettled *)
Lemma up_to_eight : forall n rg, n <= 8 -> Within n rg -> Within 8 rg.
Proof. intros n rg Hle H.
  exact (ReuseAccountingRegimeList.a_longer_bound_is_still_a_bound Ver sees
           reaches_in n 8 rg Hle H). Qed.
(** Every regime is either entered by a run of eight steps at most, or entered by
    no run at all: the deepest run any regime needs is eight steps long, so an
    exhaustive search of runs of that depth enters every regime there is. *)
Theorem every_regime_is_reached_within_eight_steps_or_by_no_run : forall rg,
  Within 8 rg \/ (forall n, ~ Within n rg).
Proof. intros rg. destruct rg.
  - left. exact (up_to_eight 1 _ (ltac:(lia)) regime_RegisterFirst_needs_at_most).
  - left. exact (up_to_eight 2 _ (ltac:(lia)) regime_RegisterNewest_needs_at_most).
  - right. exact regime_RegisterNotNewest_is_unreachable.
  - left. exact (up_to_eight 3 _ (ltac:(lia)) regime_ReleaseOldest_needs_at_most).
  - left. exact (up_to_eight 4 _ (ltac:(lia)) regime_ReleaseMiddle_needs_at_most).
  - left. exact (up_to_eight 3 _ (ltac:(lia)) regime_ReleaseNewest_needs_at_most).
  - left. exact (up_to_eight 2 _ (ltac:(lia)) regime_ReleaseAll_needs_at_most).
  - left. exact (up_to_eight 1 _ (ltac:(lia)) regime_FreshPosition_needs_at_most).
  - left. exact (up_to_eight 3 _ (ltac:(lia)) regime_ClaimFromFreeList_needs_at_most).
  - left. exact (up_to_eight 6 _ (ltac:(lia)) regime_ClaimFromDeadDequeExpired_needs_at_most).
  - left. exact (up_to_eight 4 _ (ltac:(lia)) regime_ClaimFromDeadDequeNoAudience_needs_at_most).
  - left. exact (up_to_eight 4 _ (ltac:(lia)) regime_SettleRecorded_needs_at_most).
  - left. exact (up_to_eight 4 _ (ltac:(lia)) regime_SettleSkippedNoAudience_needs_at_most).
  - left. exact (up_to_eight 3 _ (ltac:(lia)) regime_SettleNoCheckpointHeld_needs_at_most).
  - left. exact (up_to_eight 2 _ (ltac:(lia)) regime_DiesFreeNoRecord_needs_at_most).
  - left. exact (up_to_eight 4 _ (ltac:(lia)) regime_DiesFreeWithRecord_needs_at_most).
  - left. exact (up_to_eight 3 _ (ltac:(lia)) regime_DiesProtectedNoRecord_needs_at_most).
  - left. exact (up_to_eight 5 _ (ltac:(lia)) regime_DiesProtectedWithRecord_needs_at_most).
  - left. exact (up_to_eight 3 _ (ltac:(lia)) regime_DiesProtectedWhileFreeEligible_needs_at_most).
  - left. exact (up_to_eight 5 _ (ltac:(lia)) regime_PruneHistoryAudienceOnly_needs_at_most).
  - left. exact (up_to_eight 4 _ (ltac:(lia)) regime_PruneHistoryBoth_needs_at_most).
  - right. exact regime_PruneGapsAudienceOnly_is_unreachable.
  - left. exact (up_to_eight 7 _ (ltac:(lia)) regime_PruneGapsBoth_needs_at_most).
  - left. exact (up_to_eight 8 _ (ltac:(lia)) regime_PruneGapsOnDeadEntry_needs_at_most).
  - left. exact (up_to_eight 4 _ (ltac:(lia)) regime_DropRecordDead_needs_at_most).
  - left. exact (up_to_eight 3 _ (ltac:(lia)) regime_DropRecordFree_needs_at_most).
  - left. exact (up_to_eight 4 _ (ltac:(lia)) regime_DropHistoryOfRecord_needs_at_most).
  - left. exact (up_to_eight 3 _ (ltac:(lia)) regime_RollbackNewestNoSibling_needs_at_most).
  - right. exact regime_RollbackNewestWithSibling_is_unreachable.
  - left. exact (up_to_eight 4 _ (ltac:(lia)) regime_RollbackMiddleWithSibling_needs_at_most).
  - left. exact (up_to_eight 5 _ (ltac:(lia)) regime_RollbackMiddleNoSibling_needs_at_most).
  - left. exact (up_to_eight 3 _ (ltac:(lia)) regime_RollbackOldestWithSibling_needs_at_most).
  - left. exact (up_to_eight 4 _ (ltac:(lia)) regime_RollbackOldestNoSibling_needs_at_most).
  - left. exact (up_to_eight 5 _ (ltac:(lia)) regime_RevivedWithRecordAndStretch_needs_at_most).
  - left. exact (up_to_eight 7 _ (ltac:(lia)) regime_RevivedWithRecordNoStretch_needs_at_most).
  - left. exact (up_to_eight 7 _ (ltac:(lia)) regime_RevivedWithoutRecordByPrune_needs_at_most).
  - left. exact (up_to_eight 5 _ (ltac:(lia)) regime_RevivedDroppedPosition_needs_at_most).
  - left. exact (up_to_eight 6 _ (ltac:(lia)) regime_KeptBornAfterTarget_needs_at_most).
  - left. exact (up_to_eight 7 _ (ltac:(lia)) regime_KeptTargetInsideStretch_needs_at_most).
  - left. exact (up_to_eight 4 _ (ltac:(lia)) regime_KeptFreeStaysFree_needs_at_most).
  - left. exact (up_to_eight 3 _ (ltac:(lia)) regime_StaysLiveUntouched_needs_at_most).
  - left. exact (up_to_eight 6 _ (ltac:(lia)) regime_DemotedToDeadByLiveFrom_needs_at_most).
  - left. exact (up_to_eight 5 _ (ltac:(lia)) regime_DemotedToFreeByLiveFrom_needs_at_most).
  - left. exact (up_to_eight 6 _ (ltac:(lia)) regime_DemotedByStretch_needs_at_most).
  - right. exact regime_DemotedWithoutRecord_is_unreachable.
  - left. exact (up_to_eight 7 _ (ltac:(lia)) regime_UntrackedByDroppedHistory_needs_at_most).
  - left. exact (up_to_eight 4 _ (ltac:(lia)) regime_SuffixEntryTruncatedAway_needs_at_most).
  - left. exact (up_to_eight 3 _ (ltac:(lia)) regime_LiveEntryTruncatedAway_needs_at_most).
  - left. exact (up_to_eight 5 _ (ltac:(lia)) regime_DroppedEntryTruncatedAway_needs_at_most). Qed.

End ReuseAccountingRegimeBounds.
