(** ReuseAccountingRegimeList.v — the regimes of the accounting machine: one name
    for every branch a transition can take, and what it means for a step to
    exhibit it.

    The list is read off the transitions themselves. A registration is split by
    whether anything is held already; a release by where the released checkpoint
    stands in the line; a claim by what the reused position was and by whether
    anything can read the record the claim writes; a death by whether the dying
    position carried a record and by whether anything can still see the lifetime
    that ends; the two trims by whether the condition read against the
    checkpoints that can name the position is weaker than the condition read
    against every held checkpoint; a rollback by where its target stands in the
    line, by whether a newer checkpoint that saved a prefix of the same length
    survives it, and — position by position — by the four ways the truth and the
    record can meet, each with its own outcome.

    Some combinations cannot arise, and the proofs of that are here: a
    registration always carries the newest number; a target that no held
    checkpoint follows has no newer sibling; a live position carrying no record
    is never demoted, because the rule reads such a position live at every
    number; and the two moves that disagree with the truth need a record to have
    been given up first. *)
From Stdlib Require Import Arith Lia List Bool.
Import ListNotations.
From ChampMemory Require Import ReuseInventory ReuseLiveness ReuseAccounting
  ReuseAccountingCount ReuseAccountingSteps ReuseAccountingLifecycle
  ReuseAccountingPrune ReuseAccountingRollback ReuseAccountingMachine.
Import ReuseInventory.
Import ReuseLiveness.
Import ReuseAccounting.
Import ReuseAccountingSteps.
Import ReuseAccountingRollback.

Module ReuseAccountingRegimeList.

(** * The regimes *)
Inductive regime : Type :=
  (** the checkpoint line *)
  | RegisterFirst | RegisterNewest | RegisterNotNewest
  | ReleaseOldest | ReleaseMiddle | ReleaseNewest | ReleaseAll
  (** allocation and reuse *)
  | FreshPosition
  | ClaimFromFreeList | ClaimFromDeadDequeExpired | ClaimFromDeadDequeNoAudience
  | SettleRecorded | SettleSkippedNoAudience | SettleNoCheckpointHeld
  (** a position leaving the live trie *)
  | DiesFreeNoRecord | DiesFreeWithRecord | DiesProtectedNoRecord
  | DiesProtectedWithRecord | DiesProtectedWhileFreeEligible
  (** trimming a record *)
  | PruneHistoryAudienceOnly | PruneHistoryBoth
  | PruneGapsAudienceOnly | PruneGapsBoth | PruneGapsOnDeadEntry
  (** the budget refusals *)
  | DropRecordDead | DropRecordFree | DropHistoryOfRecord
  (** where the rollback's target stands *)
  | RollbackNewestNoSibling | RollbackNewestWithSibling
  | RollbackMiddleWithSibling | RollbackMiddleNoSibling
  | RollbackOldestWithSibling | RollbackOldestNoSibling
  (** one position under a rollback *)
  | RevivedWithRecordAndStretch | RevivedWithRecordNoStretch
  | RevivedWithoutRecordByPrune | RevivedDroppedPosition
  | KeptBornAfterTarget | KeptTargetInsideStretch | KeptFreeStaysFree
  | StaysLiveUntouched
  | DemotedToDeadByLiveFrom | DemotedToFreeByLiveFrom | DemotedByStretch
  | DemotedWithoutRecord | UntrackedByDroppedHistory
  | SuffixEntryTruncatedAway | LiveEntryTruncatedAway | DroppedEntryTruncatedAway.

Section Machine.
Variable Root : Type.
Variable reach : Root -> nat -> Prop.
Local Abbreviation ST := (state Root).
Local Abbreviation CP := (cp Root).
Local Abbreviation Reg := (ReuseAccountingSteps.register Root).
Local Abbreviation Rel := (ReuseAccountingSteps.release Root).
Local Abbreviation Frs := (ReuseAccountingSteps.fresh Root reach).
Local Abbreviation Clm := (ReuseAccountingSteps.claim Root reach).
Local Abbreviation Dies := (ReuseAccountingSteps.die Root reach).
Local Abbreviation PrG := (ReuseAccountingSteps.prune_gaps Root).
Local Abbreviation PrH := (ReuseAccountingSteps.prune_history Root).
Local Abbreviation DrR := (ReuseAccountingSteps.drop_record Root).
Local Abbreviation DrH := (ReuseAccountingSteps.drop_history Root).
Local Abbreviation Rbk := (ReuseAccountingRollback.rollback Root).
Local Abbreviation Aud := (ReuseAccounting.audience Root).
Local Abbreviation HistNeedless := (ReuseAccountingSteps.history_needless Root).
Local Abbreviation HistNeedlessAll := (ReuseAccountingSteps.history_needless_everywhere Root).
Local Abbreviation GapsNeedless := (ReuseAccountingSteps.gaps_needless Root).
Local Abbreviation GapsNeedlessAll := (ReuseAccountingSteps.gaps_needless_everywhere Root).

(** * What it means for a step to exhibit a regime *)
Definition enters (rg : regime) (s s' : ST) : Prop :=
  match rg with
  | RegisterFirst => Reg s s' /\ ar_held s = []
  | RegisterNewest => Reg s s' /\ ar_held s <> []
  | RegisterNotNewest =>
      Reg s s' /\ exists c, In c (ar_held s) /\ ar_time s <= cp_seq c
  | ReleaseOldest =>
      Rel s s' /\ exists c, In c (ar_held s) /\ ~ In c (ar_held s') /\
        (forall a, In a (ar_held s) -> cp_seq c <= cp_seq a) /\
        (exists b, In b (ar_held s') /\ cp_seq c < cp_seq b)
  | ReleaseMiddle =>
      Rel s s' /\ exists c, In c (ar_held s) /\ ~ In c (ar_held s') /\
        (exists a, In a (ar_held s') /\ cp_seq a < cp_seq c) /\
        (exists b, In b (ar_held s') /\ cp_seq c < cp_seq b)
  | ReleaseNewest =>
      Rel s s' /\ exists c, In c (ar_held s) /\ ~ In c (ar_held s') /\
        (forall a, In a (ar_held s) -> cp_seq a <= cp_seq c) /\
        (exists b, In b (ar_held s') /\ cp_seq b < cp_seq c)
  | ReleaseAll => Rel s s' /\ ar_held s <> [] /\ ar_held s' = []
  | FreshPosition =>
      Frs s s' /\ ar_stat s (ar_len s) = SNone /\
      ar_stat s' (ar_len s) = SLive (ar_time s) None
  | ClaimFromFreeList =>
      Clm s s' /\ exists p, ar_stat s p = SFree /\
        ar_stat s' p = SLive (ar_time s) (Some (ar_time s, []))
  | ClaimFromDeadDequeExpired =>
      Clm s s' /\ exists p e f l, ar_stat s p = SDead e f l /\
        ar_stat s' p = SLive (ar_time s) (Some (ar_time s, [])) /\
        (exists c, Aud s p c) /\
        (forall c, Aud s p c -> ~ (f <= cp_seq c <= l))
  | ClaimFromDeadDequeNoAudience =>
      Clm s s' /\ exists p e f l, ar_stat s p = SDead e f l /\
        ar_stat s' p = SLive (ar_time s) (Some (ar_time s, [])) /\
        (forall c, ~ Aud s p c)
  | SettleRecorded =>
      Clm s s' /\ exists p, ar_stat s p <> ar_stat s' p /\
        ar_stat s' p = SLive (ar_time s) (Some (ar_time s, [])) /\
        (exists c, Aud s p c)
  | SettleSkippedNoAudience =>
      Clm s s' /\ ar_held s <> [] /\ exists p, ar_stat s p <> ar_stat s' p /\
        ar_stat s' p = SLive (ar_time s) (Some (ar_time s, [])) /\
        (forall c, In c (ar_held s) -> cp_len c <= p)
  | SettleNoCheckpointHeld => Clm s s' /\ ar_held s = []
  | DiesFreeNoRecord =>
      Dies s s' /\ exists p open, ar_stat s p = SLive open None /\
        ar_stat s' p = SFree
  | DiesFreeWithRecord =>
      Dies s s' /\ exists p open lf gs, ar_stat s p = SLive open (Some (lf, gs)) /\
        ar_stat s' p = SFree
  | DiesProtectedNoRecord =>
      Dies s s' /\ exists p open e f l, ar_stat s p = SLive open None /\
        ar_stat s' p = SDead e f l
  | DiesProtectedWithRecord =>
      Dies s s' /\ exists p open lf gs e f l,
        ar_stat s p = SLive open (Some (lf, gs)) /\ ar_stat s' p = SDead e f l
  | DiesProtectedWhileFreeEligible =>
      Dies s s' /\ exists p e f l, is_live (ar_stat s p) /\
        ReuseAccountingSteps.dies_free Root s p /\ ar_stat s' p = SDead e f l
  | PruneHistoryAudienceOnly =>
      PrH s s' /\ exists p open lf gs, ar_stat s p = SLive open (Some (lf, gs)) /\
        ar_stat s' p = SLive open None /\ HistNeedless s p lf gs /\
        (forall m, ~ HistNeedlessAll s m lf gs)
  | PruneHistoryBoth =>
      PrH s s' /\ exists p open lf gs m, ar_stat s p = SLive open (Some (lf, gs)) /\
        ar_stat s' p = SLive open None /\ HistNeedless s p lf gs /\
        HistNeedlessAll s m lf gs
  | PruneGapsAudienceOnly =>
      PrG s s' /\ exists p gs, ar_stat s' p = regaps (ar_stat s p) gs /\
        GapsNeedless s p gs /\ ~ GapsNeedlessAll s p gs
  | PruneGapsBoth =>
      PrG s s' /\ exists p gs g, ar_stat s' p = regaps (ar_stat s p) gs /\
        GapsNeedless s p gs /\ GapsNeedlessAll s p gs /\
        In g (gaps_of (ar_stat s p)) /\ ~ In g gs
  | PruneGapsOnDeadEntry =>
      PrG s s' /\ exists p e f l gs g, ar_stat s p = SDead e f l /\
        ar_stat s' p = regaps (ar_stat s p) gs /\ GapsNeedless s p gs /\
        In g (e_gaps e) /\ ~ In g gs
  | DropRecordDead =>
      DrR s s' /\ exists p e f l, ar_stat s p = SDead e f l /\
        ar_stat s' p = SDropped
  | DropRecordFree =>
      DrR s s' /\ exists p, ar_stat s p = SFree /\ ar_stat s' p = SDropped
  | DropHistoryOfRecord =>
      DrH s s' /\ exists p open lf gs, ar_stat s p = SLive open (Some (lf, gs)) /\
        ar_stat s' p = SLive open None
  | RollbackNewestNoSibling =>
      exists T, Rbk T s s' /\ (forall c, In c (ar_held s) -> cp_seq c <= cp_seq T)
  | RollbackNewestWithSibling =>
      exists T, Rbk T s s' /\ (forall c, In c (ar_held s) -> cp_seq c <= cp_seq T) /\
        (exists c, In c (ar_held s') /\ cp_seq T < cp_seq c /\ cp_len c = cp_len T)
  | RollbackMiddleWithSibling =>
      exists T, Rbk T s s' /\ (exists a, In a (ar_held s) /\ cp_seq a < cp_seq T) /\
        (exists c, In c (ar_held s') /\ cp_seq T < cp_seq c /\ cp_len c = cp_len T)
  | RollbackMiddleNoSibling =>
      exists T, Rbk T s s' /\ (exists a, In a (ar_held s) /\ cp_seq a < cp_seq T) /\
        (exists b, In b (ar_held s) /\ cp_seq T < cp_seq b) /\
        (forall c, In c (ar_held s') -> ~ cp_seq T < cp_seq c)
  | RollbackOldestWithSibling =>
      exists T, Rbk T s s' /\ (forall c, In c (ar_held s) -> cp_seq T <= cp_seq c) /\
        (exists c, In c (ar_held s') /\ cp_seq T < cp_seq c /\ cp_len c = cp_len T)
  | RollbackOldestNoSibling =>
      exists T, Rbk T s s' /\ (forall c, In c (ar_held s) -> cp_seq T <= cp_seq c) /\
        (exists b, In b (ar_held s) /\ cp_seq T < cp_seq b) /\
        (forall c, In c (ar_held s') -> ~ cp_seq T < cp_seq c)
  | RevivedWithRecordAndStretch =>
      exists T p e f l, Rbk T s s' /\ p < cp_len T /\ ar_stat s p = SDead e f l /\
        ar_stat s' p =
          SLive (ar_time s) (Some (e_from e, e_gaps e ++ [(e_death e, ar_time s)])) /\
        e_death e < ar_time s
  | RevivedWithRecordNoStretch =>
      PrG s s' /\ exists p lf gs ks b,
        ar_stat s p = SLive (ar_time s) (Some (lf, gs)) /\ In (b, ar_time s) gs /\
        ar_stat s' p = SLive (ar_time s) (Some (lf, ks)) /\ ~ In (b, ar_time s) ks
  | RevivedWithoutRecordByPrune =>
      PrH s s' /\ exists p lf gs, ar_stat s p = SLive (ar_time s) (Some (lf, gs)) /\
        ar_stat s' p = SLive (ar_time s) None
  | RevivedDroppedPosition =>
      exists T p, Rbk T s s' /\ p < cp_len T /\ ar_stat s p = SDropped /\
        ar_stat s' p = SLive (ar_time s) None
  | KeptBornAfterTarget =>
      exists T p e f l, Rbk T s s' /\ p < cp_len T /\ ar_stat s p = SDead e f l /\
        ar_stat s' p = SDead e f l /\ cp_seq T < e_from e
  | KeptTargetInsideStretch =>
      exists T p e f l, Rbk T s s' /\ p < cp_len T /\ ar_stat s p = SDead e f l /\
        ar_stat s' p = SDead e f l /\ in_gaps (e_gaps e) (cp_seq T)
  | KeptFreeStaysFree =>
      exists T p, Rbk T s s' /\ p < cp_len T /\ ar_stat s p = SFree /\
        ar_stat s' p = SFree
  | StaysLiveUntouched =>
      exists T p, Rbk T s s' /\ p < cp_len T /\ is_live (ar_stat s p) /\
        ar_stat s' p = ar_stat s p
  | DemotedToDeadByLiveFrom =>
      exists T p open lf gs e f l, Rbk T s s' /\ p < cp_len T /\
        ar_stat s p = SLive open (Some (lf, gs)) /\ ar_stat s' p = SDead e f l /\
        cp_seq T < lf
  | DemotedToFreeByLiveFrom =>
      exists T p open lf gs, Rbk T s s' /\ p < cp_len T /\
        ar_stat s p = SLive open (Some (lf, gs)) /\ ar_stat s' p = SFree /\
        cp_seq T < lf
  | DemotedByStretch =>
      exists T p open lf gs, Rbk T s s' /\ p < cp_len T /\
        ar_stat s p = SLive open (Some (lf, gs)) /\ ~ is_live (ar_stat s' p) /\
        ar_stat s' p <> SNone /\ ar_stat s' p <> SDropped /\ in_gaps gs (cp_seq T)
  | DemotedWithoutRecord =>
      exists T p open, Rbk T s s' /\ p < cp_len T /\ ar_stat s p = SLive open None /\
        ((exists e f l, ar_stat s' p = SDead e f l) \/ ar_stat s' p = SFree)
  | UntrackedByDroppedHistory =>
      exists T p, Rbk T s s' /\ p < cp_len T /\ is_live (ar_stat s p) /\
        ar_stat s' p = SDropped
  | SuffixEntryTruncatedAway =>
      exists T p e f l, Rbk T s s' /\ cp_len T <= p /\ ar_stat s p = SDead e f l /\
        ar_stat s' p = SNone
  | LiveEntryTruncatedAway =>
      exists T p, Rbk T s s' /\ cp_len T <= p /\ is_live (ar_stat s p) /\
        ar_stat s' p = SNone
  | DroppedEntryTruncatedAway =>
      exists T p, Rbk T s s' /\ cp_len T <= p /\ ar_stat s p = SDropped /\
        ar_stat s' p = SNone
  end.

(** * The combinations that cannot occur *)
(** A registration carries the number the clock stands at, and every held
    checkpoint carries a smaller one. *)
Theorem regime_RegisterNotNewest_is_unreachable : forall s s',
  ReuseAccounting.Wf Root s -> ~ enters RegisterNotNewest s s'.
Proof. intros s s' [Hheld _] [_ [c [Hc Hge]]].
  pose proof (proj1 (Hheld c Hc)). lia. Qed.
(** A target no held checkpoint follows has no newer checkpoint to survive it:
    every checkpoint the rollback leaves held was held before it. *)
Theorem regime_RollbackNewestWithSibling_is_unreachable : forall s s',
  ~ enters RollbackNewestWithSibling s s'.
Proof. intros s s' [T [[_ [_ [_ [_ [Hheld' _]]]]] [Hnew [c [Hc [Hlt _]]]]]].
  pose proof (Hnew c (proj1 (proj1 (Hheld' c) Hc))). lia. Qed.
(** The rule reads a live position carrying no record live at every number, so a
    rollback either finds it alive and leaves it alone, or finds it not alive and
    untracks it — it is never parked as dead or handed back as free. *)
Theorem regime_DemotedWithoutRecord_is_unreachable : forall s s',
  ~ enters DemotedWithoutRecord s s'.
Proof. intros s s' [T [p [open [[_ [_ [_ [_ [_ [Hst _]]]]]] [Hlt [Hstp Hcase]]]]]].
  assert (Hrd : ReuseAccounting.reads Root s p (cp_seq T))
    by (unfold ReuseAccounting.reads; rewrite Hstp; exact I).
  destruct (Hst p) as [[Hge _] | [_ Hbr]]; [lia |].
  destruct Hbr as [[_ [_ Hrev]] | [[_ [Hnr _]] | [[_ [_ Hv]] | [_ [Hnr _]]]]];
    try (destruct (Hnr Hrd)).
  - destruct Hrev as [[e [f [l [Heq _]]]] | [_ Hv]];
      [rewrite Hstp in Heq; discriminate |].
    rewrite Hv, Hstp in Hcase.
    destruct Hcase as [[e [f [l Hx]]] | Hx]; discriminate.
  - rewrite Hv in Hcase. destruct Hcase as [[e [f [l Hx]]] | Hx]; discriminate. Qed.
(** The two moves that read a position against the truth need a record to have
    been given up first: while nothing is untracked, no position is revived
    without a record … *)
Theorem regime_RevivedDroppedPosition_needs_a_dropped_record : forall s s',
  ReuseAccountingRollback.NoDrop Root s -> ~ enters RevivedDroppedPosition s s'.
Proof. intros s s' HN [T [p [_ [_ [Hstp _]]]]]. exact (HN p Hstp). Qed.
(** … and while every record is read exactly, no live position is untracked. *)
Theorem regime_UntrackedByDroppedHistory_needs_a_dropped_history : forall s s',
  ReuseAccounting.Exact Root s -> ~ enters UntrackedByDroppedHistory s s'.
Proof. intros s s' HE [T [p [[HT [_ [_ [_ [_ [Hst _]]]]]] [Hlt [Hlv Hv]]]]].
  destruct (Hst p) as [[Hge _] | [_ Hbr]]; [lia |].
  destruct Hbr as [[_ [_ Hrev]] | [[_ [_ [Hnl _]]] | [[Hnt [Hrd _]] | [_ [_ Hk]]]]].
  - destruct Hrev as [[e [f [l [Heq Hx]]]] | [_ Hx]];
      [rewrite Heq in Hlv; destruct Hlv | rewrite Hx in Hv; rewrite Hv in Hlv;
       destruct Hlv].
  - destruct (Hnl Hlv).
  - exact (Hnt (HE T p HT Hlt Hrd)).
  - destruct Hk as [[Hnl _] | [_ Hdem]]; [destruct (Hnl Hlv) |].
    destruct Hdem as [[_ Hx] | [f [l [_ [_ [_ Hx]]]]]]; rewrite Hx in Hv;
      discriminate. Qed.

(** * Counting a run into a regime *)
(** A regime is entered within [n] steps when some run of fewer than [n] steps
    from the empty arena is followed by a step that exhibits it. *)
Definition entered_within (Run : nat -> ST -> Prop) (n : nat) (rg : regime) : Prop :=
  exists k s s', S k <= n /\ Run k s /\
    ReuseAccountingMachine.step Root reach s s' /\ enters rg s s'.
Lemma a_longer_bound_is_still_a_bound : forall Run n m rg,
  n <= m -> entered_within Run n rg -> entered_within Run m rg.
Proof. intros Run n m rg Hle [k [s [s' [Hk [Hr [Hst He]]]]]].
  exact (ex_intro _ k (ex_intro _ s (ex_intro _ s'
    (conj (Nat.le_trans _ _ _ Hk Hle) (conj Hr (conj Hst He)))))). Qed.

End Machine.
End ReuseAccountingRegimeList.
