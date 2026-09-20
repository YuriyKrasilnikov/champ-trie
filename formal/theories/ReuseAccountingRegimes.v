(** ReuseAccountingRegimes.v — concrete runs of the accounting machine, and what
    a run has to pay for.

    A version is read as the set of positions it reaches, so one arena can be
    carried through a run of the machine with every root written down. Each
    transition is given as a state constructor together with the side conditions
    under which the constructed state is the transition's target, which is what
    lets a run be built one step at a time and its length counted.

    Two quantities bound a run from below. The clock and the length of the arena
    each advance by one at most once per step, and a position that is not part of
    the live trie costs a step of its own; so the clock, the length and the
    presence of a reusable position are all paid for out of the step count. And a
    recorded stretch — a span of numbers a position spent outside the live trie,
    written into its record — costs five: the position must be allocated, a
    checkpoint registered over it, the position must leave the live trie, the
    clock must advance past that departure, and a rollback must bring the
    position back. *)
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

Module ReuseAccountingRegimes.

(** * A version as the set of positions it reaches *)
Definition Ver := nat -> bool.
Definition sees (r : Ver) (p : nat) : Prop := r p = true.
Definition nothing : Ver := fun _ => false.
Definition upd (r : Ver) (p : nat) (b : bool) : Ver :=
  fun q => if Nat.eqb q p then b else r q.
Lemma sees_nothing : forall p, ~ sees nothing p.
Proof. intros p H. discriminate H. Qed.
Lemma upd_in : forall r p q, sees (upd r p true) q <-> q = p \/ sees r q.
Proof. intros r p q. unfold sees, upd. destruct (Nat.eqb_spec q p) as [-> | Hne];
  [split; [intros _; left; reflexivity | intros _; reflexivity]
  | split; [intros H; right; exact H
           | intros [H | H]; [destruct (Hne H) | exact H]]]. Qed.
Lemma upd_out : forall r p q, sees (upd r p false) q <-> q <> p /\ sees r q.
Proof. intros r p q. unfold sees, upd. destruct (Nat.eqb_spec q p) as [-> | Hne];
  [split; [intros H; discriminate H | intros [H _]; destruct (H eq_refl)]
  | split; [intros H; exact (conj Hne H) | intros [_ H]; exact H]]. Qed.

Abbreviation ST := (state Ver).
Abbreviation CP := (cp Ver).

(** * Writing a state down *)
Definition mk (time len : nat) (rt : Ver) (held : list CP)
              (st : nat -> status) (h : nat -> list stretch) : ST :=
  {| ar_time := time; ar_len := len; ar_root := rt; ar_held := held;
     ar_stat := st; ar_hist := h |}.
Definition sset (st : nat -> status) (p : nat) (v : status) : nat -> status :=
  fun q => if Nat.eqb q p then v else st q.
Definition hset (h : nat -> list stretch) (p : nat) (v : list stretch)
  : nat -> list stretch := fun q => if Nat.eqb q p then v else h q.
Lemma sset_at : forall st p v, sset st p v p = v.
Proof. intros st p v. unfold sset. rewrite Nat.eqb_refl. reflexivity. Qed.
Lemma sset_off : forall st p v q, q <> p -> sset st p v q = st q.
Proof. intros st p v q H. unfold sset.
  destruct (Nat.eqb_spec q p) as [Heq | _]; [destruct (H Heq) | reflexivity]. Qed.
Lemma hset_at : forall h p v, hset h p v p = v.
Proof. intros h p v. unfold hset. rewrite Nat.eqb_refl. reflexivity. Qed.
Lemma hset_off : forall h p v q, q <> p -> hset h p v q = h q.
Proof. intros h p v q H. unfold hset.
  destruct (Nat.eqb_spec q p) as [Heq | _]; [destruct (H Heq) | reflexivity]. Qed.

(** * The transitions as state constructors *)
Definition Step : ST -> ST -> Prop := ReuseAccountingMachine.step Ver sees.
Definition Init : ST := ReuseAccountingMachine.initial Ver nothing.

Definition s_register (s : ST) : ST :=
  mk (S (ar_time s)) (ar_len s) (ar_root s)
     ({| cp_seq := ar_time s; cp_len := ar_len s; cp_root := ar_root s |}
        :: ar_held s)
     (ar_stat s) (ar_hist s).
Definition s_release (s : ST) (keep : list CP) : ST :=
  mk (ar_time s) (ar_len s) (ar_root s) keep (ar_stat s) (ar_hist s).
Definition s_fresh (s : ST) : ST :=
  mk (ar_time s) (S (ar_len s)) (upd (ar_root s) (ar_len s) true) (ar_held s)
     (sset (ar_stat s) (ar_len s) (SLive (ar_time s) None)) (ar_hist s).
Definition s_claim (s : ST) (p : nat) : ST :=
  mk (ar_time s) (ar_len s) (upd (ar_root s) p true) (ar_held s)
     (sset (ar_stat s) p (SLive (ar_time s) (Some (ar_time s, [])))) (ar_hist s).
Definition open_of (st : status) : nat :=
  match st with SLive open _ => open | _ => 0 end.
Definition s_die (s : ST) (p : nat) (v : status) : ST :=
  mk (ar_time s) (ar_len s) (upd (ar_root s) p false) (ar_held s)
     (sset (ar_stat s) p v)
     (hset (ar_hist s) p (ar_hist s p ++ [(open_of (ar_stat s p), ar_time s)])).
Definition dead_of (s : ST) (p f l : nat) : status :=
  SDead {| e_from := from_of (ar_stat s p); e_death := ar_time s;
           e_gaps := gaps_of (ar_stat s p) |} f l.
Definition s_touch (s : ST) (p : nat) (v : status) : ST :=
  mk (ar_time s) (ar_len s) (ar_root s) (ar_held s) (sset (ar_stat s) p v)
     (ar_hist s).
Definition s_rollback (s : ST) (T : CP) (ns : nat -> status) : ST :=
  mk (ar_time s) (cp_len T) (cp_root T)
     (filter (fun c => Nat.leb (cp_len c) (cp_len T)) (ar_held s)) ns
     (fun p => if Nat.ltb p (cp_len T)
               then ghost_after (ar_stat s p) (ns p) (ar_hist s p) (ar_time s)
               else []).

(** * Each constructor's state is the transition's target *)
Lemma register_holds : forall s, ReuseAccountingSteps.register Ver s (s_register s).
Proof. intros s. repeat split; intros; reflexivity. Qed.
Lemma release_holds : forall s keep, incl keep (ar_held s) ->
  ReuseAccountingSteps.release Ver s (s_release s keep).
Proof. intros s keep H. split; [reflexivity | split; [reflexivity |
  split; [reflexivity | split; [exact H | split; intros; reflexivity]]]]. Qed.
Lemma fresh_holds : forall s, ReuseAccountingSteps.fresh Ver sees s (s_fresh s).
Proof. intros s. split; [reflexivity | split; [reflexivity | split; [reflexivity |
  split; [intros q; exact (upd_in (ar_root s) (ar_len s) q) |
  split; [exact (sset_at (ar_stat s) (ar_len s) _) |
  split; [intros q Hq; exact (sset_off (ar_stat s) (ar_len s) _ q Hq)
        | intros q; reflexivity]]]]]]. Qed.
Lemma claim_holds : forall s p, ReuseAccounting.unprotected Ver s p ->
  ReuseAccountingSteps.claim Ver sees s (s_claim s p).
Proof. intros s p H. exists p. split; [exact H | split; [reflexivity |
  split; [reflexivity | split; [reflexivity |
  split; [intros q; exact (upd_in (ar_root s) p q) |
  split; [exact (sset_at (ar_stat s) p _) |
  split; [intros q Hq; exact (sset_off (ar_stat s) p _ q Hq)
        | intros q; reflexivity]]]]]]]. Qed.
Lemma die_frame : forall s p open rec v, ar_stat s p = SLive open rec ->
  ar_time (s_die s p v) = ar_time s /\ ar_len (s_die s p v) = ar_len s /\
  ar_held (s_die s p v) = ar_held s /\
  (forall q, sees (ar_root (s_die s p v)) q <-> q <> p /\ sees (ar_root s) q) /\
  ar_hist (s_die s p v) p = ar_hist s p ++ [(open, ar_time s)] /\
  (forall q, q <> p -> ar_hist (s_die s p v) q = ar_hist s q) /\
  (forall q, q <> p -> ar_stat (s_die s p v) q = ar_stat s q).
Proof. intros s p open rec v Hstp. split; [reflexivity | split; [reflexivity |
  split; [reflexivity | split; [intros q; exact (upd_out (ar_root s) p q) |]]]].
  split; [simpl; rewrite hset_at, Hstp; reflexivity |].
  split; [intros q Hq; exact (hset_off (ar_hist s) p _ q Hq)
        | intros q Hq; exact (sset_off (ar_stat s) p _ q Hq)]. Qed.
Lemma die_free_holds : forall s p open rec, ar_stat s p = SLive open rec ->
  ReuseAccountingSteps.dies_free Ver s p ->
  ReuseAccountingSteps.die Ver sees s (s_die s p SFree).
Proof. intros s p open rec Hstp Hfree. exists p, open, rec. split; [exact Hstp |].
  destruct (die_frame s p open rec SFree Hstp) as [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
  repeat (split; [assumption |]).
  left. exact (conj Hfree (sset_at (ar_stat s) p SFree)). Qed.
Lemma die_dead_holds : forall s p open rec f l, ar_stat s p = SLive open rec ->
  ReuseAccountingSteps.death_window Ver s p f l ->
  ReuseAccountingSteps.die Ver sees s (s_die s p (dead_of s p f l)).
Proof. intros s p open rec f l Hstp Hwin. exists p, open, rec.
  split; [exact Hstp |].
  destruct (die_frame s p open rec (dead_of s p f l) Hstp)
    as [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
  repeat (split; [assumption |]).
  right. exists f, l. split; [exact Hwin | exact (sset_at (ar_stat s) p _)]. Qed.
Lemma touch_holds : forall s p v,
  ReuseAccountingSteps.touch Ver p v s (s_touch s p v).
Proof. intros s p v. split;
  [split; [reflexivity | split; [reflexivity | split; [reflexivity |
   split; [reflexivity | intros q; reflexivity]]]] |].
  split; [exact (sset_at (ar_stat s) p v)
        | intros q Hq; exact (sset_off (ar_stat s) p v q Hq)]. Qed.
Lemma rollback_holds : forall s T ns, In T (ar_held s) ->
  (forall p, rb_stat Ver s T (ar_time s) p (ns p)) ->
  rollback Ver T s (s_rollback s T ns).
Proof. intros s T ns HT Hst. split; [exact HT | split; [reflexivity |
  split; [reflexivity | split; [reflexivity | split]]]].
  - intros c. simpl. rewrite filter_In. split;
      [intros [H1 H2]; exact (conj H1 (proj1 (Nat.leb_le _ _) H2))
      | intros [H1 H2]; exact (conj H1 (proj2 (Nat.leb_le _ _) H2))].
  - split; [exact Hst | split].
    + intros p Hp. simpl. destruct (Nat.ltb_spec p (cp_len T)) as [_ | Hge];
        [reflexivity | exfalso; lia].
    + intros p Hp. simpl. destruct (Nat.ltb_spec p (cp_len T)) as [Hlt | _];
        [exfalso; lia | reflexivity]. Qed.

(** * Each transition is a step of the machine *)
Lemma as_register : forall s, Step s (s_register s).
Proof. intros s. exact (or_introl (or_introl (register_holds s))). Qed.
Lemma as_release : forall s keep, incl keep (ar_held s) ->
  Step s (s_release s keep).
Proof. intros s keep H.
  exact (or_introl (or_intror (or_introl (release_holds s keep H)))). Qed.
Lemma as_fresh : forall s, Step s (s_fresh s).
Proof. intros s.
  exact (or_introl (or_intror (or_intror (or_introl (fresh_holds s))))). Qed.
Lemma as_claim : forall s p, ReuseAccounting.unprotected Ver s p ->
  Step s (s_claim s p).
Proof. intros s p H. exact (or_introl (or_intror (or_intror (or_intror
  (or_introl (claim_holds s p H)))))). Qed.
Lemma as_die_free : forall s p open rec, ar_stat s p = SLive open rec ->
  ReuseAccountingSteps.dies_free Ver s p -> Step s (s_die s p SFree).
Proof. intros s p open rec H1 H2. exact (or_introl (or_intror (or_intror
  (or_intror (or_intror (or_introl (die_free_holds s p open rec H1 H2))))))). Qed.
Lemma as_die_dead : forall s p open rec f l, ar_stat s p = SLive open rec ->
  ReuseAccountingSteps.death_window Ver s p f l ->
  Step s (s_die s p (dead_of s p f l)).
Proof. intros s p open rec f l H1 H2. exact (or_introl (or_intror (or_intror
  (or_intror (or_intror (or_introl
     (die_dead_holds s p open rec f l H1 H2))))))). Qed.
Lemma as_prune_gaps : forall s p gs, ar_stat s p <> SNone ->
  incl gs (gaps_of (ar_stat s p)) -> ReuseAccountingSteps.gaps_needless Ver s p gs ->
  Step s (s_touch s p (regaps (ar_stat s p) gs)).
Proof. intros s p gs H1 H2 H3. refine (or_introl (or_intror (or_intror (or_intror
  (or_intror (or_intror (or_introl _))))))).
  exists p, gs. exact (conj H1 (conj H2 (conj H3 (touch_holds s p _)))). Qed.
Lemma as_prune_history : forall s p open lf gs,
  ar_stat s p = SLive open (Some (lf, gs)) ->
  ReuseAccountingSteps.history_needless Ver s p lf gs ->
  Step s (s_touch s p (SLive open None)).
Proof. intros s p open lf gs H1 H2. refine (or_introl (or_intror (or_intror
  (or_intror (or_intror (or_intror (or_intror (or_introl _)))))))).
  exists p, open, lf, gs. exact (conj H1 (conj H2 (touch_holds s p _))). Qed.
Lemma as_rollback : forall s T ns, In T (ar_held s) ->
  (forall p, rb_stat Ver s T (ar_time s) p (ns p)) ->
  Step s (s_rollback s T ns).
Proof. intros s T ns H1 H2. refine (or_introl (or_intror (or_intror (or_intror
  (or_intror (or_intror (or_intror (or_intror _)))))))).
  exists T. exact (rollback_holds s T ns H1 H2). Qed.
Lemma as_drop_record : forall s p,
  ((exists e f l, ar_stat s p = SDead e f l) \/ ar_stat s p = SFree) ->
  Step s (s_touch s p SDropped).
Proof. intros s p H. refine (or_intror (or_introl _)).
  exists p. exact (conj H (touch_holds s p SDropped)). Qed.
Lemma as_drop_history : forall s p open rec, ar_stat s p = SLive open rec ->
  Step s (s_touch s p (SLive open None)).
Proof. intros s p open rec H. refine (or_intror (or_intror _)).
  exists p, open, rec. exact (conj H (touch_holds s p _)). Qed.

(** * Runs, and the invariant along them *)
Inductive reaches_in : nat -> ST -> Prop :=
  | ri_here : reaches_in 0 Init
  | ri_next : forall n s s', reaches_in n s -> Step s s' -> reaches_in (S n) s'.
Lemma reaches_in_reachable : forall n s, reaches_in n s ->
  ReuseAccountingMachine.reachable Ver Step Init s.
Proof. intros n s H. induction H as [| n s0 s1 _ IH Hst];
  [exact (ReuseAccountingMachine.reachable_here Ver Step Init)
  | exact (ReuseAccountingMachine.reachable_next Ver Step Init s0 s1 IH Hst)]. Qed.
Theorem the_invariant_holds_along_every_run : forall n s, reaches_in n s ->
  ReuseAccounting.Inv Ver sees s.
Proof. intros n s H.
  exact (ReuseAccountingMachine.every_reachable_state_holds_the_invariant
           Ver sees nothing s sees_nothing (reaches_in_reachable n s H)). Qed.

(** * What a run has to pay for *)
Definition weight (s : ST) : nat := ar_time s + ar_len s.
Definition has_reusable (s : ST) : Prop :=
  exists p, p < ar_len s /\ ~ is_live (ar_stat s p).
(** The clock and the length advance by one at most once per step, and a position
    outside the live trie costs a step of its own. *)
Theorem the_run_pays_for_the_clock_the_length_and_a_reusable_position :
  forall n s, reaches_in n s ->
    weight s <= n /\ (has_reusable s -> S (weight s) <= n).
Proof. intros n s H. induction H as [| n s0 s1 H0 IH Hstep].
  - split; [unfold weight, Init; simpl; lia
          | intros [p [Hp _]]; unfold Init in Hp; simpl in Hp; lia].
  - destruct IH as [IH1 IH2].
    assert (Hcase : weight s1 <= weight s0 \/
              (weight s1 = S (weight s0) /\ (has_reusable s1 -> has_reusable s0))).
    { unfold weight.
      destruct Hstep as [[Hx | [Hx | [Hx | [Hx | [Hx | [Hx | [Hx | [T Hx]]]]]]]]
                        | [Hx | Hx]].
      - destruct Hx as [Ht [Hl [_ [_ [Hs _]]]]]. right. split; [lia |].
        intros [p [Hp Hnl]]. exists p. rewrite Hl in Hp. rewrite (Hs p) in Hnl.
        exact (conj Hp Hnl).
      - destruct Hx as [Ht [Hl _]]. left. lia.
      - destruct Hx as [Ht [Hl [_ [_ [Hp [Hq _]]]]]]. right. split; [lia |].
        intros [q [Hq0 Hnl]]. destruct (Nat.eq_dec q (ar_len s0)) as [-> | Hne];
          [rewrite Hp in Hnl; destruct (Hnl I) |].
        rewrite Hl in Hq0. rewrite (Hq q Hne) in Hnl.
        exact (ex_intro _ q (conj (ltac:(lia) : q < ar_len s0) Hnl)).
      - destruct Hx as [p [_ [Ht [Hl _]]]]. left. lia.
      - destruct Hx as [p [open [rec [_ [Ht [Hl _]]]]]]. left. lia.
      - destruct Hx as [p [gs [_ [_ [_ [[Ht [Hl _]] _]]]]]]. left. lia.
      - destruct Hx as [p [open [lf [gs [_ [_ [[Ht [Hl _]] _]]]]]]]. left. lia.
      - pose proof (the_invariant_holds_along_every_run n s0 H0) as [[Hheld _] _].
        destruct Hx as [HT [Ht [Hl _]]]. pose proof (proj2 (Hheld T HT)).
        left. lia.
      - destruct Hx as [p [_ [[Ht [Hl _]] _]]]. left. lia.
      - destruct Hx as [p [open [rec [_ [[Ht [Hl _]] _]]]]]. left. lia. }
    destruct Hcase as [Hle | [Heq Htr]];
      [split; [lia | intros _; lia]
      | split; [lia | intros Hr; pose proof (IH2 (Htr Hr)); lia]]. Qed.
Corollary the_clock_and_the_length_are_paid_for : forall n s, reaches_in n s ->
  ar_time s + ar_len s <= n.
Proof. intros n s H.
  exact (proj1 (the_run_pays_for_the_clock_the_length_and_a_reusable_position
                  n s H)). Qed.

(** * A recorded stretch costs five steps *)
Definition has_open_gap (s : ST) : Prop :=
  exists p b d, In (b, d) (gaps_of (ar_stat s p)) /\ b < d.
Lemma gaps_of_regaps : forall st gs, incl gs (gaps_of st) ->
  incl (gaps_of (regaps st gs)) (gaps_of st).
Proof. intros st gs H. destruct st as [open [[lf gs0] |] | e f l | | |]; simpl;
  try (intros x Hx; destruct Hx); exact H. Qed.
Theorem a_recorded_stretch_costs_five_steps : forall n s, reaches_in n s ->
  has_open_gap s -> 5 <= n.
Proof. intros n s H. induction H as [| n s0 s1 H0 IH Hstep].
  - intros [p [b [d [Hin _]]]]. unfold Init in Hin. simpl in Hin. destruct Hin.
  - intros [p [b [d [Hin Hbd]]]].
    assert (Hold : gaps_of (ar_stat s1 p) = [] \/
                   incl (gaps_of (ar_stat s1 p)) (gaps_of (ar_stat s0 p)) \/
                   5 <= S n).
    { destruct Hstep as [[Hx | [Hx | [Hx | [Hx | [Hx | [Hx | [Hx | [T Hx]]]]]]]]
                        | [Hx | Hx]].
      - destruct Hx as [_ [_ [_ [_ [Hs _]]]]]. right. left. rewrite (Hs p).
        apply incl_refl.
      - destruct Hx as [_ [_ [_ [_ [Hs _]]]]]. right. left. rewrite (Hs p).
        apply incl_refl.
      - destruct Hx as [_ [_ [_ [_ [Hp [Hq _]]]]]].
        destruct (Nat.eq_dec p (ar_len s0)) as [-> | Hne];
          [left; rewrite Hp; reflexivity
          | right; left; rewrite (Hq p Hne); apply incl_refl].
      - destruct Hx as [q [_ [_ [_ [_ [_ [Hp [Hq _]]]]]]]].
        destruct (Nat.eq_dec p q) as [-> | Hne];
          [left; rewrite Hp; reflexivity
          | right; left; rewrite (Hq p Hne); apply incl_refl].
      - destruct Hx as [q [open [rec [_ [_ [_ [_ [_ [_ [_ [Hq Hcase]]]]]]]]]]].
        destruct (Nat.eq_dec p q) as [-> | Hne];
          [| right; left; rewrite (Hq p Hne); apply incl_refl].
        destruct Hcase as [[_ Hv] | [f [l [_ Hv]]]]; rewrite Hv;
          [left; reflexivity | right; left; simpl; apply incl_refl].
      - destruct Hx as [q [gs [_ [Hincl [_ [_ [Hp Hq]]]]]]].
        destruct (Nat.eq_dec p q) as [-> | Hne];
          [right; left; rewrite Hp; exact (gaps_of_regaps (ar_stat s0 q) gs Hincl)
          | right; left; rewrite (Hq p Hne); apply incl_refl].
      - destruct Hx as [q [open [lf [gs [_ [_ [[_ [_ [_ [_ _]]]] [Hp Hq]]]]]]]].
        destruct (Nat.eq_dec p q) as [-> | Hne];
          [left; rewrite Hp; reflexivity
          | right; left; rewrite (Hq p Hne); apply incl_refl].
      - pose proof (the_invariant_holds_along_every_run n s0 H0) as HI.
        pose proof HI as [[Hheld _] _].
        destruct Hx as [HT [Ht [Hl [_ [_ [Hst _]]]]]].
        destruct (Hst p) as [[Hge Hv] | [Hlt Hcase]]; [left; rewrite Hv; reflexivity |].
        destruct Hcase as [[_ [Hrd Hrev]] | [[_ [_ [_ Hv]]] | [[_ [_ Hv]] | [_ [_ Hk]]]]].
        + destruct Hrev as [[e [f [l [Heq Hv]]]] | [_ Hv]];
            [| right; left; rewrite Hv; apply incl_refl].
          (** The one step that writes a stretch: the revival records the span
              between the death it reads and the moment it runs. *)
          right. right.
          unfold ReuseAccounting.reads in Hrd. rewrite Heq in Hrd.
          destruct Hrd as [[Hf Hdth] _].
          assert (Hre : has_reusable s0)
            by (exists p; rewrite Heq; split; [pose proof (proj2 (Hheld T HT)); lia
                                              | intros []]).
          pose proof (proj2 (the_run_pays_for_the_clock_the_length_and_a_reusable_position
                               n s0 H0) Hre) as Hpay.
          unfold weight in Hpay. pose proof (proj2 (Hheld T HT)).
          (** Below the recorded death lies the target's number, and the stretch
              ends where the clock stands, so the clock stands at two at least,
              and the arena is one long at least. *)
          assert (Hgap : b = e_death e /\ d = ar_time s0 \/
                         In (b, d) (e_gaps e)).
          { rewrite Hv in Hin. simpl in Hin. apply in_app_or in Hin as [Hin | Hin];
              [right; exact Hin
              | left; destruct Hin as [Heq2 | []]; injection Heq2 as <- <-;
                split; reflexivity]. }
          destruct Hgap as [[-> ->] | Hin2]; [lia |].
          (** A stretch already recorded cost its five steps earlier. *)
          assert (Hin0 : In (b, d) (gaps_of (ar_stat s0 p)))
            by (rewrite Heq; simpl; exact Hin2).
          pose proof (IH (ex_intro _ p (ex_intro _ b (ex_intro _ d
            (conj Hin0 Hbd))))). lia.
        + left. rewrite Hv. reflexivity.
        + left. rewrite Hv. reflexivity.
        + destruct Hk as [[_ Hv] | [_ Hdem]];
            [right; left; rewrite Hv; apply incl_refl |].
          destruct Hdem as [[_ Hv] | [f [l [_ [_ [_ Hv]]]]]]; rewrite Hv;
            [left; reflexivity | right; left; simpl; apply incl_refl].
      - destruct Hx as [q [_ [_ [Hp Hq]]]].
        destruct (Nat.eq_dec p q) as [-> | Hne];
          [left; rewrite Hp; reflexivity
          | right; left; rewrite (Hq p Hne); apply incl_refl].
      - destruct Hx as [q [open [rec [_ [_ [Hp Hq]]]]]].
        destruct (Nat.eq_dec p q) as [-> | Hne];
          [left; rewrite Hp; reflexivity
          | right; left; rewrite (Hq p Hne); apply incl_refl]. }
    destruct Hold as [Hnil | [Hincl | Hdone]];
      [rewrite Hnil in Hin; destruct Hin
      | pose proof (IH (ex_intro _ p (ex_intro _ b (ex_intro _ d
          (conj (Hincl (b, d) Hin) Hbd))))); lia
      | exact Hdone]. Qed.

End ReuseAccountingRegimes.
