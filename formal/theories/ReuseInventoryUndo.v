(** ReuseInventoryUndo.v — the undo phase of a rollback under a rule that does
    not consume the journal record, and the two states the rule in place takes
    to a broken invariant.
    A position taken back while some checkpoint surviving the prune was created
    at or after its reuse goes to a set of its own — a window, no death number,
    so no later prune discards it — and its record is flagged; one no survivor
    can reach goes free and its record is dropped, no rollback being able to
    name a version at or above the reuse any more. A rollback forward to a
    target at or above the reuse redoes the record: the position leaves that
    set, live again in the version restored. A record whose number is at or
    below the oldest held checkpoint is dropped, and an entry whose record is
    gone stays a candidate. A claim may take a position from the free list,
    from the dead deque, or from that set.
    The state is ReuseInventory.v's, with that set and the flagged records; the
    invariant is that file's, plus (e) an entry's window brackets the number of
    every held version reaching its position and its lower end lies at or above
    the reuse the entry undid, and (f) the live version reaches no position in
    the set. A rollback is a prune leaving the root alone, then a phase of
    undos and redos, then the installation of the root — the order the code
    runs; (f) is restored at the installation, from (e) alone. *)
From Stdlib Require Import Arith Lia List.
Import ListNotations.
From ChampMemory Require Import ReuseInventory.
Import ReuseInventory.

Module ReuseInventoryUndo.
(** A position an undo took back: its window, and the reuse it undid. *)
Record und := { n_pos : nat; n_seq : nat; n_first : nat; n_last : nat }.
(** The resource state, the positions taken back, the records flagged undone. *)
Record ustate (Root : Type) := {
  u_base : state Root; u_undone : list und; u_flagged : list jrec }.
Arguments u_base {Root}. Arguments u_undone {Root}. Arguments u_flagged {Root}.

Section Undo.
Variable Root : Type. Variable reach : Root -> nat -> Prop.
Local Abbreviation CP := (cp Root). Local Abbreviation ST := (state Root).
Local Abbreviation UST := (ustate Root).
Local Abbreviation base_inv := (Inv Root reach).
Local Abbreviation base_inv_wrt := (Inv_wrt Root reach).
Local Abbreviation base_disc := (reused_position_seen_only_by_later_versions Root reach).

(** * The invariant, with the two clauses the set brings *)
(** Clause (e): the window brackets every held version reaching the position,
    and its lower end lies at or above the reuse undone. *)
Definition window_ok (s : ST) (n : und) : Prop :=
  n_seq n <= n_first n /\ forall c, In c (st_held s) -> reach (cp_root c) (n_pos n) ->
    n_first n <= cp_seq c /\ cp_seq c <= n_last n.
(** Clause (f) before it: the nominated version reaches no such position. *)
Definition covered_wrt (r : Root) (s : ST) (n : und) : Prop :=
  ~ reach r (n_pos n) /\ window_ok s n.
Definition UInv_wrt (r : Root) (u : UST) : Prop :=
  base_inv_wrt r (u_base u) /\ forall n, In n (u_undone u) -> covered_wrt r (u_base u) n.
Definition UInv (u : UST) : Prop := UInv_wrt (st_root (u_base u)) u.
Definition udisc (u : UST) : Prop := base_disc (u_base u).

(** * Transitions *)
(** Ordinary work may lose entries and flags, never invent one. *)
Definition carried (u u' : UST) : Prop :=
  incl (u_undone u') (u_undone u) /\ incl (u_flagged u') (u_flagged u).
Definition lift (f : ST -> ST -> Prop) (u u' : UST) : Prop :=
  f (u_base u) (u_base u') /\ carried u u'.
(** Journal records go; the implementation drops one at or below every held
    number, and nothing here needs that restriction. *)
Definition jprune (s s' : ST) : Prop :=
  st_len s' = st_len s /\ st_root s' = st_root s /\ st_held s' = st_held s /\
  st_free s' = st_free s /\ st_dead s' = st_dead s /\ st_next s' = st_next s /\
  incl (st_journal s') (st_journal s).
(** A third origin for a claim: a position taken back, under a window holding
    no held number. The journal is not consulted. *)
Definition undone_origin (u : UST) (p : nat) (w : option window) : Prop :=
  exists n, In n (u_undone u) /\ n_pos n = p /\
    forall c, In c (st_held (u_base u)) -> ~ (n_first n <= cp_seq c /\ cp_seq c <= n_last n).
Definition u_claim (u u' : UST) : Prop :=
  exists p w r, (claim_origin Root (u_base u) p w \/ undone_origin u p w) /\
    claim_settle Root reach p w r (u_base u) (u_base u') /\
    (forall n, In n (u_undone u') -> In n (u_undone u) /\ n_pos n <> p) /\
    incl (u_flagged u') (u_flagged u).
(** The prune, leaving root and length alone, and the installation after. *)
Definition prune_keep (T : CP) (s s' : ST) : Prop :=
  In T (st_held s) /\ st_len s' = st_len s /\ st_root s' = st_root s /\
  (forall c, In c (st_held s') <-> In c (st_held s) /\ cp_len c <= cp_len T) /\
  st_free s' = st_free s /\
  (forall d, In d (st_dead s') <-> In d (st_dead s) /\ d_death d <= cp_seq T) /\
  st_journal s' = st_journal s /\ st_next s' = st_next s.
Definition u_prune (T : CP) (u u' : UST) : Prop :=
  prune_keep T (u_base u) (u_base u') /\ u_undone u' = u_undone u /\ u_flagged u' = u_flagged u.
Definition install (T : CP) (s : ST) : ST :=
  {| st_len := cp_len T; st_root := cp_root T; st_held := st_held s;
     st_free := st_free s; st_dead := st_dead s; st_journal := st_journal s;
     st_next := st_next s |}.
Definition uinstall (T : CP) (u : UST) : UST :=
  {| u_base := install T (u_base u); u_undone := u_undone u; u_flagged := u_flagged u |}.
(** The window an undo records: as above, anchored at or above the reuse — the
    oldest survivor created at or after it is one of the two numbers the lower
    end is the larger of — with no death number. *)
Definition undone_window (s : ST) (p r f l : nat) : Prop :=
  r <= f /\ (forall c, In c (st_held s) -> p < cp_len c -> r <= cp_seq c -> f <= cp_seq c)
  /\ forall c, In c (st_held s) -> cp_seq c <= l.
(** The undo: a position live in the restored version is let go; one a survivor
    may reach joins the set, its record flagged and kept; one no survivor can
    reach goes free and its record is dropped. *)
Definition undo_new2 (target : nat) (r : Root) (u u' : UST) : Prop :=
  exists j, undo_frame Root target r j (u_base u) (u_base u') /\
    ~ In j (u_flagged u) /\
    ((exists f l, (exists c, In c (st_held (u_base u)) /\ j_seq j <= cp_seq c) /\
        undone_window (u_base u) (j_pos j) (j_seq j) f l /\
        dropped Root (u_base u) (u_base u') /\
        u_undone u' = {| n_pos := j_pos j; n_seq := j_seq j;
                         n_first := f; n_last := l |} :: u_undone u /\
        In j (st_journal (u_base u')) /\ In j (u_flagged u'))
     \/ (forall c, In c (st_held (u_base u)) -> cp_seq c < j_seq j) /\
        to_free Root (j_pos j) (u_base u) (u_base u') /\
        ~ In j (st_journal (u_base u')) /\ carried u u').
(** The redo: a flagged record at or below the target is applied again. *)
Definition redo (target : nat) (u u' : UST) : Prop :=
  exists j, In j (st_journal (u_base u)) /\ In j (u_flagged u) /\ j_seq j <= target /\
    u_base u' = u_base u /\ incl (u_flagged u') (u_flagged u) /\ ~ In j (u_flagged u') /\
    forall n, In n (u_undone u') -> In n (u_undone u) /\ n_pos n <> j_pos j.
Definition pass (target : nat) (r : Root) (u u' : UST) : Prop :=
  undo_new2 target r u u' \/ redo target u u'.
Inductive pass_star (target : nat) (r : Root) : UST -> UST -> Prop :=
  | pass_none : forall u, pass_star target r u u
  | pass_more : forall u u' u'', pass target r u u' ->
      pass_star target r u' u'' -> pass_star target r u u''.
(** Prune, then the phase leaving no entry the target had seen, then the root. *)
Definition rollback2 (T : CP) (u u' : UST) : Prop :=
  exists u1 u2, u_prune T u u1 /\ pass_star (cp_seq T) (cp_root T) u1 u2 /\
    (forall n, In n (u_undone u2) -> cp_seq T < n_seq n) /\ u' = uinstall T u2.

(** * What holds during the phase, before the root is installed *)
Definition phase_ok (r : Root) (u : UST) : Prop :=
  base_inv_wrt r (u_base u) /\ forall n, In n (u_undone u) -> window_ok (u_base u) n.
(** What the phase carries: that, the discipline, the target still registered. *)
Definition phase_state (target : nat) (r : Root) (u : UST) : Prop :=
  phase_ok r u /\ udisc u /\ restored_root_wrt Root target r (u_base u).
Lemma window_frame : forall s s' n, window_ok s n -> incl (st_held s') (st_held s) ->
  window_ok s' n.
Proof. intros s s' n [Ha Hb] Hh. exact (conj Ha (fun c Hc => Hb c (Hh c Hc))). Qed.
Lemma covered_frame : forall r s s' n, covered_wrt r s n ->
  incl (st_held s') (st_held s) -> covered_wrt r s' n.
Proof. intros r s s' n [Hr Hw] Hh. exact (conj Hr (window_frame s s' n Hw Hh)). Qed.
(** Clause (f) follows from clause (e) for a version held at or before the
    target: its number lies below the reuse, the window's lower end does not. *)
Lemma the_window_hides_the_position_from_an_earlier_version :
  forall target r s n, restored_root_wrt Root target r s -> window_ok s n ->
    target < n_seq n -> ~ reach r (n_pos n).
Proof. intros target r s n [c [Hc [Hroot Hseq]]] [Hanchor Hbr] Hlt Hr.
  rewrite <- Hroot in Hr. destruct (Hbr c Hc Hr) as [Hlo _]. lia. Qed.
(** The prune leaves the invariant standing against the root to be installed. *)
Lemma prune_keep_preserves_inv_wrt :
  forall T s s', base_inv s -> prune_keep T s s' -> base_inv_wrt (cp_root T) s'.
Proof. intros T s s' [Hfree [Hdead [Hjrn Hsaved]]]
         [HT [Hlen [Hroot [Hheld [Hfr [Hdd [Hjj Hnext]]]]]]].
  unfold Inv, Inv_wrt, unreached_wrt, dead_ok_wrt in *.
  assert (Hincl : forall c, In c (st_held s') -> In c (st_held s))
    by (intros c Hc; apply (proj1 (Hheld c) Hc)).
  clear Hlen Hroot. rewrite Hnext, Hjj, Hfr. split; [| split; [| split]].
  - intros q Hq. destruct (Hfree q Hq) as [_ Hu2].
    split; [exact (Hu2 T HT) | intros c Hc; exact (Hu2 c (Hincl c Hc))].
  - intros d Hd'. destruct (proj1 (Hdd d) Hd') as [Hin Hrec].
    destruct (Hdead d Hin) as [Hk1 [Hk2 Hk3]].
    split; [| split; [exact Hk2 | intros c Hc; exact (Hk3 c (Hincl c Hc))]].
    intros Hr. destruct (Hk3 T HT Hr) as [_ Hhi]. lia.
  - exact Hjrn. - intros c p Hc. exact (Hsaved c p (Hincl c Hc)). Qed.
Lemma u_prune_enters_the_phase : forall T u u', UInv u -> udisc u -> u_prune T u u' ->
  phase_state (cp_seq T) (cp_root T) u'.
Proof. intros T u u' [HI Hund] Hd [Hp Hcarry]. pose proof Hp as
    [HT [_ [_ [Hheld [_ [_ [Hjj _]]]]]]].
  assert (HT' : In T (st_held (u_base u')))
    by (apply Hheld; split; [exact HT | apply Nat.le_refl]).
  assert (Hincl : incl (st_held (u_base u')) (st_held (u_base u)))
    by (intros c Hc; exact (proj1 (proj1 (Hheld c) Hc))).
  split; [split | split].
  - exact (prune_keep_preserves_inv_wrt T (u_base u) (u_base u') HI Hp).
  - intros n Hn. rewrite (proj1 Hcarry) in Hn.
    exact (proj2 (covered_frame _ _ _ n (Hund n Hn) Hincl)).
  - apply (disc_frame Root reach (u_base u) (u_base u') Hd Hincl). rewrite Hjj; auto.
  - exists T. exact (conj HT' (conj eq_refl (Nat.le_refl (cp_seq T)))). Qed.
(** The undo's free branch rests on the discipline twice: no survivor reaches
    the position, and neither does the version the rollback restores. *)
Lemma pass_preserves_the_phase : forall target r u u',
  phase_state target r u -> pass target r u u' -> phase_state target r u'.
Proof. intros target r u u' [[HI Hwin] [Hd Hrr]] Hstep.
  destruct Hstep as [[j [[Hin [Hlt [_ [Hjj [_ [Hroot [Hheld Hnext]]]]]]] [_ Hcase]]]
                    | [j [_ [_ [_ [Hbase [_ [_ Hn]]]]]]]].
  2: { unfold phase_state, phase_ok, udisc in *. rewrite Hbase. split;
       [split; [exact HI | intros n Hn'; exact (Hwin n (proj1 (Hn n Hn')))]
       | split; [exact Hd | exact Hrr]]. }
  assert (Hunr : ~ reach r (j_pos j))
    by exact (restored_version_misses_an_undone_position Root reach target r j
                (u_base u) Hd Hrr Hin Hlt).
  assert (Hincl : incl (st_held (u_base u')) (st_held (u_base u)))
    by (rewrite Hheld; apply incl_refl).
  assert (Hd' : udisc u') by (apply (disc_frame Root reach _ _ Hd Hincl); exact Hjj).
  assert (Hrr' : restored_root_wrt Root target r (u_base u'))
    by (destruct Hrr as [c [Hc [Hcr Hcs]]]; exists c; rewrite Hheld; auto).
  split; [split | split; [exact Hd' | exact Hrr']].
  - apply (inv_frame_wrt Root reach r (u_base u) (u_base u') HI Hincl Hnext Hjj).
    + destruct Hcase as [[f [l [_ [_ [[Hfr _] _]]]]] | [Hyoung [[Hfr _] _]]];
        rewrite Hfr; [intros q Hq; left; exact Hq |].
      intros q [<- | Hq]; [right | left; exact Hq]. split; [exact Hunr |].
      intros c Hc Hr. pose proof (Hd j c Hin Hc Hr). pose proof (Hyoung c Hc). lia.
    + destruct Hcase as [[f [l [_ [_ [[_ Hdd] _]]]]] | [_ [[_ Hdd] _]]];
        rewrite Hdd; intros d Hd''; left; exact Hd''.
  - pose proof HI as [_ [_ [_ Hsaved]]].
    destruct Hcase as [[f [l [_ [[Hanch [Hlo Hhi]] [_ [Hnew _]]]]]] | [_ [_ [_ Hcar]]]];
      [| intros n Hn; exact (window_frame _ _ n (Hwin n (proj1 Hcar n Hn)) Hincl)].
    rewrite Hnew. intros n [<- | Hn]; [| exact (window_frame _ _ n (Hwin n Hn) Hincl)].
    split; [exact Hanch |]. intros c Hc Hr. rewrite Hheld in Hc.
    split; [| exact (Hhi c Hc)].
    exact (Hlo c Hc (Hsaved c (j_pos j) Hc Hr) (Hd j c Hin Hc Hr)). Qed.
Lemma pass_star_preserves_the_phase : forall target r u u',
  pass_star target r u u' -> phase_state target r u -> phase_state target r u'.
Proof. intros target r u u' Hstar.
  induction Hstar as [u | u u' u'' Hstep Hrest IH]; intros HP; [exact HP |].
  exact (IH (pass_preserves_the_phase target r u u' HP Hstep)). Qed.
(** The invariant never reads the state's own root, so the phase may run
    before the root is installed, as the code does. *)
Lemma installing_the_root_does_not_change_the_invariant :
  forall T u, UInv_wrt (cp_root T) u <-> UInv (uinstall T u).
Proof. intros T u. split; exact (fun h => h). Qed.
(** Clause (f) is restored at the installation, from clause (e) and the phase
    having left no entry at or below the target. *)
Theorem rollback2_preserves_the_invariant :
  forall T u u', UInv u -> udisc u -> rollback2 T u u' -> UInv u' /\ udisc u'.
Proof. intros T u u' HU Hd [u1 [u2 [Hpr [Hstar [Hleft ->]]]]].
  destruct (pass_star_preserves_the_phase (cp_seq T) (cp_root T) u1 u2 Hstar
              (u_prune_enters_the_phase T u u1 HU Hd Hpr)) as [[HI2 Hwin2] [Hd2 Hrr2]].
  split; [| exact Hd2]. apply (installing_the_root_does_not_change_the_invariant T u2).
  split; [exact HI2 |]. intros n Hn. split; [| exact (Hwin2 n Hn)].
  exact (the_window_hides_the_position_from_an_earlier_version (cp_seq T) (cp_root T)
           (u_base u2) n Hrr2 (Hwin2 n Hn) (Hleft n Hn)). Qed.

(** * The transitions of ordinary work over the extended state *)
(** A claim never hands out a position some held version reaches, whichever of
    the three structures it came from. *)
Theorem a_claim_takes_a_position_no_held_version_reaches : forall u p w c, UInv u ->
  (claim_origin Root (u_base u) p w \/ undone_origin u p w) ->
  In c (st_held (u_base u)) -> ~ reach (cp_root c) p.
Proof. intros u p w c [HI Hund] [Horigin | [n [Hn [Hpos Hout]]]] Hc.
  - exact (claim_takes_a_position_no_held_version_reaches Root reach (u_base u) p w c
             HI Horigin Hc).
  - intros Hr. rewrite <- Hpos in Hr.
    exact (Hout c Hc (proj2 (proj2 (Hund n Hn)) c Hc Hr)). Qed.
Lemma u_claim_preserves : forall u u', UInv u -> udisc u -> u_claim u u' -> UInv u' /\ udisc u'.
Proof. intros u u' HU Hd [p [w [r [Horigin [Hset [Hkeep Hfl]]]]]].
  pose proof (fun c Hc => a_claim_takes_a_position_no_held_version_reaches u p w c
                HU Horigin Hc) as Hno.
  destruct HU as [HI Hund]. pose proof Hset as [_ [_ [Hadds [_ [Hroot [Hheld _]]]]]].
  split; [split |].
  - exact (claim_settle_preserves_inv Root reach p w r (u_base u) (u_base u') HI Hset).
  - assert (Hincl : incl (st_held (u_base u')) (st_held (u_base u)))
      by (rewrite Hheld; apply incl_refl).
    intros n Hn. destruct (Hkeep n Hn) as [Hn0 Hne]. rewrite Hroot.
    exact (covered_frame r (u_base u) (u_base u') n
             (conj (Hadds (n_pos n) Hne (proj1 (Hund n Hn0))) (proj2 (Hund n Hn0)))
             Hincl).
  - exact (claim_settle_preserves_discipline Root reach p w r (u_base u) (u_base u')
             Hno Hd Hset). Qed.
(** Registering, releasing, a death, a write and a journal prune keep the live
    root and add at most a checkpoint over it, which reaches no such position. *)
Lemma lifted_preserves : forall f u u', UInv u -> udisc u ->
  (forall s s', base_inv s -> f s s' -> base_inv s') ->
  (forall s s', base_inv s -> base_disc s -> f s s' -> base_disc s') ->
  (forall s s', f s s' -> st_root s' = st_root s) ->
  (forall s s', f s s' -> forall c, In c (st_held s') ->
     In c (st_held s) \/ cp_root c = st_root s) ->
  lift f u u' -> UInv u' /\ udisc u'.
Proof. intros f u u' [HI Hund] Hd Hinv Hdisc Hroot Hheld [Hf [Hcar _]].
  pose proof (Hroot _ _ Hf) as Hr. split; [split |].
  - exact (Hinv _ _ HI Hf).
  - intros n Hn. pose proof (Hund n (Hcar n Hn)) as [H1 H2]. rewrite Hr.
    split; [exact H1 | split; [exact (proj1 H2) |]].
    intros c Hc Hx. destruct (Hheld _ _ Hf c Hc) as [Hin | Hcr];
      [exact (proj2 H2 c Hin Hx) | rewrite Hcr in Hx; destruct (H1 Hx)].
  - exact (Hdisc _ _ HI Hd Hf). Qed.
Lemma jprune_preserves_inv : forall s s', base_inv s -> jprune s s' -> base_inv s'.
Proof. intros s s' HI [_ [Hroot [Hheld [Hfr [Hdd [Hnext Hjj]]]]]].
  unfold Inv in *. rewrite Hroot.
  apply (inv_frame_wrt Root reach (st_root s) s s' HI);
    [rewrite Hheld; apply incl_refl | exact Hnext | exact Hjj | rewrite Hfr
    | rewrite Hdd]; auto. Qed.
Lemma jprune_preserves_discipline : forall s s', base_disc s -> jprune s s' -> base_disc s'.
Proof. intros s s' Hd [_ [_ [Hheld [_ [_ [_ Hjj]]]]]].
  apply (disc_frame Root reach s s' Hd); [rewrite Hheld; apply incl_refl | exact Hjj]. Qed.

(** * Every reachable state satisfies both *)
Definition ustep (u u' : UST) : Prop :=
  lift (register Root reach) u u' \/ lift (release Root) u u' \/
  lift (death Root reach) u u' \/ u_claim u u' \/ lift (write Root reach) u u' \/
  lift jprune u u' \/ exists T, rollback2 T u u'.
Inductive ureachable (u0 : UST) : UST -> Prop :=
  | ureachable_here : ureachable u0 u0
  | ureachable_next : forall u u', ureachable u0 u -> ustep u u' -> ureachable u0 u'.
Definition uinitial (r : Root) : UST :=
  {| u_base := initial Root r; u_undone := []; u_flagged := [] |}.
Theorem every_reachable_undo_state_is_disciplined :
  forall u0 u, UInv u0 -> udisc u0 -> ureachable u0 u -> UInv u /\ udisc u.
Proof. intros u0 u HU0 Hd0 Hreach.
  induction Hreach as [| u u' Hr [HU Hd] Hstep]; [split; assumption |].
  destruct Hstep as [H | [H | [H | [H | [H | [H | [T H]]]]]]].
  - refine (lifted_preserves _ u u' HU Hd (register_preserves_inv Root reach)
              (register_preserves_discipline Root reach) _ _ H).
    + intros s s' [_ [_ [Hx _]]]. exact Hx.
    + intros s s' [_ [_ [_ [Hx _]]]] c Hc. rewrite Hx in Hc.
      destruct Hc as [<- | Hc]; [right; reflexivity | left; exact Hc].
  - refine (lifted_preserves _ u u' HU Hd (release_preserves_inv Root reach)
              (fun s s' _ => release_preserves_discipline Root reach s s') _ _ H);
      intros s s' [_ [Hx [Hy _]]]; [exact Hx | intros c Hc; left; exact (Hy c Hc)].
  - refine (lifted_preserves _ u u' HU Hd (death_preserves_inv Root reach)
              (fun s s' _ => death_preserves_discipline Root reach s s') _ _ H);
      intros s s' [q [_ [_ [Hx [Hy _]]]]];
      [exact Hx | intros c Hc; left; rewrite <- Hy; exact Hc].
  - exact (u_claim_preserves u u' HU Hd H).
  - refine (lifted_preserves _ u u' HU Hd (write_preserves_inv Root reach)
              (fun s s' _ => write_preserves_discipline Root reach s s') _ _ H);
      intros s s' Hw; rewrite (write_touches_no_resource Root reach s s' Hw);
      [reflexivity | intros c Hc; left; exact Hc].
  - refine (lifted_preserves _ u u' HU Hd jprune_preserves_inv
              (fun s s' _ => jprune_preserves_discipline s s') _ _ H);
      intros s s' [_ [Hx [Hy _]]]; [exact Hx | intros c Hc; left; rewrite <- Hy; exact Hc].
  - exact (rollback2_preserves_the_invariant T u u' HU Hd H). Qed.
Lemma uinitial_holds_the_invariant : forall r, UInv (uinitial r) /\ udisc (uinitial r).
Proof. intros r. split; [split; [exact (proj1 (initial_holds_the_invariant Root reach r))
  | intros n []] | exact (proj2 (initial_holds_the_invariant Root reach r))]. Qed.
Corollary every_state_the_kept_record_can_reach_is_disciplined :
  forall r u, ureachable (uinitial r) u -> UInv u /\ udisc u.
Proof. intros r u. exact (every_reachable_undo_state_is_disciplined (uinitial r) u
  (proj1 (uinitial_holds_the_invariant r)) (proj2 (uinitial_holds_the_invariant r))). Qed.
End Undo.
End ReuseInventoryUndo.

(** * The rule in place, against a checkpoint that saved the target's length.
    One arena, one position, a root naming the one position its version
    reaches: root 1 reaches position 0, root 0 nothing, every checkpoint saved
    length 1. The target is taken at 1 over the empty version, the position is
    claimed and journaled at 2, and a second checkpoint is taken at 2 over a
    version that reaches it. A rollback to the target prunes nothing. A
    position free before its claim is freed by the undo; one that was dead goes
    back under the window recorded at its original death, which brackets no
    checkpoint created after the reuse — either way the next allocation may
    take it though a held version reaches it. *)
Module EqualLengthUndoCounterexample.
Import ReuseInventory.
Definition sees (r p : nat) : Prop := r = 1 /\ p = 0.
Definition target : cp nat := {| cp_seq := 1; cp_len := 1; cp_root := 0 |}.
Definition after_reuse : cp nat := {| cp_seq := 2; cp_len := 1; cp_root := 1 |}.
Definition at1 (root : nat) (f : list nat) (d : list dead_block) (j : list jrec)
  : state nat := {| st_len := 1; st_root := root; st_held := [after_reuse; target];
                    st_free := f; st_dead := d; st_journal := j; st_next := 3 |}.
Definition from_free : jrec := {| j_pos := 0; j_seq := 2; j_win := None |}.
Definition from_dead : jrec := {| j_pos := 0; j_seq := 2; j_win := Some (0, 0, 1) |}.
Definition restored : dead_block := {| d_pos := 0; d_first := 0; d_last := 0; d_death := 1 |}.
Ltac frame_of := unfold undo_frame; repeat apply conj; simpl; try reflexivity;
  [auto | lia | exists target; simpl; repeat apply conj; [auto | reflexivity | lia]
  | apply incl_nil_l].
Example before_holds_the_invariant : forall j, j_seq j <= 3 -> @Inv nat sees (at1 1 [] [] [j]).
Proof. intros j Hj. split; [| split; [| split]]; simpl;
  [intros ? [] | intros ? [] | intros j' [<- | []]; exact Hj
  | intros c p [<- | [<- | []]] [_ ->]; simpl; lia]. Qed.
Example before_is_disciplined : forall j, j_seq j <= 2 ->
  @reused_position_seen_only_by_later_versions nat sees (at1 1 [] [] [j]).
Proof. intros j Hj j' c [<- | []] Hc Hr; destruct Hc as [<- | [<- | []]];
  simpl in *; [exact Hj | destruct Hr; discriminate]. Qed.
Example prune_step : forall j, @rollback_prune nat target (at1 1 [] [] [j]) (at1 0 [] [] [j]).
Proof. intros j. unfold rollback_prune. repeat apply conj; simpl; try reflexivity;
  [auto | |].
  - intros c; simpl; split; [intros H; split; [exact H |] | tauto].
    destruct H as [<- | [<- | []]]; simpl; lia.
  - intros d; simpl; split; [intros [] | intros [[] _]]. Qed.
Example undo_frees_a_free_origin : @undo_old nat 1 (at1 0 [] [] [from_free]) (at1 0 [0] [] []).
Proof. exists from_free. split; [frame_of | split; reflexivity]. Qed.
Example undo_restores_the_window : @undo_old nat 1 (at1 0 [] [] [from_dead]) (at1 0 [] [restored] []).
Proof. exists from_dead. split; [frame_of | split; reflexivity]. Qed.
(** A free origin: the position is free while a held version reaches it. *)
Theorem old_rollback_frees_a_position_a_held_version_reaches :
  @rollback_old nat target (at1 1 [] [] [from_free]) (at1 0 [0] [] [])
  /\ ~ @Inv nat sees (at1 0 [0] [] []).
Proof. split.
  - exists (at1 0 [] [] [from_free]). split; [apply prune_step |].
    apply (undo_more nat (undo_old nat 1) _ _ _ undo_frees_a_free_origin), undo_none.
  - intros [Hfree _]. destruct (Hfree 0 (or_introl eq_refl)) as [_ H].
    apply (H after_reuse (or_introl eq_refl)). split; reflexivity. Qed.
(** A dead origin: the window restored brackets no later checkpoint, so the
    position is a candidate again while a held version reaches it. *)
Theorem old_rollback_restores_a_window_that_misses_a_later_checkpoint :
  @rollback_old nat target (at1 1 [] [] [from_dead]) (at1 0 [] [restored] [])
  /\ ~ @Inv nat sees (at1 0 [] [restored] []).
Proof. split.
  - exists (at1 0 [] [] [from_dead]). split; [apply prune_step |].
    apply (undo_more nat (undo_old nat 1) _ _ _ undo_restores_the_window), undo_none.
  - intros [_ [Hdead _]]. destruct (Hdead restored (or_introl eq_refl)) as [_ [_ H]].
    destruct (H after_reuse (or_introl eq_refl) (conj eq_refl eq_refl)) as [_ Hhi].
    simpl in Hhi. lia. Qed.
End EqualLengthUndoCounterexample.
(** * The same arena under the rule that keeps the record: the reuse journaled
    at 2 is undone by a rollback to the target at 1, and the checkpoint created
    at 2 survives the prune with a number at or above the reuse, so the position
    is taken back under the window `(2, 2)` — anchored at the reuse — instead of
    being freed. *)
Module KeptRecordUndoWitness.
Import ReuseInventory. Import ReuseInventoryUndo. Import EqualLengthUndoCounterexample.
Definition kept : und := {| n_pos := 0; n_seq := 2; n_first := 2; n_last := 2 |}.
Definition u (n : list und) (fl : list jrec) : ustate nat :=
  {| u_base := at1 1 [] [] [from_free]; u_undone := n; u_flagged := fl |}.
Definition live := u [] []. Definition taken := u [kept] [from_free].
Definition after := @uinstall nat target taken.
Example live_is_sound : @UInv nat sees live /\ @udisc nat sees live.
Proof. split; [split; [apply (before_holds_the_invariant from_free); simpl; lia
  | intros n []] | apply (before_is_disciplined from_free); simpl; lia]. Qed.
Example prune_keeps_the_root : @u_prune nat target live live.
Proof. unfold u_prune, prune_keep. repeat apply conj; simpl; try reflexivity; [auto | |].
  - intros c; simpl; split; [intros H; split; [exact H |] | tauto].
    destruct H as [<- | [<- | []]]; simpl; lia.
  - intros d; simpl; split; [intros [] | intros [[] _]]. Qed.
Example the_undo_takes_the_position_back : @undo_new2 nat 1 0 live taken.
Proof. exists from_free. split; [| split; [intros [] |]].
  - unfold undo_frame. repeat apply conj; simpl; try reflexivity; [auto | lia
      | exists target; simpl; repeat apply conj; [auto | reflexivity | lia] | apply incl_refl].
  - left. exists 2, 2. split; [| split; [| split; [| split; [| split]]]].
    + exists after_reuse. split; [left; reflexivity | simpl; lia].
    + unfold undone_window. simpl. split; [lia |]. split;
        [intros c _ _ H; exact H | intros c [<- | [<- | []]]; simpl; lia].
    + split; reflexivity. + reflexivity. + left; reflexivity. + left; reflexivity. Qed.
Example the_rollback_runs : @rollback2 nat target live after.
Proof. exists live, taken. split; [exact prune_keeps_the_root | split; [| split]].
  - apply (pass_more nat 1 0 live taken taken);
      [left; exact the_undo_takes_the_position_back | apply pass_none].
  - intros n [<- | []]; simpl; lia. - reflexivity. Qed.
(** The rule is inhabited on the state the rule in place broke: the rollback
    runs, the state it installs holds the invariant, and the position is a
    tracked candidate — where the rule in place left it free and [Inv] failed. *)
Example the_kept_record_rule_takes_the_position_back :
  @UInv nat sees live /\ @udisc nat sees live /\ @rollback2 nat target live after /\
  @UInv nat sees after /\ @udisc nat sees after /\ In kept (u_undone after).
Proof. pose proof live_is_sound as [H1 H2]. destruct (rollback2_preserves_the_invariant
    nat sees target live after H1 H2 the_rollback_runs) as [H3 H4].
  split; [exact H1 | split; [exact H2 | split; [exact the_rollback_runs
    | split; [exact H3 | split; [exact H4 | left; reflexivity]]]]]. Qed.
End KeptRecordUndoWitness.
