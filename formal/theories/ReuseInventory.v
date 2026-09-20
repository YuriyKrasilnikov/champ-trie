(** ReuseInventory.v — the resource layer as a state machine, and the rule by
    which a rollback undoes a reuse. Stands for the bookkeeping under one
    arena, not the trie: its length, the root of the live version, the
    checkpoints held, the free positions, the dead positions with the window
    of numbers recorded at their death, the journal of reuses handed out, and
    the next number. A version is a root, and all that matters of a root is
    which positions it reaches; [reach] depends on the root alone, so no
    transition can move what a version sees.
    [Inv_wrt r]: (a) a free position is reached by no held version and not by
    [r]; (b) a dead position's window brackets the number of every held
    version reaching it, that position is unreached by [r], and the window's
    upper end lies below the number recorded at the death; (c) a journaled
    reuse carries a number at or below the next one; (d) a version reaches
    only positions inside the prefix it saved. [Inv] is [Inv_wrt] at the live
    root, a parameter because a rollback may install it after the phase that
    repairs (a) and (b). Under [undo_old] the origin alone decides where an
    undone position goes, and a checkpoint that saved exactly the target's
    length survives the prune and can reach a position neither destination
    protects; under [undo_new] the window is recomputed against the survivors,
    and [Inv] holds. What carries that repair is
    [reused_position_seen_only_by_later_versions] — a held version reaching a
    journaled position was created at or after that reuse — which
    [claim_takes_a_position_no_held_version_reaches] establishes and every
    transition preserves, so it holds in every reachable state. *)
From Stdlib Require Import Arith Lia List.
Import ListNotations.
Module ReuseInventory.
(** A registered checkpoint: its number, the arena length it saved, and the
    root a rollback to it reinstalls. *)
Record cp (Root : Type) := { cp_seq : nat; cp_len : nat; cp_root : Root }.
Arguments cp_seq {Root}. Arguments cp_len {Root}. Arguments cp_root {Root}.
(** A dead position: the window recorded at its death — oldest held protector,
    newest held then — and the next number at that moment. *)
Record dead_block := { d_pos : nat; d_first : nat; d_last : nat; d_death : nat }.
Definition window := (nat * nat * nat)%type.
(** One completed reuse: the position handed out, the next number then, and
    the window it carried at its original death, absent for a free origin. *)
Record jrec := { j_pos : nat; j_seq : nat; j_win : option window }.
Record state (Root : Type) := {
  st_len : nat; st_root : Root; st_held : list (cp Root); st_free : list nat;
  st_dead : list dead_block; st_journal : list jrec; st_next : nat }.
Arguments st_len {Root}. Arguments st_root {Root}. Arguments st_held {Root}.
Arguments st_free {Root}. Arguments st_dead {Root}. Arguments st_journal {Root}.
Arguments st_next {Root}.
Section Resource.
Variable Root : Type. Variable reach : Root -> nat -> Prop.
Local Abbreviation CP := (cp Root). Local Abbreviation ST := (state Root).

(** * The invariant, read against a nominated version *)
Definition unreached_wrt (r : Root) (s : ST) (p : nat) : Prop :=
  ~ reach r p /\ forall c, In c (st_held s) -> ~ reach (cp_root c) p.
Definition dead_ok_wrt (r : Root) (s : ST) (d : dead_block) : Prop :=
  ~ reach r (d_pos d) /\ d_last d < d_death d /\
  (forall c, In c (st_held s) -> reach (cp_root c) (d_pos d) ->
     d_first d <= cp_seq c /\ cp_seq c <= d_last d).
Definition Inv_wrt (r : Root) (s : ST) : Prop :=
  (forall p, In p (st_free s) -> unreached_wrt r s p) /\
  (forall d, In d (st_dead s) -> dead_ok_wrt r s d) /\
  (forall j, In j (st_journal s) -> j_seq j <= st_next s) /\
  (forall c p, In c (st_held s) -> reach (cp_root c) p -> p < cp_len c).
Definition Inv (s : ST) : Prop := Inv_wrt (st_root s) s.
(** A held version reaching a journaled position was created at or after that
    reuse: the reuse introduced the content it reaches. *)
Definition reused_position_seen_only_by_later_versions (s : ST) : Prop :=
  forall j c, In j (st_journal s) -> In c (st_held s) ->
    reach (cp_root c) (j_pos j) -> j_seq j <= cp_seq c.
Local Abbreviation disc := reused_position_seen_only_by_later_versions.

(** * Transitions *)
Definition register (s s' : ST) : Prop :=
  (forall p, reach (st_root s) p -> p < st_len s) /\ st_len s' = st_len s /\
  st_root s' = st_root s /\ st_held s' =
    {| cp_seq := st_next s; cp_len := st_len s; cp_root := st_root s |} :: st_held s /\
  st_free s' = st_free s /\ st_dead s' = st_dead s /\
  st_journal s' = st_journal s /\ st_next s' = S (st_next s).
Definition release (s s' : ST) : Prop :=
  st_len s' = st_len s /\ st_root s' = st_root s /\ incl (st_held s') (st_held s) /\
  st_free s' = st_free s /\ st_dead s' = st_dead s /\
  st_journal s' = st_journal s /\ st_next s' = st_next s.
(** A position the live version no longer reaches: free at once when no held
    checkpoint's saved length passes it, else dead under a window bracketing
    every held protector, its upper end below the next number. *)
Definition death (s s' : ST) : Prop :=
  exists p, ~ reach (st_root s) p /\ st_len s' = st_len s /\
    st_root s' = st_root s /\ st_held s' = st_held s /\
    st_journal s' = st_journal s /\ st_next s' = st_next s /\
    ((forall c, In c (st_held s) -> cp_len c <= p) /\
       st_free s' = p :: st_free s /\ st_dead s' = st_dead s
     \/ exists f l, (forall c, In c (st_held s) -> p < cp_len c -> f <= cp_seq c) /\
          (forall c, In c (st_held s) -> cp_seq c <= l) /\ l < st_next s /\
          st_free s' = st_free s /\ st_dead s' =
            {| d_pos := p; d_first := f; d_last := l; d_death := st_next s |} :: st_dead s).
(** Where a claimed position came from, and the window the journal records for
    it: the free list, or a dead entry whose window holds no held number. *)
Definition claim_origin (s : ST) (p : nat) (w : option window) : Prop :=
  w = None /\ In p (st_free s)
  \/ exists d, In d (st_dead s) /\ d_pos d = p /\
       w = Some (d_first d, d_last d, d_death d) /\
       forall c, In c (st_held s) -> ~ (d_first d <= cp_seq c /\ cp_seq c <= d_last d).
(** The settlement of a claim, whatever the position came from: it leaves both
    structures, the live version becomes one reaching it and nothing else it
    missed, and the reuse is journaled under the next number. *)
Definition claim_settle (p : nat) (w : option window) (r : Root) (s s' : ST) : Prop :=
  p < st_len s /\ reach r p /\
  (forall q, q <> p -> ~ reach (st_root s) q -> ~ reach r q) /\
  st_len s' = st_len s /\ st_root s' = r /\ st_held s' = st_held s /\
  incl (st_free s') (st_free s) /\ ~ In p (st_free s') /\
  incl (st_dead s') (st_dead s) /\ (forall d, In d (st_dead s') -> d_pos d <> p) /\
  st_journal s' = {| j_pos := p; j_seq := st_next s; j_win := w |} :: st_journal s /\
  st_next s' = st_next s.
Definition claim (s s' : ST) : Prop :=
  exists p w r, claim_origin s p w /\ claim_settle p w r s s'.
(** A write into a position the live version reaches: no resource moves. *)
Definition write (s s' : ST) : Prop := exists p, reach (st_root s) p /\ s' = s.
Definition rollback_prune (T : CP) (s s' : ST) : Prop :=
  In T (st_held s) /\ st_len s' = cp_len T /\ st_root s' = cp_root T /\
  (forall c, In c (st_held s') <-> In c (st_held s) /\ cp_len c <= cp_len T) /\
  st_free s' = st_free s /\
  (forall d, In d (st_dead s') <-> In d (st_dead s) /\ d_death d <= cp_seq T) /\
  st_journal s' = st_journal s /\ st_next s' = st_next s.
(** The version a rollback makes live is the target's: held, at or before it. *)
Definition restored_root_wrt (target : nat) (r : Root) (s : ST) : Prop :=
  exists c, In c (st_held s) /\ cp_root c = r /\ cp_seq c <= target.
(** What an undo step leaves alone under any rule. *)
Definition undo_frame (target : nat) (r : Root) (j : jrec) (s s' : ST) : Prop :=
  In j (st_journal s) /\ target < j_seq j /\ restored_root_wrt target r s /\
  incl (st_journal s') (st_journal s) /\ st_len s' = st_len s /\
  st_root s' = st_root s /\ st_held s' = st_held s /\ st_next s' = st_next s.
Definition to_free (p : nat) (s s' : ST) : Prop :=
  st_free s' = p :: st_free s /\ st_dead s' = st_dead s.
Definition to_dead (d : dead_block) (s s' : ST) : Prop :=
  st_free s' = st_free s /\ st_dead s' = d :: st_dead s.
Definition dropped (s s' : ST) : Prop :=
  st_free s' = st_free s /\ st_dead s' = st_dead s.
(** The position died after the target, which therefore held it live. *)
Definition death_after_target (target : nat) (j : jrec) : Prop :=
  exists f l ds, j_win j = Some (f, l, ds) /\ target < ds.
(** The rule in place: the origin alone decides the destination. *)
Definition undo_old (target : nat) (s s' : ST) : Prop :=
  exists j, undo_frame target (st_root s) j s s' /\
    match j_win j with
    | None => to_free (j_pos j) s s'
    | Some (f, l, ds) => if ds <=? target
        then to_dead {| d_pos := j_pos j; d_first := f; d_last := l; d_death := ds |} s s'
        else dropped s s'
    end.
(** A window recomputed against the survivors of a prune: a lower end below
    every survivor that saved a prefix past the position and was created at or
    after the reuse, an upper end above them all and below next. *)
Definition fresh_window (s : ST) (p r f l : nat) : Prop :=
  (forall c, In c (st_held s) -> p < cp_len c -> r <= cp_seq c -> f <= cp_seq c) /\
  (forall c, In c (st_held s) -> cp_seq c <= l) /\ l < st_next s.
(** The repaired rule: a position some survivor may reach goes dead under a
    fresh window; one no survivor can reach goes free whatever its origin. *)
Definition undo_new (target : nat) (s s' : ST) : Prop :=
  exists j, undo_frame target (st_root s) j s s' /\
    (death_after_target target j /\ dropped s s'
     \/ ~ death_after_target target j /\
        ((exists f l, (exists c, In c (st_held s) /\ j_seq j <= cp_seq c) /\
            fresh_window s (j_pos j) (j_seq j) f l /\
            to_dead {| d_pos := j_pos j; d_first := f; d_last := l;
                       d_death := st_next s |} s s')
         \/ (forall c, In c (st_held s) -> cp_seq c < j_seq j) /\ to_free (j_pos j) s s')).
Inductive undo_star (step : ST -> ST -> Prop) : ST -> ST -> Prop :=
  | undo_none : forall s, undo_star step s s
  | undo_more : forall s s' s'',
      step s s' -> undo_star step s' s'' -> undo_star step s s''.
Definition rollback_old (T : CP) (s s' : ST) : Prop :=
  exists s1, rollback_prune T s s1 /\ undo_star (undo_old (cp_seq T)) s1 s'.
Definition rollback_new (T : CP) (s s' : ST) : Prop :=
  exists s1, rollback_prune T s s1 /\ undo_star (undo_new (cp_seq T)) s1 s'.

(** * The invariant is preserved by ordinary work *)
(** Each free position and dead entry the step carries was there, or is good. *)
Lemma inv_frame_wrt :
  forall r s s', Inv_wrt r s -> incl (st_held s') (st_held s) ->
    st_next s' = st_next s ->
    (forall j, In j (st_journal s') -> In j (st_journal s)) ->
    (forall p, In p (st_free s') -> In p (st_free s) \/ unreached_wrt r s p) ->
    (forall d, In d (st_dead s') -> In d (st_dead s) \/ dead_ok_wrt r s d) ->
    Inv_wrt r s'.
Proof. intros r s s' [Hfree [Hdead [Hjrn Hsaved]]] Hheld Hnext Hj Hf Hd.
  unfold Inv_wrt, unreached_wrt, dead_ok_wrt in *. rewrite Hnext.
  split; [| split; [| split]].
  - intros p Hp. destruct (Hf p Hp) as [Hin | Hu];
      [destruct (Hfree p Hin) as [H1 H2] | destruct Hu as [H1 H2]];
      (split; [exact H1 | intros c Hc; exact (H2 c (Hheld c Hc))]).
  - intros d Hd'. destruct (Hd d Hd') as [Hin | Hok];
      [destruct (Hdead d Hin) as [H1 [H2 H3]] | destruct Hok as [H1 [H2 H3]]];
      (split; [exact H1 | split; [exact H2 | intros c Hc; exact (H3 c (Hheld c Hc))]]).
  - intros j Hin. exact (Hjrn j (Hj j Hin)).
  - intros c p Hc. exact (Hsaved c p (Hheld c Hc)). Qed.
Ltac frame_onto HI Hroot := unfold Inv in *; rewrite Hroot;
  apply (inv_frame_wrt _ _ _ HI).
Lemma register_preserves_inv : forall s s', Inv s -> register s s' -> Inv s'.
Proof. intros s s' [Hfree [Hdead [Hjrn Hsaved]]]
         [Hlive [Hlen [Hroot [Hheld [Hfr [Hdd [Hjj Hnext]]]]]]].
  unfold Inv, Inv_wrt, unreached_wrt, dead_ok_wrt in *.
  clear Hlen. rewrite Hroot, Hheld, Hfr, Hdd, Hjj, Hnext. split; [| split; [| split]].
  - intros p Hp. destruct (Hfree p Hp) as [Hu1 Hu2]. split; [exact Hu1 |].
    intros c [<- | Hc]; simpl; [exact Hu1 | exact (Hu2 c Hc)].
  - intros d Hd. destruct (Hdead d Hd) as [Hk1 [Hk2 Hk3]].
    split; [exact Hk1 | split; [exact Hk2 |]].
    intros c [<- | Hc] Hr; simpl in *; [exfalso; exact (Hk1 Hr) | exact (Hk3 c Hc Hr)].
  - intros j Hin. pose proof (Hjrn j Hin). lia.
  - intros c p [<- | Hc] Hr; simpl in *; [exact (Hlive p Hr) | exact (Hsaved c p Hc Hr)]. Qed.
Lemma release_preserves_inv : forall s s', Inv s -> release s s' -> Inv s'.
Proof. intros s s' HI [Hlen [Hroot [Hheld [Hfr [Hdd [Hjj Hnext]]]]]].
  frame_onto HI Hroot; [exact Hheld | exact Hnext | rewrite Hjj | rewrite Hfr
    | rewrite Hdd]; auto. Qed.
Lemma death_preserves_inv : forall s s', Inv s -> death s s' -> Inv s'.
Proof. intros s s' HI [p [Hunr [Hlen [Hroot [Hheld [Hjj [Hnext Hcase]]]]]]].
  pose proof HI as [_ [_ [_ Hsaved]]].
  assert (Hincl : incl (st_held s') (st_held s)) by (rewrite Hheld; apply incl_refl).
  frame_onto HI Hroot; [exact Hincl | exact Hnext | rewrite Hjj; auto | |].
  - destruct Hcase as [[Hshort [Hfr _]] | [f [l [_ [_ [_ [Hfr _]]]]]]]; rewrite Hfr;
      [| auto].
    intros q [<- | Hin]; [right | left; exact Hin]. split; [exact Hunr |].
    intros c Hc Hr. pose proof (Hsaved c p Hc Hr). pose proof (Hshort c Hc). lia.
  - destruct Hcase as [[_ [_ Hdd]] | [f [l [Hlo [Hhi [Hlt [_ Hdd]]]]]]]; rewrite Hdd;
      [auto |].
    intros d [<- | Hin]; [right | left; exact Hin].
    simpl. split; [exact Hunr | split; [exact Hlt |]]. intros c Hc Hr.
    split; [apply Hlo; [exact Hc | exact (Hsaved c p Hc Hr)] | apply Hhi, Hc]. Qed.
(** A claim never hands out a position some held version reaches: the free list
    holds none such, and a dead entry is claimed only when no held number falls
    inside the window bracketing every such version. *)
Theorem claim_takes_a_position_no_held_version_reaches :
  forall s p w c,
    Inv s -> claim_origin s p w -> In c (st_held s) -> ~ reach (cp_root c) p.
Proof. intros s p w c [Hfree [Hdead _]] Horigin Hc Hr.
  destruct Horigin as [[_ Hin] | [d [Hin [Hpos [_ Hout]]]]].
  - exact (proj2 (Hfree p Hin) c Hc Hr).
  - apply (Hout c Hc). rewrite <- Hpos in Hr. exact (proj2 (proj2 (Hdead d Hin)) c Hc Hr). Qed.
Lemma claim_settle_preserves_inv :
  forall p w r s s', Inv s -> claim_settle p w r s s' -> Inv s'.
Proof. intros p w r s s' HI [_ [_ [Hadds [Hlen [Hroot [Hheld
    [Hfr [Hnp [Hdd [Hdp [Hjj Hnext]]]]]]]]]]].
  destruct HI as [Hfree [Hdead [Hjrn Hsaved]]].
  unfold Inv, Inv_wrt, unreached_wrt, dead_ok_wrt in *.
  clear Hlen. rewrite Hroot, Hheld, Hnext, Hjj. split; [| split; [| split]].
  - intros q Hq. destruct (Hfree q (Hfr q Hq)) as [Hu1 Hu2]. split; [| exact Hu2].
    apply Hadds; [intros ->; exact (Hnp Hq) | exact Hu1].
  - intros d Hd'. destruct (Hdead d (Hdd d Hd')) as [Hk1 [Hk2 Hk3]].
    split; [| split; [exact Hk2 | exact Hk3]]. apply Hadds; [exact (Hdp d Hd') | exact Hk1].
  - intros j [<- | Hin]; simpl; [lia | exact (Hjrn j Hin)]. - exact Hsaved. Qed.
Lemma claim_preserves_inv : forall s s', Inv s -> claim s s' -> Inv s'.
Proof. intros s s' HI [p [w [r [_ Hsettle]]]].
  exact (claim_settle_preserves_inv p w r s s' HI Hsettle). Qed.
Lemma write_touches_no_resource : forall s s', write s s' -> s' = s.
Proof. intros s s' [p [_ Heq]]. exact Heq. Qed.
Lemma write_preserves_inv : forall s s', Inv s -> write s s' -> Inv s'.
Proof. intros s s' HI Hw. rewrite (write_touches_no_resource s s' Hw). exact HI. Qed.
Lemma rollback_prune_preserves_inv :
  forall T s s', Inv s -> rollback_prune T s s' -> Inv s'.
Proof. intros T s s' [Hfree [Hdead [Hjrn Hsaved]]]
         [HT [Hlen [Hroot [Hheld [Hfr [Hdd [Hjj Hnext]]]]]]].
  unfold Inv, Inv_wrt, unreached_wrt, dead_ok_wrt in *.
  assert (Hincl : forall c, In c (st_held s') -> In c (st_held s))
    by (intros c Hc; apply (proj1 (Hheld c) Hc)).
  clear Hlen. rewrite Hroot, Hnext, Hjj, Hfr. split; [| split; [| split]].
  - intros q Hq. destruct (Hfree q Hq) as [_ Hu2].
    split; [exact (Hu2 T HT) | intros c Hc; exact (Hu2 c (Hincl c Hc))].
  - intros d Hd'. destruct (proj1 (Hdd d) Hd') as [Hin Hrec].
    destruct (Hdead d Hin) as [Hk1 [Hk2 Hk3]].
    split; [| split; [exact Hk2 | intros c Hc; exact (Hk3 c (Hincl c Hc))]].
    intros Hr. destruct (Hk3 T HT Hr) as [_ Hhi]. lia.
  - exact Hjrn. - intros c p Hc. exact (Hsaved c p (Hincl c Hc)). Qed.

(** * The step the repaired rule turns on is preserved by every transition *)
Lemma disc_frame : forall s s', disc s -> incl (st_held s') (st_held s) ->
  (forall j, In j (st_journal s') -> In j (st_journal s)) -> disc s'.
Proof. intros s s' Hd Hh Hj j c Hj' Hc. exact (Hd j c (Hj j Hj') (Hh c Hc)). Qed.
(** The checkpoint a registration adds carries the next number. *)
Lemma register_preserves_discipline :
  forall s s', Inv s -> disc s -> register s s' -> disc s'.
Proof. intros s s' [_ [_ [Hjrn _]]] Hd [_ [_ [_ [Hheld [_ [_ [Hjj _]]]]]]] j c Hj Hc Hr.
  rewrite Hjj in Hj. rewrite Hheld in Hc. destruct Hc as [<- | Hc];
    [simpl; exact (Hjrn j Hj) | exact (Hd j c Hj Hc Hr)]. Qed.
(** The entry a claim adds names a position no held version reaches. *)
Lemma claim_settle_preserves_discipline :
  forall p w r s s', (forall c, In c (st_held s) -> ~ reach (cp_root c) p) ->
    disc s -> claim_settle p w r s s' -> disc s'.
Proof. intros p w r s s' Hno Hd
    [_ [_ [_ [_ [_ [Hheld [_ [_ [_ [_ [Hjj _]]]]]]]]]]] j c Hj Hc Hr.
  rewrite Hjj in Hj. rewrite Hheld in Hc. destruct Hj as [<- | Hj];
    [simpl in Hr; destruct (Hno c Hc Hr) | exact (Hd j c Hj Hc Hr)]. Qed.
Lemma claim_preserves_discipline :
  forall s s', Inv s -> disc s -> claim s s' -> disc s'.
Proof. intros s s' HI Hd [p [w [r [Horigin Hsettle]]]].
  exact (claim_settle_preserves_discipline p w r s s'
    (fun c Hc => claim_takes_a_position_no_held_version_reaches s p w c HI Horigin Hc)
    Hd Hsettle). Qed.
Lemma release_preserves_discipline : forall s s', disc s -> release s s' -> disc s'.
Proof. intros s s' Hd [_ [_ [Hheld [_ [_ [Hjj _]]]]]].
  apply (disc_frame s s' Hd Hheld). rewrite Hjj; auto. Qed.
Lemma death_preserves_discipline : forall s s', disc s -> death s s' -> disc s'.
Proof. intros s s' Hd [p [_ [_ [_ [Hheld [Hjj _]]]]]]. apply (disc_frame s s' Hd);
  [rewrite Hheld; apply incl_refl | rewrite Hjj; auto]. Qed.
Lemma write_preserves_discipline : forall s s', disc s -> write s s' -> disc s'.
Proof. intros s s' Hd Hw. rewrite (write_touches_no_resource s s' Hw). exact Hd. Qed.
Lemma rollback_prune_preserves_discipline :
  forall T s s', disc s -> rollback_prune T s s' -> disc s'.
Proof. intros T s s' Hd [_ [_ [_ [Hheld [_ [_ [Hjj _]]]]]]]. apply (disc_frame s s' Hd);
  [intros c Hc; exact (proj1 (proj1 (Hheld c) Hc)) | rewrite Hjj; auto]. Qed.
(** The restored version was fixed before every reuse the undo phase walks. *)
Lemma restored_version_misses_an_undone_position :
  forall target r j s, disc s -> restored_root_wrt target r s ->
    In j (st_journal s) -> target < j_seq j -> ~ reach r (j_pos j).
Proof. intros target r j s Hdisc [c [Hc [Hroot Hseq]]] Hin Hlt Hr.
  rewrite <- Hroot in Hr. pose proof (Hdisc j c Hin Hc Hr). lia. Qed.

(** * The repaired undo rule *)
Lemma undo_new_preserves_discipline :
  forall target s s', disc s -> undo_new target s s' -> disc s'.
Proof. intros target s s' Hd [j [[_ [_ [_ [Hjj [_ [_ [Hheld _]]]]]]] _]].
  apply (disc_frame s s' Hd); [rewrite Hheld; apply incl_refl | exact Hjj]. Qed.
(** In the dead branch the fresh window brackets every survivor reaching the
    position: its saved prefix passes the position (clause (d)) and it was
    created at or after the reuse. In the free branch no survivor reaches it. *)
Theorem undo_new_preserves_inv :
  forall target s s', Inv s -> disc s -> undo_new target s s' -> Inv s'.
Proof. intros target s s' HI Hdisc
    [j [[Hin [Hlt [Hrr [Hjj [Hlen [Hroot [Hheld Hnext]]]]]]] Hcase]].
  pose proof HI as [_ [_ [_ Hsaved]]].
  assert (Hunr : ~ reach (st_root s) (j_pos j))
    by exact (restored_version_misses_an_undone_position target (st_root s) j s
                Hdisc Hrr Hin Hlt).
  assert (Hincl : incl (st_held s') (st_held s)) by (rewrite Hheld; apply incl_refl).
  frame_onto HI Hroot; [exact Hincl | exact Hnext | exact Hjj | |].
  - destruct Hcase as [[_ [Hfr _]] | [_ [[f [l [_ [_ [Hfr _]]]]] | [Hyoung [Hfr _]]]]];
      rewrite Hfr; try (intros q Hq; left; exact Hq).
    intros q [<- | Hq]; [right | left; exact Hq]. split; [exact Hunr |].
    intros c Hc Hr. pose proof (Hdisc j c Hin Hc Hr). pose proof (Hyoung c Hc). lia.
  - destruct Hcase as
      [[_ [_ Hdd]] | [_ [[f [l [_ [[Hlo [Hhi Hn]] [_ Hdd]]]]] | [_ [_ Hdd]]]]];
      rewrite Hdd; try (intros d Hd; left; exact Hd).
    intros d [<- | Hd]; [right | left; exact Hd].
    simpl. split; [exact Hunr | split; [exact Hn |]].
    intros c Hc Hr. split; [| exact (Hhi c Hc)].
    exact (Hlo c Hc (Hsaved c (j_pos j) Hc Hr) (Hdisc j c Hin Hc Hr)). Qed.
Lemma undo_new_star_preserves_inv :
  forall target s s', undo_star (undo_new target) s s' ->
    Inv s -> disc s -> Inv s' /\ disc s'.
Proof. intros target s s' Hstar.
  induction Hstar as [s | s s' s'' Hstep Hrest IH]; intros HI Hdisc;
    [split; assumption |].
  apply IH; [exact (undo_new_preserves_inv target s s' HI Hdisc Hstep)
            | exact (undo_new_preserves_discipline target s s' Hdisc Hstep)]. Qed.
Theorem rollback_new_preserves_inv :
  forall T s s', Inv s -> disc s -> rollback_new T s s' -> Inv s' /\ disc s'.
Proof. intros T s s' HI Hdisc [s1 [Hprune Hstar]].
  exact (undo_new_star_preserves_inv (cp_seq T) s1 s' Hstar
           (rollback_prune_preserves_inv T s s1 HI Hprune)
           (rollback_prune_preserves_discipline T s s1 Hdisc Hprune)). Qed.

(** * Every reachable state satisfies both *)
Definition step (rb : CP -> ST -> ST -> Prop) (s s' : ST) : Prop :=
  register s s' \/ release s s' \/ death s s' \/ claim s s' \/ write s s'
  \/ exists T, rb T s s'.
Inductive reachable (rb : CP -> ST -> ST -> Prop) (s0 : ST) : ST -> Prop :=
  | reachable_here : reachable rb s0 s0
  | reachable_next : forall s s',
      reachable rb s0 s -> step rb s s' -> reachable rb s0 s'.
(** An empty arena: nothing allocated, nothing held, nothing recorded. *)
Definition initial (r : Root) : ST :=
  {| st_len := 0; st_root := r; st_held := []; st_free := []; st_dead := [];
     st_journal := []; st_next := 0 |}.
Lemma initial_holds_the_invariant : forall r, Inv (initial r) /\ disc (initial r).
Proof. intros r. split; [split; [| split; [| split]] |].
  - intros p []. - intros d []. - intros j []. - intros c p []. - intros j c []. Qed.
(** Whatever rollback rule preserves the pair, every state the transitions can
    reach from one satisfying it satisfies it too. *)
Theorem every_reachable_state_is_disciplined :
  forall rb, (forall T s s', Inv s -> disc s -> rb T s s' -> Inv s' /\ disc s') ->
    forall s0 s, Inv s0 -> disc s0 -> reachable rb s0 s -> Inv s /\ disc s.
Proof. intros rb Hrb s0 s HI0 Hd0 Hreach.
  induction Hreach as [| s s' Hr [HI Hd] Hstep]; [split; assumption |].
  destruct Hstep as [H | [H | [H | [H | [H | [T H]]]]]].
  - exact (conj (register_preserves_inv s s' HI H)
                (register_preserves_discipline s s' HI Hd H)).
  - exact (conj (release_preserves_inv s s' HI H)
                (release_preserves_discipline s s' Hd H)).
  - exact (conj (death_preserves_inv s s' HI H) (death_preserves_discipline s s' Hd H)).
  - exact (conj (claim_preserves_inv s s' HI H)
                (claim_preserves_discipline s s' HI Hd H)).
  - exact (conj (write_preserves_inv s s' HI H) (write_preserves_discipline s s' Hd H)).
  - exact (Hrb T s s' HI Hd H). Qed.
Corollary every_state_reachable_from_an_empty_arena_is_disciplined :
  forall rb, (forall T s s', Inv s -> disc s -> rb T s s' -> Inv s' /\ disc s') ->
    forall r s, reachable rb (initial r) s -> Inv s /\ disc s.
Proof. intros rb Hrb r s. exact (every_reachable_state_is_disciplined rb Hrb
  (initial r) s (proj1 (initial_holds_the_invariant r))
  (proj2 (initial_holds_the_invariant r))). Qed.
Corollary every_state_the_repaired_rule_can_reach_is_disciplined :
  forall r s, reachable rollback_new (initial r) s -> Inv s /\ disc s.
Proof. exact (every_state_reachable_from_an_empty_arena_is_disciplined
                rollback_new rollback_new_preserves_inv). Qed.
End Resource.
End ReuseInventory.
