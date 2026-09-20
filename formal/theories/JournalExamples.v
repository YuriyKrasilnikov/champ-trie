(** JournalExamples.v — two runs of the composite journal on which a rule that
    compares recorded lengths alone keeps a checkpoint no replay can restore.
    Both fix the abstract value type at [nat], which is the one place a concrete
    distinctness of two values is load-bearing. *)
From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.
From ChampMemory Require Import Arena Journal.

(** * Example (§3, the "равные длины" / "Контрпример 5" counterexample):
    equal lengths do not mean equal state, so pruning must look at the
    marker, not just the length.

    [Value := nat]. c0 is created on arena [10;20;30] (length 3) with an
    empty journal (marker 0). A logged write (remove without any
    allocation: same slot, same length) then overwrites slot 1 from 20
    to 99, and c1 is created right after — length 3, *the same as c0*,
    marker 1. Rolling back to c0 correctly restores slot 1 to 20 (an
    instance of Theorem 3 above) and discards the record. Under a
    lengths-only prune rule, c1 (length 3 <= 3) would still look valid
    after this rollback; but nothing remains in the journal capable of
    reproducing c1's own content (slot 1 = 99) — replaying "up to
    marker 1" against the post-rollback, empty-journal state is a
    no-op, landing on slot 1 = 20, not 99. The marker rule avoids ever
    reaching this state: it prunes c1 (marker 1 > target marker 0) at
    the moment c0 is applied. *)
Module JournalEqualLengthsCounterexample.

Definition s0 : Arena.state nat := 10 :: 20 :: 30 :: nil.

Definition the_write : Journal.combined_event := Journal.CLoggedWrite 0 1 20 99.

Definition cs0 : Journal.combined_state := {| Journal.cs_arena := s0; Journal.cs_journal := nil |}.

Definition final : Journal.combined_state := Journal.combined_run cs0 (the_write :: nil).

(** c1's arena content (its snapshot at creation) and its length. *)
Example c1_arena_is : final.(Journal.cs_arena) = 10 :: 99 :: 30 :: nil.
Proof. vm_compute. reflexivity. Qed.

Example c1_length_equals_c0_length :
  length final.(Journal.cs_arena) = length s0.
Proof. vm_compute. reflexivity. Qed.

(** Lengths-only rule: c1 (length 3) does not exceed target c0
    (length 3) — it would be judged "still valid". *)
Example lengths_only_rule_would_not_prune_c1 :
  length final.(Journal.cs_arena) <= length s0.
Proof. vm_compute. lia. Qed.

(** Marker rule: c1's marker (1, the journal size at its creation)
    exceeds c0's marker (0) — correctly pruned. *)
Example marker_rule_prunes_c1 : 0 < 1.
Proof. lia. Qed.

(** Rolling back to c0 (target marker 0) restores slot 1 to 20 and
    empties the journal (Theorem 3, specialised to this trace). *)
Example rollback_to_c0_restores_slot1 :
  firstn (length s0) (Journal.replay_to 0 final.(Journal.cs_journal) final.(Journal.cs_arena)) = s0.
Proof. vm_compute. reflexivity. Qed.

Example rollback_to_c0_empties_the_journal :
  Journal.truncate_journal_tail 0 final.(Journal.cs_journal) = nil.
Proof. vm_compute. reflexivity. Qed.

(** c1 is not restorable afterwards: attempting to reach marker 1 (c1)
    from the post-rollback state (arena restored, journal emptied) is a
    no-op — there is nothing left to redo — landing on slot 1 = 20, not
    c1's true recorded content, 99. *)
Example c1_not_restorable_after_rollback_to_c0 :
  nth_error
    (Journal.replay_to 1
       (Journal.truncate_journal_tail 0 final.(Journal.cs_journal))
       (Journal.replay_to 0 final.(Journal.cs_journal) final.(Journal.cs_arena)))
    1
  = Some 20.
Proof. vm_compute. reflexivity. Qed.

Theorem lengths_only_rule_hides_an_unrestorable_checkpoint :
  length final.(Journal.cs_arena) <= length s0 /\
  nth_error final.(Journal.cs_arena) 1 = Some 99 /\
  nth_error
    (Journal.replay_to 1
       (Journal.truncate_journal_tail 0 final.(Journal.cs_journal))
       (Journal.replay_to 0 final.(Journal.cs_journal) final.(Journal.cs_arena)))
    1
  = Some 20.
Proof.
  split; [| split].
  - exact lengths_only_rule_would_not_prune_c1.
  - vm_compute. reflexivity.
  - exact c1_not_restorable_after_rollback_to_c0.
Qed.

End JournalEqualLengthsCounterexample.

(** * Example (§0/§6.7, coordinate reuse after a rollback, continuation of
    the counterexample above): the journal covers [head, tail), and the
    rollback to c0 set tail back to m(c0) = 0. The next logged write on the
    new branch therefore receives marker 0 again — the very coordinate the
    discarded record carried — and the tail count is again 1, which is also
    c1's marker. Neither the tail count nor the record marker distinguishes
    the new branch from the old one, and a range check head <= m(c1) <= tail
    passes. What keeps c1 from being applied is that its registry entry was
    irreversibly pruned when c0 was applied (m(c1) = 1 > 0 = m(c0)), before
    the coordinate was reused. Replaying "to marker 1" on the new branch is a
    no-op that lands on the new branch's content (slot 1 = 77), not on c1's
    (slot 1 = 99). *)
Module JournalMarkerReuseContinuation.

Import JournalEqualLengthsCounterexample.

Definition post_rollback_arena : Arena.state nat :=
  Journal.replay_to 0 final.(Journal.cs_journal) final.(Journal.cs_arena).

Definition post_rollback_journal : list (@Journal.journal_record nat) :=
  Journal.truncate_journal_tail 0 final.(Journal.cs_journal).

Definition old_record : @Journal.journal_record nat := {| Journal.jr_marker := 0; Journal.jr_slot := 1; Journal.jr_old := 20 |}.

(** The tail was reset to m(c0) = 0 by the rollback, so the new write is
    appended at coordinate 0. *)
Definition new_write : Journal.combined_event := Journal.CLoggedWrite 0 1 20 77.

Definition cs1 : Journal.combined_state := {| Journal.cs_arena := post_rollback_arena; Journal.cs_journal := post_rollback_journal |}.

Definition after_new_write : Journal.combined_state := Journal.combined_run cs1 (new_write :: nil).

Definition new_record : @Journal.journal_record nat := {| Journal.jr_marker := 0; Journal.jr_slot := 1; Journal.jr_old := 20 |}.

(** c1's marker, the tail count at its creation. *)
Definition c1_marker : nat := 1.

Example post_rollback_journal_is_empty : post_rollback_journal = nil.
Proof. vm_compute. reflexivity. Qed.

Example new_branch_journal_is_exactly_new_record :
  after_new_write.(Journal.cs_journal) = new_record :: nil.
Proof. vm_compute. reflexivity. Qed.

(** Same tail count as right after the original logged write. *)
Example same_tail_count :
  length after_new_write.(Journal.cs_journal) = length final.(Journal.cs_journal).
Proof. vm_compute. reflexivity. Qed.

(** Same record coordinate as the discarded record. *)
Example same_record_marker :
  new_record.(Journal.jr_marker) = old_record.(Journal.jr_marker).
Proof. vm_compute. reflexivity. Qed.

(** c1's marker lies within the new branch's range [head, tail) = [0, 1]. *)
Example c1_marker_within_new_range :
  c1_marker <= length after_new_write.(Journal.cs_journal).
Proof. vm_compute. lia. Qed.

(** Replaying the new branch to c1's marker does not reproduce c1: the only
    record has marker 0 < 1 and is left alone, so slot 1 keeps the new
    branch's 77 rather than c1's 99. *)
Example replay_to_c1_marker_on_new_branch_is_not_c1 :
  nth_error
    (Journal.replay_to c1_marker after_new_write.(Journal.cs_journal) after_new_write.(Journal.cs_arena))
    1
  = Some 77.
Proof. vm_compute. reflexivity. Qed.

Theorem coordinate_reuse_is_invisible_to_the_journal :
  length after_new_write.(Journal.cs_journal) = length final.(Journal.cs_journal) /\
  new_record.(Journal.jr_marker) = old_record.(Journal.jr_marker) /\
  c1_marker <= length after_new_write.(Journal.cs_journal) /\
  nth_error
    (Journal.replay_to c1_marker after_new_write.(Journal.cs_journal) after_new_write.(Journal.cs_arena))
    1
  = Some 77.
Proof.
  split; [exact same_tail_count | split; [exact same_record_marker | split; [exact c1_marker_within_new_range | exact replay_to_c1_marker_on_new_branch_is_not_c1]]].
Qed.

End JournalMarkerReuseContinuation.
