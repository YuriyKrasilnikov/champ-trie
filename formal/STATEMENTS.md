# STATEMENTS.md — formal claim → Coq name → file:line

This index states the formal claim beside its fully qualified Rocq name.
All Coq names below are given fully qualified from the module opened by
`From ChampMemory Require Import <File>.` (e.g. `Arena.checkpoint_valid_prefix`); the
file:line column points at the `Theorem`/`Lemma`/`Example`/`Module` keyword.

## §0 — Arena, Lemma 0

| formal claim | Coq name | file:line |
|---|---|---|
| Lemma 0, monotonicity ("валидна и в t1") | `Arena.checkpoint_valid_prefix` | `theories/Arena.v:129` |
| Lemma 0, irreversibility (general form) | `Arena.truncation_below_invalidates_forever` | `theories/Arena.v:144` |
| Lemma 0, as stated in the specification ("truncation below l invalidates every checkpoint with length > l permanently") | `Arena.truncate_invalidates_checkpoints_above` | `theories/Arena.v:158` |
| (reusable one-arena core of the frontier theorem) | `Arena.frontier_discipline_preserves_prefix` | `theories/Arena.v:273` |

## §1 — Frontier maximum and its remarks

| formal claim | Coq name | file:line |
|---|---|---|
| Theorem 1 (rollback restores the prefix under the max-frontier discipline) | `Frontier.Frontier.rollback_restores_prefix` | `theories/Frontier.v:110` |
| Remark 2 ("минимум неверен"), the write permitted by min/forbidden by max | `Frontier.FrontierMinimumRuleCounterexample.minimum_rule_permits_the_write`, `.maximum_rule_forbids_the_write` | `theories/Frontier.v:170`, `:175` |
| Remark 2, the resulting forgery after applying c2 | `Frontier.FrontierMinimumRuleCounterexample.applying_c2_shows_the_forgery`, `.minimum_rule_breaks_theorem_1` | `theories/Frontier.v:192`, `:196` |

Remarks 1 and 3 (why P1/P2 rather than allocation order; the frontier-snapshot
argument) are discussed in the file header comment but not separately mechanised;
see NOTES.md.

## Block reuse below the frontier

The rule: a dead block B at arena position `idx` may be written again, below the
frontier, exactly when no checkpoint created while B was live is still held.

| item | Coq name | file:line |
|---|---|---|
| Reuse preserves every held version (a rollback after a reuse write into B denotes what a rollback before it denoted) | `Reuse.Reuse.reuse_preserves_every_held_version` | `theories/Reuse.v:270` |
| L1, a checkpoint created before B's allocation recorded a length ≤ `idx` | `Reuse.Reuse.earlier_checkpoint_length_below_block` | `theories/Reuse.v:178` |
| L1 on the rollback: such a checkpoint's restored prefix stops at or before B, so a write into B leaves it identical (Theorem 1's case) | `Reuse.Reuse.rollback_truncates_block` | `theories/Reuse.v:195` |
| L2, a checkpoint created after B's death does not reach B | `Reuse.Reuse.later_checkpoint_does_not_reach_block` | `theories/Reuse.v:212` |
| A write into a block the version does not reach leaves its observation alone | `Reuse.Reuse.write_outside_reach_preserves_observation` | `theories/Reuse.v:225` |
| The rule in the two-case form the theorem uses (length ≤ `idx`, or created after the death) | `Reuse.Reuse.reuse_rule_splits` | `theories/Reuse.v:249` |
| (slot-level core: an in-place write changes the targeted slot only, and keeps the arena length) | `Reuse.Reuse.nth_error_replace_other`, `.nth_error_step_write_other`, `.step_write_preserves_length` | `theories/Reuse.v:38`, `:54`, `:65` |
| The rule is necessary: a still-held checkpoint created during B's lifetime does reach B, and the reuse write changes what a rollback to it denotes | `Reuse.ReuseDuringLifetimeCounterexample.reuse_during_lifetime_changes_the_observation` (built from `.write_targets_the_block`, `.checkpoint_created_during_lifetime`, `.block_inside_restored_prefix`, `.held_version_reaches_the_block`, `.observation_before_reuse`, `.observation_after_reuse`) | `theories/Reuse.v:389` (`:353`, `:358`, `:363`, `:368`, `:377`, `:381`) |
| The abstract observation interface is satisfiable (concrete `reach`/`obs` meeting both hypotheses) | `Reuse.ReuseDuringLifetimeCounterexample.reach_slot_in_range`, `.obs_slot_agree` | `theories/Reuse.v:328`, `:332` |

## Block reuse: the lifetimes of one run of slots (not in the source documents above)

A run of slots at arena position `idx` is allocated, dies, is handed out again, dies
again; its history is the list of those lifetimes, each beginning at or after the
previous one ended. A lifetime spans the half-open interval `[alloc, death)`: the
number recorded at a death is the registry's next sequence number, so every checkpoint
held at that moment carries a smaller one and the first created afterwards carries
exactly it. The rule as applied at a reuse compares the window recorded at the death —
`[first, last]`, `first` the oldest checkpoint held then whose saved length exceeds
`idx`, `last` the newest held then — against the checkpoints held at the reuse.

| item | Coq name | file:line |
|---|---|---|
| The half-open lifetime, its two complements, and the trichotomy of a sequence number against a lifetime | `ReuseLifetimes.ReuseLifetimes.created_during`, `.created_before`, `.created_after`, `.lifetime_trichotomy` | `theories/ReuseLifetimes.v:62`, `:67`, `:72`, `:77` |
| A checkpoint carrying the number recorded at a death was created after it (inside the closed interval, outside the lifetime) | `ReuseLifetimes.ReuseLifetimes.death_number_is_after_the_death` | `theories/ReuseLifetimes.v:92` |
| The history of one run: lifetimes oldest first, each ending at or after it begins and the next beginning at or after it ended | `ReuseLifetimes.ReuseLifetimes.ordered_history` | `theories/ReuseLifetimes.v:104` |
| A later lifetime of the same run begins at or after an earlier one ended, at any distance | `ReuseLifetimes.ReuseLifetimes.later_lifetime_starts_after` (from `.nth_error_earlier_exists`) | `theories/ReuseLifetimes.v:124` (`:111`) |
| A checkpoint created during one lifetime of a run was created during no other | `ReuseLifetimes.ReuseLifetimes.lifetimes_do_not_overlap` | `theories/ReuseLifetimes.v:145` |
| A checkpoint whose recorded prefix stops at or before the run reaches none of its slots (the one case recorded length settles) | `ReuseLifetimes.ReuseLifetimes.short_prefix_misses_the_block` | `theories/ReuseLifetimes.v:185` |
| A run no held checkpoint's recorded length reaches is free the moment it dies: a write into it leaves every held version as it was | `ReuseLifetimes.ReuseLifetimes.unprotected_position_reuse_preserves_every_held_version` | `theories/ReuseLifetimes.v:198` |
| L2 under the half-open lifetime: a checkpoint created at or after the recorded death does not reach the run | `ReuseLifetimes.ReuseLifetimes.later_checkpoint_does_not_reach_block` | `theories/ReuseLifetimes.v:237` |
| The rule in the two-case form the theorem uses (length ≤ `idx`, or created at or after the recorded death) | `ReuseLifetimes.ReuseLifetimes.reuse_rule_splits` | `theories/ReuseLifetimes.v:254` |
| Reuse preserves every held version, half-open lifetime (the statement of record) | `ReuseLifetimes.ReuseLifetimes.reuse_preserves_every_held_version` | `theories/ReuseLifetimes.v:274` |
| The closed-interval rule forbids strictly more reuses than the half-open one | `ReuseLifetimes.ReuseLifetimes.closed_interval_rule_is_stronger` | `theories/ReuseLifetimes.v:299` |
| The closed-interval rule of `Reuse.v` preserves every held version too, as a corollary of the half-open theorem | `ReuseLifetimes.ReuseLifetimes.reuse_preserves_every_held_version_under_the_closed_rule` | `theories/ReuseLifetimes.v:310` |
| The checkpoints a reuse write could show, the window recorded at the death, and the rule applied against it | `ReuseWindow.ReuseWindow.could_observe`, `.in_window`, `.window_rule_permits_reuse` | `theories/ReuseWindow.v:143`, `:147`, `:152` |
| Only a checkpoint created while the lifetime was live can reach the run at the moment of the reuse | `ReuseWindow.ReuseWindow.observer_is_created_during_the_lifetime` | `theories/ReuseWindow.v:159` |
| The window recorded at the death is a superset: it covers every checkpoint a reuse write could show | `ReuseWindow.ReuseWindow.window_covers_every_observer` | `theories/ReuseWindow.v:176` |
| The window rule preserves every held version (no case resting on recorded length) | `ReuseWindow.ReuseWindow.window_rule_preserves_every_held_version` | `theories/ReuseWindow.v:194` |
| A checkpoint a reuse in lifetime k could show was created during no other lifetime of the run | `ReuseWindow.ReuseWindow.observer_belongs_to_no_other_lifetime` | `theories/ReuseWindow.v:212` |

Assumptions of the window theorem (`Section` hypotheses, discharged into explicit
premises of every statement that uses them) and the implementation invariant each
encodes:

| assumption | invariant it encodes | file:line |
|---|---|---|
| `history_ordered`, `L_is_the_kth_lifetime` | a run is handed out again only after it has died, so its lifetimes are a list in which each begins at or after the previous ended | `theories/ReuseWindow.v:81`, `:82` |
| `roots_fixed_before_the_lifetime_miss_it` | the slots a version reaches are fixed by the root it recorded at its creation; the run's slots are named by the handle the allocator issues when the lifetime begins and their content is written after that, so a root fixed earlier names none of them — whatever prefix length that checkpoint recorded, and after the first lifetime it may well have recorded one past `idx` | `theories/ReuseWindow.v:104`
| *obligation on the implementation, not discharged in the theory* | for the first lifetime of a run the hypothesis follows from arena growth (`ReuseLifetimes.short_prefix_misses_the_block`); for every later lifetime it holds only by induction over the earlier ones: the run's previous content became unreachable at its death (`death_ends_every_reference` for that lifetime), and the reuse write that starts the new lifetime happens above the checkpoint front or into a run no held checkpoint reaches — the discipline `src/arena/champ_store.rs` keeps by claiming a run only when `try_reuse` finds no held checkpoint in its recorded window. The theory assumes that induction; it does not carry it. | `theories/ReuseWindow.v:104` |
| `death_ends_every_reference` | at a death the run is unreachable from the live version and a reference to it is introduced only by an allocation; the number recorded at the death is the registry's next one, so this covers every checkpoint created from that number on | `theories/ReuseWindow.v:113` |
| `held_since_creation` | a registry record is held continuously from its registration to the release of its last handle | `theories/ReuseWindow.v:120` |
| `lifetime_checkpoints_saw_the_block` | the run's slots stay allocated throughout the lifetime and a checkpoint records the arena lengths at its creation, so one created during the lifetime recorded a length past `idx` | `theories/ReuseWindow.v:127` |
| `window_first_is_the_oldest_protector` | the window's lower end is the oldest checkpoint held at the death whose saved length in the arena exceeds `idx` | `theories/ReuseWindow.v:133` |
| `window_last_is_the_newest_held_at_death` | the window's upper end is the newest checkpoint held at the death | `theories/ReuseWindow.v:138` |

The example: one run, slot 1 of the arena `[10; 20; 30]`, with two lifetimes `[0, 3)`
and `[5, 9)`, the window `[1, 7]` recorded at the second death, and three checkpoints
around that second lifetime.

| item | Coq name | file:line |
|---|---|---|
| The run's two lifetimes form a history, the second at index 1 | `ReuseWindow.SecondLifetimeReuseExample.history_is_ordered`, `.second_lifetime_is_the_one_at_index_one` | `theories/ReuseWindow.v:271`, `:284` |
| A checkpoint created before the second lifetime recorded a prefix past the run's position — recorded length does not place it before the lifetime's content | `ReuseWindow.SecondLifetimeReuseExample.older_checkpoint_recorded_a_prefix_past_the_run`, `.older_checkpoint_precedes_the_second_lifetime` | `theories/ReuseWindow.v:304`, `:308` |
| Its root reaches no slot of the run, so it could not observe the reuse write | `ReuseWindow.SecondLifetimeReuseExample.older_checkpoint_misses_the_run`, `.older_checkpoint_could_not_observe` | `theories/ReuseWindow.v:313`, `:318` |
| The window holds it all the same, and the rule refuses the reuse while it is held: the answer is the safe one, not the exact one | `ReuseWindow.SecondLifetimeReuseExample.window_contains_the_older_checkpoint`, `.window_rule_refuses_the_reuse_while_it_is_held` | `theories/ReuseWindow.v:326`, `:330` |
| A checkpoint created while the second lifetime was live does reach the run, and the window holds it | `ReuseWindow.SecondLifetimeReuseExample.lifetime_checkpoint_was_created_during_the_second_lifetime`, `.lifetime_checkpoint_reaches_the_run`, `.lifetime_checkpoint_could_observe`, `.window_contains_the_lifetime_checkpoint` | `theories/ReuseWindow.v:339`, `:343`, `:352`, `:358` |
| The rule is necessary: with that checkpoint held, the reuse write changes what a rollback to it denotes | `ReuseWindow.SecondLifetimeReuseExample.reuse_during_the_second_lifetime_changes_the_observation` (from `.observation_before_the_reuse`, `.observation_after_the_reuse`) | `theories/ReuseWindow.v:375` (`:362`, `:367`) |
| A checkpoint carrying the number recorded at the death: inside the closed interval, outside the lifetime, outside the window — a reuse is permitted while it is held | `ReuseWindow.SecondLifetimeReuseExample.boundary_checkpoint_is_inside_the_closed_interval`, `.boundary_checkpoint_is_after_the_death`, `.window_excludes_the_boundary_checkpoint` | `theories/ReuseWindow.v:387`, `:391`, `:396` |

## Block reuse: the resource layer and the undo rule of a rollback

The layer below the trie, as a state machine over one arena: an arena length, the
root of the live version, a finite set of held checkpoints `(seq, saved length,
root)`, a set of free positions, a set of dead positions each carrying the window
`(first, last)` recorded at its death together with that death's sequence number,
a journal of reuses `(position, reuse_seq, origin window option)`, and a next
sequence number. `ReuseInventoryUndo.v` extends that state with a set of taken-back
positions `(position, reuse_seq, first, last)` and with the journal records flagged
as taken back. Reachability from a root to a position is abstract (`reach`, a
`Section` variable); the facts the implementation guarantees of it are premises of
the transitions that use them, and are listed in the assumptions table below.

`Inv_wrt r`: (a) a free position is reached by no held version and not by `r`;
(b) a dead position's window brackets the sequence number of every held version
reaching it, that position is unreached by `r`, and the window's upper end lies
below the number recorded at the death; (c) a journaled reuse carries a number at
or below the next one; (d) a version reaches only positions inside the prefix it
saved. `Inv` is `Inv_wrt` at the live root; the root is a parameter because a
rollback installs it only after the phase that repairs (a) and (b). `UInv_wrt r`
adds (e) a taken-back entry's window brackets the sequence number of every held
version reaching its position, and its lower end lies at or above the reuse the
entry undid; (f) `r` reaches no taken-back position. Clauses (a)-(c) and (e)-(f)
are the ones the rules are stated against; the live-version half of (b), its
`last < death` half, the anchoring half of (e) and clause (d) are what make them
stable under `register` and under the prune, and each is a fact the implementation
already keeps (see the table).

| item | Coq name | file:line |
|---|---|---|
| The state: a checkpoint, a dead position with its window, a journaled reuse, and the state itself | `ReuseInventory.cp`, `.dead_block`, `.jrec`, `.state` | `theories/ReuseInventory.v:30`, `:34`, `:38`, `:39` |
| `Inv_wrt` and its four clauses, over the auxiliary `unreached_wrt` and `dead_ok_wrt`; `Inv` is `Inv_wrt` at the live root | `ReuseInventory.ReuseInventory.Inv_wrt`, `.Inv` (from `.unreached_wrt`, `.dead_ok_wrt`) | `theories/ReuseInventory.v:56`, `:61` (`:50`, `:52`) |
| The step the repair turns on: a held version reaching a journaled position was created at or after that reuse | `ReuseInventory.ReuseInventory.reused_position_seen_only_by_later_versions` | `theories/ReuseInventory.v:64` |
| Transitions: register, release, death, claim origin, claim settlement and claim, write | `ReuseInventory.ReuseInventory.register`, `.release`, `.death`, `.claim_origin`, `.claim_settle`, `.claim`, `.write` | `theories/ReuseInventory.v:70`, `:76`, `:83`, `:95`, `:103`, `:111`, `:114` |
| A rollback's prune phase, the version it restores, and the frame every undo step shares | `ReuseInventory.ReuseInventory.rollback_prune`, `.restored_root_wrt`, `.undo_frame`, `.to_free`, `.to_dead`, `.dropped`, `.death_after_target` | `theories/ReuseInventory.v:115`, `:122`, `:125`, `:129`, `:131`, `:133`, `:136` |
| The undo rule in place (the origin decides the destination) and the repaired rule (the window recomputed against the survivors) | `ReuseInventory.ReuseInventory.undo_old`, `.fresh_window`, `.undo_new` | `theories/ReuseInventory.v:139`, `:150`, `:155` |
| A rollback: one prune, then any number of undo steps, under either rule | `ReuseInventory.ReuseInventory.undo_star`, `.rollback_old`, `.rollback_new` | `theories/ReuseInventory.v:164`, `:168`, `:170` |
| (1) `Inv` is preserved by register, release, death, the claim settlement, a claim and a write | `ReuseInventory.ReuseInventory.register_preserves_inv`, `.release_preserves_inv`, `.death_preserves_inv`, `.claim_settle_preserves_inv`, `.claim_preserves_inv`, `.write_preserves_inv` (over the shared `.inv_frame_wrt`, and `.write_touches_no_resource`) | `theories/ReuseInventory.v:195`, `:207`, `:211`, `:235`, `:247`, `:252` (`:175`, `:250`) |
| (4) Under `Inv`, a claim never hands out a position some held version reaches — what makes `ReuseWindow.window_rule_preserves_every_held_version` applicable to the reuse write that follows | `ReuseInventory.ReuseInventory.claim_takes_a_position_no_held_version_reaches` | `theories/ReuseInventory.v:228` |
| The prune phase preserves `Inv` | `ReuseInventory.ReuseInventory.rollback_prune_preserves_inv` | `theories/ReuseInventory.v:254` |
| The step is preserved by the two transitions that can break it — a registration, whose new checkpoint carries the next number, and a claim, whose new entry names a position no held version reaches | `ReuseInventory.ReuseInventory.register_preserves_discipline`, `.claim_settle_preserves_discipline`, `.claim_preserves_discipline` | `theories/ReuseInventory.v:275`, `:281`, `:288` |
| … and by release, death, write and the prune, over a shared frame | `ReuseInventory.ReuseInventory.disc_frame`, `.release_preserves_discipline`, `.death_preserves_discipline`, `.write_preserves_discipline`, `.rollback_prune_preserves_discipline` | `theories/ReuseInventory.v:271`, `:294`, `:297`, `:300`, `:302` |
| The restored version reaches no position whose reuse the undo phase walks | `ReuseInventory.ReuseInventory.restored_version_misses_an_undone_position` | `theories/ReuseInventory.v:307` |
| (3) `Inv` is preserved by one undo step under the repaired rule, by any number of them, and by a whole rollback | `ReuseInventory.ReuseInventory.undo_new_preserves_inv`, `.undo_new_star_preserves_inv`, `.rollback_new_preserves_inv` (with `.undo_new_preserves_discipline`) | `theories/ReuseInventory.v:321`, `:342`, `:350` (`:314`) |
| The state machine, the empty arena, and: under any rollback rule preserving the pair, every state the transitions reach from one satisfying `Inv` and the step also satisfies both — so the step is never assumed of a running state | `ReuseInventory.ReuseInventory.step`, `.reachable`, `.initial`, `.initial_holds_the_invariant`, `.every_reachable_state_is_disciplined`, `.every_state_reachable_from_an_empty_arena_is_disciplined` | `theories/ReuseInventory.v:358`, `:361`, `:366`, `:369`, `:374`, `:389` |
| … instantiated at the repaired rule | `ReuseInventory.ReuseInventory.every_state_the_repaired_rule_can_reach_is_disciplined` | `theories/ReuseInventory.v:395` |

The rule that keeps the journal record across an undo, with the taken-back set:

| item | Coq name | file:line |
|---|---|---|
| The extended state: a taken-back entry, and the state carrying that set and the flagged records | `ReuseInventoryUndo.und`, `.ustate` | `theories/ReuseInventoryUndo.v:28`, `:30` |
| Clause (e) and clause (f), and the extended invariant and step | `ReuseInventoryUndo.ReuseInventoryUndo.window_ok`, `.covered_wrt`, `.UInv_wrt`, `.UInv`, `.udisc` | `theories/ReuseInventoryUndo.v:45`, `:49`, `:51`, `:53`, `:54` |
| The transitions of ordinary work, lifted; the journal prune; the third claim origin and the claim | `ReuseInventoryUndo.ReuseInventoryUndo.carried`, `.lift`, `.jprune`, `.undone_origin`, `.u_claim` | `theories/ReuseInventoryUndo.v:58`, `:60`, `:64`, `:70`, `:73` |
| The prune that leaves the root alone, and the installation that follows the phase | `ReuseInventoryUndo.ReuseInventoryUndo.prune_keep`, `.u_prune`, `.install`, `.uinstall` | `theories/ReuseInventoryUndo.v:79`, `:85`, `:87`, `:91` |
| (2) the window an undo records, the undo, the redo, the phase and a whole rollback | `ReuseInventoryUndo.ReuseInventoryUndo.undone_window`, `.undo_new2`, `.redo`, `.pass`, `.pass_star`, `.rollback2` | `theories/ReuseInventoryUndo.v:96`, `:102`, `:115`, `:119`, `:121`, `:126` |
| What holds during the phase: the invariant read against the root to be installed, clause (e) for every entry, the discipline, and the target still registered | `ReuseInventoryUndo.ReuseInventoryUndo.phase_ok`, `.phase_state` | `theories/ReuseInventoryUndo.v:131`, `:134` |
| Clause (f) is a consequence of clause (e) for a version held at or before the target — what lets the phase run before the root is installed | `ReuseInventoryUndo.ReuseInventoryUndo.the_window_hides_the_position_from_an_earlier_version` (over `.window_frame`, `.covered_frame`) | `theories/ReuseInventoryUndo.v:144` (`:136`, `:139`) |
| The prune leaves the invariant standing against the root the rollback will install, and enters the phase | `ReuseInventoryUndo.ReuseInventoryUndo.prune_keep_preserves_inv_wrt`, `.u_prune_enters_the_phase` | `theories/ReuseInventoryUndo.v:150`, `:165` |
| (2) one undo or redo step, and any number of them, keep the phase's invariant, the discipline and the target's registration | `ReuseInventoryUndo.ReuseInventoryUndo.pass_preserves_the_phase`, `.pass_star_preserves_the_phase` | `theories/ReuseInventoryUndo.v:181`, `:212` |
| Installing the root does not change the invariant, which never reads the state's own root: the model runs the phase before the installation, as the code does, and the placement is immaterial to `UInv` | `ReuseInventoryUndo.ReuseInventoryUndo.installing_the_root_does_not_change_the_invariant` | `theories/ReuseInventoryUndo.v:219` |
| (2) a whole rollback under the rule that keeps the record preserves `UInv` and the step | `ReuseInventoryUndo.ReuseInventoryUndo.rollback2_preserves_the_invariant` | `theories/ReuseInventoryUndo.v:224` |
| (4, extended) a claim never hands out a position some held version reaches, from any of the three structures; the claim preserves `UInv` and the step | `ReuseInventoryUndo.ReuseInventoryUndo.a_claim_takes_a_position_no_held_version_reaches`, `.u_claim_preserves` | `theories/ReuseInventoryUndo.v:237`, `:245` |
| Register, release, death, write and the journal prune preserve both | `ReuseInventoryUndo.ReuseInventoryUndo.lifted_preserves`, `.jprune_preserves_inv`, `.jprune_preserves_discipline` | `theories/ReuseInventoryUndo.v:262`, `:277`, `:283` |
| (1, extended) the extended state machine, the empty arena, and: every state it reaches from one satisfying `UInv` and the step satisfies both | `ReuseInventoryUndo.ReuseInventoryUndo.ustep`, `.ureachable`, `.uinitial`, `.uinitial_holds_the_invariant`, `.every_reachable_undo_state_is_disciplined`, `.every_state_the_kept_record_can_reach_is_disciplined` | `theories/ReuseInventoryUndo.v:288`, `:292`, `:295`, `:323`, `:297`, `:326` |
| (2, counterexample) `Inv` is **not** preserved by a rollback under the rule in place, from a **free** origin: the concrete state, the prune that leaves the equal-length checkpoint held, the undo that frees the position, and the invariant broken | `ReuseInventoryUndo.EqualLengthUndoCounterexample.old_rollback_frees_a_position_a_held_version_reaches` (from `.before_holds_the_invariant`, `.before_is_disciplined`, `.prune_step`, `.undo_frees_a_free_origin`) | `theories/ReuseInventoryUndo.v:376` (`:357`, `:361`, `:365`, `:371`) |
| **(non-vacuity)** the rule that keeps the record is inhabited on the very state the rule in place breaks: the same arena and checkpoints, the rollback to the target runs, the state it installs satisfies `UInv`, and position 0 is a tracked candidate under the window `(2, 2)` — where `undo_old` left it free and `Inv` failed | `ReuseInventoryUndo.KeptRecordUndoWitness.the_kept_record_rule_takes_the_position_back` (from `.live_is_sound`, `.prune_keeps_the_root`, `.the_undo_takes_the_position_back`, `.the_rollback_runs`, over `.kept`, `.live`, `.taken`, `.after`) | `theories/ReuseInventoryUndo.v:433` (`:408`, `:411`, `:416`, `:425`, `:403`, `:406`, `:406`, `:407`) |
| (4, counterexample) … and from a **dead** origin: the undo restores the window recorded at the original death, which brackets no checkpoint created after the reuse, so the position is a candidate again while a held version reaches it | `ReuseInventoryUndo.EqualLengthUndoCounterexample.old_rollback_restores_a_window_that_misses_a_later_checkpoint` (from the same three, and `.undo_restores_the_window`) | `theories/ReuseInventoryUndo.v:386` (`:373`) |

The premises of the model (each discharged into an explicit hypothesis of every
statement that uses it) and the implementation invariant each encodes:

| premise | invariant it encodes | file:line |
|---|---|---|
| `register`'s `forall p, reach (st_root s) p -> p < st_len s` | a checkpoint records the arena length it saw, and the live version names no slot beyond it: `Registry::register` takes the lengths the store reports at that moment | `theories/ReuseInventory.v:70` |
| `death`'s `~ reach (st_root s) p` | a handle reaches the reuse bookkeeping only once the plan that unlinked it has published, so the live root no longer reaches it (`commit_dying`, after every write the plan carries) | `theories/ReuseInventory.v:83` |
| `death`'s free branch `forall c held, cp_len c <= p` | `Registry::protection_at` answers `None` exactly when no held record's saved length in that arena reaches the position, and the handle is then free the moment it dies | `theories/ReuseInventory.v:83` |
| `death`'s window bounds, and `l < st_next s` | `protection_at` returns the oldest held record whose saved length passes the position, the newest held record, and the registry's next number — which every issued number is below | `theories/ReuseInventory.v:83` |
| `claim_origin`'s dead branch `forall c held, ~ (first <= cp_seq c <= last)` | `try_reuse` claims a dead handle only when `Registry::held_in(first, last)` is false | `theories/ReuseInventory.v:95` |
| `claim_settle`'s `reach r p` and `forall q <> p, ~ reach (st_root s) q -> ~ reach r q` | the plan writes the claimed run into the version it publishes and into nothing else: a fresh allocation is reached by no root that already existed, and the reuse introduces the only new reference | `theories/ReuseInventory.v:103` |
| `claim_settle`'s `~ In p (st_free s')` and `forall d in dead s', d_pos d <> p` | `try_reuse` removes the handle it hands out from the structure it took it from, and a handle is never in two of them | `theories/ReuseInventory.v:103` |
| `rollback_prune`'s and `prune_keep`'s held characterization | `Registry::prune` discards exactly the held records whose saved lengths exceed the target's in some arena — and only those, so an equal-length record survives | `theories/ReuseInventory.v:115`, `theories/ReuseInventoryUndo.v:79` |
| `rollback_prune`'s and `prune_keep`'s dead characterization | `discard_deaths_after` keeps exactly the dead entries whose `death_seq` is at or below the target's | `theories/ReuseInventory.v:115`, `theories/ReuseInventoryUndo.v:79` |
| `undo_frame`'s `restored_root_wrt target r s` | a rollback installs the target's root and the target is still held: `try_rollback` publishes `cp.root`, and `admit` has already checked the registry still holds the ticket | `theories/ReuseInventory.v:125` |
| `undo_frame`'s `target < j_seq j` | `undo_reuses_after` walks from the back and stops at the first record with `reuse_seq <= target_seq` | `theories/ReuseInventory.v:125` |
| `undo_new`'s `fresh_window` bounds and `l < st_next s` | `first` is the larger of the oldest surviving protector (`protection_at` over the survivors) and the oldest surviving record created at or after the reuse, `last` is the newest survivor, and the death number recorded is the registry's next one | `theories/ReuseInventory.v:150` |
| `undo_new2`'s `undone_window` bounds | the same two numbers as `fresh_window`, without a death marker: `first'` is the larger of the oldest surviving protector at the position (`protection_at` over the survivors) and the oldest survivor created at or after the reuse (`oldest_held_at_or_after(reuse_seq)`), and `last` is the newest survivor | `theories/ReuseInventoryUndo.v:96` |
| **`undo_new2`'s `r <= f`, i.e. `reuse_seq <= first'` — the premise that anchors the recomputed window at the reuse.** The **code obligation**: the undo must build the lower end as `max(first, oldest held >= reuse_seq)`, so that `first'` is at or above `reuse_seq` — the second term of the maximum is, by construction, and taking the maximum keeps it. It is the anchoring half of clause (e), and it is what makes clause (f) derivable at the prune rather than assumed: a version held at or before the target carries a number below the reuse, so `first' <= cp_seq` fails for it and it cannot reach the position (`the_window_hides_the_position_from_an_earlier_version`). If the window's lower end is ever computed without the `oldest held >= reuse_seq` term — or clamped below it — the model's clause (f) is false and `rollback2_preserves_the_invariant` no longer applies to the code. Checkable where the window is built, against `reuse_seq` | `theories/ReuseInventoryUndo.v:96` (used at `:144`, established at `:181`) |
| `undo_new2`'s `~ In j (u_flagged u)`, and `redo`'s `In j (u_flagged u)` with `j_seq j <= target` | a rollback undoes a record that is applied and redoes one that is flagged undone; the walk that undoes stops at the first record at or below the target, and the walk that redoes takes only records at or below it | `theories/ReuseInventoryUndo.v:102`, `:115` |
| `undo_new2`'s `In j (st_journal (u_base u'))` in the taken-back branch, and `~ In j (st_journal (u_base u'))` in the free branch | the record survives an undo that protects the position and is dropped by one that frees it: once every held checkpoint is older than the reuse, no rollback can name a version at or above it | `theories/ReuseInventoryUndo.v:102` |
| `undone_origin`'s `forall c held, ~ (n_first n <= cp_seq c <= n_last n)` | `try_reuse` takes a taken-back handle only when `Registry::held_in(first, last)` is false, the same test the dead deque gets | `theories/ReuseInventoryUndo.v:70` |
| `u_claim`'s `forall n in undone u', n_pos n <> p` | a claim removes the entry it took from the taken-back set, as it does from the free list and the dead deque | `theories/ReuseInventoryUndo.v:73` |
| `jprune`'s `incl (st_journal s') (st_journal s)` | journal records are dropped, never invented; the implementation drops a record whose `reuse_seq` is at or below the oldest held number, and nothing in the proofs needs that restriction | `theories/ReuseInventoryUndo.v:64` |
| `rollback2`'s `forall n in undone u2, cp_seq T < n_seq n` | the redo walk runs to completion: when it stops, no taken-back entry names a reuse the target's own version had already seen | `theories/ReuseInventoryUndo.v:126` |
| `Inv` clause (d) | a rollback truncates each arena to the length the checkpoint saved, so the version it restores reaches no position at or beyond that length — the abstract form of `ReuseLifetimes.short_prefix_misses_the_block` | `theories/ReuseInventory.v:56` |
| `reused_position_seen_only_by_later_versions` | **the step both repaired rules turn on**, and no longer a hypothesis about a running state: a root is fixed at its checkpoint's creation and a reuse introduces the only reference to the position it hands out; the position was reached by no held version at the claim — the free list holds no such position, and a dead or taken-back one is claimed only when `held_in` of its window is false. `claim_takes_a_position_no_held_version_reaches` is that argument, `every_reachable_state_is_disciplined` chains it, and it closes both branches of `undo_new_preserves_inv` and of `pass_preserves_the_phase`: a survivor reaching the position has `reuse_seq <= cp_seq`, so the recomputed window's lower end covers it, and where no survivor carries a number at or above `reuse_seq` no survivor reaches the position at all | `theories/ReuseInventory.v:64` |

Modelling choices: `reach` depends on the root alone, which is how "a checkpoint's
root is fixed at creation" and "a write into a position changes no root's reach"
are carried — no transition can move a root's reach, and `write` leaves the state
identical (`write_touches_no_resource`). The held set, the free list, the dead
deque, the journal and the taken-back set are lists read through `In`, so a set is
a list and a `release` may drop any subset, which is weaker than the
implementation's one-record release and therefore covers it. One arena: the three
of the store are the direct product of three independent copies, as in
`Frontier.v`. The byte budget that can drop a death, a reuse record or a restored
entry is not modelled; dropping one only removes an entry from a set the invariant
quantifies over, and leaves the handle allocated and untracked — so the model
proves the rules safe and says nothing about a handle being *kept*: neither `Inv`
nor `UInv` has a completeness clause. The undo of `undo_new2` has the two cases the
rule has, and no third for a record whose original death postdates the target: that
record takes whichever of the two its survivors decide, which is safe and at worst
conservative. An undo and a redo of the same position may be interleaved in either
order inside `pass_star`; the redo then removes an entry the undo has just added,
which leaves the handle allocated and untracked — safe, and again not a completeness
claim. `rollback2` is stated in the order the code runs: prune (holding the root),
then the phase, then the installation — and
`installing_the_root_does_not_change_the_invariant` shows the placement immaterial
to the invariant, which reads the root only as a parameter.

**Non-vacuity of `rollback2`.** The rule is inhabited on the counterexample's own
arena: from `at1 1 [] [] [from_free]` with nothing taken back, `u_prune target`
keeps both checkpoints and the root, the undo takes position 0 back under the
window `(2, 2)` because `after_reuse` survives with `cp_seq = 2 = reuse_seq`, the
phase leaves an entry whose reuse number exceeds the target's, and the installation
yields a state satisfying `UInv` in which position 0 is a tracked candidate — where
`undo_old` made it free and broke `Inv`. Mechanised as
`KeptRecordUndoWitness.the_kept_record_rule_takes_the_position_back`
(`theories/ReuseInventoryUndo.v:433`), so no result about the rule is vacuous.

**The induction obligation of `ReuseWindow.v`'s `roots_fixed_before_the_lifetime_miss_it`
(`theories/ReuseWindow.v:104`)** — "a root fixed before lifetime `k` reaches no
position of the run" — *cannot be carried in that file as it stands*. The proof is
an induction on `k` whose step splits a checkpoint `c` held at the reuse that begins
lifetime `k+1` by the trichotomy against lifetime `k`; each branch needs a
hypothesis the section has only for its single lifetime `L`:

1. `c` created **before** lifetime `k` — the induction hypothesis. It closes the
   branch only if every lifetime's reachability is read at the one arena the section
   fixes; read at the arena of each lifetime's own reuse, it needs in addition that a
   root's reach is determined by the content it reaches, i.e. the `obs_agree`
   (`theories/ReuseWindow.v:64`) of `reach` rather than of `obs`:
   `forall r s s', length s = length s' -> (forall i, reach r s i -> nth_error s i = nth_error s' i) -> forall i, reach r s' i <-> reach r s i`.
   This is the formal content of "the reuse write is the only way content enters".
2. `c` created **during** lifetime `k` — `c` cannot be held at the reuse that begins
   `k+1`: it was held at `k`'s death with a saved length past the run, so it lies in
   `k`'s window, and the rule refused the reuse while it was held. Needs, per lifetime
   `j <= k`: `held_at_death_j` with `held_since_creation` (`:120`),
   `window_first_is_the_oldest_protector` (`:133`) and
   `window_last_is_the_newest_held_at_death` (`:138`) at `j`'s window, and
   `window_rule_permits_reuse` (`:152`) at `j`'s window against the checkpoints held
   at the reuse under analysis.
3. `c` created **after** lifetime `k`'s death and before `k+1`'s allocation —
   `death_ends_every_reference` (`:113`) for lifetime `j = k`, not only for `L`.

The base case `k = 0` is already available: `Reuse.earlier_checkpoints_precede_allocation`
with `Reuse.earlier_checkpoint_length_below_block`, through
`ReuseLifetimes.short_prefix_misses_the_block` (`theories/ReuseLifetimes.v:185`).
So the obligation needs the section's single-lifetime hypotheses replaced by
families indexed by the lifetimes of `hist` (items 2 and 3), plus the one new
hypothesis on `reach` of item 1 unless all reachability is read at a single arena.
With those, `roots_fixed_before_the_lifetime_miss_it` becomes a lemma rather than a
hypothesis; without them it is not derivable from what the file assumes.

## Block reuse: which rollback targets read a dead position as live

One position, one sequence line. A position's true history is a list of alive
stretches `[b, d)` — the numbers during which the position was part of the live
trie, one stretch per lifetime of the content sitting there, ordered by `chain`:
`b_i < d_i <= b_{i+1}` (a position still live carries an open stretch, and the
death that closes it at `d` leaves the two readings agreeing below `d`:
`the_death_closes_the_open_stretch`). A recorded entry is `(live_from, death,
gaps)`; the rule reads the position as live under a target `t` exactly when
`live_from <= t < death` and `t` lies in no recorded gap, and an entry read as
live is discarded — the position is live again, not a candidate for reuse. The
rule is decidable, and `live_under` is its boolean form.

An entry is **sound** for a history when the numbers it reads as live are a
superset of the true alive numbers below the recorded death — equivalently, every
number the rule reads as dead-or-absent is truly outside every alive stretch
(`soundness_reads_as_no_live_number_called_dead`); **complete** when the converse
inclusion holds; **current** when nothing is alive at or after the recorded death.
Soundness is what carries the safety argument, completeness what bounds the loss.

| item | Coq name | file:line |
|---|---|---|
| The true history: one stretch, the numbers a list of stretches covers, a position alive at a number, and the chronological order | `ReuseLiveness.ReuseLiveness.stretch`, `.covers`, `.alive`, `.chain`, `.hist_ok` | `theories/ReuseLiveness.v:35`, `:37`, `:40`, `:61`, `:66` |
| The open last stretch of a live position, and the death that closes it | `ReuseLiveness.ReuseLiveness.alive_open`, `.the_death_closes_the_open_stretch` | `theories/ReuseLiveness.v:80`, `:81` |
| The recorded entry, its gaps, and the rule that reads it — with the boolean form the decision is taken in | `ReuseLiveness.ReuseLiveness.entry`, `.in_gaps`, `.rule_live`, `.entry_ok`, `.gaps_hit`, `.live_under`, `.live_under_iff`, `.rule_live_dec` | `theories/ReuseLiveness.v:90`, `:91`, `:95`, `:97`, `:100`, `:102`, `:111`, `:120` |
| Soundness, completeness, currency, and soundness read as "no live number is called dead" | `ReuseLiveness.ReuseLiveness.sound`, `.complete`, `.current`, `.soundness_reads_as_no_live_number_called_dead` | `theories/ReuseLiveness.v:127`, `:130`, `:133`, `:135` |
| (1) the entry a first death records — `live_from = b_0`, no gap — is sound, complete and current | `ReuseLiveness.ReuseLiveness.first_record`, `.the_entry_recorded_at_a_first_death_is_sound` | `theories/ReuseLiveness.v:149`, `:151` |
| … and the widest reading a dropped record falls back to, `(0, death, [])`, is sound for any history | `ReuseLiveness.ReuseLiveness.the_default_record_is_sound` | `theories/ReuseLiveness.v:161` |
| (2) the stretch between a death and the revival is truly dead, before and after the revival | `ReuseLiveness.ReuseLiveness.the_recorded_gap_is_truly_dead`, `.the_recorded_gap_stays_dead_after_the_revival` | `theories/ReuseLiveness.v:174`, `:177` |
| (2) a revival and the death after it preserve well-formedness, `entry_ok`, soundness and currency: the carried entry `(live_from, d', gaps ++ [(death, v)])` is sound for `h ++ [(v, d')]` | `ReuseLiveness.ReuseLiveness.revived_record`, `.a_revival_and_the_next_death_preserve_soundness` (over `.the_history_ends_at_the_recorded_death`, `.chain_app`) | `theories/ReuseLiveness.v:169`, `:181` (`:140`, `:71`) |
| (3) forgetting gaps only widens the set read as live, and any subset of the gaps keeps soundness — the oldest included | `ReuseLiveness.ReuseLiveness.widens`, `.widening_preserves_soundness`, `.forget`, `.forgetting_a_gap_grows_the_set_read_as_live`, `.forgetting_a_gap_preserves_soundness`, `.forgetting_the_oldest_gap_preserves_soundness` | `theories/ReuseLiveness.v:210`, `:211`, `:215`, `:217`, `:222`, `:226` |
| … and so does a lower start, the other direction the fallback moves in | `ReuseLiveness.ReuseLiveness.a_lower_start_grows_the_set_read_as_live` | `theories/ReuseLiveness.v:230` |
| (4, MAIN) under a sound, current entry the rule discards every entry the restored root reaches; contrapositive: an entry the rule keeps names a position that root cannot reach | `ReuseLiveness.ReuseLiveness.the_rule_discards_every_entry_the_restored_root_reaches`, `.an_entry_the_rule_keeps_is_unreached_by_the_restored_root` | `theories/ReuseLiveness.v:320`, `:328` |
| … and no version fixed inside a gap reaches the position | `ReuseLiveness.ReuseLiveness.no_checkpoint_registered_inside_a_gap_reaches_the_position` | `theories/ReuseLiveness.v:313` |
| (4) the prune with the one premise replaced, and: it keeps every entry the old premise kept | `ReuseLiveness.ReuseLiveness.prune_by_the_rule`, `.the_rule_keeps_every_entry_the_death_number_kept`, `.the_repaired_prune_keeps_every_entry_the_old_prune_kept` | `theories/ReuseLiveness.v:343`, `:351`, `:355` |
| (4) the clause-(f)-style conclusion at the discard step: no candidate the prune leaves is reached by the root the rollback installs — and with the window half added, that is `ReuseInventory.dead_ok_wrt` at that root | `ReuseLiveness.ReuseLiveness.the_prune_leaves_no_candidate_the_restored_root_reaches`, `.the_kept_entries_meet_the_dead_clause_against_the_restored_root` | `theories/ReuseLiveness.v:363`, `:371` |
| (6) the entry a whole history records, the carry-forward as its closed form, and: with every gap kept the rule reads exactly the numbers the history covers | `ReuseLiveness.ReuseLiveness.gaps_from`, `.death_from`, `.record`, `.the_next_death_records_the_closed_form`, `.the_record_of_a_history_reads_exactly_its_alive_numbers` | `theories/ReuseLiveness.v:235`, `:237`, `:239`, `:258`, `:263` |
| (6) at most two gaps — the stretches an entry keeps at once — so no gap is forgotten and the two sets are equal: the rule itself loses no slot | `ReuseLiveness.ReuseLiveness.dead_gap_slots`, `.with_no_gap_forgotten_the_rule_is_exact` | `theories/ReuseLiveness.v:288`, `:289` |

The premise of `rollback_prune` that changes: **`(forall d, In d (st_dead s') <-> In d
(st_dead s) /\ d_death d <= cp_seq T)` (`theories/ReuseInventory.v:115`, the dead
characterization, listed in the premises table above as "`discard_deaths_after`
keeps exactly the dead entries whose `death_seq` is at or below the target's")
becomes `(forall d, In d (st_dead s') <-> In d (st_dead s) /\ ~ rule_live (rec d)
(cp_seq T))` — the entries the rule declares not live stay**
(`prune_by_the_rule`, `theories/ReuseLiveness.v:343`). Nothing else in
`rollback_prune` or `u_prune` moves, and the new premise is the weaker of the two
(`the_repaired_prune_keeps_every_entry_the_old_prune_kept`,
`theories/ReuseLiveness.v:355`), so every entry the old prune kept the repaired one
keeps as well. What the old premise bought at the prune —
`~ reach (cp_root T) (d_pos d)` for every surviving entry, the first half of
`dead_ok_wrt` and the dead-entry form of clause (f) — the rule now buys from
soundness alone (`the_prune_leaves_no_candidate_the_restored_root_reaches`).

(5) **The rule that reads the death number alone is not safe to keep: it is
complete but not sound in the other direction — it discards entries naming
positions the target finds dead.** Seven public calls — insert; `a` = checkpoint;
remove; `b` = checkpoint; rollback(`a`); remove; rollback(`b`) — build the history
`[(0, 1)]` and the entry `(0, 2, [(1, 2)])`: the position is live from the start of
the line, `a` is registered at 0 while it is live, the first remove kills it at 1,
`b` is registered at 1 while it is dead, the rollback to `a` finds 0 inside the
position's own stretch and takes it back, recording `[1, 2)` — the death, and the
number the line stood at when the revival read it — as a gap, and the second remove
kills it again at 2 (no checkpoint is registered during that second lifetime, so it
covers no number at all). A rollback to `b` names 1: `1 < 2`, so "death after the
target" discards the entry, while the position is dead at 1 and the version `b`
restores cannot reach it — the slot is tracked by nothing afterwards. The rule
reading the gap keeps it.

| item | Coq name | file:line |
|---|---|---|
| The history and the entry the seven calls build, and the rule that reads the death number alone | `SevenCallLeak.leak_hist`, `.leak_entry`, `.old_rule_live` | `theories/ReuseLiveness.v:402`, `:403`, `:406` |
| They are well formed, and the entry is sound, complete and current for that history | `SevenCallLeak.the_history_and_the_entry_are_well_formed` | `theories/ReuseLiveness.v:407` |
| (5) the old rule discards it, and the target finds the position dead | `SevenCallLeak.the_old_rule_discards_an_entry_the_target_finds_dead` | `theories/ReuseLiveness.v:419` |
| (5) the rule reading the gap keeps it | `SevenCallLeak.the_rule_reading_the_gap_keeps_it` | `theories/ReuseLiveness.v:423` |
| (5) the discard is a lost slot, not a handed-out one: no version a rollback to that target can restore reaches the position | `SevenCallLeak.the_discarded_slot_is_reached_by_no_restorable_version` | `theories/ReuseLiveness.v:428` |

The premises of this model (each an explicit hypothesis or `Section` variable of
every statement that uses it) and the implementation invariant each encodes:

| premise | invariant it encodes | file:line |
|---|---|---|
| `a_checkpoint_reaches_a_position_only_while_it_was_alive`: `reach (cp_root c) p -> alive (hist p) (cp_seq c)` | **a checkpoint registered at a number captures the state at that number.** A root is fixed when its checkpoint is registered, and the content at a position is never rewritten while a held checkpoint reaches it: a claim takes a position from the free list, the dead deque or the taken-back set only when no held record's number falls in its window (`Registry::held_in`), which is `ReuseInventoryUndo.a_claim_takes_a_position_no_held_version_reaches` (`theories/ReuseInventoryUndo.v:237`). So whether the version a checkpoint restores reaches a position depends only on where its number falls in that position's own history | `theories/ReuseLiveness.v:309` |
| `hist : nat -> list stretch` with `hist_ok`/`chain` | one global sequence line, and a position's lifetimes are disjoint and ordered on it: `Registry::next_seq` never decreases, a lifetime begins when a claim or a revival hands the position out and ends at the `next_seq` its death records | `theories/ReuseLiveness.v:61`, `:66`, `:306` |
| `current (hist p) e` — nothing is alive at or after the recorded death | an entry sitting in the dead or deferred deque names a position that is not part of the live trie and has not been since its recorded death: `try_reuse` removes the entry it hands out and `discard_suffix` removes the one it revives, so while the entry is in a deque no later lifetime has begun and `death_seq` is that position's latest death | `theories/ReuseLiveness.v:133` |
| `entry_ok e` — `live_from <= death`, and every gap ends at or before the death | `die` records `live_from` from the position's own `revived` entry (or `Seq(0)`) and `death_seq` as the registry's current `next_seq`, and each gap `(death_seq, next)` `discard_suffix` folds in was closed at a `next_seq` at or before the death that now records it | `theories/ReuseLiveness.v:97` |
| the revival lemma's `e_death e <= v` and `v < d'` | the revival reads `Registry::next_seq()` after the death that recorded the entry, and the death that follows reads a later one still — sequence numbers only grow, and the gap `(death_seq, next)` is exactly `DeadGaps::push`'s argument in `discard_suffix` | `theories/ReuseLiveness.v:181` |
| `incl gs (e_gaps e)` in the forgetting lemmas | `DEAD_GAP_SLOTS = 2`: a third stretch folds in by forgetting the oldest kept (`DeadGaps::push`), and nothing else is dropped; the model's gap list is unbounded and forgetting is any sublist | `theories/ReuseLiveness.v:222`, `:226` |
| `rec : dead_block -> entry` | the three fields each dead block carries beside its window: `live_from`, `death_seq`, `gaps` | `theories/ReuseLiveness.v:335` |
| `every_dead_entry_is_sound_and_current` | every entry in the deques was recorded by `die` from that position's own history — the first death, or a revival's carry-forward — which is what the three preservation results establish, and the position has been dead since | `theories/ReuseLiveness.v:336` |
| `the_recorded_death_is_the_entry_death`: `e_death (rec d) = d_death d` | the number the rule tests against is the `death_seq` field the dead block already carries, not a second one | `theories/ReuseLiveness.v:338` |

Modelling choices: time is the sequence line, so a lifetime during which no
checkpoint is registered covers no number and the second lifetime of the seven-call
history is the empty stretch `[2, 2)` — omitted from `leak_hist` rather than
recorded, since `chain` asks for nonempty stretches and an empty one changes no
`alive`. The byte budget that can drop a `revived` record is not modelled as a
transition; the entry that a dropped record leads to is `(0, death, [])`, and
`the_default_record_is_sound` shows that reading sound for any history. The model
says nothing about a slot being *kept*: `sound` has no completeness clause, and
`with_no_gap_forgotten_the_rule_is_exact` is the only statement that bounds the
loss — for the histories whose gaps all fit.

## Block reuse: the four sets of one arena, and the count that must add up

One arena, one sequence line, one status per position. A position is LIVE — the
current root reaches it, and it carries at most a history `(live_from, gaps)` —
or DEAD under a protection window `[first, last]` and a recorded entry
`(live_from, death, gaps)`, or FREE, or DROPPED: untracked from here on, and
counted as such. Beside the recorded data each position carries its true history
as a ghost: the closed stretches of numbers during which a version fixed at that
number reaches it, the current one open from the number the lifetime began at
(`truly_at` reads `ReuseLiveness.alive_open`, so the ghost grows with every
transition — a death closes the open stretch, a revival opens a new one). The
record is read by `reads_at`: a live position with a history at the numbers at or
after its start that no gap holds, one without a history at every number, a dead
position by `ReuseLiveness.rule_live`.

The two readings meet at the numbers the held checkpoints carry. **`Sound`**: a
number a held checkpoint carries at which the position was truly alive is read
live — this is what keeps a claim from handing out a position some held version
reaches, and it holds in every state. **`Exact`**: no other number a held
checkpoint carries is read live — this is what makes a rollback move exactly the
positions whose true state changes, and only a budget drop of a live position's
history breaks it. The soundness `ReuseLiveness` assumes of every dead entry
(`every_dead_entry_is_sound_and_current`) is discharged here: it is a clause of
the invariant, preserved by every transition, and its conclusion for a prune is
`the_rule_reads_live_every_held_checkpoint_that_reaches_a_dead_position`.

**The audience.** Both quantify over the held checkpoints whose saved length
passes the position, and nothing else ever reads that position's record: a
rollback to a checkpoint whose saved length stops at or before the position
truncates the position away, and a checkpoint whose saved length stops there
reaches the position under no reading. Those checkpoints are the position's
audience, and every condition under which a record may be trimmed is read against
it. The conditions read against every held checkpoint, whatever its saved length,
are the stronger ones and are kept beside them, each with the derivation.

The development is twelve files, in the order `_CoqProject` lists them: the state
and its invariant, the four sets, the transitions, the transitions of a position's
life, the prunes, the rollback, the machine, the runs that refute the earlier
rules, the stretch of a run over which an answer about a record cannot change, the
protection window wider than the computed one, the stretches of a dead entry given
up under a byte ceiling, and the position taken out of the sets it can be handed
out from.

### The state, the invariant and safety — `theories/ReuseAccounting.v`

| item | Coq name | file:line |
|---|---|---|
| The four statuses, the data each carries, and the state (clock, length, root, held checkpoints, status per position, ghost history per position) | `ReuseAccounting.status`, `.state` | `theories/ReuseAccounting.v:35`, `:84` |
| The rule's reading of a record, the truth (a live position's stretch is open), and the shape a record must have against the clock | `ReuseAccounting.reads_at`, `.truly_at`, `.stat_ok`, `.truly`, `.reads` | `theories/ReuseAccounting.v:65`, `:73`, `:76`, `:96`, `:98` |
| The invariant: shape, the capture principle, the live root against the open stretch, soundness, the protection window — and the whole | `ReuseAccounting.ReuseAccounting.Wf`, `.Captures`, `.LiveIsReached`, `.Sound`, `.Protected`, `.Inv` (with `.Exact`) | `theories/ReuseAccounting.v:104`, `:113`, `:117`, `:121`, `:130`, `:134` (`:125`) |
| The clock: nothing is truly alive at it but the live positions, and nothing is read live there but the live positions | `.nothing_is_alive_at_the_clock`, `.the_clock_sees_the_live_positions`, `.the_clock_is_read_live_on_the_live_positions` | `theories/ReuseAccounting.v:138`, `:141`, `:148` |
| **SAFETY (a)** no dead or free position is reached by the current root | `.no_dead_or_free_position_is_reached_by_the_live_root` | `theories/ReuseAccounting.v:160` |
| **SAFETY (b)** every held checkpoint reaching a dead position lies in its window | `.every_held_checkpoint_reaching_a_dead_position_lies_in_its_window` | `theories/ReuseAccounting.v:165` |
| **SAFETY (c)** every recorded entry is read live at the number of every held checkpoint that reaches it — the conclusion `ReuseLiveness` took as a hypothesis about the entries | `.the_rule_reads_live_every_held_checkpoint_that_reaches_a_dead_position` | `theories/ReuseAccounting.v:173` |
| The audience of a position, and: a checkpoint that reaches a position is in its audience | `.audience`, `.a_checkpoint_that_reaches_a_position_is_in_its_audience` | `theories/ReuseAccounting.v:184`, `:186` |
| … and what safety buys: a free position, or a dead one whose window holds the number of no checkpoint in its audience, is reached by no held version | `.unprotected`, `.a_claimable_position_is_reached_by_no_held_version` | `theories/ReuseAccounting.v:193`, `:206` |
| The same test taken over every held checkpoint is the stronger one | `.unprotected_everywhere`, `.a_position_free_of_every_checkpoint_is_free_of_its_audience` | `theories/ReuseAccounting.v:198`, `:202` |

```coq
Definition audience (s : ST) (p : nat) (c : CP) : Prop :=
  In c (ar_held s) /\ p < cp_len c.

Definition unprotected (s : ST) (p : nat) : Prop :=
  ar_stat s p = SFree \/
  exists e f l, ar_stat s p = SDead e f l /\
    forall c, audience s p c -> ~ (f <= cp_seq c /\ cp_seq c <= l).

Definition unprotected_everywhere (s : ST) (p : nat) : Prop :=
  ar_stat s p = SFree \/
  exists e f l, ar_stat s p = SDead e f l /\
    forall c, In c (ar_held s) -> ~ (f <= cp_seq c /\ cp_seq c <= l).

Lemma a_position_free_of_every_checkpoint_is_free_of_its_audience : forall s p,
  unprotected_everywhere s p -> unprotected s p.

Theorem a_claimable_position_is_reached_by_no_held_version :
  forall s p c, Inv s -> unprotected s p -> In c (ar_held s) ->
    ~ reach (cp_root c) p.
```

### The four sets and the count — `theories/ReuseAccountingCount.v`

| item | Coq name | file:line |
|---|---|---|
| **COMPLETENESS** every allocated position is in exactly one of LIVE (reached by the current root), DEAD, FREE, DROPPED | `ReuseAccountingCount.ReuseAccountingCount.in_class`, `.every_allocated_position_is_in_exactly_one_class` (over `.slot_class`, `.class_of`) | `theories/ReuseAccountingCount.v:35`, `:42` (`:23`, `:24`) |
| … as a count: the allocated positions are the four counts | `.cnt`, `.the_allocated_positions_are_the_four_counts` (over `.the_classes_split_a_list`) | `theories/ReuseAccountingCount.v:65`, `:75` (`:67`) |
| **EXACTNESS** with nothing dropped, `allocated − reusable = live` | `.allocated_minus_reusable_is_live` | `theories/ReuseAccountingCount.v:86` |

### The transitions, and what a record is kept for — `theories/ReuseAccountingSteps.v`

A record is kept for the position's audience. `history_needless` says the whole
record of a live position may go: every checkpoint in the audience reads the
position live without it. `gaps_needless` says a set of gaps may replace the
recorded one: it holds every number the audience carries that the recorded set
holds — in particular, gaps holding none of those numbers may be dropped.

```coq
Definition history_needless (s : ST) (p lf : nat) (gs : list stretch) : Prop :=
  forall c, audience s p c -> lf <= cp_seq c /\ ~ in_gaps gs (cp_seq c).

Definition gaps_needless (s : ST) (p : nat) (gs : list stretch) : Prop :=
  forall c, audience s p c ->
    in_gaps (gaps_of (ar_stat s p)) (cp_seq c) -> in_gaps gs (cp_seq c).

Definition prune_gaps (s s' : ST) : Prop :=
  exists p gs, ar_stat s p <> SNone /\ incl gs (gaps_of (ar_stat s p)) /\
    gaps_needless s p gs /\ touch p (regaps (ar_stat s p) gs) s s'.

Definition prune_history (s s' : ST) : Prop :=
  exists p open lf gs, ar_stat s p = SLive open (Some (lf, gs)) /\
    history_needless s p lf gs /\ touch p (SLive open None) s s'.
```

The conditions read against every held checkpoint — the record kept from a number
at or below the oldest held one, and no held number in a gap — imply them:

```coq
Definition oldest_held (s : ST) (m : nat) : Prop :=
  forall c, In c (ar_held s) -> m <= cp_seq c.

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

Lemma gaps_needless_everywhere_are_needless_for_the_audience :
  forall s p gs, gaps_needless_everywhere s p gs -> gaps_needless s p gs.
```

The audience only ever loses members, save for a checkpoint a registration adds,
which carries the number the clock stands at — at or above the number a recorded
lifetime began at, and above every recorded gap, since both lie at or below the
clock:

```coq
Lemma the_clock_is_above_a_recorded_history : forall s p open lf gs, Wf s ->
  ar_stat s p = SLive open (Some (lf, gs)) ->
  lf <= ar_time s /\ ~ in_gaps gs (ar_time s).

Theorem the_audience_condition_survives_a_registration :
  forall s s' p open lf gs, Wf s -> ar_stat s p = SLive open (Some (lf, gs)) ->
    register s s' -> history_needless s p lf gs -> history_needless s' p lf gs.

Theorem the_audience_condition_survives_a_release :
  forall s s' p lf gs, release s s' ->
    history_needless s p lf gs -> history_needless s' p lf gs.
```

The window a death records is read against a floor; the floor the bookkeeping
uses is the number the recorded lifetime began at. For a record that may go, that
floor selects the same protectors as no floor at all, so dropping the record moves
no protection:

```coq
Definition death_window_from (s : ST) (p floor f l : nat) : Prop :=
  floor <= f /\
  (forall c, In c (ar_held s) -> p < cp_len c ->
     floor <= cp_seq c -> f <= cp_seq c) /\
  (forall c, In c (ar_held s) -> p < cp_len c -> cp_seq c <= l).

Definition death_window (s : ST) (p f l : nat) : Prop :=
  death_window_from s p (from_of (ar_stat s p)) f l.

Definition death_window_everywhere (s : ST) (p f l : nat) : Prop :=
  from_of (ar_stat s p) <= f /\
  (forall c, In c (ar_held s) -> p < cp_len c ->
     from_of (ar_stat s p) <= cp_seq c -> f <= cp_seq c) /\
  (forall c, In c (ar_held s) -> cp_seq c <= l).

Lemma a_window_reaching_every_held_number_is_a_death_window : forall s p f l,
  death_window_everywhere s p f l -> death_window s p f l.

Theorem the_floor_of_a_needless_record_removes_no_protector :
  forall s p open lf gs f, ar_stat s p = SLive open (Some (lf, gs)) ->
    history_needless s p lf gs ->
    ((forall c, In c (ar_held s) -> p < cp_len c -> lf <= cp_seq c -> f <= cp_seq c)
     <-> (forall c, In c (ar_held s) -> p < cp_len c -> f <= cp_seq c)).

Corollary the_window_of_a_needless_record_needs_no_floor :
  forall s p open lf gs f l, ar_stat s p = SLive open (Some (lf, gs)) ->
    history_needless s p lf gs -> lf <= f ->
    (death_window s p f l <-> death_window_from s p 0 f l).

Corollary the_window_is_the_same_once_the_record_is_gone :
  forall s s' p open lf gs f l, ar_stat s p = SLive open (Some (lf, gs)) ->
    history_needless s p lf gs -> lf <= f ->
    ar_held s' = ar_held s -> ar_stat s' p = SLive open None ->
    (death_window s p f l <-> death_window s' p f l).

Theorem a_needless_record_does_not_decide_a_free_death :
  forall s s' p open lf gs, ar_stat s p = SLive open (Some (lf, gs)) ->
    history_needless s p lf gs -> ar_held s' = ar_held s ->
    ar_stat s' p = SLive open None ->
    (dies_free s p <-> dies_free s' p).
```

So a record that may go decides nothing at the death that follows: neither which
checkpoints the window protects against, nor whether the position is free or dead.

| item | Coq name | file:line |
|---|---|---|
| What a record is kept for, and what may replace it | `ReuseAccountingSteps.ReuseAccountingSteps.history_needless`, `.gaps_needless` | `theories/ReuseAccountingSteps.v:40`, `:45` |
| Transitions: a checkpoint registered and released, a fresh position, a claim and its settlement, a death (free branch and window branch) | `.quiet`, `.touch`, `.register`, `.release`, `.fresh`, `.claim`, `.dies_free`, `.death_window_from`, `.death_window`, `.die` | `theories/ReuseAccountingSteps.v:51`, `:55`, `:58`, `:63`, `:69`, `:77`, `:87`, `:93`, `:99`, `:112` |
| … forgetting gaps the audience does not fall in, the two budget events, and the lossless drop of a record the audience reads live | `.prune_gaps`, `.drop_record`, `.drop_history`, `.prune_history` | `theories/ReuseAccountingSteps.v:126`, `:132`, `:135`, `:139` |
| The same three conditions read against every held checkpoint, and each implying its audience form | `.oldest_held`, `.history_needless_everywhere`, `.gaps_needless_everywhere`, `.death_window_everywhere`, `.a_record_needless_everywhere_is_needless_for_the_audience`, `.gaps_needless_everywhere_are_needless_for_the_audience`, `.a_window_reaching_every_held_number_is_a_death_window` | `theories/ReuseAccountingSteps.v:146`, `:150`, `:154`, `:103`, `:158`, `:163`, `:108` |
| The audience only loses members, and the one a registration adds reads the record as the bookkeeping already decided | `.a_shrinking_audience_keeps_a_needless_record`, `.the_clock_is_above_a_recorded_history`, `.the_audience_condition_survives_a_registration`, `.the_audience_condition_survives_a_release` | `theories/ReuseAccountingSteps.v:170`, `:176`, `:185`, `:191` |
| The floor of a record that may go selects no protector away, so the window is the same with the floor, with no floor, and once the record is gone | `.the_floor_of_a_needless_record_removes_no_protector`, `.the_window_of_a_needless_record_needs_no_floor`, `.the_window_is_the_same_once_the_record_is_gone` | `theories/ReuseAccountingSteps.v:202`, `:212`, `:225` |
| One position's status replaced — the state a two-step move passes through | `.with_stat`, `.with_stat_at`, `.with_stat_elsewhere`, `.with_stat_is_quiet` | `theories/ReuseAccountingSteps.v:238`, `:243`, `:246`, `:250` |
| A death is free exactly when no held checkpoint can name the position, with the record or without it | `.a_needless_record_does_not_decide_a_free_death` | `theories/ReuseAccountingSteps.v:261` |

### The transitions of a position's life — `theories/ReuseAccountingLifecycle.v`

| item | Coq name | file:line |
|---|---|---|
| A recorded shape stays recorded as the clock advances; an allocated or live position lies below the length | `ReuseAccountingLifecycle.ReuseAccountingLifecycle.stat_ok_mono`, `.an_allocated_status_is_below_the_length`, `.a_live_position_is_allocated` | `theories/ReuseAccountingLifecycle.v:45`, `:49`, `:54` |
| Preservation of `Inv` by a registration, a release, a fresh position, a claim and a death | `.register_preserves_inv`, `.release_preserves_inv`, `.fresh_preserves_inv`, `.claim_preserves_inv`, `.die_preserves_inv` | `theories/ReuseAccountingLifecycle.v:59`, `:107`, `:133`, `:176`, `:248` |
| Preservation of `Exact` by each of them | `.register_preserves_exact`, `.release_preserves_exact`, `.fresh_preserves_exact`, `.claim_preserves_exact`, `.die_preserves_exact` | `theories/ReuseAccountingLifecycle.v:94`, `:127`, `:167`, `:223`, `:313` |
| The entry a death records reads exactly what the live record read, below the clock | `.the_death_records_what_the_history_read`, `.the_death_reads_no_more_than_the_history` | `theories/ReuseAccountingLifecycle.v:234`, `:241` |

### The prunes and the budget events — `theories/ReuseAccountingPrune.v`

A prune may only widen the set of numbers a record is read live at, which is what
keeps `Sound`; and it may not widen it at any number the audience carries, which
is what keeps `Exact`. A budget event gives up the second half.

```coq
Theorem the_gaps_no_checkpoint_of_the_audience_falls_in_may_be_dropped :
  forall s p keep drop, incl keep (gaps_of (ar_stat s p)) ->
    incl (gaps_of (ar_stat s p)) (keep ++ drop) ->
    (forall c, audience s p c -> ~ in_gaps drop (cp_seq c)) ->
    gaps_needless s p keep.
```

| item | Coq name | file:line |
|---|---|---|
| The frame of a replaced status, for the invariant and for the exact reading | `ReuseAccountingPrune.ReuseAccountingPrune.touch_preserves_inv`, `.touch_preserves_exact` | `theories/ReuseAccountingPrune.v:40`, `:82` |
| Re-gapping a record: it stays live, keeps its truth, widens what it reads, narrows back where the kept gaps cover, and stays in shape | `.regaps_live`, `.regaps_truly`, `.regaps_not_none`, `.regaps_dropped`, `.regaps_dead`, `.regaps_widens`, `.regaps_narrows`, `.regaps_stat_ok` (over `.in_gaps_incl`) | `theories/ReuseAccountingPrune.v:96`, `:98`, `:101`, `:104`, `:106`, `:110`, `:116`, `:121` (`:94`) |
| Preservation of `Inv` by the two prunes and the two budget events | `.prune_gaps_preserves_inv`, `.prune_history_preserves_inv`, `.drop_record_preserves_inv`, `.drop_history_preserves_inv` | `theories/ReuseAccountingPrune.v:127`, `:176`, `:145`, `:163` |
| Preservation of `Exact` by the two prunes and by the record drop — and not by the history drop, which is what makes it a budget event | `.prune_gaps_preserves_exact`, `.prune_history_preserves_exact`, `.drop_record_preserves_exact` | `theories/ReuseAccountingPrune.v:138`, `:181`, `:156` |
| Which gaps a prune may drop: any whose numbers the audience does not carry | `.the_gaps_no_checkpoint_of_the_audience_falls_in_may_be_dropped` | `theories/ReuseAccountingPrune.v:191` |

### The rollback — `theories/ReuseAccountingRollback.v`

Every position the move reads lies inside the prefix the target saved, so the
target is in that position's audience: the record a prune kept for the audience is
exactly the record this move reads.

| item | Coq name | file:line |
|---|---|---|
| The ghost update: the stretch a position that stops being live has been open for closes at the moment of the change | `ReuseAccountingRollback.ghost_after` (with `.ghost_after_bound`) | `theories/ReuseAccountingRollback.v:34` (`:42`) |
| Revival, demotion (free branch, window branch anchored at `live_from`), what a position the target finds dead keeps, and the whole per-position reading — by the truth and by the record | `ReuseAccountingRollback.ReuseAccountingRollback.revived`, `.demoted`, `.kept`, `.rb_stat` | `theories/ReuseAccountingRollback.v:67`, `:74`, `:84`, `:88` |
| The rollback: the prune and truncation, then the per-position move | `.rollback` | `theories/ReuseAccountingRollback.v:96` |
| The move leaves the truth below the clock alone | `.the_rollback_keeps_the_truth_below_the_clock` | `theories/ReuseAccountingRollback.v:107` |
| **SAFETY under rollback**: `Inv` is preserved — the heart is that the status the move leaves is live exactly where the target found the position alive | `.rollback_preserves_inv` | `theories/ReuseAccountingRollback.v:138` |
| **COMPLETENESS under rollback**: with every record read exactly, neither disagreement can arise, so the move is made for exactly the positions whose true state changes and nothing is untracked | `.NoDrop`, `.rollback_preserves_exact` | `theories/ReuseAccountingRollback.v:261`, `:262` |

### The machine as a whole — `theories/ReuseAccountingMachine.v`

| item | Coq name | file:line |
|---|---|---|
| The machine: every transition, the budget-free ones, the empty arena, and reachability | `ReuseAccountingMachine.ReuseAccountingMachine.step`, `.budget_free`, `.reachable`, `.initial`, `.the_empty_arena_holds_everything` | `theories/ReuseAccountingMachine.v:55`, `:51`, `:57`, `:61`, `:64` |
| Every state the machine can reach holds the invariant, and every allocated position of it is in exactly one class | `.a_step_keeps_the_invariant`, `.every_reachable_state_holds_the_invariant`, `.every_allocated_position_of_a_reachable_state_is_in_exactly_one_class` | `theories/ReuseAccountingMachine.v:118`, `:132`, `:137` |
| A run with no budget event tracks every position, so `allocated − reusable = live` | `.a_budget_free_step_keeps_everything`, `.a_run_with_no_budget_event_tracks_every_position`, `.the_arena_identity_of_a_budget_free_run` | `theories/ReuseAccountingMachine.v:77`, `:147`, `:153` |
| **MONOTONICITY**: every checkpoint a transition leaves held was held before it or carries the number the clock stood at, so a record found needless stays needless, and an answer kept while the machine runs is at worst conservative | `.every_checkpoint_a_step_holds_was_held_or_carries_the_clock`, `.a_needless_record_stays_needless`, `.a_stale_needless_answer_is_still_true` | `theories/ReuseAccountingMachine.v:166`, `:189`, `:199` |
| A claim of a position no held checkpoint can name records nothing: it is the claim followed by the lossless prune of the record it would have written, and `Inv`, `Exact` and the empty untracked set survive it | `.claim_unrecorded`, `.an_unrecorded_claim_is_a_claim_and_a_lossless_prune`, `.an_unrecorded_claim_keeps_everything` | `theories/ReuseAccountingMachine.v:209`, `:219`, `:236` |
| A revival may leave the stretch the position spent dead unrecorded, and may leave the whole carried record unwritten: the rollback followed by a lossless prune | `.a_revival_may_omit_the_closed_gap`, `.a_revival_may_omit_the_whole_record` | `theories/ReuseAccountingMachine.v:252`, `:283` |

```coq
Theorem a_needless_record_stays_needless : forall s s' p open lf gs,
  Wf s -> ar_stat s p = SLive open (Some (lf, gs)) -> step s s' ->
  history_needless s p lf gs -> history_needless s' p lf gs.

Corollary a_stale_needless_answer_is_still_true : forall s s' p open lf gs,
  Inv s -> ar_stat s p = SLive open (Some (lf, gs)) -> step s s' ->
  ar_stat s' p = ar_stat s p -> history_needless s p lf gs ->
  ar_stat s' p = SLive open (Some (lf, gs)) /\ history_needless s' p lf gs.

Definition claim_unrecorded (s s' : ST) : Prop :=
  exists p, unprotected s p /\
    (forall c, In c (ar_held s) -> cp_len c <= p) /\
    ar_time s' = ar_time s /\ ar_len s' = ar_len s /\ ar_held s' = ar_held s /\
    (forall q, reach (ar_root s') q <-> q = p \/ reach (ar_root s) q) /\
    ar_stat s' p = SLive (ar_time s) None /\
    (forall q, q <> p -> ar_stat s' q = ar_stat s q) /\
    (forall q, ar_hist s' q = ar_hist s q).

Theorem an_unrecorded_claim_is_a_claim_and_a_lossless_prune : forall s s',
  claim_unrecorded s s' ->
  exists s0, claim Root reach s s0 /\ prune_history Root s0 s'.

Corollary an_unrecorded_claim_keeps_everything : forall s s',
  Inv s -> Exact s -> NoDrop s -> claim_unrecorded s s' ->
  Inv s' /\ Exact s' /\ NoDrop s'.

Theorem a_revival_may_omit_the_closed_gap :
  forall T s s' p e f l, Inv s -> Exact s -> NoDrop s -> rollback T s s' ->
    ar_stat s p = SDead e f l ->
    ar_stat s' p = SLive (ar_time s)
                     (Some (e_from e, e_gaps e ++ [(e_death e, ar_time s)])) ->
    (forall c, In c (ar_held s') -> p < cp_len c -> cp_seq c < e_death e) ->
    exists s'', prune_gaps Root s' s'' /\
      ar_stat s'' p = SLive (ar_time s) (Some (e_from e, e_gaps e)) /\
      Inv s'' /\ Exact s'' /\ NoDrop s''.

Theorem a_revival_may_omit_the_whole_record :
  forall T s s' p open lf gs, Inv s -> Exact s -> NoDrop s -> rollback T s s' ->
    ar_stat s' p = SLive open (Some (lf, gs)) ->
    history_needless s' p lf gs ->
    exists s'', prune_history Root s' s'' /\ ar_stat s'' p = SLive open None /\
      Inv s'' /\ Exact s'' /\ NoDrop s''.
```

### The runs that settle the rules — `theories/ReuseAccountingExamples.v`

**The two rules of the earlier design break the partition, and the unified rule
keeps it.** Both counterexamples run on one arena and one position, with a root
naming the one position its version reaches.

*Seven calls* — insert; `a` = checkpoint; remove; `b` = checkpoint;
rollback(`a`); remove; rollback(`b`) — leave the position dead at the moment the
line stands at 2, entry `(0, 2, [(1, 2)])` over the history `[0,1) ∪ [2,2)`. The
version `b` restores does not reach the position: its number 1 lies in the
recorded gap. Discarding the entry because its death lies after the target
(`old_discard`) leaves the position allocated, unreached and in none of the four
sets, with no record dropped. That gap is also the sharp case for the gap prune:
`b` is in position 0's audience and carries the number the gap holds, so the
prune refuses to drop it.

*Nine calls* — insert(1); remove(1); `u` = checkpoint; insert(2); `c1` =
checkpoint; remove(2); `c2` = checkpoint; rollback(`u`); rollback(`c2`) — leave
the position dead with entry `(1, 2, [])` over `[0,0) ∪ [1,2)`, every checkpoint
having saved the same length, so the rollback to `u` prunes none of them. The
undo of the earlier design parks the position under a window anchored at the
reuse and reaching the newest held number, `[1, 2]`, and redoes the reuse for any
target inside it — `c2`'s number 2 is, and `c2`'s root does not reach the
position, so the redo hands it back as part of a live trie that does not reach
it: again allocated, unreached, in no set, with no record dropped.

*Four calls* — `a` = checkpoint on an empty map; insert; remove; insert — leave
one position, live from the number the second insert ran at, and one held
checkpoint carrying a saved length of 0. Nothing can name the position, so its
record may go; the condition read against every held checkpoint fails for every
floor, since the only held number lies below the number the lifetime began at.
This is the separation between the two conditions, and the prune it licenses
keeps `Inv`, `Exact` and the empty untracked set.

| item | Coq name | file:line |
|---|---|---|
| The state the seven calls build, and that it holds `Inv`, `Exact` and nothing dropped | `SevenCallPartitionLeak.S7`, `.the_state_the_seven_calls_build_is_sound` | `theories/ReuseAccountingExamples.v:39`, `:51` |
| The unified rollback to `b` runs and keeps the position in the dead set, uniquely | `SevenCallPartitionLeak.the_unified_rule_keeps_the_entry`, `.the_unified_rule_keeps_the_position_in_the_dead_set` | `theories/ReuseAccountingExamples.v:84`, `:96` |
| The rule that reads the death number alone fires at that rollback, and the state it leaves has the position allocated, unreached and in no class — so it fails `Inv` | `SevenCallPartitionLeak.old_discard`, `.S7bad`, `.the_old_discard_rule_leaves_the_position_in_no_set` | `theories/ReuseAccountingExamples.v:109`, `:46`, `:110` |
| The recorded gap is needed by the audience: the checkpoint `b` can name the position and carries the number the gap holds, so the gap prune refuses to drop it | `SevenCallPartitionLeak.the_recorded_gap_is_needed_by_the_audience` | `theories/ReuseAccountingExamples.v:127` |
| The state the nine calls build, and that it holds `Inv`, `Exact` and nothing dropped | `NineCallRedoLeak.S9`, `.the_state_the_nine_calls_build_is_sound` | `theories/ReuseAccountingExamples.v:166`, `:176` |
| The unified rollback to `c2` runs and keeps the position in the dead set, uniquely | `NineCallRedoLeak.the_unified_rule_keeps_the_entry`, `.the_unified_rule_keeps_the_position_in_the_dead_set` | `theories/ReuseAccountingExamples.v:211`, `:223` |
| The redo rule — target inside the parked window, or at or above the reuse — fires at that rollback, and the state it leaves has the position allocated, unreached and in no class | `NineCallRedoLeak.old_redo`, `.old_redo_by_number`, `.S9bad`, `.the_old_redo_rule_leaves_the_position_in_no_set` | `theories/ReuseAccountingExamples.v:238`, `:239`, `:171`, `:240` |
| The state the four calls build, that it holds `Inv`, `Exact` and nothing dropped, and that its record may go for its audience while the condition over every held checkpoint refuses — with the prune firing and keeping everything | `FourCallPruneWitness.S4`, `.the_state_the_four_calls_build_is_sound`, `.the_audience_lets_the_record_go_where_every_checkpoint_would_not` | `theories/ReuseAccountingExamples.v:269`, `:272`, `:294` |

The premises of this model (each a clause of `Inv`, proved preserved by every
transition, not assumed) and the implementation invariant each encodes:

| clause | invariant it encodes | file:line |
|---|---|---|
| `Captures`: `reach (cp_root c) p <-> p < cp_len c /\ truly s p (cp_seq c)` | **the capture principle.** A checkpoint registered at a number captures the state at that number: its root is fixed then, the arena length it saved bounds the positions it can name, and the content at a position is never rewritten while a held checkpoint reaches it, because a claim takes only a free or unprotected position (`a_claimable_position_is_reached_by_no_held_version`). So what the restored root reaches is decided by the position's own history and the saved length — nothing else. It is also what makes the audience the whole audience: a checkpoint whose saved length stops at or before a position reaches it under no reading | `theories/ReuseAccounting.v:113` |
| `LiveIsReached`: `reach (ar_root s) p <-> is_live (ar_stat s p)` | **the live set is the reach of the current root.** A position is LIVE exactly while its ghost stretch is open: the allocation and the settlement of a claim open one and make the root reach the position, a death closes it and the root stops reaching it, and a rollback installs the target's root, which reaches what the target's number found alive | `theories/ReuseAccounting.v:117` |
| `Sound` | every entry in the deques and every live history was recorded from that position's own lifetime, so no number a held checkpoint carries is read dead while the position was alive there | `theories/ReuseAccounting.v:121` |
| `Exact` | no record has been dropped over the byte budget: the rule reads live only where the position truly was | `theories/ReuseAccounting.v:125` |
| `Protected` | the window recorded at a death or a demotion brackets the number of every held checkpoint reaching the position, which is what `try_reuse` tests | `theories/ReuseAccounting.v:130` |
| `Wf`: `cp_seq c < ar_time s` for every held checkpoint | **the clock is strictly above every registered number.** A registration takes the current number and advances the clock; a death, a claim and a rollback read the current number without advancing it. Without this a death could record the number a held checkpoint carries, and the entry would be read dead at a number that checkpoint reaches | `theories/ReuseAccounting.v:104` |
| `Wf`: `stat_ok` — nothing recorded lies at or beyond the clock | **a recorded gap is closed, and a recorded start is in the past.** This is what makes the audience condition monotone: the number a later registration carries is the clock's, so it lies above every recorded gap and at or above every recorded start, and an answer of "needless" computed earlier is still right for it (`the_clock_is_above_a_recorded_history`). A gap left open past the clock, or a start recorded ahead of it, would break that | `theories/ReuseAccounting.v:104` |
| `Wf`: `cp_len c <= ar_len s`, and a position at or above the length has no status and no history | a checkpoint saved a prefix of the arena as it then was; a fresh position lies beyond every earlier checkpoint's saved length, and a rollback truncates to the target's | `theories/ReuseAccounting.v:104` |

Modelling choices, and what this model does **not** carry:

- **Soundness is relative to the held checkpoints, and cannot be absolute.** A
  claim gives a position a new lifetime and a record `(claim number, [])` while
  the position's earlier lifetimes stay in the ghost history; the rule then reads
  those earlier numbers as dead. That is correct because no held checkpoint's
  number falls in them (the claim takes only an unprotected position), and it is
  why `Sound`/`Exact` are stated against the held checkpoints rather than as
  `ReuseLiveness.sound`/`.complete`, which quantify over all numbers.
- **A record is trimmed against the audience, never against a single number.**
  There is no lossless transition that lowers a dead entry's `live_from`, and none
  that drops a dead entry outright: the only lossless trim of a dead record is
  `prune_gaps`. Widening a dead entry downwards is `drop_record`'s business — a
  budget event.
- The untracked set is ghost accounting, not an action: at a rollback a position
  whose record contradicts the truth becomes DROPPED (`rb_stat`'s third branch),
  and one whose record was dropped while a held checkpoint still reached it comes
  back live with no history (`rb_stat`'s second branch). The implementation does
  nothing at those positions; the model counts them so that the partition holds
  in every state.
- A gap may be empty — a death at the number a revival read — and an empty
  stretch covers nothing, so nothing turns on it.
- A truncated position loses its ghost history: every checkpoint that could name
  it was pruned at the same rollback.
- There is no `write` transition: a write moves no resource and changes no root.
- The number of gaps is not bounded here; `prune_gaps` forgets any gap holding no
  number of the position's audience, which covers `DEAD_GAP_SLOTS` only where the
  gap it drops is such a gap. Dropping a gap that does hold one is
  `drop_history`'s business — a budget event, not a lossless prune.
- The composite moves are stated as factorisations, not as new transitions: an
  unrecorded claim, and a revival that omits the gap or the record, are exhibited
  as a transition followed by a prune. Nothing in the machine has to be extended
  to run them.

### The stretch of a run over which an answer cannot change — `theories/ReuseAccountingEpoch.v`

An answer about a record — may this history go, may this set of gaps replace the
recorded one — is read against the position's audience, so it can turn only when
the held set changes. Two transitions take a checkpoint out of the held set: a
release, and a rollback whose prune discards a checkpoint that saved a longer
prefix than the target. Every other transition leaves the held set alone or puts
one checkpoint in front of it, and the one a registration adds carries the number
the clock stands at — at or above the start of a recorded lifetime and inside no
recorded gap. So over any stretch of a run in which no checkpoint leaves the held
set and the position's own record is not replaced, both answers are the same at
both ends, in **both directions**: a record still needed stays needed, one found
needless stays needless, and reading it again yields nothing.

```coq
Definition holds_on (s s' : ST) : Prop :=
  forall c, In c (ar_held s) -> In c (ar_held s').

Lemma every_step_keeps_extends_releases_or_rolls_back : forall s s', step s s' ->
  ar_held s' = ar_held s \/ (exists c0, ar_held s' = c0 :: ar_held s) \/
  release Root s s' \/ (exists T, rollback T s s').

Theorem only_a_release_or_a_rollback_can_drop_a_checkpoint : forall s s' c,
  step s s' -> In c (ar_held s) -> ~ In c (ar_held s') ->
  release Root s s' \/ (exists T, rollback T s s').

Theorem a_rollback_drops_exactly_the_checkpoints_that_saved_a_longer_prefix :
  forall T s s' c, rollback T s s' -> In c (ar_held s) ->
    (~ In c (ar_held s') <-> cp_len T < cp_len c).

Theorem a_live_record_gets_the_same_answer_while_no_checkpoint_leaves :
  forall s s' p open lf gs, Wf s -> ar_stat s p = SLive open (Some (lf, gs)) ->
    step s s' -> holds_on s s' ->
    (history_needless s' p lf gs <-> history_needless s p lf gs).

Theorem a_set_of_gaps_gets_the_same_answer_while_no_checkpoint_leaves :
  forall s s' p ks, Wf s -> step s s' -> holds_on s s' ->
    ar_stat s' p = ar_stat s p ->
    (gaps_needless s' p ks <-> gaps_needless s p ks).

Definition within_one_release_epoch (p : nat) (s s' : ST) : Prop :=
  step s s' /\ holds_on s s' /\ ar_stat s' p = ar_stat s p.

Theorem re_examining_a_record_within_one_release_epoch_gives_the_same_answer :
  forall s s' p open lf gs, Inv s -> ar_stat s p = SLive open (Some (lf, gs)) ->
    run_within_one_release_epoch p s s' ->
    Inv s' /\ ar_stat s' p = SLive open (Some (lf, gs)) /\
    (history_needless s' p lf gs <-> history_needless s p lf gs) /\
    (forall ks, gaps_needless s' p ks <-> gaps_needless s p ks).

Corollary a_needed_record_stays_needed_and_a_needless_one_stays_needless :
  forall s s' p open lf gs, Inv s -> ar_stat s p = SLive open (Some (lf, gs)) ->
    run_within_one_release_epoch p s s' ->
    (history_needless s p lf gs -> history_needless s' p lf gs) /\
    (~ history_needless s p lf gs -> ~ history_needless s' p lf gs).

Definition counts_the_steps_that_drop_a_checkpoint (E : ST -> nat) : Prop :=
  forall s s', step s s' -> E s' = E s -> holds_on s s'.

Corollary an_unchanged_count_gives_the_same_answer : forall E s s' p open lf gs,
  counts_the_steps_that_drop_a_checkpoint E -> Inv s ->
  ar_stat s p = SLive open (Some (lf, gs)) -> run_at_one_count E p s s' ->
  ar_stat s' p = SLive open (Some (lf, gs)) /\
  (history_needless s' p lf gs <-> history_needless s p lf gs) /\
  (forall ks, gaps_needless s' p ks <-> gaps_needless s p ks).
```

| item | Coq name | file:line |
|---|---|---|
| No checkpoint leaves the held set; the shape every transition leaves it in | `ReuseAccountingEpoch.ReuseAccountingEpoch.holds_on`, `.every_step_keeps_extends_releases_or_rolls_back`, `.a_step_that_only_keeps_or_extends_the_held_set_holds_on` | `theories/ReuseAccountingEpoch.v:48`, `:52`, `:78` |
| **THE TWO STEPS THAT MATTER** only a release or a rollback can take a checkpoint out; a rollback takes out exactly the checkpoints that saved a longer prefix than its target, so one that meets none takes out nothing, as does a release that gives up nothing | `.only_a_release_or_a_rollback_can_drop_a_checkpoint`, `.a_rollback_drops_exactly_the_checkpoints_that_saved_a_longer_prefix`, `.a_rollback_that_discards_no_checkpoint_keeps_the_held_set`, `.a_release_that_gives_up_no_checkpoint_keeps_the_held_set` | `theories/ReuseAccountingEpoch.v:69`, `:85`, `:92`, `:97` |
| **INVARIANCE (one step, both directions)** the answer about a live position's record, and the answer about a set of gaps offered in place of the recorded ones, are unchanged by any step that takes no checkpoint out — the clock lies in no recorded gap | `.the_clock_lies_in_no_recorded_gap`, `.a_live_record_gets_the_same_answer_while_no_checkpoint_leaves`, `.a_set_of_gaps_gets_the_same_answer_while_no_checkpoint_leaves` | `theories/ReuseAccountingEpoch.v:104`, `:111`, `:124` |
| **INVARIANCE (a stretch of a run)** over a stretch on which no checkpoint leaves and the record is not replaced, the record stands and both answers are unchanged, so a needed record stays needed and a needless one stays needless | `.within_one_release_epoch`, `.run_within_one_release_epoch`, `.re_examining_a_record_within_one_release_epoch_gives_the_same_answer`, `.a_needed_record_stays_needed_and_a_needless_one_stays_needless` | `theories/ReuseAccountingEpoch.v:141`, `:143`, `:149`, `:170` |
| The record a claim writes and the record a revival writes are covered from the moment they are written | `.the_record_a_claim_writes_gets_the_same_answer_to_the_end_of_the_stretch`, `.the_record_a_revival_writes_gets_the_same_answer_to_the_end_of_the_stretch` | `theories/ReuseAccountingEpoch.v:183`, `:199` |
| **THE FORM THE BOOKKEEPING USES** a number beside the arena that changes at every step taking a checkpoint out; if it has not changed since a record was last read, reading it again gives the same answer | `.counts_the_steps_that_drop_a_checkpoint`, `.run_at_one_count`, `.a_run_at_one_count_is_a_run_within_one_release_epoch`, `.an_unchanged_count_gives_the_same_answer` | `theories/ReuseAccountingEpoch.v:219`, `:221`, `:227`, `:237` |

The invariance of the answer about a history needs no hypothesis that the step
leaves the position's record alone: `history_needless s p lf gs` reads the held
set, the position and the pair it is handed, and nothing else. The hypothesis
`ar_stat s' p = ar_stat s p` is there to keep that pair the record stored at the
position — and for the answer about gaps, which does read the recorded set. The
result needs neither `Exact` nor an empty untracked set, so it holds in runs that
have already given records up.

### A protection window wider than the computed one — `theories/ReuseAccountingWideWindow.v`

The window a death records has to bracket the number of every checkpoint that can
name the position; where its lower end sits below those numbers is free. Clamping
it to the number the ending lifetime began at is one choice, and a lower end
below that number is another. A window is admitted here as soon as its two ends
bracket the audience, with no lower bound on its lower end.

Such a window is the clamped one moved outwards, and moving a recorded window
outwards changes nothing but the window: the numbers the entry is read live at
are the entry's own, so the truth, the reading, `Sound` and `Exact` are all
untouched, and the bracketing the invariant demands only gets easier. What a
wider window does is withhold — a position the wider window offers for reuse was
already on offer under the clamped one.

```coq
Definition death_window_with_no_floor (s : ST) (p f l : nat) : Prop :=
  (forall c, In c (ar_held s) -> p < cp_len c ->
     from_of (ar_stat s p) <= cp_seq c -> f <= cp_seq c) /\
  (forall c, In c (ar_held s) -> p < cp_len c -> cp_seq c <= l).

Definition widen_window (s s' : ST) : Prop :=
  exists p e f l f' l', ar_stat s p = SDead e f l /\ f' <= f /\ l <= l' /\
    touch p (SDead e f' l') s s'.

Definition die_with_no_floor (s s' : ST) : Prop :=
  exists p open rec, ar_stat s p = SLive open rec /\
    ar_time s' = ar_time s /\ ar_len s' = ar_len s /\ ar_held s' = ar_held s /\
    (forall q, reach (ar_root s') q <-> q <> p /\ reach (ar_root s) q) /\
    ar_hist s' p = ar_hist s p ++ [(open, ar_time s)] /\
    (forall q, q <> p -> ar_hist s' q = ar_hist s q) /\
    (forall q, q <> p -> ar_stat s' q = ar_stat s q) /\
    (dies_free Root s p /\ ar_stat s' p = SFree
     \/ exists f l, death_window_with_no_floor s p f l /\
          ar_stat s' p = SDead {| e_from := from_of (ar_stat s p);
                                  e_death := ar_time s;
                                  e_gaps := gaps_of (ar_stat s p) |} f l).

Theorem every_death_is_a_death_with_no_floor : forall s s',
  die s s' -> die_with_no_floor s s'.

Theorem a_death_with_no_floor_is_a_death_and_a_widening : forall s s',
  die_with_no_floor s s' ->
  die s s' \/ exists s0, die s s0 /\ widen_window s0 s'.

Corollary a_death_with_no_floor_keeps_the_invariant : forall s s',
  Inv s -> die_with_no_floor s s' -> Inv s'.

Corollary a_death_with_no_floor_keeps_the_exact_reading : forall s s',
  Inv s -> Exact s -> die_with_no_floor s s' -> Exact s'.

Theorem a_position_a_wider_window_offers_was_offered_before : forall s s' p,
  widen_window s s' -> unprotected s' p -> unprotected s p.
```

| item | Coq name | file:line |
|---|---|---|
| A window whose ends bracket the audience, with no lower bound on its lower end; the computed window is one of these, and clamping the lower end of one gives the computed window | `ReuseAccountingWideWindow.ReuseAccountingWideWindow.death_window_with_no_floor`, `.the_clamped_window_is_a_window_with_no_floor`, `.clamping_the_lower_end_gives_the_computed_window` | `theories/ReuseAccountingWideWindow.v:47`, `:52`, `:57` |
| Moving a recorded window outwards, and that it keeps the invariant and the exact reading — the bracketing the invariant demands only gets easier | `.widen_window`, `.a_wider_window_brackets_every_held_version_the_narrow_one_did`, `.widen_window_preserves_inv`, `.widen_window_preserves_exact` | `theories/ReuseAccountingWideWindow.v:66`, `:70`, `:77`, `:118` |
| **A WIDER WINDOW ONLY WITHHOLDS** a position the wider window leaves free of its audience was free of it under the narrower one | `.a_position_a_wider_window_offers_was_offered_before` | `theories/ReuseAccountingWideWindow.v:133` |
| The death under such a window: every death the bookkeeping records is one, and one is a death the bookkeeping records with its window then moved outwards | `.die_with_no_floor`, `.every_death_is_a_death_with_no_floor`, `.a_death_with_no_floor_is_a_death_and_a_widening` | `theories/ReuseAccountingWideWindow.v:150`, `:163`, `:174` |
| **SAFETY** it keeps the invariant and the exact reading; the clamped death is the special case, so the earlier preservation statements are this one read at a window that needs no moving | `.a_death_with_no_floor_keeps_the_invariant`, `.a_death_with_no_floor_keeps_the_exact_reading`, `.the_clamped_death_keeps_the_invariant`, `.the_clamped_death_keeps_the_exact_reading` | `theories/ReuseAccountingWideWindow.v:208`, `:216`, `:226`, `:231` |

`ReuseAccountingSteps.death_window` and `ReuseAccountingLifecycle.die_preserves_inv`
are unchanged; `the_clamped_death_keeps_the_invariant` and
`the_clamped_death_keeps_the_exact_reading` re-derive them from the wider form,
so nothing that held of the clamped death is given up.

### Giving up the stretches a dead entry records — `theories/ReuseAccountingDeadGaps.v`

Under a ceiling on the bytes the bookkeeping may hold, the stretches a dead
entry records can be refused while the entry itself — its start, its death and
its window — is kept. The entry is then read live at every number inside its own
stretch, including the numbers the refused stretches held. That only widens the
reading, so `Sound` survives and the position stays in the dead set. What it
costs is `Exact`: a held checkpoint whose number a refused stretch held now reads
the position live although no version fixed at that number reaches it, and the
next rollback to that checkpoint finds record and truth disagreeing and untracks
the position. So it belongs with the transitions paid for in positions.

```coq
Definition drop_gaps_of_dead (s s' : ST) : Prop :=
  exists p e f l gs, ar_stat s p = SDead e f l /\ incl gs (e_gaps e) /\
    touch p (regaps (ar_stat s p) gs) s s'.

Theorem the_drop_only_widens_what_reads_live : forall s s' p gs,
  incl gs (gaps_of (ar_stat s p)) -> touch p (regaps (ar_stat s p) gs) s s' ->
  forall q t, reads s q t -> reads s' q t.

Theorem drop_gaps_of_dead_preserves_inv : forall s s',
  Inv s -> drop_gaps_of_dead s s' -> Inv s'.

Definition machine_step (s s' : ST) : Prop :=
  ReuseAccountingMachine.step Root reach s s' \/ drop_gaps_of_dead s s' \/
  ReuseAccountingWideWindow.die_with_no_floor Root reach s s'.

Theorem a_machine_step_keeps_the_invariant : forall s s',
  Inv s -> machine_step s s' -> Inv s'.
```

| item | Coq name | file:line |
|---|---|---|
| The transition, the entry it leaves, and that the position stays in the dead set | `ReuseAccountingDeadGaps.ReuseAccountingDeadGaps.drop_gaps_of_dead`, `.the_entry_the_drop_leaves`, `.the_drop_keeps_the_position_in_the_dead_set` | `theories/ReuseAccountingDeadGaps.v:54`, `:58`, `:65` |
| **SAFETY** it only widens what reads live, so the invariant survives | `.the_drop_only_widens_what_reads_live`, `.drop_gaps_of_dead_preserves_inv` | `theories/ReuseAccountingDeadGaps.v:72`, `:81` |
| The machine read with this transition and with a death whose window was never clamped: every earlier transition is one of its transitions, every earlier run one of its runs, and the invariant and the partition hold in every state it reaches | `.machine_step`, `.every_step_is_a_machine_step`, `.a_machine_step_keeps_the_invariant`, `.every_state_a_step_reaches_this_machine_reaches`, `.every_state_this_machine_reaches_holds_the_invariant`, `.every_allocated_position_this_machine_reaches_is_in_exactly_one_class` | `theories/ReuseAccountingDeadGaps.v:100`, `:103`, `:106`, `:113`, `:120`, `:128` |
| **THE COST** on the seven-call arena: the entry and the invariant survive the drop and the reading only widens, the exact reading does not survive it, and the rollback to the checkpoint whose number the refused stretch held untracks the position — where with the stretch kept the same rollback leaves it dead | `TheStretchOfADeadEntryGivenUp.the_drop_of_the_recorded_stretch`, `.the_drop_keeps_the_entry_and_the_invariant`, `.the_drop_breaks_the_exact_reading`, `.the_rollback_that_follows_the_drop`, `.the_drop_costs_the_position_at_the_next_rollback` | `theories/ReuseAccountingDeadGaps.v:170`, `:179`, `:198`, `:209`, `:222` |

The run is the seven-call one: insert; `a` = checkpoint; remove; `b` =
checkpoint; rollback(`a`); remove; rollback(`b`), which leaves the position dead
at the moment the line stands at 2 with entry `(0, 2, [(1, 2)])` over the history
`[0,1) ∪ [2,2)`. The checkpoint `b` saved a prefix that passes the position and
carries the number 1, which that stretch holds: the stretch is exactly what tells
the rule that `b`'s version does not reach the position.

### The position taken out of the sets it can be handed out from — `theories/ReuseAccountingClaimed.v`

Handing a position over is three moves, not one. The position is TAKEN: it leaves
the free list and the dead deque, so nothing else can be given it, while nothing
yet reaches it. Then either it is SETTLED — the content is built and the live
trie takes it over — or it is RESTORED: the content is abandoned and the position
goes back to the set it came from, exactly as it was. Between the take and its
answer the position is in none of the four sets the arena reports, so the state
of the arena is the state of the bookkeeping together with the positions
currently taken, and its classes are five: `allocated = live + dead + free +
taken + untracked`.

The obligation this puts on the implementation is that the take is always
answered, and that nothing of the arena runs in between — in particular nothing
whose failure could carry control away and leave the answer unmade. A position
left taken is a position the arena has lost for the rest of the run: allocated,
reached by nothing, on no list it hands out from, and not counted as untracked.

```coq
Record cstate (Root : Type) := {
  c_base : state Root; c_marks : nat -> bool }.

Definition taken (cs : CST) (p : nat) : Prop := c_marks cs p = true.
Definition nothing_is_taken (cs : CST) : Prop := forall p, c_marks cs p = false.

Definition in_class_with_taken (cs : CST) (p : nat) (k : class_with_taken) : Prop :=
  match k with
  | KLive => reach (ar_root (c_base cs)) p
  | KDead => (exists e f l, ar_stat (c_base cs) p = SDead e f l) /\ ~ taken cs p
  | KFree => ar_stat (c_base cs) p = SFree /\ ~ taken cs p
  | KTaken => taken cs p
  | KDropped => ar_stat (c_base cs) p = SDropped
  end.

Definition CInv (cs : CST) : Prop :=
  Inv (c_base cs) /\ forall p, taken cs p -> unprotected (c_base cs) p.

Definition take_at (p : nat) (cs cs' : CST) : Prop :=
  unprotected (c_base cs) p /\ c_marks cs p = false /\
  c_base cs' = c_base cs /\ c_marks cs' p = true /\
  (forall q, q <> p -> c_marks cs' q = c_marks cs q).

Definition restore_at (p : nat) (cs cs' : CST) : Prop :=
  c_marks cs p = true /\ c_base cs' = c_base cs /\ c_marks cs' p = false /\
  (forall q, q <> p -> c_marks cs' q = c_marks cs q).

Definition settle (p : nat) (cs cs' : CST) : Prop :=
  c_marks cs p = true /\ settle_at p (c_base cs) (c_base cs') /\
  c_marks cs' p = false /\ (forall q, q <> p -> c_marks cs' q = c_marks cs q).

Definition cstep (cs cs' : CST) : Prop :=
  (exists p, take_at p cs cs') \/ (exists p, settle p cs cs') \/
  (exists p, restore_at p cs cs') \/
  (nothing_is_taken cs /\
   ReuseAccountingMachine.step Root reach (c_base cs) (c_base cs') /\
   (forall q, c_marks cs' q = c_marks cs q)).

Theorem a_step_keeps_the_invariant : forall cs cs', CInv cs -> cstep cs cs' ->
  CInv cs'.

Theorem every_allocated_position_is_in_exactly_one_of_the_five_classes :
  forall cs p, CInv cs -> p < ar_len (c_base cs) ->
    exists k, in_class_with_taken cs p k /\
      forall k', in_class_with_taken cs p k' -> k' = k.

Theorem a_taken_position_is_in_no_class_the_arena_reports : forall cs p,
  CInv cs -> taken cs p ->
  p < ar_len (c_base cs) /\ in_class_with_taken cs p KTaken /\
  (forall k, k <> KTaken -> ~ in_class_with_taken cs p k).

Theorem only_a_settlement_or_a_restoration_may_run_while_a_position_is_taken :
  forall cs cs', something_is_taken cs -> cstep cs cs' ->
  (exists p, take_at p cs cs') \/ (exists p, settle p cs cs') \/
  (exists p, restore_at p cs cs').

Theorem the_arena_reports_every_allocated_position_exactly_while_nothing_is_taken :
  forall cs, CInv cs ->
  ((forall p, p < ar_len (c_base cs) ->
      exists k, k <> KTaken /\ in_class_with_taken cs p k /\
        forall k', in_class_with_taken cs p k' -> k' = k)
   <-> nothing_is_taken cs).

Theorem the_allocated_positions_are_the_five_counts : forall cs,
  ar_len (c_base cs) = ccnt cs KLive + ccnt cs KDead + ccnt cs KFree +
                       ccnt cs KTaken + ccnt cs KDropped.

Theorem a_taken_position_is_missing_from_the_four_counts : forall cs p,
  CInv cs -> taken cs p ->
  ccnt cs KLive + ccnt cs KDead + ccnt cs KFree + ccnt cs KDropped <
    ar_len (c_base cs).
```

| item | Coq name | file:line |
|---|---|---|
| The state of the arena: the bookkeeping together with the positions currently taken | `ReuseAccountingClaimed.cstate`, `ReuseAccountingClaimed.ReuseAccountingClaimed.taken`, `.nothing_is_taken`, `.something_is_taken` | `theories/ReuseAccountingClaimed.v:38`, `:51`, `:52`, `:53` |
| The five classes, and how the four of the bookkeeping sit inside them | `.class_with_taken`, `.in_class_with_taken`, `.four_of`, `.five_of`, `.the_four_classes_name_themselves`, `.a_class_the_arena_reports_is_one_of_the_four`, `.an_untaken_position_keeps_its_class` | `theories/ReuseAccountingClaimed.v:56`, `:58`, `:66`, `:71`, `:75`, `:78`, `:82` |
| The invariant: the bookkeeping holds its own, and every position currently taken was one the arena could have handed out | `.CInv`, `.a_taken_position_is_allocated` | `theories/ReuseAccountingClaimed.v:94`, `:96` |
| **THE LOST POSITION** a taken position is allocated and in none of the four classes the arena reports | `.a_taken_position_is_in_no_class_the_arena_reports` | `theories/ReuseAccountingClaimed.v:102` |
| **COMPLETENESS WITH FIVE CLASSES** every allocated position is in exactly one of live, dead, free, taken, untracked | `.every_allocated_position_is_in_exactly_one_of_the_five_classes` | `theories/ReuseAccountingClaimed.v:117` |
| … as a count: the allocated positions are the five counts, the count names the class it counts, and with nothing taken the four counts of the bookkeeping add up | `.class_with_taken_eqb`, `.class5_of`, `.ccnt`, `.the_count_names_the_class`, `.the_five_classes_split_a_list`, `.the_allocated_positions_are_the_five_counts`, `.while_nothing_is_taken_the_four_counts_add_up` | `theories/ReuseAccountingClaimed.v:149`, `:154`, `:156`, `:159`, `:172`, `:183`, `:194` |
| **THE MISSING POSITION AS A NUMBER** with a position taken, the four counts of the bookkeeping fall short of the allocated positions | `.no_class_of_the_bookkeeping_is_the_taken_one`, `.a_filter_that_keeps_something_is_nonempty`, `.a_taken_position_is_missing_from_the_four_counts` | `theories/ReuseAccountingClaimed.v:190`, `:204`, `:212` |
| The three moves — the take, the settlement (the claim the bookkeeping makes), the restoration — and that a settlement leaves the other taken positions on offer | `.settle_at`, `.a_settlement_is_the_claim_the_bookkeeping_makes`, `.a_settlement_leaves_the_other_taken_positions_on_offer`, `.take_at`, `.restore_at`, `.settle` | `theories/ReuseAccountingClaimed.v:226`, `:233`, `:236`, `:244`, `:249`, `:253` |
| **SAFETY** the arena moves only while nothing is taken, and the invariant holds in every state reached | `.cstep`, `.creachable`, `.a_step_keeps_the_invariant`, `.every_state_this_machine_reaches_holds_the_invariant` | `theories/ReuseAccountingClaimed.v:257`, `:263`, `:269`, `:293` |
| **THE OBLIGATION** while a position is taken the only moves left are its settlement and its restoration; and the arena reports every allocated position exactly while nothing is taken | `.only_a_settlement_or_a_restoration_may_run_while_a_position_is_taken`, `.the_arena_reports_every_allocated_position_exactly_while_nothing_is_taken` | `theories/ReuseAccountingClaimed.v:301`, `:309` |
| **THE RUN THAT LOSES A POSITION** three public calls — insert; remove; and the start of a second insert that takes the freed position — reach a state where the position is allocated, reached by nothing, in none of the four reported classes, and in the taken one; making the answer puts it back on the free list it came from | `TheAnswerToATakeThatIsNeverMade.the_insert`, `.the_remove`, `.the_start_of_the_second_insert`, `.the_answer_that_puts_it_back`, `.the_run`, `.a_take_whose_answer_is_never_made_loses_the_position` | `theories/ReuseAccountingClaimed.v:361`, `:368`, `:378`, `:382`, `:395`, `:401` |

Two things the invariant does not forbid, and the implementation must: a position
may be taken while another is already taken, and the bookkeeping's own claim
(`ReuseAccountingSteps.claim`) may be made at a position that is taken, since its
only guard is that the position be free of its audience — which staying in the
base status keeps true. Taking a position twice is ruled out by `take_at`'s
`c_marks cs p = false`; the second is ruled out only by the rule that the arena
moves only while nothing is taken.

### Status of the older reuse theories

| theory | status |
|---|---|
| `Arena.v`, `Registry.v` | **true and used.** Lemma 0 and Theorem 2 are about truncation and the registry alone; nothing in reuse touches them. `Registry.newest_first` (the chain) holds with reuse |
| `Frontier.v` | **true, but its hypothesis is not the code's.** `respects_frontier` — every write lands at or above the front — is **false** once a position below the front is reused, so `rollback_restores_prefix` does not apply verbatim: a rollback does not restore the prefix byte for byte. What survives is observation equivalence: a held version sees the same contents, which is `ReuseWindow.window_rule_preserves_every_held_version` together with `ReuseAccounting.a_claimable_position_is_reached_by_no_held_version`. Read "saved length ⇒ restored content" as "saved length bounds the positions the version can name", which is the `cp_len` half of `Captures` |
| `Reuse.v`, `ReuseLifetimes.v` | **true of one lifetime, kept as a record of an intermediate model of the whole history.** `lifetime = {lt_alloc; lt_death}` and `ordered_history` describe a content's single stretch; a second stretch opened by a revival is outside the model. `dead_block_unreferenced` — "created at or after the recorded death ⇒ does not reach" — holds only for the latest death; `ReuseAccounting.Captures` replaces it and is preserved by every transition |
| `ReuseWindow.v` | **true, and the window keeps a role: it is the PROTECTION set, not the liveness rule.** The window rule answers "may this position be handed out now"; which rollback targets read it live is `ReuseLiveness.rule_live`. `death_ends_every_reference` and `history_ordered` are line readings assumed as section hypotheses; `ReuseAccounting.Protected` is the same protection statement, carried as an invariant rather than assumed. Its window is read against every held checkpoint; the shipped one is read against the position's audience at both ends (`ReuseAccountingSteps.death_window`), with the wider reading kept as `death_window_everywhere` and shown to imply it |
| `ReuseInventory.v` | **invariant true and reused; one transition superseded.** `Inv_wrt` is tree-agnostic and is the ancestor of `Protected` and of the free/dead clauses. `rollback_prune`'s dead characterization (`d_death d <= cp_seq T`) is the discarding rule the seven-call history refutes; the replacement is `ReuseLiveness.prune_by_the_rule`, and in the shipped machine `ReuseAccountingRollback.rb_stat`. `death_after_target` ("which therefore held it live") is true only of positions the prune truncates |
| `ReuseInventoryUndo.v` | **the rule of an intermediate design, kept as a record; not the shipped one.** The undone set, the flagged journal records and `redo` (fire at `j_seq j <= target`, or for a target inside the parked window) are superseded: a parked position is a dead position with `live_from` at the reuse, and a redo is an ordinary revival by the liveness rule. `NineCallRedoLeak` is the counterexample to that rule's completeness. What survives is `a_claim_takes_a_position_no_held_version_reaches` and the shape of the window argument |
| `ReuseLiveness.v` | **true and central.** `stretch`, `alive`, `alive_open`, `rule_live`, `sound`, `complete`, the revival lemma and `SevenCallLeak` are reused directly. Its `hist` is static and `every_dead_entry_is_sound_and_current` is a hypothesis; the accounting theories make the history dynamic and prove that hypothesis as an invariant (`Sound`, and `the_rule_reads_live_every_held_checkpoint_that_reaches_a_dead_position`). Its `sound`/`complete` are absolute; the shipped mechanism holds them only against the checkpoints that can name the position |
| `Journal.v`, `JournalExamples.v`, `Budget.v` | **true; the journal they model is the reuse journal the shipped mechanism removes.** The budget statements still apply to the tables that remain (`live_history`, `dead_gaps`), and the event they model is `drop_record`/`drop_history` here |

Which hypotheses of `ReuseLiveness.v` are discharged where:

| hypothesis of `ReuseLiveness.v` | discharged as |
|---|---|
| `every_dead_entry_is_sound_and_current` (`theories/ReuseLiveness.v:336`) | the `Sound` clause of `ReuseAccounting.Inv` (`theories/ReuseAccounting.v:121`), proved preserved by every transition in `ReuseAccountingLifecycle.v`, `ReuseAccountingPrune.v` and `ReuseAccountingRollback.v`; its conclusion for a prune is `the_rule_reads_live_every_held_checkpoint_that_reaches_a_dead_position` (`theories/ReuseAccounting.v:173`) |
| `the_recorded_death_is_the_entry_death` (`theories/ReuseLiveness.v:338`) | by construction: a death writes `e_death := ar_time s` into the entry it records, and the window and the entry are one object (`ReuseAccountingSteps.die`, `theories/ReuseAccountingSteps.v:112`) |
| the capture premise on `reach` (`theories/ReuseLiveness.v:313`, `:320`) | the `Captures` clause of `ReuseAccounting.Inv` (`theories/ReuseAccounting.v:113`), likewise preserved by every transition |
| `hist` static, `rec` fixed per position (`Section` variables) | the `ar_stat`/`ar_hist` fields of `ReuseAccounting.state` (`theories/ReuseAccounting.v:84`), which every transition moves |


## Block reuse: every regime of the accounting machine, and the shortest run into each

A **regime** is one branch of one transition: the transitions of the accounting
machine are split by every guard that changes what the bookkeeping does, and each
combination of those guards gets a name. The list is read off the transitions
themselves rather than off intuition — a registration by whether anything is held
already; a release by where the released checkpoint stands in the line; a claim by
what the reused position was and by whether anything can read the record the claim
writes; a death by whether the dying position carried a record and by whether
anything can still see the lifetime that ends; each of the two trims by whether
the condition read against the checkpoints that can name the position is weaker
than the condition read against every held checkpoint; a rollback by where its
target stands in the line, by whether a newer checkpoint that saved a prefix of
the same length survives it, and — position by position — by the four ways the
truth and the record can meet, each with its own outcome. Forty-nine regimes come
out of that split. Forty-five are reached by a run from the empty arena, and four
are proved unreachable.

Runs are counted in **machine steps**, and public calls are a different count: a
checkpoint is one step, an insert that allocates is one step, an insert that
reuses is a claim and — where the record it writes can be read by nobody — the
trim that follows it, a remove is one step, a rollback is one step whatever it
moves, and each budget refusal is a step of its own inside the call that ran out
of room. The deepest run any regime needs is eight steps, so a search over runs of
eight steps enters every regime there is
(`ReuseAccountingRegimeBounds.ReuseAccountingRegimeBounds.every_regime_is_reached_within_eight_steps_or_by_no_run`).

The development is five files: the runs and what a run has to pay for, the regime
list with the combinations that cannot occur, the runs for the lifecycle regimes,
the runs for the rollback regimes, and the bounds.

### Building runs, and what a run pays for — `theories/ReuseAccountingRegimes.v`

| item | Coq name | file:line |
|---|---|---|
| A version read as the set of positions it reaches, so a whole run can be written down | `ReuseAccountingRegimes.Ver`, `.sees`, `.upd`, `.upd_in`, `.upd_out` | `theories/ReuseAccountingRegimes.v:33`, `:34`, `:36`, `:40`, `:45` |
| Each transition as a state constructor, with the side conditions that make the constructed state its target | `.s_register`, `.s_release`, `.s_fresh`, `.s_claim`, `.s_die`, `.s_touch`, `.s_rollback` (with `.register_holds` … `.rollback_holds`) | `theories/ReuseAccountingRegimes.v:77`–`:102` (`:110`–`:165`) |
| … and each as a step of the machine | `.as_register`, `.as_release`, `.as_fresh`, `.as_claim`, `.as_die_free`, `.as_die_dead`, `.as_prune_gaps`, `.as_prune_history`, `.as_rollback`, `.as_drop_record`, `.as_drop_history` | `theories/ReuseAccountingRegimes.v:180`–`:227` |
| Runs of a counted length from the empty arena, and the invariant along every one of them | `.reaches_in`, `.reaches_in_reachable`, `.the_invariant_holds_along_every_run` | `theories/ReuseAccountingRegimes.v:233`, `:236`, `:241` |
| **LOWER BOUND** the clock and the length of the arena each advance by one at most once per step, and a position outside the live trie costs a step of its own | `.weight`, `.has_reusable`, `.the_run_pays_for_the_clock_the_length_and_a_reusable_position`, `.the_clock_and_the_length_are_paid_for` | `theories/ReuseAccountingRegimes.v:248`, `:249`, `:253`, `:286` |
| **LOWER BOUND** a recorded stretch costs five steps: the position allocated, a checkpoint registered over it, the position out of the live trie, the clock advanced past that departure, and a rollback bringing it back | `.has_open_gap`, `.a_recorded_stretch_costs_five_steps` | `theories/ReuseAccountingRegimes.v:293`, `:299` |

### The regimes, and the combinations that cannot occur — `theories/ReuseAccountingRegimeList.v`

| item | Coq name | file:line |
|---|---|---|
| The forty-nine regimes, and what it means for a step to exhibit one | `ReuseAccountingRegimeList.regime`, `.enters` | `theories/ReuseAccountingRegimeList.v:37`, `:88` |
| A registration carries the newest number, so it never lands below a held one | `.regime_RegisterNotNewest_is_unreachable` | `theories/ReuseAccountingRegimeList.v:251` |
| A target no held checkpoint follows has no newer checkpoint to survive it | `.regime_RollbackNewestWithSibling_is_unreachable` | `theories/ReuseAccountingRegimeList.v:257` |
| A live position carrying no record is never parked as dead nor handed back as free: the rule reads such a position live at every number, so a rollback either leaves it alone or untracks it | `.regime_DemotedWithoutRecord_is_unreachable` | `theories/ReuseAccountingRegimeList.v:264` |
| The two moves that read a position against the truth need a record to have been given up first | `.regime_RevivedDroppedPosition_needs_a_dropped_record`, `.regime_UntrackedByDroppedHistory_needs_a_dropped_history` | `theories/ReuseAccountingRegimeList.v:280`, `:284` |
| Entering a regime within a bound, and a longer bound is still a bound | `.entered_within`, `.a_longer_bound_is_still_a_bound` | `theories/ReuseAccountingRegimeList.v:301`, `:304` |

### The bounds and the unreachable regimes — `theories/ReuseAccountingRegimeBounds.v`

| item | Coq name | file:line |
|---|---|---|
| Two checkpoints cost two steps, so a rollback that leaves a newer checkpoint of the same saved length standing needs three | `.a_second_checkpoint_costs_two_steps`, `.regime_RollbackOldestWithSibling_needs_at_least`, `.regime_RollbackMiddleWithSibling_needs_at_least` | `theories/ReuseAccountingRegimeBounds.v:41`, `:47`, `:54` |
| The revival that records a stretch needs five steps; a move that reads a number inside a stretch already recorded needs six | `.regime_RevivedWithRecordAndStretch_needs_at_least`, `.regime_KeptTargetInsideStretch_needs_at_least`, `.regime_DemotedByStretch_needs_at_least` | `theories/ReuseAccountingRegimeBounds.v:63`, `:72`, `:80` |
| **EVERY RUN** a held checkpoint whose saved length stops at or before a position carries a number below every stretch that position's record holds | `.status_predates`, `.ShortHeldPredates`, `.every_run_keeps_the_short_held_checkpoints_behind` | `theories/ReuseAccountingRegimeBounds.v:90`, `:93`, `:136` |
| … so no checkpoint outside a position's audience ever falls inside a stretch it records, and the stretch trim's two conditions are one condition | `.no_checkpoint_outside_the_audience_lies_in_a_recorded_stretch`, `.the_two_gap_conditions_agree_along_every_run` | `theories/ReuseAccountingRegimeBounds.v:201`, `:208` |
| … and the stretch trim never fires where the condition read against every held checkpoint would refuse | `.regime_PruneGapsAudienceOnly_is_unreachable` | `theories/ReuseAccountingRegimeBounds.v:216` |
| The other three unreachable regimes, along any run | `.regime_RegisterNotNewest_is_unreachable`, `.regime_RollbackNewestWithSibling_is_unreachable`, `.regime_DemotedWithoutRecord_is_unreachable` | `theories/ReuseAccountingRegimeBounds.v:222`, `:227`, `:232` |
| The two regimes a run reaches only after a budget refusal | `.regime_RevivedDroppedPosition_needs_a_budget_event`, `.regime_UntrackedByDroppedHistory_needs_a_budget_event` | `theories/ReuseAccountingRegimeBounds.v:238`, `:244` |
| **COMPLETENESS** every regime is entered by a run of eight steps at most, or by no run at all | `.every_regime_is_reached_within_eight_steps_or_by_no_run` | `theories/ReuseAccountingRegimeBounds.v:259` |

### The table of regimes

The runs are written as public calls; `checkpoint a` names the checkpoint the call
registers, `rollback(a)` and `release(a)` name it again. "+ refusal" is a budget
refusal taken inside the call before it, and "+ trim" a trim taken inside the call
before it — each of those is a machine step, which is why the step count can
exceed the number of calls. The witnesses are the `needs_at_most` statements of
`theories/ReuseAccountingRegimeRuns.v` and `theories/ReuseAccountingRegimeRollback.v`;
the bounds are the `needs_at_least` statements of `theories/ReuseAccountingRegimeBounds.v`.

| regime | reached | shortest run found | steps | no run shorter than | behaviour |
|---|---|---|---|---|---|
| `RegisterFirst` | yes | `checkpoint a` on an empty map | 1 | — | a first held checkpoint |
| `RegisterNewest` | yes | `checkpoint a; checkpoint b` | 2 | — | a checkpoint above those held |
| `RegisterNotNewest` | **no** — a registration carries the number the clock stands at and every held checkpoint carries a smaller one | — | — | — | — |
| `ReleaseOldest` | yes | `checkpoint a; checkpoint b; release(a)` | 3 | — | ReleaseOldest |
| `ReleaseMiddle` | yes | `checkpoint a; checkpoint b; checkpoint c; release(b)` | 4 | — | ReleaseMiddle |
| `ReleaseNewest` | yes | `checkpoint a; checkpoint b; release(b)` | 3 | — | ReleaseNewest |
| `ReleaseAll` | yes | `checkpoint a; release(a)` | 2 | — | the last held checkpoint released |
| `FreshPosition` | yes | `insert` | 1 | — | a position allocated past the arena |
| `ClaimFromFreeList` | yes | `insert; remove; insert` | 3 | — | ClaimFromFreeList |
| `ClaimFromDeadDequeExpired` | yes | `insert; checkpoint a; remove; checkpoint b; release(a); insert` | 6 | — | ClaimFromDeadDeque |
| `ClaimFromDeadDequeNoAudience` | yes | `checkpoint a` on an empty map`; insert; remove; insert` | 4 | — | ClaimFromDeadDeque, the window read by nobody |
| `SettleRecorded` | yes | `insert; remove; checkpoint a; insert` | 4 | — | SettleRecorded |
| `SettleSkippedNoAudience` | yes | `checkpoint a` on an empty map`; insert; remove; insert` | 4 | — | SettleSkippedNoAudience |
| `SettleNoCheckpointHeld` | yes | `insert; remove; insert` | 3 | — | SettleNoCheckpointHeld |
| `DiesFreeNoRecord` | yes | `insert; remove` | 2 | — | DiesFreeNoRecord |
| `DiesFreeWithRecord` | yes | `insert; remove; insert; remove` | 4 | — | DiesFreeWithRecord |
| `DiesProtectedNoRecord` | yes | `insert; checkpoint a; remove` | 3 | — | DiesProtectedNoRecord |
| `DiesProtectedWithRecord` | yes | `insert; remove; insert; checkpoint a; remove` | 5 | — | DiesProtectedWithRecord |
| `DiesProtectedWhileFreeEligible` | yes | `checkpoint a` on an empty map`; insert; remove` | 3 | — | none: the transition permits parking a position under a window although the free branch is open |
| `PruneHistoryAudienceOnly` | yes | `checkpoint a` on an empty map`; insert; remove; insert` + trim | 5 | — | the record trim, where the condition read against every held checkpoint refuses |
| `PruneHistoryBoth` | yes | `insert; remove; insert` + trim | 4 | — | the record trim, both conditions holding |
| `PruneGapsAudienceOnly` | **no** — a held checkpoint too short to name a position carries a number below every stretch that position records | — | — | — | — |
| `PruneGapsBoth` | yes | `insert; checkpoint a; remove; checkpoint b; rollback(a); release(b)` + trim | 7 | — | the stretch trim |
| `PruneGapsOnDeadEntry` | yes | `insert; checkpoint a; remove; checkpoint b; rollback(a); remove; release(b)` + trim | 8 | — | a stretch trimmed from a parked entry in place |
| `DropRecordDead` | yes | `insert; checkpoint a; remove` + refusal | 4 | — | a parked entry given up |
| `DropRecordFree` | yes | `insert; remove` + refusal | 3 | — | a free position's record given up |
| `DropHistoryOfRecord` | yes | `insert; remove; insert` + refusal | 4 | — | a live position's record given up |
| `RollbackNewestNoSibling` | yes | `checkpoint a; checkpoint b; rollback(b)` | 3 | — | a rollback to the newest held checkpoint |
| `RollbackNewestWithSibling` | **no** — every checkpoint a rollback leaves held was held before it | — | — | — | — |
| `RollbackMiddleWithSibling` | yes | `checkpoint a; checkpoint b; checkpoint c; rollback(b)` | 4 | 3 | RollbackWithNewerEqualLengthSiblingHeld |
| `RollbackMiddleNoSibling` | yes | `checkpoint a; checkpoint b; insert; checkpoint c; rollback(b)` | 5 | — | a rollback that drops every newer checkpoint |
| `RollbackOldestWithSibling` | yes | `checkpoint a; checkpoint b; rollback(a)` | 3 | 3 (tight) | RollbackWithNewerEqualLengthSiblingHeld |
| `RollbackOldestNoSibling` | yes | `checkpoint a` on an empty map`; insert; checkpoint b; rollback(a)` | 4 | — | a rollback that drops every newer checkpoint |
| `RevivedWithRecordAndStretch` | yes | `insert; checkpoint a; remove; checkpoint b; rollback(a)` | 5 | 5 (tight) | RevivedWithRecordAndStretch |
| `RevivedWithRecordNoStretch` | yes | `insert; checkpoint a; remove; checkpoint b; rollback(a); release(b)` + trim | 7 | — | RevivedWithRecordNoStretch |
| `RevivedWithoutRecordByPrune` | yes | the same run, the whole record trimmed instead of the stretch | 7 | — | RevivedWithoutRecord |
| `RevivedDroppedPosition` | yes | `insert; checkpoint a; remove` + refusal + `rollback(a)` | 5 | — | RevivedWithoutRecord, after a budget refusal |
| `KeptBornAfterTarget` | yes | `insert; remove; checkpoint a; insert; remove; rollback(a)` | 6 | — | KeptBornAfterTarget |
| `KeptTargetInsideStretch` | yes | `insert; checkpoint a; remove; checkpoint b; rollback(a); remove; rollback(b)` | 7 | 6 | KeptTargetInsideStretch |
| `KeptFreeStaysFree` | yes | `insert; remove; checkpoint a; rollback(a)` | 4 | — | a free position left free by a rollback |
| `StaysLiveUntouched` | yes | `insert; checkpoint a; rollback(a)` | 3 | — | a live position the target finds alive and leaves alone |
| `DemotedToDeadByLiveFrom` | yes | `insert; remove; checkpoint a; insert; checkpoint b; rollback(a)` | 6 | — | DemotedToDeadByLiveFrom |
| `DemotedToFreeByLiveFrom` | yes | `insert; remove; checkpoint a; insert; rollback(a)` | 5 | — | DemotedToFreeByLiveFrom |
| `DemotedByStretch` | yes | `insert; checkpoint a; remove; checkpoint b; rollback(a); rollback(b)` | 6 | 6 (tight) | DemotedByStretch |
| `DemotedWithoutRecord` | **no** — the rule reads a record-less live position live at every number | — | — | — | — |
| `UntrackedByDroppedHistory` | yes | `insert; checkpoint a; remove; checkpoint b; rollback(a)` + refusal + `rollback(b)` | 7 | — | a live position untracked by a rollback, only after a budget refusal |
| `SuffixEntryTruncatedAway` | yes | `checkpoint a` on an empty map`; insert; remove; rollback(a)` | 4 | — | SuffixEntryTruncatedAway |
| `LiveEntryTruncatedAway` | yes | `checkpoint a` on an empty map`; insert; rollback(a)` | 3 | — | LiveEntryTruncatedAway |
| `DroppedEntryTruncatedAway` | yes | `checkpoint a` on an empty map`; insert; remove` + refusal + `rollback(a)` | 5 | — | an untracked position truncated away, which retracks it |

### What the split turned up

- **The stretch trim needs no audience.** The record trim genuinely needs the
  condition read against the checkpoints that can name the position: a checkpoint
  taken while the arena was shorter carries a number below the lifetime the record
  begins at, and the condition read against every held checkpoint refuses there
  (`PruneHistoryAudienceOnly`, four calls). The stretch trim does not: along every
  run, a held checkpoint whose saved length stops at or before a position carries
  a number below every stretch the position records, so the two conditions
  coincide and `PruneGapsAudienceOnly` is unreachable. The reason is that such a
  checkpoint was registered while the arena was that short — the position was not
  allocated then — and a rollback that shortens the arena erases the position's
  record with it.
- **A record-less live position is never demoted.** The rule reads it live at
  every number, so a rollback finds it alive and leaves it, or finds it not alive
  and untracks it. The move that parks a live position under a window is therefore
  reachable only for positions that carry a record.
- **Two rollback moves need a budget refusal first.** Reviving a position with no
  record (the truth says alive, the record says nothing) and untracking a live
  position (the record says live, the truth says not) are exactly the two moves
  the exact reading forbids; each needs a record to have been given up earlier in
  the run. Both are reachable, at five and seven steps.
- **Two branches the transitions have that no behaviour name covered.** A free
  position surviving a rollback (`KeptFreeStaysFree`) and a live position the
  target finds alive and leaves untouched (`StaysLiveUntouched`) are separate
  branches of the per-position move, at four and three steps. So is an untracked
  position truncated away (`DroppedEntryTruncatedAway`), which returns the arena
  to a state where every allocated position is tracked again.
- **A death may park a position although it could free it.** The death transition
  offers both branches whenever no held checkpoint can name the position; nothing
  forces the free one (`DiesProtectedWhileFreeEligible`, three calls). An
  implementation that always prefers the free branch enters a strict subset of the
  transition's behaviours, and the regime is the one place that shows it.
- **Registering below a held number, and a newest target with a newer sibling, are
  impossible** — the first because a registration carries the clock's number, the
  second because a rollback holds no checkpoint it did not hold before. Neither
  needs a search.
- **The depth that matters is eight.** Nothing needs more, and the two regimes
  that set that depth are the stretch trim on a parked entry (eight) and the runs
  that read a number inside a recorded stretch (six to seven). A recorded stretch
  cannot appear before the fifth step, so a search shallower than five enters no
  stretch regime at all.

## §2 — Theorem 2 (registry), parts (a) and (d), and remark (b)

| formal claim | Coq name | file:line |
|---|---|---|
| Theorem 2(a), strategy B: not pruned ⇔ valid by arenas after a completed rollback | `Registry.Registry.prune_correct_iff_valid` | `theories/Registry.v:123` |
| (bridge: one arena's truncation-to-target ⇔ the plain length comparison used above) | `Registry.Registry.single_truncate_valid_iff` | `theories/Registry.v:106` |
| Theorem 2(d), order N → C → E safe at the one panic-reachable interruption point | `Registry.Registry.order_NCE_safe_at_the_only_reachable_interruption` | `theories/Registry.v:179` |
| Theorem 2(d) remark, the wrong order N → E → C fails | `Registry.Registry.OrderNECFailsExample.order_NEC_breaks_theorem_2d` (and the two witnesses `.r_is_pruned_by_T`, `.r_valid_at_interrupted_NEC`) | `theories/Registry.v:224` (`:212`, `:220`) |
| Remark (b) / target-validation scenario (c100/c200/c300): pruning before the target check leaves a valid checkpoint below the frontier | `Registry.Registry.R0ScenarioExample.r0_prevents_the_frontier_bug` (built from `.registry3_bad_front_drops_below_c300`, `.registry2_front_is_300`, `.r0_rejects_the_pruned_target`) | `theories/Registry.v:306` (`:287`, `:274`, `:299`) |
| Registry list in creation order: pruning from the newest record while the lengths exceed the target equals the full predicate prune (Lemma 0's consequence, §0) | `Registry.Registry.prune_suffix_equiv` | `theories/Registry.v:425` |

## §3 — Theorem 3 (composite restoration, strategy H) and the marker examples

The theorem and the machinery it needs are in `theories/Journal.v`; the two runs
that settle the pruning rule are in `theories/JournalExamples.v`, which fixes the
abstract value type at `nat` — the one place a concrete distinctness of two values
is load-bearing.

| formal claim | Coq name | file:line |
|---|---|---|
| Theorem 3 (replay to the marker + arena truncation restores the prefix) | `Journal.Journal.rollback_restores_prefix` | `theories/Journal.v:414` |
| "Контрпример 5" / equal-lengths counterexample (c0, logged write, c1 with the same length, rollback to c0 ⇒ c1 pruned by marker, not restorable under lengths-only) | `JournalExamples.JournalEqualLengthsCounterexample.lengths_only_rule_hides_an_unrestorable_checkpoint` (built from `.c1_length_equals_c0_length`, `.marker_rule_prunes_c1`, `.c1_not_restorable_after_rollback_to_c0`) | `theories/JournalExamples.v:80` (`:42`, `:54`, `:71`) |
| Coordinate reuse after a rollback (same tail count and same record marker on the new branch; c1 rejected only by the irreversible prune) | `JournalExamples.JournalMarkerReuseContinuation.coordinate_reuse_is_invisible_to_the_journal` | `theories/JournalExamples.v:167` (module at `:110`) |
| Corollary (clone of an applied point stays applicable) / mode-switch corollary | discussed in the file header only, not separately mechanised (single-rollback scope, see NOTES.md) | — |

## §4 — Theorem 4a (journal budget) and the debt remark

| formal claim | Coq name | file:line |
|---|---|---|
| Theorem 4a (LogicalJournal ≤ α·AdmissionAnchor at admission) | `Budget.Budget.journal_le_alpha_anchor` | `theories/Budget.v:278` |
| Budget-debt / shrink example (1000 → 100): journal > α·CurrentLive but ≤ α·AdmissionAnchor | `Budget.BudgetShrinkExample.shrink_scenario_debt_relative_to_live_not_anchor` (built from `.journal_exceeds_alpha_times_current_live`, `.journal_within_alpha_times_anchor`) | `theories/Budget.v:340` (`:329`, `:336`) |
| Theorem 4b | **not proved** (out of scope) | — |

## The order of a full-hash collision bucket (not in the source documents above)

The contract: every construction and every extension path leaves each full-hash
collision bucket exactly as a sequence of inserts of the same entries leaves it —
the entries already stored keep their positions, an identity the bucket does not
hold is appended at the position of its first occurrence in the batch, and the
entry stored under an identity is the one of its last occurrence. An entry is
modelled as an identity (what `Eq` compares) paired with a representation
(everything else it carries: the key object's own stored form and the value); a
map is observed as the family of its buckets, one per route hash.

| code | Coq name | file:line |
|---|---|---|
| `src/ops/insert/collision.rs` `insert_into_collision` — overwrite in place, else append; the reference step, and a sequence of them | `BucketOrder.ins`, `BucketOrder.insert_loop` | `theories/BucketOrder.v:106`, `:112` |
| `src/ops/trie_order.rs` `collapse_duplicate_keys` — first position, last key and value; one pass serving both the batch path (`src/ops/batch/prepare.rs` `collect_batch`) and the bulk path (`src/ops/bulk.rs` `prepare_entries`) | `BucketOrder.first_entries`, `.last_entry_of`, `.collapse` | `theories/BucketOrder.v:185`, `:192`, `:196` |
| That collapse is one more insert per arrival, hence the insert loop from nothing | `BucketOrder.collapsing_one_more_arrival_is_one_more_insert`, `.collapsing_is_the_insert_loop_from_nothing` | `theories/BucketOrder.v:260`, `:306` |
| Its identities are the batch's own, each once, and each carries its last occurrence's entry | `BucketOrder.the_collapsed_batch_carries_each_identity_once`, `.a_collapsed_entry_is_the_last_occurrence_of_its_identity` | `theories/BucketOrder.v:311`, `:315` |
| `src/ops/batch/collision.rs` `merge_collision` — each stored position replaced by its candidate, unmatched candidates appended in arrival order | `BucketOrder.match_for`, `.absent_from`, `.merge` | `theories/BucketOrder.v:337`, `:340`, `:344` |
| Preparing and then merging reads as the loop (two phases, one sequence) | `BucketOrder.merging_a_collapsed_batch_is_the_insert_loop` (from `.merging_one_more_candidate_is_one_more_insert`) | `theories/BucketOrder.v:444` (`:397`) |
| `src/ops/batch/collision.rs`, the `rotate_right` loop over `incoming[overwrites..]` | `BucketOrderPaths.pull`, `.partition_matches` | `theories/BucketOrderPaths.v:314`, `:327` |
| What that loop leaves of the candidates is exactly those the bucket does not hold, in arrival order; the matches come out in stored-position order; the block it rebuilds is the merge | `BucketOrderPaths.the_remainder_of_the_walk_is_the_candidates_the_bucket_lacks`, `.the_matches_come_out_in_stored_position_order`, `.the_block_the_walk_rebuilds_is_the_merge` | `theories/BucketOrderPaths.v:392`, `:428`, `:473` |
| `src/ops/trie_order.rs` `sort_by_trie_order` and its two orderings: `sort_by_carried_arrival`, an unstable sort of the items themselves on the pair (order key, arrival) they carry, and `permute_into_trie_order`/`permute_through`, an unstable sort of one packed key `order_key << 64 \| arrival` per item | `BucketOrderPaths.with_arrivals`, `.packed_before`, `.orders_the_batch` | `theories/BucketOrderPaths.v:155`, `:159`, `:164` |
| Any permutation of the (order key, arrival) pairs sorted under their strict lexicographic order is the one arrival-stable ordering — which covers both orderings at once: the carried pair and the packed key are the same pair, read as a pair and as one integer. So either unstable sort leaves the same sequence | `BucketOrderPaths.two_permutations_sorted_by_the_packed_key_are_the_same`, `.an_ordering_of_a_batch_is_unique` | `theories/BucketOrderPaths.v:218`, `:227` |
| Why the arrival index must be in the key: sorting by the order key alone leaves two sorted permutations as soon as two entries tie | `BucketOrderPaths.sorting_by_the_route_hash_alone_leaves_two_orders` | `theories/BucketOrderPaths.v:235` |
| `src/ops/trie_order.rs` `order_in_place`, and `src/ops/tree_builder.rs` `build_prepared_collision_node` reading the ordered run back: the run of one route hash is that class's own arrival order | `BucketOrderPaths.the_class_run_of_an_ordered_batch_is_its_arrival_order` | `theories/BucketOrderPaths.v:250` |
| `src/ops/tree_builder.rs` `build_range` (generic over a `Buildable` item) and `src/ops/batch.rs` `merge_node` routing by fragment: the classes do not interfere | `BucketOrderPaths.the_bucket_of_an_insert_loop_is_the_insert_loop_of_the_bucket`, `.the_bucket_of_a_collapsed_batch_is_the_collapse_of_the_bucket` | `theories/BucketOrderPaths.v:136`, `:144` |
| MAIN — `src/ops/batch/prepare.rs` `collect_batch` followed by `src/ops/batch/collision.rs` `merge_collision`: ordering, collapsing and merging the class's run leaves the bucket the loop leaves. **Its two hypotheses: the ordering is a sorted permutation of pairwise distinct (order key, arrival) pairs — discharged by construction and by assertion, see below; the stored bucket holds each identity once — discharged by nothing, see the assumptions** | `BucketOrderPaths.the_prepared_bucket_is_the_bucket_the_insert_loop_leaves` | `theories/BucketOrderPaths.v:273` |
| `src/ops/batch/inline.rs` `merge_empty_position` — a fragment that held nothing takes the class's collapsed run | `BucketOrderPaths.a_position_that_held_nothing_takes_the_collapsed_run` | `theories/BucketOrderPaths.v:291` |
| `src/ops/batch/inline.rs` `merge_inline_bucket` — a fragment that held one entry keeps it ahead of the incoming keys it ties with: the split bucket holds stored entries in arrival order, no ordinal among them, and the entry already there is placed by order key alone (`partition_point`), which puts it in front of every key it ties with. Its `debug_assert!` states the caller invariant the statement needs, that one prepared key matches the stored entry at most once | `BucketOrderPaths.a_position_that_held_one_entry_keeps_it_in_front` | `theories/BucketOrderPaths.v:301` |
| `src/ops/trie_order.rs` `collapse_duplicate_keys`'s `distinct_arrivals` shortcut — an item that arrived before that bound is kept without being compared with the entries already kept | `BucketOrderVariants.ins_skipping`, `.collapse_skipping`, `.every_skipped_identity_is_new` | `theories/BucketOrderVariants.v:50`, `:52`, `:56` |
| The shortcut leaves the plain collapse exactly when no skipped item's identity occurs earlier in the batch | `BucketOrderVariants.a_search_skipped_only_for_new_identities_is_the_collapse` (from `.a_skipped_search_for_a_new_identity_changes_nothing`) | `theories/BucketOrderVariants.v:107` (`:90`) |
| A seed of pairwise distinct identities supplies exactly that, so `prepare_entries`' seeded shortcut computes the same collapse as the unshortened pass. **Of its two hypotheses, "nothing outside the seed is marked" is discharged by construction** (`distinct_arrivals` is the seed's own length, read before a single incoming pair is handed over, and every later ordinal is larger) **and "the seed's identities are pairwise distinct" by doc alone** | `BucketOrderVariants.skipping_the_search_among_a_distinct_seed_is_the_collapse` (from `.a_seed_of_distinct_identities_carries_only_new_ones`, `.an_unmarked_run_skips_no_search`) | `theories/BucketOrderVariants.v:137` (`:120`, `:115`) |
| Without it the shortcut is wrong: a seed carrying one identity twice keeps both occurrences where the collapse keeps one | `BucketOrderVariants.BucketsThatDiffer.a_seed_with_a_repeated_identity_keeps_both_occurrences` | `theories/BucketOrderVariants.v:238` |
| A collapsed position keeps the identity of its first occurrence, so the collapse moves no entry across route hashes and the order key stays where it was — `src/ops/tree_builder.rs` `build_prepared_node`'s `is_in_trie_order` precondition survives preparation. What the collapse does not keep is the ordinal at a kept position, so the sequence must not be ordered by (order key, arrival) again; `src/ops/trie_order.rs` `collapse_duplicate_keys` now says both in its own doc | `BucketOrder.the_last_entry_of_an_identity_carries_it`, `.the_collapsed_identities_are_the_first_occurrences` | `theories/BucketOrder.v:199`, `:251` |
| `src/ops/bulk.rs` `prepare_entries(store, seed: PreparedEntries, iter)` over `src/ops/rebuild.rs` `prepare_rebuild_input`'s live entries followed by the incoming pairs (public entry points in `src/map/bulk.rs`: `build_from_iter`, `batch_extend`, `extend_rebuild_whole_map`). **Hypothesis `NoDup (idents seed)`: discharged by doc** — `prepare_entries` states it of its `seed`, and the one caller that passes a non-empty one walks a live map, whose keys are distinct by the map's own invariant | `BucketOrder.preparing_a_seeded_batch_is_the_insert_loop` | `theories/BucketOrder.v:455` |
| Keeping a repeated identity at its last position is not the loop, on `[C:20; D:30; C:21]` | `BucketOrderVariants.last_positions`; `BucketOrderVariants.BucketsThatDiffer.keeping_a_repeat_at_its_last_position_is_not_the_loop` | `theories/BucketOrderVariants.v:160`; `:249` |
| Taking a match out by moving the last candidate into its place is not the loop, on base `[A; B]` with batch `[A:9; C; D]` | `BucketOrderVariants.swap_pull`, `.merge_by_swapping`; `BucketOrderVariants.BucketsThatDiffer.taking_a_match_out_by_moving_the_last_candidate_in_is_not_the_loop` | `theories/BucketOrderVariants.v:171`, `:190`; `:260` |
| Putting the entry already stored after the incoming keys is not the loop, on base `[A]` with batch `[C; D]` | `BucketOrderVariants.the_stored_entry_last`; `BucketOrderVariants.BucketsThatDiffer.putting_the_stored_entry_after_the_incoming_keys_is_not_the_loop` | `theories/BucketOrderVariants.v:194`; `:274` |

The ordering theorem reads the arrival positions as `0 .. n-1` along the
sequence handed to the sort. **Discharged by construction:** one place assigns
an ordinal, `src/ops/tree_builder.rs` `PreparedEntries::push` behind
`push_stored` and `push_observed`, and it assigns the position the entry takes
when it is handed over; the field is private with a read-only accessor, so an
entry cannot be built or renumbered anywhere else, and `PreparedEntries` is
what `prepare_entries` takes rather than a bare vector. Hence no two ordinals
are equal, an ordinal ascends with position, and everything handed over before
the incoming pairs carries a smaller one — which is what
`src/ops/rebuild.rs` `prepare_rebuild_input` and `src/ops/bulk.rs`
`prepare_entries` rely on, the first handing the live entries over and the
second continuing the same sequence. **Discharged by assertion as well:**
`src/ops/trie_order.rs` `sort_by_trie_order` opens with a `debug_assert!` that
the ordinals it is given ascend strictly along the slice. A stored-entry batch
carries no ordinal and takes the slice index the packing enumerates
(`permute_through`, whose destination width is a type parameter instantiated at
`u32` and at `usize`); the split bucket of `src/ops/batch/inline.rs` carries
none either and is never ordered — it is built in arrival order and handed
straight to the builder. Pairwise distinct arrivals are what make the sorted
permutation unique; nothing else about them is used.

Assumptions (`Section` hypotheses, discharged into explicit premises of every
statement that uses them) and what each encodes:

- `BucketOrder.v`: `eqK_spec` — the identity equality test decides identity
  equality. Instantiated concretely, at identities and representations as plain
  numbers, by `theories/BucketOrderVariants.v`.
- `BucketOrderPaths.v`: `eqK_spec`, `eqH_spec` — the two equality tests decide;
  `before_trans`, `before_irrefl` — the trie order on route hashes is a strict
  order. All four are satisfied by hash values as numbers and `<`
  (`BucketOrderPaths.HashValuesAsNumbers`, `theories/BucketOrderPaths.v:485`).
- `BucketOrderVariants.v`: `eqK_spec`, for the shortcut theorems only; the four
  variants themselves are definitions and need none. Both files of the section
  below: none.

A stored bucket is assumed to hold each identity once (`NoDup (idents base)`,
an explicit premise of every merge statement); a prepared run of candidates is
duplicate-free by construction
(`BucketOrder.the_collapsed_batch_carries_each_identity_once`).

## The live-history table, its index and its gapped set (not in the source documents above)

The table is a finite map from a stamped handle — an arena slot together with
the generation holding it, ordered slot first — to that position's own starting
sequence number and the stretches it spent dead. The index (the set of
(starting number, handle) pairs) and the gapped set (the handles carrying a
stretch) are maintained record by record beside it; each is also a plain
function of the table, and the statements are that the two readings never part
company.

| code | Coq name | file:line |
|---|---|---|
| `src/arena/reuse/mod.rs` `live_history: BTreeMap<Idx<H::Item>, LiveEntry<H>>`, `live_from_index`, `gapped`; `Idx` ordered by `(slot, stamp)` | `ReuseIndex.probe_lt`, `.record`, `.index_of`, `.gapped_of`, `.state`, `.agrees` | `theories/ReuseIndex.v:34`, `:82`, `:92`, `:95`, `:98`, `:103` |
| Two generations of one slot are two keys, one below the other | `ReuseIndex.two_generations_of_one_slot_are_two_handles` | `theories/ReuseIndex.v:67` |
| `src/arena/reuse/history.rs` `live_history_remove` | `ReuseIndex.live_history_remove`; `.taking_a_record_out_keeps_the_index_and_the_gapped_set` | `theories/ReuseIndex.v:186`; `:220` |
| `src/arena/reuse/history.rs` `live_history_insert` — remove, then insert or, refused by the budget, nothing | `ReuseIndex.live_history_insert`; `.filing_a_record_keeps_the_index_and_the_gapped_set` | `theories/ReuseIndex.v:196`; `:275` |
| `src/arena/reuse/history.rs` `prune_live_gaps` — prune in place, the handle joining or leaving the gapped set | `ReuseIndex.prune_live_gaps`; `.pruning_a_record_keeps_the_index_and_the_gapped_set` | `theories/ReuseIndex.v:206`; `:332` |
| The handle order survives each of the three | `ReuseIndex.taking_a_record_out_keeps_the_state_ordered`, `.pruning_a_record_keeps_the_state_ordered` | `theories/ReuseIndex.v:250`, `:393` |
| `src/arena/reuse/trim.rs` `drop_live_above` — take the largest key out while its slot is at or beyond the length | `ReuseIndexTrim.drop_live_above`, `.drop_above` | `theories/ReuseIndexTrim.v:30`, `:41` |
| Under the slot-first order the records naming a slot at or beyond a length are exactly a suffix of the table | `ReuseIndexTrim.the_records_at_or_beyond_a_length_are_a_suffix_of_the_table` | `theories/ReuseIndexTrim.v:98` |
| So the walk removes exactly them, and keeps both readings and the order | `ReuseIndexTrim.dropping_above_a_length_keeps_exactly_the_records_below_it`, `.dropping_above_a_length_keeps_the_index_and_the_gapped_set`, `.the_walk_keeps_the_table_ordered` | `theories/ReuseIndexTrim.v:171`, `:189`, `:193` |
| One slot under two generations, side by side in one table, both taken out by a length below the slot | `ReuseIndexTrim.TwoGenerationsOfOneSlot.the_table_is_kept_in_handle_order`, `.the_two_generations_are_two_keys`, `.dropping_above_the_slot_takes_both_generations_out`, `.dropping_above_the_slot_keeps_both_readings` | `theories/ReuseIndexTrim.v:214`, `:223`, `:237`, `:241` (module at `:205`) |

## Successful exit cleanup and capacity-rounded distinctness bitmaps

`EpilogueBitmap.v` is a local resource-contract model. Its state separates the
entry-buffer's reserved bytes from all other governed scratch bytes; its cleanup list
is in destruction order, so its head corresponds to the next physical `pop_back`.
Above the ceiling, retention clears other scratch and clears entry capacity only when
the debt is empty. Bitmap words are requested from observed arena capacity with 64
slots per word and a four-word floor. The reservation trace counts logical growth
requests, never universal allocator realloc events.

The trace bound has an explicit implementation boundary: a caller must preserve the
previous returned bitmap capacity, pass monotone observed arena capacities, and map
its boolean request to `reserve_for`'s target-versus-current-capacity predicate. The
theory derives the strict-growth condition from those facts; it does not prove the
Rust call sites, `Vec` allocation result, `Drop`/`Hash` panic behaviour, aliasing, or
a doubling factor.

Observed arena capacity is monotone only within one storage lifetime. Replacing
storage through `extend_rebuild_whole_map` starts a separate `None` trace with that
storage's own current bitmap capacity; it may therefore reset or shrink capacity.

| item | Coq name | file:line |
|---|---|---|
| An interrupted drain removes its already-popped values, can resume without replay, and never changes either reserved-capacity group | `EpilogueBitmap.interrupted_drain_resumes_without_replay`, `.drain_never_changes_reserved_capacities` | `theories/EpilogueBitmap.v:55`, `:63` |
| At or below the ceiling retention preserves the whole resource state | `EpilogueBitmap.retention_le_ceiling_keeps_everything` | `theories/EpilogueBitmap.v:80` |
| Above the ceiling, nonempty debt preserves only entry bytes; empty debt frees both groups; retention never changes debt | `EpilogueBitmap.retention_above_ceiling_with_debt_keeps_only_entry`, `.retention_above_ceiling_empty_debt_frees_all`, `.retention_preserves_debt` | `theories/EpilogueBitmap.v:90`, `:102`, `:114` |
| A successful epilogue drains debt before retention, is within the ceiling, and leaves zero governed bytes under ceiling zero | `EpilogueBitmap.successful_epilogue_has_no_debt`, `.successful_epilogue_is_within_ceiling`, `.successful_epilogue_zero_ceiling_frees_governed_scratch` | `theories/EpilogueBitmap.v:131`, `:138`, `:149` |
| Concrete executions distinguish the rejected `5/10/empty` retention result and protected debt retaining entry bytes only | `EpilogueBitmap.empty_debt_5_10_resets_all`, `.debt_5_10_keeps_entry_only` | `theories/EpilogueBitmap.v:160`, `:165` |
| Requested bitmap words retain the four-word minimum and cover every observed reserved slot | `EpilogueBitmap.words_for_has_minimum`, `.words_needed_covers_reserved`, `.words_for_covers_reserved` | `theories/EpilogueBitmap.v:177`, `:180`, `:190` |
| A returned bitmap capacity covering an unchanged observation needs no new request; a true reserve predicate implies strict observed capacity growth under the stated preserved-capacity premises | `EpilogueBitmap.unchanged_observation_needs_no_request`, `.request_needed_requires_strict_capacity_increase` | `theories/EpilogueBitmap.v:207`, `:218` |
| Logical requests are bounded by first activation plus strict observed arena-capacity increases within one storage lifetime; returned word capacity is carried into the next step | `EpilogueBitmap.request_count_bounded_by_first_and_capacity_increases`, `.first_activation_and_growth_bound`, `.retained_999_blocks_request_at_513` | `theories/EpilogueBitmap.v:283`, `:311`, `:270` |

## Mechanisation checks

- `rocq makefile -f _CoqProject -o Makefile && make clean; make -j4`: exits 0 from a
  clean tree. The only warnings are the `Unused introduction patterns` notices from
  the `solve` branches of two counterexample proofs in
  `theories/ReuseAccountingExamples.v`.
- `grep -nE "Admitted|^Axiom|^Parameter|admit\." theories/*.v`: no matches.
- `wc -l theories/*.v`: every file is under 500 lines; the longest are
  `theories/BucketOrderPaths.v` (494), `theories/ReuseAccountingRegimeRuns.v` (491),
  `theories/BucketOrder.v` (467), `theories/Journal.v` (459) and
  `theories/Registry.v` (448).
- `Print Assumptions` on all 734 `Theorem`/`Lemma`/`Corollary`/`Example` names of the
  thirty-five files listed in `_CoqProject`: every one reports
  `Closed under the global context.`
- Nothing in the development is a top-level `Parameter` or `Axiom`. Every abstraction
  is a `Section` variable that the section discharges into an explicit argument, or a
  record field: the abstract value type, the abstract `Root` and the reachability
  relation `reach`, the per-position history and recorded data of
  `theories/ReuseLiveness.v`, the budget constants of `theories/Budget.v`, the
  identity and representation types and their equality test of
  `theories/BucketOrder.v`, the route hash and the trie order of
  `theories/BucketOrderPaths.v`, and the budget test of `theories/ReuseIndex.v`.
- The files that declare `Hypothesis` are `theories/Reuse.v` (two, on the abstract
  `reach`/`obs` pair), `theories/ReuseLifetimes.v` and `theories/ReuseWindow.v` (the
  same two, plus the eight line readings listed with that section),
  `theories/ReuseLiveness.v` (three), `theories/BucketOrder.v` (one, that the
  identity equality test decides), `theories/BucketOrderPaths.v` (four, the two
  equality tests and the two strict-order readings) and
  `theories/BucketOrderVariants.v` (one, the same identity equality test, for the
  shortcut theorems only). Each is discharged into an
  explicit premise of every statement that uses it, and every counterexample module
  instantiates the abstractions concretely, so nothing in them is vacuous.
  `theories/ReuseInventory.v`, `theories/ReuseInventoryUndo.v`,
  `theories/ReuseIndex.v`,
  `theories/ReuseIndexTrim.v` and the seventeen accounting files declare none: every
  premise of those models is an explicit hypothesis of the statement that uses it, or
  a clause of an invariant proved preserved by every transition.
- Statement counts per file, in the order `_CoqProject` lists them:
  `Arena.v` 13, `Frontier.v` 7, `Reuse.v` 18, `ReuseLifetimes.v` 12, `ReuseWindow.v`
  22, `ReuseInventory.v` 27, `ReuseInventoryUndo.v` 29, `ReuseLiveness.v` 41,
  `ReuseAccounting.v` 9, `ReuseAccountingCount.v` 5, `ReuseAccountingSteps.v` 14,
  `ReuseAccountingLifecycle.v` 15, `ReuseAccountingPrune.v` 19,
  `ReuseAccountingRollback.v` 4, `ReuseAccountingMachine.v` 15,
  `ReuseAccountingExamples.v` 11, `ReuseAccountingEpoch.v` 15,
  `ReuseAccountingWideWindow.v` 12, `ReuseAccountingDeadGaps.v` 14,
  `ReuseAccountingClaimed.v` 29, `ReuseAccountingRegimes.v` 33,
  `ReuseAccountingRegimeList.v` 6, `ReuseAccountingRegimeRuns.v` 79,
  `ReuseAccountingRegimeRollback.v` 27, `ReuseAccountingRegimeBounds.v` 26,
  `BucketOrder.v` 43, `BucketOrderPaths.v` 36, `BucketOrderVariants.v` 11,
  `ReuseIndex.v` 19, `ReuseIndexTrim.v` 22, `Registry.v` 22, `Journal.v` 17,
  `JournalExamples.v` 15, `Budget.v` 25, `EpilogueBitmap.v` 22.
