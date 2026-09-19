//! Every short schedule of registry operations against a reference model.
//!
//! The reference recomputes the front as the maximum over every held,
//! undiscarded record and discards on rollback every record that exceeds the
//! target in some arena. Histories are reachable ones: lengths only grow
//! between checkpoints and fall back to a valid checkpoint's lengths on
//! rollback. Each history is replayed from scratch, so the schedule is
//! deterministic and complete up to its depth.

use crate::registry::{Registry, Ticket};
use crate::{ArenaCounts, CheckpointArena};

/// Projects `lens` onto the one field naming `arena`, mirroring the
/// registry's own private projection for the brute-force oracle below.
const fn arena_component(lens: ArenaCounts, arena: CheckpointArena) -> usize {
    match arena {
        CheckpointArena::Nodes => lens.nodes,
        CheckpointArena::Entries => lens.entries,
        CheckpointArena::Children => lens.children,
    }
}

/// Reference model of the registry: the front is recomputed as the maximum
/// over every held, undiscarded record, and a rollback discards every record
/// that exceeds the target in some arena.
mod reference {
    use crate::ArenaCounts;

    #[derive(Clone)]
    pub struct Record {
        pub lens: ArenaCounts,
        pub handles: u32,
        pub pruned: bool,
    }

    pub fn front(records: &[Record]) -> ArenaCounts {
        records.iter().filter(|r| r.handles > 0 && !r.pruned).fold(
            ArenaCounts::default(),
            |acc, r| ArenaCounts {
                nodes: acc.nodes.max(r.lens.nodes),
                entries: acc.entries.max(r.lens.entries),
                children: acc.children.max(r.lens.children),
            },
        )
    }

    pub fn prune(records: &mut [Record], target: ArenaCounts) {
        for r in records.iter_mut().filter(|r| r.handles > 0) {
            r.pruned |= r.lens.nodes > target.nodes
                || r.lens.entries > target.entries
                || r.lens.children > target.children;
        }
    }
}

/// One step of a reachable registry history. Lengths only grow between
/// checkpoints and fall back to a valid checkpoint's lengths on rollback.
#[derive(Clone, Copy, Debug)]
enum Step {
    Register { grow: ArenaCounts },
    Retain(usize),
    Release(usize),
    Rollback(usize),
}

struct Run {
    registry: Registry,
    tickets: Vec<Ticket>,
    model: Vec<reference::Record>,
    current: ArenaCounts,
}

impl Run {
    fn new() -> Self {
        Self {
            registry: Registry::new(),
            tickets: Vec::new(),
            model: Vec::new(),
            current: ArenaCounts::default(),
        }
    }

    /// Replays `history` from scratch; every step of a recorded history is
    /// applicable.
    fn replay(history: &[Step]) -> Self {
        let mut run = Self::new();
        for step in history {
            assert!(apply(&mut run, *step));
        }
        run
    }
}

fn apply(run: &mut Run, step: Step) -> bool {
    match step {
        Step::Register { grow } => {
            run.current = ArenaCounts {
                nodes: run.current.nodes + grow.nodes,
                entries: run.current.entries + grow.entries,
                children: run.current.children + grow.children,
            };
            run.tickets.push(run.registry.register(run.current));
            run.model.push(reference::Record {
                lens: run.current,
                handles: 1,
                pruned: false,
            });
        }
        Step::Retain(i) => {
            if run.model.get(i).is_none_or(|r| r.handles == 0) {
                return false;
            }
            run.registry.retain(run.tickets[i]);
            run.model[i].handles += 1;
        }
        Step::Release(i) => {
            if run.model.get(i).is_none_or(|r| r.handles == 0) {
                return false;
            }
            run.registry.release(run.tickets[i]);
            run.model[i].handles -= 1;
        }
        Step::Rollback(i) => {
            if run.model.get(i).is_none_or(|r| r.handles == 0 || r.pruned) {
                return false;
            }
            run.registry.prune(run.tickets[i]);
            let target = run.model[i].lens;
            reference::prune(&mut run.model, target);
            run.current = target;
        }
    }
    true
}

fn check(run: &Run, history: &[Step]) {
    assert_eq!(
        run.registry.front(),
        reference::front(&run.model),
        "front after {history:?}"
    );
    for (i, ticket) in run.tickets.iter().enumerate() {
        let record = &run.model[i];
        assert_eq!(
            run.registry.holds(*ticket),
            record.handles > 0 && !record.pruned,
            "record {i} after {history:?}"
        );
    }
    assert_eq!(
        run.registry.has_live(),
        run.model.iter().any(|r| r.handles > 0),
        "liveness after {history:?}"
    );
    for i in 0..run.tickets.len() {
        for j in i..run.tickets.len() {
            let first = run.tickets[i].seq();
            let last = run.tickets[j].seq();
            let expected = run.model.iter().enumerate().any(|(k, r)| {
                let seq = run.tickets[k].seq();
                r.handles > 0 && !r.pruned && seq >= first && seq <= last
            });
            assert_eq!(
                run.registry.held_in(first, last),
                expected,
                "held_in({first:?}, {last:?}) after {history:?}"
            );
        }
    }
    let newest = run
        .model
        .iter()
        .enumerate()
        .filter(|(_, r)| r.handles > 0 && !r.pruned)
        .map(|(k, _)| run.tickets[k].seq())
        .max();

    for arena in [
        CheckpointArena::Nodes,
        CheckpointArena::Entries,
        CheckpointArena::Children,
    ] {
        // Every fixed small index, plus the exact boundary of each held
        // record's saved length and of the current length: the positions
        // where an off-by-one in the by-length index would show up.
        let mut indices: Vec<usize> = (0..=5).collect();
        for record in &run.model {
            let len = arena_component(record.lens, arena);
            if let Some(boundary) = len.checked_sub(1) {
                indices.push(boundary);
            }
        }
        if let Some(boundary) = arena_component(run.current, arena).checked_sub(1) {
            indices.push(boundary);
        }

        for idx in indices {
            let oldest_above = run
                .model
                .iter()
                .enumerate()
                .filter(|(_, r)| r.handles > 0 && !r.pruned)
                .filter(|(_, r)| arena_component(r.lens, arena) > idx)
                .map(|(k, _)| run.tickets[k].seq())
                .min();
            assert_eq!(
                run.registry.oldest_held_with_lens_above(arena, idx),
                oldest_above,
                "oldest_held_with_lens_above({arena:?}, {idx}) after {history:?}"
            );
            // `protection_at`'s own answer, brute forced from the same
            // model: the oldest and newest held record reaching `idx`, and
            // the registry's own next sequence number (not itself in
            // question here).
            let expected_protection = oldest_above.map(|first| {
                (
                    first,
                    newest.expect("a record above idx implies some held record exists"),
                    run.registry.next_seq(),
                )
            });
            assert_eq!(
                run.registry.protection_at(arena, idx).window,
                expected_protection,
                "protection_at({arena:?}, {idx}) after {history:?}"
            );
        }
    }
    assert_eq!(
        run.registry.newest_held_seq(),
        newest,
        "newest_held_seq after {history:?}"
    );
}

fn explore(history: &mut Vec<Step>, depth: usize, alphabet: &[Step], count: &mut usize) {
    let run = Run::replay(history);
    check(&run, history);
    *count += 1;
    if depth == 0 {
        return;
    }
    for step in alphabet {
        let mut probe = Run::replay(history);
        if !apply(&mut probe, *step) {
            continue;
        }
        history.push(*step);
        explore(history, depth - 1, alphabet, count);
        history.pop();
    }
}

#[test]
fn every_short_registry_schedule_matches_the_reference_model() {
    let grow = |nodes, entries, children| Step::Register {
        grow: ArenaCounts {
            nodes,
            entries,
            children,
        },
    };
    let alphabet = [
        grow(0, 0, 0),
        grow(1, 0, 0),
        grow(0, 1, 0),
        grow(1, 1, 1),
        Step::Retain(0),
        Step::Retain(1),
        Step::Release(0),
        Step::Release(1),
        Step::Release(2),
        Step::Rollback(0),
        Step::Rollback(1),
    ];
    let mut count = 0;
    explore(&mut Vec::new(), 5, &alphabet, &mut count);
    assert!(
        count > 1_000,
        "the schedule space was explored: {count} histories"
    );
}
