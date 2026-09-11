//! Registry and arenas agree after every interruption of a rollback.
//!
//! A later checkpoint can exceed the target in any non-empty subset of the
//! three arenas; the entries arena is the only one whose truncation runs
//! user destructors, so a panic can interrupt the rollback at any element
//! of the discarded entries suffix. After every such interruption, and after
//! the retry that finishes it, a checkpoint the registry discarded must be
//! one the arenas reject, and the target must stay valid by both judges.

use std::hash::{Hash, Hasher};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use crate::arena::ChampArena;
use crate::node::{Entry, Node};
use crate::registry::Registration;
use crate::store::{ChampStore, StoreCheckpoint};

/// Value whose destructor panics while its own flag is set.
struct Bomb(Arc<AtomicBool>);

impl Hash for Bomb {
    fn hash<H: Hasher>(&self, _: &mut H) {}
}

impl Drop for Bomb {
    fn drop(&mut self) {
        assert!(!self.0.load(Ordering::SeqCst), "injected destructor panic");
    }
}

type Store = ChampArena<u64, Bomb>;

fn empty_node(store: &mut Store) -> safe_bump::Idx<Node<u64, Bomb>> {
    let data = store.alloc_entries(std::iter::empty());
    let children = store.alloc_children(std::iter::empty());
    store.alloc_node(Node::Inner {
        data_map: 0,
        node_map: 0,
        data,
        children,
        adhash: 0,
    })
}

fn entry(key: u64, flag: &Arc<AtomicBool>) -> Entry<u64, Bomb> {
    Entry {
        route_hash: key,
        key,
        value: Bomb(Arc::clone(flag)),
        contribution: key,
    }
}

/// Which arenas the later checkpoint exceeds the target in.
#[derive(Clone, Copy)]
struct Growth {
    nodes: bool,
    children: bool,
    entries: bool,
}

const SUBSETS: [Growth; 7] = [
    Growth {
        nodes: true,
        children: false,
        entries: false,
    },
    Growth {
        nodes: false,
        children: true,
        entries: false,
    },
    Growth {
        nodes: false,
        children: false,
        entries: true,
    },
    Growth {
        nodes: true,
        children: true,
        entries: false,
    },
    Growth {
        nodes: true,
        children: false,
        entries: true,
    },
    Growth {
        nodes: false,
        children: true,
        entries: true,
    },
    Growth {
        nodes: true,
        children: true,
        entries: true,
    },
];

const SUFFIX: usize = 3;

struct Scenario {
    store: Store,
    target: (Registration, StoreCheckpoint<u64, Bomb>),
    later: (Registration, StoreCheckpoint<u64, Bomb>),
    flags: Vec<Arc<AtomicBool>>,
}

fn scenario(growth: Growth) -> Scenario {
    let mut store = Store::new();
    let flags: Vec<Arc<AtomicBool>> = (0..2 + SUFFIX)
        .map(|_| Arc::new(AtomicBool::new(false)))
        .collect();
    let base_node = empty_node(&mut store);
    let _ = store.alloc_entries([entry(0, &flags[0]), entry(1, &flags[1])]);
    let _ = store.alloc_children([base_node]);
    let target_cp = store.checkpoint();
    let target = Registration::new(store.registry(), target_cp.lengths());

    if growth.nodes {
        let _ = empty_node(&mut store);
        let _ = empty_node(&mut store);
    }
    if growth.children {
        let _ = store.alloc_children([base_node, base_node]);
    }
    if growth.entries {
        let _ = store.alloc_entries((0..SUFFIX).map(|i| {
            let key = 10 + u64::try_from(i).expect("suffix position fits u64");
            entry(key, &flags[2 + i])
        }));
    }
    let later_cp = store.checkpoint();
    let later = Registration::new(store.registry(), later_cp.lengths());
    assert!(
        later_cp.lengths() != target_cp.lengths(),
        "the later checkpoint exceeds the target somewhere"
    );
    Scenario {
        store,
        target: (target, target_cp),
        later: (later, later_cp),
        flags,
    }
}

fn assert_agreement(s: &Scenario, context: &str) {
    let registry = s.store.registry();
    assert!(
        s.target.0.is_held_by(registry) && s.store.validate_checkpoint(s.target.1).is_ok(),
        "{context}: the target stays valid by both judges"
    );
    assert!(
        !s.later.0.is_held_by(registry),
        "{context}: the later checkpoint is discarded"
    );
    assert!(
        s.store.validate_checkpoint(s.later.1).is_err(),
        "{context}: a discarded checkpoint is rejected by the arenas"
    );
}

/// Runs the facade's rollback protocol on the adapter, letting the entries
/// truncation panic when a flag is armed.
fn roll_back(s: &mut Scenario) -> Result<(), ()> {
    s.store.begin_write();
    s.target.0.prune_beyond();
    s.store.rollback_structure(s.target.1);
    s.store.end_write();
    let cp = s.target.1;
    catch_unwind(AssertUnwindSafe(|| s.store.rollback_entries(cp))).map_err(|_| ())
}

#[test]
fn every_arena_subset_and_every_interruption_keep_the_judges_agreeing() {
    for (index, growth) in SUBSETS.iter().copied().enumerate() {
        let armed_positions: Vec<Option<usize>> = if growth.entries {
            std::iter::once(None).chain((0..SUFFIX).map(Some)).collect()
        } else {
            vec![None]
        };
        for armed in armed_positions {
            let mut s = scenario(growth);
            let context = format!("subset {index}, armed {armed:?}");
            if let Some(position) = armed {
                s.flags[2 + position].store(true, Ordering::SeqCst);
                assert!(
                    roll_back(&mut s).is_err(),
                    "{context}: the destructor panic surfaces"
                );
                s.flags[2 + position].store(false, Ordering::SeqCst);
                assert_agreement(&s, &format!("{context}, interrupted"));
                // The suffix is popped from its end: an element armed near
                // the front is dropped last, so the arena may already stand
                // at the target when the panic surfaces.
                assert!(
                    s.store.arena_len().1 >= s.target.1.lengths().entries,
                    "{context}: the truncation never goes below the target"
                );
                // The retry finishes the truncation without the registry or
                // the published state changing again.
                let cp = s.target.1;
                s.store.rollback_entries(cp);
            } else {
                assert!(roll_back(&mut s).is_ok(), "{context}: no destructor panics");
            }
            assert_agreement(&s, &format!("{context}, finished"));
            let lens = s.target.1.lengths();
            assert_eq!(
                s.store.arena_len(),
                (lens.nodes, lens.entries, lens.children),
                "{context}"
            );
        }
    }
}
