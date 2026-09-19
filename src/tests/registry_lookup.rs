//! `Registry::newest_before`: which held checkpoint, if any, an audience
//! test finds strictly before a given sequence number.

use crate::registry::{Registry, Seq};
use crate::{ArenaCounts, CheckpointArena};

#[test]
fn newest_before_finds_the_newest_held_checkpoint_strictly_before_a_point() {
    let registry = Registry::new();
    assert_eq!(registry.newest_before(CheckpointArena::Nodes, Seq(0)), None);

    let lens = |nodes| ArenaCounts {
        nodes,
        entries: 0,
        children: 0,
    };
    let a = registry.register(lens(5));
    let b = registry.register(lens(9));

    assert_eq!(
        registry.newest_before(CheckpointArena::Nodes, a.seq()),
        None,
        "nothing is held before the very first checkpoint"
    );
    assert_eq!(
        registry.newest_before(CheckpointArena::Nodes, b.seq()),
        Some((a.seq(), 5)),
        "a is the newest held checkpoint strictly before b"
    );
    let after_both = Seq(b.seq().0 + 1);
    assert_eq!(
        registry.newest_before(CheckpointArena::Nodes, after_both),
        Some((b.seq(), 9)),
        "b is the newest held checkpoint strictly before a point after both"
    );

    registry.release(b);
    assert_eq!(
        registry.newest_before(CheckpointArena::Nodes, after_both),
        Some((a.seq(), 5)),
        "once b is released, a is the newest held checkpoint left"
    );
    registry.release(a);
}
