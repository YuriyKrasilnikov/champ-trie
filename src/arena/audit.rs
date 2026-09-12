//! Read-path audit, test builds only: once a within-plan reuse (see
//! [`dying`](super::dying)) has claimed a node, entry or child block a plan
//! marked dying, nothing later in the same plan may read it — its slot now
//! belongs to a pending write, and a read would see stale, dead content
//! instead. Preparation for one operation visits each node once in post
//! order, so a well-formed plan never triggers this.

use safe_bump::Idx;

use crate::node::{Entry, Node};

use super::ChampArena;

impl<K, V> ChampArena<K, V> {
    /// Panics if `idx` names a node the running plan has already reused.
    pub(super) fn assert_node_not_dying(&self, idx: Idx<Node<K, V>>) {
        assert!(
            !self.reused_in_plan_nodes.contains(&idx),
            "prepare read a node after a within-plan reuse claimed it"
        );
    }

    /// Panics if `idx` falls inside an entry block the running plan has
    /// already reused.
    pub(super) fn assert_entry_not_dying(&self, idx: Idx<Entry<K, V>>) {
        assert!(
            !self
                .reused_in_plan_entries
                .iter()
                .any(|block| block.contains(idx)),
            "prepare read an entry from a block a within-plan reuse claimed"
        );
    }

    /// Panics if `idx` falls inside a child block the running plan has
    /// already reused.
    pub(super) fn assert_child_not_dying(&self, idx: Idx<Idx<Node<K, V>>>) {
        assert!(
            !self
                .reused_in_plan_children
                .iter()
                .any(|block| block.contains(idx)),
            "prepare read a child from a block a within-plan reuse claimed"
        );
    }
}
