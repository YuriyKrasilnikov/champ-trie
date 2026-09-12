//! Kinds of commands applied inside an open write window, recorded without
//! their payload for exact-sequence assertions in tests.

use super::ChampArena;

/// Kind of one applied command, recorded without its payload.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CommandKind {
    /// A node write.
    Node,
    /// A child-pointer write.
    Child,
    /// An entry write.
    Entry,
}

impl<K, V> ChampArena<K, V> {
    /// Kinds of commands applied so far in the write window currently open,
    /// in application order.
    pub fn applied(&self) -> &[CommandKind] {
        &self.applied
    }
}
