//! Kinds of commands applied inside an open write window, recorded without
//! their payload for exact-sequence assertions in tests.

use super::ChampArena;

/// Kind of one applied command, recorded without its payload.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CommandKind {
    /// An entry write.
    Entry,
    /// A node write that changed only the `AdHash` field.
    Fingerprint,
    /// A node write that replaced the whole record.
    Node,
    /// A child-pointer write.
    Child,
}

impl<K, V> ChampArena<K, V> {
    /// Kinds of commands applied so far in the write window currently open,
    /// in application order.
    pub fn applied(&self) -> &[CommandKind] {
        &self.applied
    }
}
