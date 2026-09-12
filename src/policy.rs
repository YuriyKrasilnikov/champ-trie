//! Memory policy controlling how much scratch storage a map keeps warm.

/// Controls how much of a map's scratch storage stays warm between
/// mutations.
///
/// `#[non_exhaustive]` and built through [`new`](Self::new) plus a `with_*`
/// setter per field, so more fields can join `retained_scratch_bytes` later
/// without breaking existing construction.
#[non_exhaustive]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MemoryPolicy {
    /// Ceiling, in bytes, on the combined capacity of a map's scratch
    /// buffers. A mutation or a rollback that leaves them over this bound
    /// drops every one of those allocations instead of keeping it warm for
    /// the next call.
    pub retained_scratch_bytes: usize,
}

impl MemoryPolicy {
    const DEFAULT_RETAINED_SCRATCH_BYTES: usize = 1024 * 1024;

    /// Creates the default policy: a one mebibyte retained-scratch ceiling.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            retained_scratch_bytes: Self::DEFAULT_RETAINED_SCRATCH_BYTES,
        }
    }

    /// Returns a copy with the retained-scratch ceiling replaced.
    #[must_use]
    pub const fn with_retained_scratch_bytes(mut self, retained_scratch_bytes: usize) -> Self {
        self.retained_scratch_bytes = retained_scratch_bytes;
        self
    }
}

impl Default for MemoryPolicy {
    fn default() -> Self {
        Self::new()
    }
}
