//! Test-only CHAMP operation counters.
//!
//! On traced mutating executor paths, `hash_key` counts invocations of user key
//! `Hash`, not output streams: insertion/preparation fans one invocation into
//! route and content-key projections. `hash_value` counts the separate
//! content-value projection. Library builds keep this type zero-sized and the
//! recording methods compile to no-ops.

macro_rules! trace_events {
    ($($name:ident),* $(,)?) => {
        /// Counters mirroring the CHAMP operation vocabulary.
        ///
        /// Fields exist only while compiling the test suite.
        #[derive(Debug, Default, Clone, Copy, Eq, PartialEq)]
        pub struct TraceCounters {
            $(
                /// Number of `
                #[doc = stringify!($name)]
                /// ` events recorded.
                #[cfg(test)]
                pub $name: u64,
            )*
        }

        impl TraceCounters {
            /// Returns a fresh zeroed counter set.
            #[must_use]
            pub const fn new() -> Self {
                Self {
                    $(
                        #[cfg(test)]
                        $name: 0,
                    )*
                }
            }

            /// Resets all counters to zero.
            #[cfg(test)]
            pub const fn reset(&mut self) {
                #[cfg(test)]
                {
                    $( self.$name = 0; )*
                }
            }

            /// Returns a counter set holding `self - other` per field.
            ///
            /// Saturating subtraction guards against underflow when `self < other`.
            #[must_use]
            #[cfg(test)]
            pub const fn subtract(&self, _other: &Self) -> Self {
                Self {
                    $(
                        #[cfg(test)]
                        $name: self.$name.saturating_sub(_other.$name),
                    )*
                }
            }

            $(
                /// Records one `
                #[doc = stringify!($name)]
                /// ` event.
                ///
                /// # Panics
                ///
                /// Panics if the counter cannot represent one more event.
                /// This keeps overflow behaviour identical in debug and release builds.
                #[inline]
                #[allow(dead_code)]
                pub const fn $name(&mut self) {
                    #[cfg(test)]
                    {
                        self.$name = match self.$name.checked_add(1) {
                            Some(next) => next,
                            None => panic!("trace counter overflow"),
                        };
                    }
                }
            )*
        }
    };
}

trace_events!(
    hash_key,
    hash_value,
    create_entry,
    visit_node,
    compare_key,
    read_entry,
    read_child,
    copy_node,
    copy_entry_block,
    copy_child_block,
    write_node,
    write_child,
    write_entry,
    alloc_node,
    alloc_entry_block,
    alloc_child_block,
    retain_dead_node,
    retain_dead_entry,
    retain_dead_child,
    arena_grow,
    create_collision_node,
    create_inner_node,
    compact_visit_live_node,
    compact_copy_live_node,
    compact_discard_dead,
    update_root,
    update_adhash,
    checkpoint_create,
    rollback_arena,
    batch_dedup,
    group_by_path,
    reuse_unaffected_child,
    rebuild_subtree,
);
