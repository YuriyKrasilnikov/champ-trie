//! Test-only CHAMP operation counters.
//!
//! On traced mutating executor paths, `hash_key` counts invocations of user key
//! `Hash`, not output streams: insertion/preparation fans one invocation into
//! route and content-key projections. `hash_value` counts the separate
//! content-value projection. Library builds keep this type zero-sized and the
//! recording methods compile to no-ops.

macro_rules! trace_events {
    (user: [$($user:ident),* $(,)?], structural: [$($name:ident),* $(,)?]) => {
        /// Counters mirroring the CHAMP operation vocabulary.
        ///
        /// Fields exist only while compiling the test suite. The user events
        /// — hashing, comparing and cloning keys and values — also count how
        /// often they occur inside a write window, where no user code may
        /// run.
        #[derive(Debug, Default, Clone, Copy, Eq, PartialEq)]
        pub struct TraceCounters {
            $(
                /// Number of `
                #[doc = stringify!($user)]
                /// ` events recorded.
                #[cfg(test)]
                pub $user: u64,
            )*
            $(
                /// Number of `
                #[doc = stringify!($name)]
                /// ` events recorded.
                #[cfg(test)]
                pub $name: u64,
            )*
            /// Whether a write window is open.
            #[cfg(test)]
            pub in_write: bool,
            /// User events recorded while a write window was open.
            #[cfg(test)]
            pub user_code_in_write: u64,
        }

        impl TraceCounters {
            /// Returns a fresh zeroed counter set.
            #[must_use]
            pub const fn new() -> Self {
                Self {
                    $(
                        #[cfg(test)]
                        $user: 0,
                    )*
                    $(
                        #[cfg(test)]
                        $name: 0,
                    )*
                    #[cfg(test)]
                    in_write: false,
                    #[cfg(test)]
                    user_code_in_write: 0,
                }
            }

            /// Resets all counters to zero.
            #[cfg(test)]
            pub const fn reset(&mut self) {
                #[cfg(test)]
                {
                    $( self.$user = 0; )*
                    $( self.$name = 0; )*
                    self.user_code_in_write = 0;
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
                        $user: self.$user.saturating_sub(_other.$user),
                    )*
                    $(
                        #[cfg(test)]
                        $name: self.$name.saturating_sub(_other.$name),
                    )*
                    #[cfg(test)]
                    in_write: self.in_write,
                    #[cfg(test)]
                    user_code_in_write: self
                        .user_code_in_write
                        .saturating_sub(_other.user_code_in_write),
                }
            }

            /// Marks the opening of a write window.
            #[inline]
            pub const fn enter_write(&mut self) {
                #[cfg(test)]
                {
                    self.in_write = true;
                }
            }

            /// Marks the closing of a write window.
            #[inline]
            pub const fn leave_write(&mut self) {
                #[cfg(test)]
                {
                    self.in_write = false;
                }
            }

            $(
                /// Records one `
                #[doc = stringify!($user)]
                /// ` event, a user callback.
                ///
                /// # Panics
                ///
                /// Panics if the counter cannot represent one more event.
                /// This keeps overflow behaviour identical in debug and release builds.
                #[inline]
                #[allow(dead_code)]
                pub const fn $user(&mut self) {
                    #[cfg(test)]
                    {
                        self.$user = match self.$user.checked_add(1) {
                            Some(next) => next,
                            None => panic!("trace counter overflow"),
                        };
                        if self.in_write {
                            self.user_code_in_write += 1;
                        }
                    }
                }
            )*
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
    user: [hash_key, hash_value, create_entry, compare_key, clone_value],
    structural: [
    visit_node,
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
    reuse_plan_node,
    reuse_plan_entry_block,
    reuse_plan_child_block,
    ]
);
