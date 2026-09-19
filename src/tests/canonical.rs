//! Canonical-form witnesses: same contents must produce the same live tree.
//!
//! The crate head invariant promises "same contents = same structure modulo
//! full-hash collision-entry order". These tests enforce it with the
//! strongest witness stack available in-process:
//!
//! - `structural_bytes` — the stable in-process description of the live tree,
//! - `len` and `adhash` — content-multiset witnesses,
//! - the collected `iter()` sequence — pins entry order, including
//!   collision-bucket order, which every write path here shares because all
//!   of them keep the first-occurrence position of a key and append new
//!   colliding keys at the bucket tail.
//!
//! Comparisons run across insertion orders and public write paths (insert,
//! bulk build, batch merge, whole-map rebuild, and remove).

mod build_paths;
mod collision_buckets;
mod exhaustive_paths;
mod random_paths;
mod support;
mod sync_paths;
mod write_order;
