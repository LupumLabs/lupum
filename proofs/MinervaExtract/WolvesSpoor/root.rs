//! Extraction root for the `WolvesSpoor` model.
//!
//! Mounts both shipped sources unmodified. `spoor.rs` is mounted as `flow` because Lean would read
//! the prefix of `spoor.Clearance` as a field or parameter named `spoor`. See `mod.adoc`.

#![no_std]

extern crate alloc;

#[path = "../../../engine/wolves/src/capability.rs"]
pub mod capability;
#[path = "../../../engine/wolves/src/spoor.rs"]
pub mod flow;
