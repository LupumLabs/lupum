//! Owned replicated registers and observed sets over Minerva's causal kernel.
//!
//! Each owner binds edits, synchronization, and snapshots to one [`Identity`].
//! Local operations publish before returning their [`Applied`] receipt. Receive
//! compares retained bindings and checks limits before publishing a merge.
//!
//! The caller supplies exclusive writer assignment, truthful causal evidence,
//! authentication, stable value semantics, and durability. Rust ownership does
//! not establish those deployment facts. In particular, cloning a snapshot does
//! not authorize another writer or make an older allocator safe to restore.
//!
//! Values and keys must retain their meaning, including through interior aliases.
//! `Clone`, `Eq`, and borrowed reads do not establish transitive immutability.
//! Binding checks cover retained evidence only, not discarded historical values.
//!
//! Functions and variants that expose Minerva's types, such as `kernel`,
//! `try_from_kernel`, `try_from_parts`, `context` and [`ElementId::dot`], follow
//! Minerva's version and are outside this crate's semver promise.
//!
//! This crate is synchronous and `no_std + alloc`. It owns no transport, clock,
//! persistence, membership policy, or background work. These frontend contracts
//! are tested against the shipped kernel; they are not a claim of full formal
//! verification of either the frontend or Minerva's composite CRDT operations.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

mod common;
mod core;
mod register;
mod set;
pub mod wire;

pub use common::{
    Applied, ElementId, Error, Identity, Limits, ReceiveReceipt, Resource, SyncLimits, SyncMode,
    SyncResponse, Writer,
};
pub use register::{
    MultiValueRegister, RegisterChange, RegisterClaim, RegisterEdit, RegisterRead, RegisterSnapshot,
};
pub use set::{ObservedSet, SetChange, SetClaim, SetEdit, SetSnapshot};

#[cfg(doctest)]
#[doc = include_str!("../README.md")]
mod readme_doctests {}
