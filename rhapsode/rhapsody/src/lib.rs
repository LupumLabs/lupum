//! Deterministic replicated registers, sets and maps, and the causal store under them.
//!
//! Built directly over `minerva` (causal order and dot contexts), `rhapsody` is the pure causal
//! state kernel shared across the LUPUM ecosystem:
//!
//! - [`collections`] holds [`MultiValueRegister`], [`ObservedSet`] and [`ObservedMap`]. They keep
//!   concurrent values and converge in any delivery order, with incremental receive deltas on
//!   [`ObservedSet`] and [`ObservedMap`].
//! - [`domain`] holds the store itself: immutable records of the application under one history,
//!   with transactional [`domain::Preview`] commits, and [`domain::DotRuns`] for that history.
//!
//! This crate is `#![no_std]` with `alloc`, `#![forbid(unsafe_code)]`, synchronous, and performs
//! no input or output. Nothing here is bytes: `rhapsode` composes on `rhapsody` to add portable
//! frames, replicated text, durable journals, and Python, Node.js, Ruby, and WebAssembly bindings,
//! while `fora` and deterministic Wasm components embed `rhapsody` directly with wire formats of
//! their own.
//!
//! Each active writer requires an exclusive station ID for its history. Station assignment, peer
//! authentication, transport and storage remain host responsibilities.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

#[cfg(test)]
extern crate std;

pub mod collections;
pub mod domain;

// Formal proofs elsewhere extract these two by name. Nothing here runs them, and both stay as they
// are until the proofs read `domain` and `collections`.
#[allow(dead_code)]
mod common;
#[allow(dead_code)]
mod core;

mod dots;
mod host;

#[doc(inline)]
pub use collections::{MultiValueRegister, ObservedMap, ObservedSet};
#[doc(inline)]
pub use domain::{Scope, Writer};

#[cfg(doctest)]
#[doc = include_str!("../README.md")]
mod readme_doctests {}
