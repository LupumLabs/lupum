//! An affine execution boundary over duplicable contexts.
//!
//! [`Computation`] owns one suspended callback. Sequencing, reindexing, and
//! execution consume it; nothing copies it. A context is `Copy`: `bind` gives
//! the same point to both stages, and a diagonal duplicates coordinates, never
//! a callback, a result, or a resource. Resources enter through an exclusive
//! borrow at `run`.
//!
//! This crate defines no geometry. [`Substitution`] is the only way to change
//! the context type; it is sealed, and this crate implements it for exactly
//! the checked maps of `affectus` that are substitutions: `CubeMap`. A new
//! geometry enters by extending `affectus` and this crate together.
//!
//! This is a constant-resource prototype, not a Rust effect checker or a proof
//! of callback purity, termination, or dependent Kleisli extension.
//! Allocation and Rust destructors remain ordinary host effects. Dropping a
//! computation drops its captures; execution is at most once, not mandatory.

#![no_std]

extern crate alloc;

mod computation;
pub mod desc;
mod substitution;

pub use computation::Computation;
pub use substitution::Substitution;
