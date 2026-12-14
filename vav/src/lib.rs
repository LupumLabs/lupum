//! Admitted fragments of the Issy workspace's developing dCBPV+ language.
//!
//! Boolean lowering, dependent captures, supported assignments, and owned
//! sequencing retain their source and scope invariants. [`surface`] gives
//! owned sequences a concrete syntax. Issy provides the frontend macros; proof
//! orchestration stays in tools such as the `issy` command line. The
//! optional `quiver` feature interprets Potentia free paths in the telescope
//! fragment.
//!
//! ```
//! use vav::boolean::Program;
//!
//! let program = Program::parse(quote::quote! {
//!     fn meet(x: ::core::primitive::bool, y: ::core::primitive::bool)
//!         -> ::core::primitive::bool { x && y }
//! })?;
//! let term = program.lower();
//! assert_eq!(term.arity(), 2);
//! assert_eq!(term.agda()?.as_str(), "(branch (param fzero) (param (fsuc fzero)) (lit false))");
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

#![cfg_attr(docsrs, feature(doc_cfg))]

#[cfg(doctest)]
#[doc = include_str!("../README.md")]
mod readme_doctests {}

pub mod admission;
pub mod assignment;
pub mod boolean;
pub mod cell;
pub mod finite;
pub mod fragment;
pub mod owned;
#[cfg(feature = "quiver")]
pub mod quiver;
pub mod record;
pub mod sequence_family;
pub mod surface;
pub mod syntax;
pub mod telescope;
pub mod vector;

mod debug;

#[cfg(test)]
mod tests;
