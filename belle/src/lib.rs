//! Bounded Pure-style implication with an opaque natural-deduction boundary.
//!
//! Propositions are syntax. A [`Theorem`] retains every undischarged hypothesis;
//! it is closed only when [`Theorem::hypotheses`] is empty. This fragment grants
//! no Vav execution capability and admits no external proof into its theorem kernel.
//! A [`term::Term`] also retains which slot each assumption uses; erasure to a
//! [`Theorem`] is one-way.
//! The opt-in `frontend` feature admits Boolean definitions and scoped expressions
//! through Vav. The companion `issy` crate exposes the `issy!` macro.
//! The `certificate` module decodes transport candidates without granting proof status.
//! The [`isar`] module preserves source tokens and parses bounded statement headers;
//! it does not elaborate Isar commands or resolve Rust names.
//!
//! ```
//! use belle::{Formula, Theorem};
//!
//! let p = Formula::parse("P")?;
//! let identity = Theorem::assume(p.clone()).introduce(&p)?;
//! assert!(identity.hypotheses().is_empty());
//! assert_eq!(identity.conclusion().to_string(), "(P ==> P)");
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

#![no_std]
#![cfg_attr(docsrs, feature(doc_cfg))]

extern crate alloc;

#[cfg(feature = "frontend")]
pub mod frontend;

#[cfg(feature = "intuit")]
pub mod interpretation;

pub mod certificate;
pub mod isar;
pub mod term;

mod formula;
mod kernel;
mod parse;

pub use formula::{Formula, FormulaLimit, MAX_ATOM_BYTES, MAX_DEPTH, MAX_NODES};
pub use kernel::{MAX_HYPOTHESES, RuleError, Theorem};
pub use parse::{MAX_SOURCE_BYTES, ParseError, ParseErrorKind};
