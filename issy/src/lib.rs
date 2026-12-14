//! Inference Satisfiability in Seeple yondmist
//!
//! Issy has three parts: a certificate checker, three macros, and one module
//! for each of its mathematics crates. No feature is on by default, and `full`
//! enables the macros and every module. The `cli` feature, which `full` leaves
//! out, builds the `issy` command line and adds no library items.
//!
//! ```toml
//! issy = { version = "0.2.0", features = ["macros"] }
//! ```
//!
//! [`bisimulation`] checks finite non-bisimilarity certificates. It is
//! available in every build and needs no allocation or library dependencies.
//!
#![cfg_attr(
    feature = "macros",
    doc = "The `macros` feature enables the three macros.
[`issy!`] emits ordinary Rust after Vav admits the Boolean expression.
`assert definition` also checks every Boolean input in const evaluation.
[`post`] attaches an obligation for the workspace's standalone-source verifier.
Ordinary compilation checks the form of the annotation. The verifier checks
the obligation against the compiler-extracted function.
[`settle`] attaches an Agda contract to a Boolean function. Compilation
settles admission only; Agda, checking the obligation that `issy settle emit`
writes, settles the named proof.
[`post`] parses with syn on rustc's thread, which gave at least 7.5 MiB of
stack in Vav's measurement, above the 5 MiB of
`vav::syntax::PARSER_STACK_BYTES`; [`issy!`] and [`settle`] recurse only to
their depth limits."
)]
#![cfg_attr(
    not(feature = "macros"),
    doc = "The `macros` feature, off in this build, enables the `issy!`, `post`
and `settle` macros."
)]
//!
//! The expansions work in `no_std` consumers. Native builds require Rust 1.98
//! or later and the Cargo dependencies. The verification tools run separately.
//!
//! # Modules
//!
//! Each module re-exports the crate of the same name, with that crate's
//! default features, behind the feature of the same name.
//!
//! - `affect`: finite cube and simplex geometry and the affine execution
//!   boundary, over `affectus` and `affectio`.
//! - `belle`: bounded implication logic, an Isabelle-like frontend, and
//!   finite-model interpretation.
//! - `intuit`: bounded, allocation-free intuitionistic forcing over finite
//!   information models.
//! - `intuitif`: bounded selection from caller-offered intuitionistic frontier
//!   probes.
//! - `potentia`: finite quivers and admitted free paths for directed semantics.
//! - `vav`: bounded Rust fragments for Boolean lowering, dependent captures,
//!   and owned sequencing. Vav needs `std`; the other modules are `no_std`.

#![no_std]
#![cfg_attr(docsrs, feature(doc_cfg))]

pub mod bisimulation;

#[cfg(feature = "macros")]
#[cfg_attr(docsrs, doc(cfg(feature = "macros")))]
#[doc(inline)]
pub use issy_macros::{issy, post, settle};

#[cfg(feature = "affect")]
#[cfg_attr(docsrs, doc(cfg(feature = "affect")))]
pub use affect;
#[cfg(feature = "belle")]
#[cfg_attr(docsrs, doc(cfg(feature = "belle")))]
pub use belle;
#[cfg(feature = "intuit")]
#[cfg_attr(docsrs, doc(cfg(feature = "intuit")))]
pub use intuit;
#[cfg(feature = "intuitif")]
#[cfg_attr(docsrs, doc(cfg(feature = "intuitif")))]
pub use intuitif;
#[cfg(feature = "potentia")]
#[cfg_attr(docsrs, doc(cfg(feature = "potentia")))]
pub use potentia;
#[cfg(feature = "vav")]
#[cfg_attr(docsrs, doc(cfg(feature = "vav")))]
pub use vav;
