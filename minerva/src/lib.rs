//! `no_std`-first primitives for causal ordering in distributed systems.
//!
//! [`kairos`] provides thread-safe and single-threaded Hybrid Logical Clocks. Its 128-bit
//! [`Kairos`](kairos::Kairos) stamp orders physical time, logical time, a
//! caller-defined kairotic tag, and station identity.
//!
//! [`metis`] adds causal delivery, exact dot sets, stability tracking,
//! causal stores, sequence CRDTs, and recorded membership. Its witness types
//! distinguish proven state from raw input at compile time.
//!
//! The companion [`intuit`](https://github.com/LupumLabs/lupum/tree/main/intuit)
//! crate evaluates persistent propositional formulas over finite information models.
//!
//! The optional `chronos` adapter provides OS-backed time sources when the
//! `std` feature is enabled. The core remains `no_std`.
//!
//! Minerva owns mechanism. It validates structure, preserves causal
//! invariants, returns typed refusals, and offers explicit resource bounds.
//! Callers own trust, retry, conflict resolution, reclamation, and membership
//! policy.
//!
//! # Example
//!
//! Two replicas write one sequence and converge:
//!
//! ```
//! use minerva::kairos::{Clock, TickCounter};
//! use minerva::metis::{Anchor, Composer, DotSet, Locus, Rhapsody, Vouched};
//!
//! let clock = Clock::with_default_config(TickCounter::new(), 1)?;
//! let mut ada = Composer::<Rhapsody>::new(1);
//! let mut bea = Composer::<Rhapsody>::new(2);
//!
//! // Ada writes one element. The write mints a dot: the element's identity.
//! let rank = clock.now(0u16);
//! let (_dot, _delta) = ada.compose(|assigned| {
//!     let mut rhapsody = Rhapsody::new();
//!     assert!(rhapsody.weave(assigned, Locus { anchor: Anchor::Origin, rank }));
//!     (rhapsody, DotSet::new())
//! });
//!
//! // Bea absorbs what Ada owes her. Both replicas read the same order.
//! let owed = ada.owed_to(bea.state().context());
//! let _ = bea.absorb(Vouched::trust(1, &owed));
//! assert_eq!(ada.state().store().order(), bea.state().store().order());
//! # Ok::<(), minerva::kairos::ClockError>(())
//! ```
//!
//! [The first-document chapter](https://github.com/LupumLabs/lupum/blob/main/minerva/docs/journey/first-document.typ)
//! extends this example to a full replicated document.
#![cfg_attr(docsrs, feature(doc_cfg))]
#![deny(clippy::all)]
#![deny(clippy::dbg_macro)]
#![deny(clippy::cargo)]
#![deny(clippy::nursery)]
#![deny(clippy::pedantic)]
#![deny(missing_docs)]
#![forbid(unsafe_code)]
#![deny(unsafe_op_in_unsafe_fn)]
#![deny(unused_results)]
#![no_std]

#[cfg(feature = "std")]
extern crate std;

/// Keep the published example checked against the public API.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
mod readme_doctests {}

pub mod kairos;

mod kripke;

// Quiver presentations consume the model outside the extracted explorer core.
mod kripke_quiver;

// Lock programs as a model for the explorer; outside `kripke`, which the
// extraction probes copy.
mod deadlock;

// Consumer fixtures stay outside the module copied by the extraction probes.
#[cfg(test)]
mod kripke_fixtures;

pub mod metis;

pub mod presentation;

#[cfg(feature = "std")]
pub mod chronos;
