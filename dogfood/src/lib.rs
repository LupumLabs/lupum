//! Deterministic fault injection for code that must survive the world, and the means to
//! trust what it says.
//!
//! One law: every nondeterministic decision is a choice among `ways`, and way 0
//! is the world behaving. A sweep, a seed, a ticket, a shrinker, and a fuzzer
//! are only sources of answers.
//!
//! - [`service`] acts out the world's faults, which must be survived.
//! - [`inspect`] plants bugs, which must be caught: a check that never fails proves
//!   nothing.
//! - [`tasting`] compares two implementations on the same choices, and keeps evidence on
//!   whether one may replace the other.
//!
//! `dogfood` is `#![no_std]` with zero external dependencies. Without the
//! default `alloc` feature, which needs atomic pointers, only [`tasting`], [`Seed`] and
//! [`Verdict`] remain.
#![no_std]
#![cfg_attr(not(feature = "alloc"), allow(rustdoc::broken_intra_doc_links))]

#[cfg(feature = "alloc")]
extern crate alloc;
#[cfg(test)]
extern crate std;

#[cfg(feature = "alloc")]
pub mod inspect;
#[cfg(all(test, feature = "alloc"))]
mod planted;
pub mod service;
pub mod tasting;
mod verdict;

pub use service::Seed;
#[cfg(feature = "alloc")]
pub use service::Ticket;
pub use verdict::Verdict;

#[cfg(all(doctest, feature = "alloc"))]
#[doc = include_str!("../README.md")]
struct Readme;
