//! Replicated plain text, registers, sets and maps, and causal application records.
//!
//! - [`Text`] replicates plain Unicode text by incremental [`text::Change`] or
//!   complete [`text::Snapshot`].
//! - [`DurableText`] pairs fixed-quota text editing with atomic compare-and-commit checkpoints
//!   and an idempotent retry journal.
//! - [`collections`] holds [`MultiValueRegister`], [`ObservedSet`] and [`ObservedMap`], which keep
//!   concurrent values, and exchange changes and claims as [`Text`] does.
//! - [`domain`] provides a causal store for immutable application-defined records with
//!   transactional [`domain::Preview`] commits and derived retirements.
//!
//! Each active writer requires an exclusive station ID for its history. Station assignment,
//! peer authentication, transport, and storage durability remain host responsibilities.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

#[cfg(any(feature = "std", test))]
extern crate std;

pub mod collections;
pub mod domain;
pub mod durable;
pub mod text;

#[doc(inline)]
pub use collections::{MultiValueRegister, ObservedMap, ObservedSet};
#[doc(inline)]
pub use durable::DurableText;

mod envelope;
mod wire;

pub use domain::{Scope, Writer};
pub use envelope::{Family, Header, Kind, peek};
#[doc(inline)]
pub use text::Text;
pub use wire::FrameError;

#[cfg(doctest)]
#[doc = include_str!("../README.md")]
mod readme_doctests {}
