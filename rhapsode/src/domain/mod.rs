//! A causal store of immutable application records under one shared history, and its frames.
//!
//! The store comes from [`rhapsody::domain`]. A [`Domain`] shows the exact effect of every mutation
//! as a [`Preview`] before anything moves, and replicas converge once they have admitted the same
//! changes in any order. Record semantics belong to the application.
//!
//! [`Frames`] encode changes, snapshots and claims of [`Canonical`] records. A host with a format of
//! its own can inspect every exchanged value through its accessors and reconstruct it from its
//! parts.
//!
//! Always authenticate peers: any absorbed change can retire arbitrary live dots and advance
//! counters on any station.

pub(crate) mod frame;

pub use frame::Frames;
#[doc(inline)]
pub use rhapsody::domain::{
    Atom, Canonical, Change, Claim, Digest, Domain, DomainError, DomainLimits, Dot, DotRuns,
    Effect, Fingerprint, Holdings, Preview, Ready, Record, Resource, Run, Scope, Standing, Told,
    Uncovered, Writer,
};
