//! Claims, evidence, and staleness for pinned projects.
//!
//! `wills` re-exports the pure deterministic core from [`will`] and adds the
//! host layer: bounded on-disk workspaces ([`workspace`]), Git pinning and
//! staging ([`git`]), supervised checker execution ([`exec`]), and the `wills`
//! command-line tool.

#![forbid(unsafe_code)]

pub mod exec;
pub mod git;
pub mod workspace;

pub use will::*;
pub use workspace::{LoadError, Loaded, SITE_MARKER, Workspace, publish_site};
