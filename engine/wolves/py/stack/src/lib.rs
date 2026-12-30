//! Findings, gates, dates, and declared stacks for the Python package of `wolves`.
//!
//! `wolves.assessment`, `wolves.date`, and `wolves.stack` are made from these modules. No Rust
//! program that builds on `wolves` needs them, so they are not part of that crate.
//!
//! - `assessment` gates pass only what a finished assessor reports and the policy tolerates or a
//!   waiver excuses, on a `date` that the host supplies.
//! - `stack` reports every dependency, license, and owner that a declared ledger does not permit or
//!   does not know.
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;
#[cfg(test)]
extern crate std;

pub mod assessment;
pub mod date;
#[cfg(feature = "serde")]
mod decode;
pub mod stack;

// The modules, and the source that `decode` shares with `wolves`, name these by `crate::`.
#[cfg(all(test, feature = "serde"))]
use wolves::spoor;
use wolves::{capability, scope, security};
