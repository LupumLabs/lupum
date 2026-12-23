#![no_std]
#![forbid(unsafe_code)]
#![deny(missing_docs)]
#![deny(clippy::all, clippy::pedantic)]
#![deny(rustdoc::broken_intra_doc_links)]

//! Deterministic `no_std` session controller and wire communication interfaces
//! for `wdaemon` and external hosts in the Marcellus ecosystem.
//!
//! - [`controller`] owns bounded, branded multi-session admission, FIFO
//!   command delivery, and exclusive seat custody without I/O or clocks.
//! - [`protocol`] defines the validated wire vocabulary (`OpenPath`, `Request`,
//!   `Reply`, `OpenOutcome`) and sans-I/O framing primitives.
//! - [`io`] defines the minimal [`FrameRead`] and [`FrameWrite`] traits that
//!   `wdaemon` and external clients implement over their chosen transport.

extern crate alloc;

pub mod controller;
pub mod io;
pub mod protocol;

pub use io::{FrameRead, FrameWrite, IoError};
pub use protocol::{FrameError, OpenOutcome, OpenPath, PathError, Reply, Request};
