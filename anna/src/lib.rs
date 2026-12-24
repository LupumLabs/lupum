//! Whole messages out of a stream that may be cut anywhere.
//!
//! `anna` is `#![no_std]` with `alloc`, has no dependencies, and performs no I/O: the caller reads
//! bytes, hands them over in whatever pieces they arrive, and carries out any repair itself.
//!
//! - [`lines`]: newline-ended messages under a length ceiling.
//! - [`log`]: the records of an append-only log, and what a crash left at its end.
//! - [`json`]: whether bytes are a compact JSON object that was cut short.
//! - [`shape`]: the same for JSON whose fields are known, down to the last byte.
//!
//! Three properties hold throughout, each under a property test:
//! - how the input is split into pieces never changes what comes out;
//! - no more than the ceiling is held of any one message, and a longer one is an error for good;
//! - a log's end is called torn only if its bytes could not be a whole record.
#![no_std]

extern crate alloc;
#[cfg(test)]
extern crate std;

#[cfg(doctest)]
#[doc = include_str!("../README.md")]
struct Readme;

pub mod json;
pub mod lines;
pub mod log;
pub mod shape;
