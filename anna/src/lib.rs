//! Exact byte prefixes, stream framing and crash recovery.
//!
//! `anna` is `#![no_std]` with `alloc` and has no runtime dependencies.
//! Callers handle I/O and any repair. Prefix recognition and format classification
//! use no heap allocation. Static [horizon analysis](discriminate::horizon) can allocate.
//!
//! - [`lines`]: newline-ended messages under a length ceiling.
//! - [`log`]: the records of an append-only log, and what a crash left at its end.
//! - [`json`]: whether bytes are a compact JSON object that was cut short.
//! - [`shape`]: the same for JSON whose fields are known, down to the last byte.
//! - [`sse`]: incremental WHATWG Server-Sent Events decoding under line and event ceilings.
//! - [`content_length`]: incremental `Content-Length` header/body framing under strict ceilings.
//! - [`binlog`]: length-prefixed binary logs, and what a crash left at their end.
//! - [`binshape`]: exact prefixes of bounded, self-delimiting binary records.
//! - [`discriminate`]: which formats could have written a prefix.
//!
//! The framing rules for [`lines`], [`log`] and [`binlog`] are tested here and
//! proved for their extracted decision functions in `proofs/MinervaExtract/Anna`.
//!
//! - With the same verification decisions, splitting input preserves delivered
//!   records, positions, pending bytes and terminal errors.
//! - An overlong line stops at the first excess byte. The error is permanent
//!   on [`log::Reader`] and recoverable with [`lines::Lines::drain_overlong`].
//!   An oversized binary frame stops at its header.
//! - An incomplete frame cannot be delivered. For a prefix-free line format,
//!   a sound strict-prefix predicate cannot mark a whole record torn.
//!
//! Any repair still requires the [documented storage conditions](log).
//! I/O, buffer allocation and caller-supplied verification remain external.
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;
#[cfg(test)]
extern crate std;

#[cfg(doctest)]
#[doc = include_str!("../README.md")]
struct Readme;

pub mod binlog;
pub mod binshape;
mod buffer;
#[path = "horizon/classes.rs"]
mod classes;
pub mod content_length;
pub mod discriminate;
mod first;
mod horizon;
pub mod json;
pub mod lines;
pub mod log;
mod paths;
mod position;
mod prefix;
pub mod shape;
pub mod sse;
mod utf8;
mod wire;
