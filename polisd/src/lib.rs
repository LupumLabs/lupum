//! The Polis Daemon (`polisd`): LUPUM's local-first coordination wire protocol
//! and permissive client SDK.
//!
//! By default this crate is `#![no_std]` + `alloc` and exports the canonical
//! [`wire`] protocol (validated names, opaque handles, scopes, envelopes,
//! typed writes, typed queries, and correlated reply/receipt decoders).
//!
//! Enable feature `client` for the synchronous `client` driver (`Client`,
//! `Transport`, `Extension`, `PreparedExtension`) and, on Linux and macOS, the
//! private local `UnixDoor` socket transport. This crate has no global runtime,
//! executable entry point, or dependency on the AGPL application.

#![no_std]
#![forbid(unsafe_code)]
#![deny(missing_docs)]

extern crate alloc;

#[cfg(feature = "client")]
extern crate std;

#[cfg(feature = "client")]
pub mod client;
#[cfg(all(feature = "client", any(target_os = "linux", target_os = "macos")))]
mod local;
pub mod wire;
