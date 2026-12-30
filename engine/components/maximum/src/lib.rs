//! Pure, independently selectable components for [`lupum`].
//!
//! Features make code available. The host must separately approve each
//! operation and its limits. No component registers itself or performs I/O.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;
#[cfg(all(test, feature = "audit"))]
extern crate std;

pub use lupum;

#[cfg(any(
    feature = "attest",
    feature = "audio",
    feature = "audit",
    feature = "finance",
    feature = "media",
    feature = "search",
    feature = "tabular"
))]
pub mod input;

#[cfg(feature = "attest")]
pub mod attest;
#[cfg(feature = "audio")]
pub mod audio;
#[cfg(feature = "audit")]
pub mod audit;
#[cfg(feature = "finance")]
pub mod finance;
#[cfg(feature = "media")]
pub mod media;
#[cfg(feature = "search")]
pub mod search;
#[cfg(feature = "tabular")]
pub mod tabular;
