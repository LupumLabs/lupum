//! Pure, bounded compatibility operations for recorded proof tooling.
//!
//! Serialization profiles name different historical digest domains. Callers
//! must select one explicitly; none authenticates an external invocation.

mod error;
mod json;
mod sharing;
#[cfg(test)]
mod tests;

pub use error::ErrorCode;
pub use json::{JsonFormat, JsonProfile, decode_json, encode_json};
pub use sharing::resolve_sharing;

use sha2::{Digest, Sha256};
use std::fmt;

/// A fail-closed refusal carrying the maintained category and source context.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error {
    /// Stable refusal category.
    pub code: ErrorCode,
    /// Location within the input or operation.
    pub path: String,
    /// Explanation without an implicit execution or adequacy claim.
    pub detail: String,
}

impl Error {
    /// Constructs a contextual refusal.
    pub fn new(code: ErrorCode, path: impl Into<String>, detail: impl Into<String>) -> Self {
        Self {
            code,
            path: path.into(),
            detail: detail.into(),
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "{} at {}: {}", self.code, self.path, self.detail)
    }
}

impl std::error::Error for Error {}

/// SHA-256 of the supplied bytes, represented in lowercase hexadecimal.
pub fn sha256(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

/// Maximum bytes admitted by the Intuitif JSON profile.
pub const MAX_BYTES: usize = 64 * 1024 * 1024;
/// Maximum unshared or expanded JSON node count for Intuitif.
pub const MAX_NODES: usize = 2_000_000;
/// Maximum expanded sharing payload: UTF-8 string values and object keys plus
/// stored decimal number bytes, counting every occurrence in the owned result.
/// Container/value overhead is bounded separately by `MAX_NODES` and depth.
pub const MAX_EXPANDED_PAYLOAD_BYTES: usize = 64 * 1024 * 1024;
/// Maximum emitted Intuitif Lean artifact size.
pub const MAX_OUTPUT: usize = 16 * 1024 * 1024;

/// The common result type for pure compatibility operations.
pub type Result<T> = std::result::Result<T, Error>;
