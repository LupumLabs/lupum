//! `beowulf`: deterministic, linear-time policy enforcement, sensitive-data masking,
//! prompt-injection heuristics, and exploit scanning engine for `lupum` and `wolfgang`.
//!
//! Design invariants:
//! - `#![no_std]` with `alloc`, zero I/O, linear-time scanning with an explicit UTF-8
//!   byte ceiling (`max_scan_bytes`), and `#![forbid(unsafe_code)]`.
//! - Sensitive-data masking is idempotent and never echoes raw secrets in reports.
//! - [`PolicyEnforcer`] enforces [`wolves::PolicyGrant`] rules and inspection policies
//!   jointly, returning a single-use `#[must_use]` [`EnforcementPermit`] with an
//!   operation-specific payload only when every invariant holds, or a redacted
//!   [`EnforcementRejection`] when failing closed.
#![no_std]

extern crate alloc;
#[cfg(test)]
extern crate std;

pub use wolves;

pub mod enforcer;
mod json_sanitize;
pub mod mask;
pub mod scan;

pub use enforcer::{
    AdmittedChatTurn, AdmittedDataEgress, AdmittedToolCall, EnforcementPermit,
    EnforcementRejection, EnforcerConfigError, JsonOutputError, PolicyEnforcer, WolfgangInspector,
};
pub use mask::{
    bound_redacted_diagnostic, bounded_utf8_prefix, mask_baseline_secrets, mask_sensitive_text,
};
pub use scan::{scan_exploits, scan_prompt_injection};
