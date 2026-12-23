//! `wolves`: small, deterministic, fail-closed policy kernel for `lupum` and `wolfgang`.
//!
//! Design invariants:
//! - `#![no_std]` with `alloc`, zero I/O, zero clocks, and `#![forbid(unsafe_code)]`.
//! - Authority can only be attenuated (narrowed), never widened: for any two grants
//!   `a` and `b`, `a.attenuate(&b)` admits only actions permitted by both `a` and `b`.
//! - Fail-closed defaults: empty capability sets, `ToolAccessMode::DenyAll`, and
//!   strict data-classification egress ceilings deny any unrecognized or elevated request.
//! - Evaluation is pure and collects all violated invariants in canonical order without
//!   echoing raw secrets.
//! - `spoor` labels only accumulate by join, and a trail's API only raises it. A clearance
//!   admits exactly the labels below its ceiling, so flow checks are downward closed and
//!   distribute over join.
#![no_std]

#[cfg(feature = "alloc")]
extern crate alloc;
#[cfg(test)]
extern crate std;

#[cfg(feature = "alloc")]
pub mod capability;
#[cfg(feature = "alloc")]
pub mod decision;
#[cfg(feature = "alloc")]
pub mod security;
#[cfg(feature = "alloc")]
pub mod spoor;

#[cfg(feature = "alloc")]
pub use capability::{
    BudgetCeiling, Capability, CapabilitySet, DEFAULT_MAX_TOOL_ARG_BYTES, DataClassification,
    MAX_PRINCIPAL_ID_BYTES, MAX_TOOL_ARG_BYTES, MAX_TOOL_NAME_BYTES, PolicyGrant, PrincipalId,
    PrincipalIdError, ToolAccessMode, ToolPolicy, ToolPolicyError,
};
#[cfg(feature = "alloc")]
pub use decision::{PolicyDecision, PolicyRequest, PolicyViolation, evaluate_policy};
#[cfg(feature = "alloc")]
pub use security::{
    BoundedSecurityReport, DEFAULT_MAX_SCAN_BYTES, FindingCategory, MAX_BOUNDED_SECURITY_FINDINGS,
    MAX_BOUNDED_SECURITY_REDACTIONS, MAX_SCAN_BYTES, MIN_SCAN_BYTES, MaskReport, RedactionRecord,
    SecurityAction, SecurityFinding, SecurityReport, SensitiveKind, Severity, WolfgangConfig,
    WolfgangConfigError,
};
#[cfg(feature = "alloc")]
pub use spoor::{
    Clearance, FlowDenial, FlowViolation, Integrity, MAX_SOURCES, Raiser, Reach, Rise, SourceId,
    SourceSet, Spoor, Trail,
};
