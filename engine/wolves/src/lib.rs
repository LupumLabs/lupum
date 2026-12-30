#![cfg_attr(feature = "alloc", doc = include_str!("front.md"))]
#![cfg_attr(
    not(feature = "alloc"),
    doc = "Policy for agents and their tools. All of it needs the feature `alloc`, which is on by default."
)]
#![no_std]

#[cfg(feature = "alloc")]
extern crate alloc;
#[cfg(test)]
extern crate std;

#[cfg(feature = "alloc")]
pub mod affordance;
#[cfg(feature = "serde")]
mod decode;
#[cfg(feature = "alloc")]
pub mod gang;
#[cfg(feature = "alloc")]
pub mod lineage;
#[cfg(feature = "alloc")]
pub mod policy;
#[cfg(feature = "alloc")]
pub mod relay;
#[cfg(feature = "alloc")]
pub mod scope;
#[cfg(feature = "alloc")]
pub mod security;

// From here on, the paths of 0.1.3. Each leads to something that one of the modules above has, and goes with 0.2.0.
// `tests/old_paths.rs` has them all.
#[cfg(feature = "alloc")]
#[doc(hidden)]
pub mod capability;
#[cfg(feature = "alloc")]
#[doc(hidden)]
pub mod decision {
    pub use crate::policy::{
        PolicyDecision, PolicyRequest, PolicyViolation, evaluate as evaluate_policy,
    };
}
#[cfg(feature = "alloc")]
#[doc(hidden)]
pub mod spoor;

#[cfg(feature = "alloc")]
#[doc(hidden)]
pub use capability::{
    BudgetCeiling, Capability, CapabilitySet, DEFAULT_MAX_TOOL_ARG_BYTES, DataClassification,
    MAX_PRINCIPAL_ID_BYTES, MAX_TOOL_ARG_BYTES, MAX_TOOL_NAME_BYTES, PolicyGrant, PrincipalId,
    PrincipalIdError, ToolAccessMode, ToolPolicy, ToolPolicyError,
};
#[cfg(feature = "alloc")]
#[doc(hidden)]
pub use decision::{PolicyDecision, PolicyRequest, PolicyViolation, evaluate_policy};
#[cfg(feature = "alloc")]
#[doc(hidden)]
pub use security::{
    BoundedSecurityReport, DEFAULT_MAX_SCAN_BYTES, FindingCategory, MAX_BOUNDED_SECURITY_FINDINGS,
    MAX_BOUNDED_SECURITY_REDACTIONS, MAX_SCAN_BYTES, MIN_SCAN_BYTES, MaskReport, RedactionRecord,
    SecurityAction, SecurityFinding, SecurityReport, SensitiveKind, Severity, WolfgangConfig,
    WolfgangConfigError,
};
#[cfg(feature = "alloc")]
#[doc(hidden)]
pub use spoor::{
    Clearance, FlowDenial, FlowViolation, Integrity, MAX_SOURCES, Raiser, Reach, Rise, SourceId,
    SourceSet, Spoor, Trail,
};
