//! What an agent may do: a grant for each principal, and the decision on each request.
//!
//! A [`PolicyGrant`] says which [`Capability`] a principal has, which tools it may call, how confidential the data
//! may be that it sends out, and what it may spend. [`evaluate`] holds one [`PolicyRequest`] against it, and what a
//! scanner has [found](crate::security), if one was asked.
//!
//! Invariants:
//! - It fails closed. [`PolicyGrant::deny_all`] has no capability and no tool, and
//!   [`DataClassification::Restricted`] data never leaves the trust boundary.
//! - A request is what the host says it is. Where the grant has a ceiling for it, a call of a model is refused if it
//!   does not say its cost or its tokens, and a tool call if it does not say its count. But a tool call without
//!   [`tool_arg_bytes`](PolicyRequest::tool_arg_bytes) is not held against the limit on arguments, so a host gives the
//!   size each time.
//! - Authority only narrows. [`PolicyGrant::attenuate`] admits what both grants admit, so what is passed on is never
//!   more than there was.
//! - A [`PolicyDecision::Deny`] has every violation, in one order, and none of them has the name of a tool or an
//!   argument, which could hold a secret.
//! - Direct `serde::Deserialize` on [`PolicyGrant`], [`ToolPolicy`], [`ToolAccessMode`], and [`PrincipalId`]
//!   validates values after decoding without imposing outer wire-frame or collection-cardinality pre-allocation
//!   bounds; untrusted wire inputs must decode through `RelayClaim` (under `serde`) or enforce a bounded raw frame
//!   size before deserializing.
//!
//! ```
//! use wolves::policy::{
//!     Capability, CapabilitySet, DataClassification, PolicyGrant, PolicyRequest, PrincipalId, ToolPolicy, evaluate,
//! };
//!
//! let mut grant = PolicyGrant::deny_all(PrincipalId::new("ada")?);
//! grant.capabilities = CapabilitySet::from_atom(Capability::ToolInvoke);
//! grant.tool_policy = ToolPolicy::allow_only(["read_file"], 1024)?;
//!
//! let tools = CapabilitySet::from_atom(Capability::ToolInvoke);
//! let mut request = PolicyRequest::new(tools, DataClassification::Internal, false);
//! request.tool_name = Some("read_file");
//! request.tool_arg_bytes = Some(120);
//! assert!(evaluate(&grant, &request, None).is_allowed());
//!
//! // To send something out takes a capability of its own, whether or not the caller says so.
//! request.is_external_egress = true;
//! let decision = evaluate(&grant, &request, None);
//! assert_eq!(decision.violations()[0].to_string(), "missing required capabilities: data_egress");
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

mod decision;
mod level;

pub use decision::{PolicyDecision, PolicyRequest, PolicyViolation, evaluate};
pub use level::UnknownLevel;

#[doc(inline)]
pub use crate::capability::{
    BudgetCeiling, Capability, CapabilitySet, DEFAULT_MAX_TOOL_ARG_BYTES, DataClassification,
    MAX_PRINCIPAL_ID_BYTES, MAX_TOOL_ARG_BYTES, MAX_TOOL_NAME_BYTES, PrincipalId, PrincipalIdError,
    ToolAccessMode, ToolPolicy, ToolPolicyError, is_valid_tool_name,
};
// `src/capability.rs` is pinned, and says the old name there. This comes before what it says.
/// All that one principal may do. [`evaluate`] holds each request against it.
///
#[doc(inline)]
pub use crate::capability::PolicyGrant;
