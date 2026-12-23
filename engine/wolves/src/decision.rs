//! Pure, deterministic, fail-closed policy evaluation over [`PolicyGrant`] and
//! [`SecurityReport`].

use alloc::vec::Vec;
use core::{fmt, num::NonZeroU32};

#[cfg(feature = "serde")]
use serde::Serialize;

use crate::{
    capability::{Capability, CapabilitySet, DataClassification, MAX_TOOL_ARG_BYTES, PolicyGrant},
    security::SecurityReport,
};

/// Structured inputs describing an operation submitted to [`evaluate_policy`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PolicyRequest<'a> {
    /// Explicit capabilities required to execute this operation.
    ///
    /// [`evaluate_policy`] additionally derives mandatory [`Capability::DataEgress`] when
    /// `is_external_egress` is `true`, and [`Capability::ToolInvoke`] when any tool field is set.
    pub required_capabilities: CapabilitySet,
    /// Classification of the payload being processed or transmitted.
    pub data_classification: DataClassification,
    /// `true` when the payload will cross an external network or third-party upstream boundary.
    pub is_external_egress: bool,
    /// `true` when sensitive-data masking is active for this operation.
    ///
    /// External egress of [`DataClassification::Confidential`] payloads fails closed unless
    /// `sensitive_masking_active` is `true`.
    pub sensitive_masking_active: bool,
    /// Optional tool name when evaluating a tool invocation.
    pub tool_name: Option<&'a str>,
    /// Serialized byte length of tool arguments when evaluating a tool invocation.
    pub tool_arg_bytes: Option<usize>,
    /// Optional estimated or worst-case cost in micro-USD.
    pub estimated_cost_micro_usd: Option<u64>,
    /// Optional estimated or upper-bound token count.
    pub estimated_tokens: Option<u32>,
    /// Optional 1-based ordinal tool-call count (including the current invocation).
    pub tool_call_count: Option<NonZeroU32>,
}

impl<'a> PolicyRequest<'a> {
    /// Constructs a request requiring `required_capabilities` over `data_classification`.
    pub const fn new(
        required_capabilities: CapabilitySet,
        data_classification: DataClassification,
        is_external_egress: bool,
    ) -> Self {
        Self {
            required_capabilities,
            data_classification,
            is_external_egress,
            sensitive_masking_active: false,
            tool_name: None,
            tool_arg_bytes: None,
            estimated_cost_micro_usd: None,
            estimated_tokens: None,
            tool_call_count: None,
        }
    }
}

/// Deterministic, redacted policy violation recorded when [`evaluate_policy`] fails closed.
///
/// Untrusted strings (such as raw tool names or arguments) are intentionally omitted so
/// denial envelopes and `Display` output cannot leak credentials or sensitive payloads.
#[derive(Clone, Debug, Eq, PartialEq)]
#[cfg_attr(feature = "serde", derive(Serialize))]
#[cfg_attr(feature = "serde", serde(tag = "kind", rename_all = "snake_case"))]
pub enum PolicyViolation {
    /// Grant itself failed structural invariant validation (invalid tool names or byte bounds).
    InvalidPolicyGrant,
    /// One or more required capabilities were absent from the grant.
    MissingCapabilities {
        /// Exact subset of required capabilities missing from the grant.
        missing: CapabilitySet,
    },
    /// External egress was attempted for data above the grant's classification ceiling
    /// (or for [`DataClassification::Restricted`], which unconditionally forbids egress).
    ClassificationExceedsEgressCeiling {
        /// Classification of the attempted payload.
        data: DataClassification,
        /// Highest classification permitted to egress under the grant.
        ceiling: DataClassification,
    },
    /// External egress of [`DataClassification::Confidential`] data requires sensitive masking.
    ConfidentialEgressRequiresMasking,
    /// Tool invocation was not permitted by the grant's [`crate::ToolPolicy`].
    ToolDenied,
    /// Tool arguments exceeded the grant's byte ceiling (either before or after masking).
    ToolArgsTooLarge {
        /// Observed serialized argument byte length.
        actual_bytes: usize,
        /// Configured maximum argument byte length.
        max_bytes: usize,
    },
    /// A tool operation was requested without a tool name.
    ToolNameMissing,
    /// Tool arguments were not structurally valid JSON or could not be safely sanitized.
    ToolArgsInvalidJson,
    /// Grant configures a cost ceiling for model dispatch, but the request omitted an estimate.
    MissingCostEstimate {
        /// Configured ceiling in micro-USD.
        ceiling_micro_usd: u64,
    },
    /// Estimated cost exceeded the grant's micro-USD ceiling.
    CostCeilingExceeded {
        /// Observed or estimated cost in micro-USD.
        estimated_micro_usd: u64,
        /// Configured ceiling in micro-USD.
        ceiling_micro_usd: u64,
    },
    /// Grant configures a token ceiling for model dispatch, but the request omitted an estimate.
    MissingTokenEstimate {
        /// Configured token ceiling.
        ceiling_tokens: u32,
    },
    /// Estimated tokens exceeded the grant's token ceiling.
    TokenCeilingExceeded {
        /// Observed or estimated tokens.
        estimated_tokens: u32,
        /// Configured token ceiling.
        ceiling_tokens: u32,
    },
    /// Grant configures a tool-call limit, but the tool request omitted a call count.
    MissingToolCallCount {
        /// Configured tool-call limit.
        limit: u16,
    },
    /// Tool-call count exceeded the grant's per-loop limit.
    ToolCallLimitExceeded {
        /// Observed or requested 1-based tool-call ordinal.
        requested: u32,
        /// Configured tool-call limit.
        limit: u16,
    },
    /// Deterministic security inspection (`wolfgang` / `beowulf`) produced blocking findings.
    SecurityFindingsBlocked {
        /// Number of findings recorded in the blocking security report.
        finding_count: usize,
    },
}

impl fmt::Display for PolicyViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidPolicyGrant => f.write_str("policy grant failed invariant validation"),
            Self::MissingCapabilities { missing } => {
                write!(f, "missing required capabilities: {missing}")
            }
            // No ceiling admits restricted data, so naming one would suggest raising it.
            Self::ClassificationExceedsEgressCeiling {
                data: DataClassification::Restricted,
                ..
            } => f.write_str("restricted data may never cross an external egress boundary"),
            Self::ClassificationExceedsEgressCeiling { data, ceiling } => write!(
                f,
                "data classification {data:?} exceeds egress ceiling {ceiling:?}"
            ),
            Self::ConfidentialEgressRequiresMasking => f.write_str(
                "confidential external egress requires sensitive-data masking to be enabled",
            ),
            Self::ToolDenied => f.write_str("requested tool is denied by policy"),
            Self::ToolArgsTooLarge {
                actual_bytes,
                max_bytes,
            } => write!(
                f,
                "tool arguments size {actual_bytes} exceeds policy ceiling {max_bytes}"
            ),
            Self::ToolNameMissing => f.write_str("tool operation requested without a tool_name"),
            Self::ToolArgsInvalidJson => {
                f.write_str("tool arguments are not valid JSON for safe policy sanitization")
            }
            Self::MissingCostEstimate { ceiling_micro_usd } => write!(
                f,
                "cost estimate required because grant enforces ceiling {ceiling_micro_usd} micro-USD"
            ),
            Self::CostCeilingExceeded {
                estimated_micro_usd,
                ceiling_micro_usd,
            } => write!(
                f,
                "estimated cost {estimated_micro_usd} micro-USD exceeds ceiling {ceiling_micro_usd}"
            ),
            Self::MissingTokenEstimate { ceiling_tokens } => write!(
                f,
                "token estimate required because grant enforces ceiling {ceiling_tokens} tokens"
            ),
            Self::TokenCeilingExceeded {
                estimated_tokens,
                ceiling_tokens,
            } => write!(
                f,
                "estimated tokens {estimated_tokens} exceed ceiling {ceiling_tokens}"
            ),
            Self::MissingToolCallCount { limit } => write!(
                f,
                "tool call count required because grant enforces limit {limit}"
            ),
            Self::ToolCallLimitExceeded { requested, limit } => {
                write!(f, "tool call count {requested} exceeds limit {limit}")
            }
            Self::SecurityFindingsBlocked { finding_count } => write!(
                f,
                "security inspection blocked operation ({finding_count} finding(s))"
            ),
        }
    }
}

/// Deterministic outcome produced by [`evaluate_policy`].
#[derive(Clone, Debug, Eq, PartialEq)]
#[cfg_attr(feature = "serde", derive(Serialize))]
#[cfg_attr(feature = "serde", serde(tag = "decision", rename_all = "snake_case"))]
pub enum PolicyDecision {
    /// Operation satisfied every policy rule with no findings or redactions.
    Allow,
    /// Operation satisfied every policy rule after masking sensitive data.
    AllowWithRedactions {
        /// Count of masked sensitive spans.
        redaction_count: usize,
    },
    /// Operation satisfied policy rules while recording non-blocking audit findings.
    AuditOnly {
        /// Count of recorded non-blocking findings.
        finding_count: usize,
        /// Count of masked sensitive spans.
        redaction_count: usize,
    },
    /// Operation failed closed with one or more violated invariants.
    Deny {
        /// Complete canonical list of violated invariants.
        violations: Vec<PolicyViolation>,
    },
}

impl PolicyDecision {
    /// Returns `true` iff the operation is permitted to proceed.
    pub const fn is_allowed(&self) -> bool {
        !matches!(self, Self::Deny { .. })
    }

    /// Returns the slice of recorded violations (`&[]` when allowed).
    pub fn violations(&self) -> &[PolicyViolation] {
        match self {
            Self::Deny { violations } => violations.as_slice(),
            Self::Allow | Self::AllowWithRedactions { .. } | Self::AuditOnly { .. } => &[],
        }
    }
}

/// Evaluates `request` and optional `security` report against `grant` deterministically.
///
/// Never short-circuits: derives mandatory operation capabilities from `request` fields,
/// enforces fail-closed budget ceilings when accounting estimates are absent, and collects
/// all violated invariants in canonical order.
pub fn evaluate_policy(
    grant: &PolicyGrant,
    request: &PolicyRequest<'_>,
    security: Option<&SecurityReport>,
) -> PolicyDecision {
    let mut violations = Vec::new();

    // 0. Validate grant invariants first so manually constructed invalid grants fail closed.
    if grant.validate().is_err() {
        violations.push(PolicyViolation::InvalidPolicyGrant);
    }

    let is_egress_operation = request.is_external_egress
        || request
            .required_capabilities
            .contains(Capability::DataEgress);
    let is_tool_operation = request.tool_name.is_some()
        || request.tool_arg_bytes.is_some()
        || request.tool_call_count.is_some()
        || request
            .required_capabilities
            .contains(Capability::ToolInvoke);

    // 1. Capability authority check (always derive mandatory operation capabilities).
    let mut effective_required = request.required_capabilities;
    if is_egress_operation {
        effective_required = effective_required.with(Capability::DataEgress);
    }
    if is_tool_operation {
        effective_required = effective_required.with(Capability::ToolInvoke);
    }
    let missing = grant.capabilities.missing_from(effective_required);
    if !missing.is_empty() {
        violations.push(PolicyViolation::MissingCapabilities { missing });
    }

    // 2. External data-classification egress check (`Restricted` always fails closed, and
    //    `Confidential` requires active sensitive-data masking).
    if is_egress_operation {
        if !request
            .data_classification
            .egress_permitted(grant.max_egress_classification)
        {
            violations.push(PolicyViolation::ClassificationExceedsEgressCeiling {
                data: request.data_classification,
                ceiling: grant.max_egress_classification,
            });
        }
        if request.data_classification == DataClassification::Confidential
            && !request.sensitive_masking_active
        {
            violations.push(PolicyViolation::ConfidentialEgressRequiresMasking);
        }
    }

    // 3. Tool authorization and argument size ceiling (every recognized tool op needs a name).
    if is_tool_operation {
        match request.tool_name {
            Some(name) => {
                if !grant.tool_policy.is_tool_allowed(name) {
                    violations.push(PolicyViolation::ToolDenied);
                }
                let effective_max_bytes = grant.tool_policy.max_arg_bytes.min(MAX_TOOL_ARG_BYTES);
                if let Some(actual_bytes) = request.tool_arg_bytes
                    && actual_bytes > effective_max_bytes
                {
                    violations.push(PolicyViolation::ToolArgsTooLarge {
                        actual_bytes,
                        max_bytes: effective_max_bytes,
                    });
                }
            }
            None => {
                violations.push(PolicyViolation::ToolNameMissing);
            }
        }
    }

    // 4. Resource and spend ceilings (fail closed when configured ceilings lack estimates).
    let is_model_dispatch = effective_required.contains(Capability::ModelRoute);
    if let Some(ceiling) = grant.budget.max_cost_micro_usd {
        match request.estimated_cost_micro_usd {
            Some(estimated) if estimated > ceiling => {
                violations.push(PolicyViolation::CostCeilingExceeded {
                    estimated_micro_usd: estimated,
                    ceiling_micro_usd: ceiling,
                });
            }
            None if is_model_dispatch => {
                violations.push(PolicyViolation::MissingCostEstimate {
                    ceiling_micro_usd: ceiling,
                });
            }
            _ => {}
        }
    }
    if let Some(ceiling) = grant.budget.max_tokens {
        match request.estimated_tokens {
            Some(estimated) if estimated > ceiling => {
                violations.push(PolicyViolation::TokenCeilingExceeded {
                    estimated_tokens: estimated,
                    ceiling_tokens: ceiling,
                });
            }
            None if is_model_dispatch => {
                violations.push(PolicyViolation::MissingTokenEstimate {
                    ceiling_tokens: ceiling,
                });
            }
            _ => {}
        }
    }
    if let Some(limit) = grant.budget.max_tool_calls {
        match request.tool_call_count {
            Some(requested) if requested.get() > u32::from(limit) => {
                violations.push(PolicyViolation::ToolCallLimitExceeded {
                    requested: requested.get(),
                    limit,
                });
            }
            None if is_tool_operation => {
                violations.push(PolicyViolation::MissingToolCallCount { limit });
            }
            _ => {}
        }
    }

    // 5. Security inspection report check.
    if let Some(report) = security
        && report.blocked
    {
        violations.push(PolicyViolation::SecurityFindingsBlocked {
            finding_count: report.findings.len(),
        });
    }

    if !violations.is_empty() {
        return PolicyDecision::Deny { violations };
    }

    match security {
        Some(report) if !report.findings.is_empty() => PolicyDecision::AuditOnly {
            finding_count: report.findings.len(),
            redaction_count: report.redactions.len(),
        },
        Some(report) if !report.redactions.is_empty() => PolicyDecision::AllowWithRedactions {
            redaction_count: report.redactions.len(),
        },
        _ => PolicyDecision::Allow,
    }
}

#[cfg(test)]
mod tests {
    use alloc::{
        collections::BTreeSet,
        format,
        string::{String, ToString},
        vec,
    };
    use proptest::prelude::*;

    use super::*;
    use crate::{
        BudgetCeiling, Capability, DEFAULT_MAX_TOOL_ARG_BYTES, PrincipalId, ToolAccessMode,
        ToolPolicy,
    };

    fn arb_capability_set() -> impl Strategy<Value = CapabilitySet> {
        (0u16..(1u16 << Capability::ALL.len())).prop_map(|bits| {
            let mut set = CapabilitySet::EMPTY;
            for cap in Capability::ALL {
                if (bits & (1u16 << (cap as u8))) != 0 {
                    set = set.with(cap);
                }
            }
            set
        })
    }

    fn arb_classification() -> impl Strategy<Value = DataClassification> {
        prop_oneof![
            Just(DataClassification::Public),
            Just(DataClassification::Internal),
            Just(DataClassification::Confidential),
            Just(DataClassification::Restricted),
        ]
    }

    fn arb_tool_name() -> impl Strategy<Value = String> {
        prop_oneof![
            Just("ops_evaluate_slo".to_string()),
            Just("search_docs".to_string()),
            Just("shell_exec".to_string()),
            Just("s3_put".to_string()),
            Just("math_eval".to_string()),
        ]
    }

    fn arb_tool_mode() -> impl Strategy<Value = ToolAccessMode> {
        prop_oneof![
            Just(ToolAccessMode::DenyAll),
            proptest::collection::btree_set(arb_tool_name(), 0..=4)
                .prop_map(ToolAccessMode::AllowList),
            proptest::collection::btree_set(arb_tool_name(), 0..=4)
                .prop_map(ToolAccessMode::DenyList),
        ]
    }

    fn arb_budget() -> impl Strategy<Value = BudgetCeiling> {
        (
            proptest::option::of(0u64..=10_000_000),
            proptest::option::of(0u32..=128_000),
            proptest::option::of(0u16..=32),
        )
            .prop_map(
                |(max_cost_micro_usd, max_tokens, max_tool_calls)| BudgetCeiling {
                    max_cost_micro_usd,
                    max_tokens,
                    max_tool_calls,
                },
            )
    }

    fn arb_grant(principal: &'static str) -> impl Strategy<Value = PolicyGrant> {
        (
            arb_capability_set(),
            arb_classification(),
            arb_tool_mode(),
            1usize..=DEFAULT_MAX_TOOL_ARG_BYTES,
            arb_budget(),
        )
            .prop_map(
                move |(capabilities, max_egress_classification, mode, max_arg_bytes, budget)| {
                    PolicyGrant {
                        principal: PrincipalId::new(principal).unwrap(),
                        capabilities,
                        max_egress_classification,
                        tool_policy: ToolPolicy {
                            mode,
                            max_arg_bytes,
                        },
                        budget,
                    }
                },
            )
    }

    #[test]
    fn classification_lattice_matches_polis_and_unconditionally_forbids_restricted_egress() {
        use DataClassification::*;
        assert!(Public < Internal);
        assert!(Internal < Confidential);
        assert!(Confidential < Restricted);

        let all = [Public, Internal, Confidential, Restricted];
        for data in all {
            for ceiling in all {
                let expected = data != Restricted && data <= ceiling;
                assert_eq!(
                    data.egress_permitted(ceiling),
                    expected,
                    "egress_permitted({data:?}, {ceiling:?})"
                );
            }
        }
        assert!(!Restricted.egress_permitted(Restricted));
    }

    #[test]
    fn underdeclared_requests_still_require_derived_egress_and_tool_capabilities() {
        // Deny-all grant must reject Public external egress even when caller passes EMPTY caps.
        let deny_all = PolicyGrant::deny_all(PrincipalId::new("svc:anon").unwrap());
        let egress_req = PolicyRequest::new(CapabilitySet::EMPTY, DataClassification::Public, true);
        let decision = evaluate_policy(&deny_all, &egress_req, None);
        assert_eq!(
            decision,
            PolicyDecision::Deny {
                violations: vec![PolicyViolation::MissingCapabilities {
                    missing: CapabilitySet::from_atom(Capability::DataEgress),
                }]
            }
        );

        // Grant with allowed tool but no ToolInvoke capability must still deny named invocation.
        let tool_without_cap = PolicyGrant {
            principal: PrincipalId::new("svc:no-tool-cap").unwrap(),
            capabilities: CapabilitySet::from_atom(Capability::ModelRoute),
            max_egress_classification: DataClassification::Internal,
            tool_policy: ToolPolicy::allow_only(["ops_evaluate_slo"], 1024).unwrap(),
            budget: BudgetCeiling::default(),
        };
        let mut tool_req =
            PolicyRequest::new(CapabilitySet::EMPTY, DataClassification::Internal, false);
        tool_req.tool_name = Some("ops_evaluate_slo");
        let tool_decision = evaluate_policy(&tool_without_cap, &tool_req, None);
        assert_eq!(
            tool_decision,
            PolicyDecision::Deny {
                violations: vec![PolicyViolation::MissingCapabilities {
                    missing: CapabilitySet::from_atom(Capability::ToolInvoke),
                }]
            }
        );
    }

    #[test]
    fn missing_estimates_fail_closed_under_zero_and_nonzero_budget_ceilings() {
        for (cost_cap, tok_cap) in [(0u64, 0u32), (50_000, 4_096)] {
            let grant = PolicyGrant {
                principal: PrincipalId::new("svc:budgeted").unwrap(),
                capabilities: CapabilitySet::from_atom(Capability::ModelRoute),
                max_egress_classification: DataClassification::Internal,
                tool_policy: ToolPolicy::deny_all(),
                budget: BudgetCeiling {
                    max_cost_micro_usd: Some(cost_cap),
                    max_tokens: Some(tok_cap),
                    max_tool_calls: None,
                },
            };
            let req = PolicyRequest::new(
                CapabilitySet::from_atom(Capability::ModelRoute),
                DataClassification::Internal,
                false,
            );
            let decision = evaluate_policy(&grant, &req, None);
            assert_eq!(
                decision,
                PolicyDecision::Deny {
                    violations: vec![
                        PolicyViolation::MissingCostEstimate {
                            ceiling_micro_usd: cost_cap
                        },
                        PolicyViolation::MissingTokenEstimate {
                            ceiling_tokens: tok_cap
                        },
                    ]
                }
            );
        }
    }

    #[test]
    fn tool_denied_violation_never_echoes_credential_shaped_tool_names() {
        let grant = PolicyGrant::deny_all(PrincipalId::new("svc:anon").unwrap());
        let synthetic_cred = "sk-proj-abcdefghijklmnopqrstuvwxyz123456";
        let mut req = PolicyRequest::new(
            CapabilitySet::from_atom(Capability::ToolInvoke),
            DataClassification::Internal,
            false,
        );
        req.tool_name = Some(synthetic_cred);
        let decision = evaluate_policy(&grant, &req, None);
        for v in decision.violations() {
            let rendered = format!("{v} | {v:?}");
            assert!(!rendered.contains("sk-proj-"));
            assert!(!rendered.contains("abcdefghijklmnopqrstuvwxyz"));
        }
        assert!(decision.violations().contains(&PolicyViolation::ToolDenied));
    }

    #[test]
    fn a_missing_capability_is_named_in_the_violation_text() {
        let grant = PolicyGrant::deny_all(PrincipalId::new("svc:anon").unwrap());
        let req = PolicyRequest::new(
            CapabilitySet::from_atom(Capability::StorageWrite),
            DataClassification::Internal,
            true,
        );
        let decision = evaluate_policy(&grant, &req, None);
        assert_eq!(
            decision.violations()[0].to_string(),
            "missing required capabilities: data_egress, storage_write"
        );
        assert_eq!(CapabilitySet::EMPTY.to_string(), "none");
    }

    #[test]
    fn deny_all_grant_fails_closed_for_capabilities_egress_and_tools() {
        let grant = PolicyGrant::deny_all(PrincipalId::new("svc:anon").unwrap());
        let mut req = PolicyRequest::new(
            CapabilitySet::from_slice(&[Capability::ModelRoute, Capability::ToolInvoke]),
            DataClassification::Restricted,
            true,
        );
        req.tool_name = Some("ops_evaluate_slo");
        req.tool_arg_bytes = Some(128);

        let decision = evaluate_policy(&grant, &req, None);
        assert!(!decision.is_allowed());
        assert_eq!(decision.violations().len(), 3);
        assert!(matches!(
            decision.violations()[0],
            PolicyViolation::MissingCapabilities { .. }
        ));
        assert!(matches!(
            decision.violations()[1],
            PolicyViolation::ClassificationExceedsEgressCeiling {
                data: DataClassification::Restricted,
                ceiling: DataClassification::Public,
            }
        ));
        assert_eq!(decision.violations()[2], PolicyViolation::ToolDenied);
    }

    #[test]
    fn principal_id_rejects_empty_control_and_oversized_inputs() {
        assert!(PrincipalId::new("").is_err());
        assert!(PrincipalId::new("alice smith").is_err());
        assert!(PrincipalId::new("alice\nbob").is_err());
        assert!(PrincipalId::new("a".repeat(crate::MAX_PRINCIPAL_ID_BYTES + 1)).is_err());
        assert_eq!(
            PrincipalId::new("agent:marcellus/worker-1@prod")
                .unwrap()
                .as_str(),
            "agent:marcellus/worker-1@prod"
        );
    }

    #[test]
    fn internal_non_egress_request_allows_restricted_data_when_capabilities_match() {
        let grant = PolicyGrant {
            principal: PrincipalId::new("local:worker").unwrap(),
            capabilities: CapabilitySet::from_atom(Capability::StorageRead),
            max_egress_classification: DataClassification::Public,
            tool_policy: ToolPolicy::deny_all(),
            budget: BudgetCeiling::default(),
        };
        let req = PolicyRequest::new(
            CapabilitySet::from_atom(Capability::StorageRead),
            DataClassification::Restricted,
            false,
        );
        assert_eq!(evaluate_policy(&grant, &req, None), PolicyDecision::Allow);
    }

    #[test]
    fn tool_args_without_tool_name_fails_closed() {
        let mut allowed = BTreeSet::new();
        allowed.insert("math_eval".to_string());
        let grant = PolicyGrant {
            principal: PrincipalId::new("agent:1").unwrap(),
            capabilities: CapabilitySet::from_atom(Capability::ToolInvoke),
            max_egress_classification: DataClassification::Internal,
            tool_policy: ToolPolicy {
                mode: ToolAccessMode::AllowList(allowed),
                max_arg_bytes: 1024,
            },
            budget: BudgetCeiling::default(),
        };
        let mut req = PolicyRequest::new(
            CapabilitySet::from_atom(Capability::ToolInvoke),
            DataClassification::Internal,
            false,
        );
        req.tool_arg_bytes = Some(16);
        let decision = evaluate_policy(&grant, &req, None);
        assert_eq!(
            decision,
            PolicyDecision::Deny {
                violations: vec![PolicyViolation::ToolNameMissing]
            }
        );

        let cap_only_req = PolicyRequest::new(
            CapabilitySet::from_atom(Capability::ToolInvoke),
            DataClassification::Internal,
            false,
        );
        assert_eq!(
            evaluate_policy(&grant, &cap_only_req, None),
            PolicyDecision::Deny {
                violations: vec![PolicyViolation::ToolNameMissing]
            }
        );
    }

    #[test]
    fn explicit_egress_cap_confidential_masking_and_invalid_grant_fail_closed() {
        let grant = PolicyGrant {
            principal: PrincipalId::new("svc:egress").unwrap(),
            capabilities: CapabilitySet::from_atom(Capability::DataEgress),
            max_egress_classification: DataClassification::Confidential,
            tool_policy: ToolPolicy::deny_all(),
            budget: BudgetCeiling::default(),
        };
        let restricted_req = PolicyRequest::new(
            CapabilitySet::from_atom(Capability::DataEgress),
            DataClassification::Restricted,
            false,
        );
        assert_eq!(
            evaluate_policy(&grant, &restricted_req, None),
            PolicyDecision::Deny {
                violations: vec![PolicyViolation::ClassificationExceedsEgressCeiling {
                    data: DataClassification::Restricted,
                    ceiling: DataClassification::Confidential,
                }]
            }
        );

        let mut conf_req = PolicyRequest::new(
            CapabilitySet::from_atom(Capability::DataEgress),
            DataClassification::Confidential,
            true,
        );
        assert_eq!(
            evaluate_policy(&grant, &conf_req, None),
            PolicyDecision::Deny {
                violations: vec![PolicyViolation::ConfidentialEgressRequiresMasking]
            }
        );
        conf_req.sensitive_masking_active = true;
        assert_eq!(
            evaluate_policy(&grant, &conf_req, None),
            PolicyDecision::Allow
        );

        let mut bad_deny = BTreeSet::new();
        bad_deny.insert("shell_exec ".to_string());
        let bad_grant = PolicyGrant {
            principal: PrincipalId::new("svc:bad").unwrap(),
            capabilities: CapabilitySet::from_atom(Capability::ToolInvoke),
            max_egress_classification: DataClassification::Internal,
            tool_policy: ToolPolicy {
                mode: ToolAccessMode::DenyList(bad_deny),
                max_arg_bytes: 1024,
            },
            budget: BudgetCeiling::default(),
        };
        let mut tool_req = PolicyRequest::new(
            CapabilitySet::from_atom(Capability::ToolInvoke),
            DataClassification::Internal,
            false,
        );
        tool_req.tool_name = Some("shell_exec");
        let bad_decision = evaluate_policy(&bad_grant, &tool_req, None);
        assert!(
            bad_decision
                .violations()
                .contains(&PolicyViolation::InvalidPolicyGrant)
        );

        // Invalid parent or child grant (malformed denylist or out-of-range arg cap) cannot
        // regain validity through attenuation.
        let valid_child = PolicyGrant {
            principal: PrincipalId::new("svc:child").unwrap(),
            capabilities: CapabilitySet::from_atom(Capability::ToolInvoke),
            max_egress_classification: DataClassification::Internal,
            tool_policy: ToolPolicy::allow_only(["shell_exec"], 1024).unwrap(),
            budget: BudgetCeiling::default(),
        };
        assert!(bad_grant.attenuate(&valid_child).is_err());
        assert!(valid_child.attenuate(&bad_grant).is_err());

        let oversized_cap_grant = PolicyGrant {
            principal: PrincipalId::new("svc:oversized").unwrap(),
            capabilities: CapabilitySet::from_atom(Capability::ToolInvoke),
            max_egress_classification: DataClassification::Internal,
            tool_policy: ToolPolicy {
                mode: ToolAccessMode::DenyAll,
                max_arg_bytes: crate::MAX_TOOL_ARG_BYTES + 1,
            },
            budget: BudgetCeiling::default(),
        };
        assert!(oversized_cap_grant.attenuate(&valid_child).is_err());
        assert!(valid_child.attenuate(&oversized_cap_grant).is_err());

        let cred_err = ToolPolicy::allow_only(["sk-proj-abcdefghijklmnopqrstuvwxyz123456 bad"], 64)
            .expect_err("whitespace tool name must fail");
        let rendered = format!("{cred_err} | {cred_err:?}");
        assert!(!rendered.contains("sk-proj-"));
        assert!(!rendered.contains("abcdefghijklmnopqrstuvwxyz"));
    }

    proptest! {
        #[test]
        fn tool_access_attenuation_is_exact_boolean_conjunction(
            a in arb_tool_mode(),
            b in arb_tool_mode(),
            tool in arb_tool_name(),
        ) {
            let attenuated = a.attenuate(&b);
            prop_assert_eq!(
                attenuated.is_tool_allowed(&tool),
                a.is_tool_allowed(&tool) && b.is_tool_allowed(&tool)
            );
        }

        #[test]
        fn grant_attenuation_never_widens_authority(
            parent in arb_grant("parent"),
            child in arb_grant("child"),
            req_caps in arb_capability_set(),
            data_class in arb_classification(),
            egress in any::<bool>(),
            masking in any::<bool>(),
            tool in proptest::option::of(arb_tool_name()),
            arg_bytes in proptest::option::of(0usize..=(DEFAULT_MAX_TOOL_ARG_BYTES + 1024)),
            cost in proptest::option::of(0u64..=20_000_000),
            tokens in proptest::option::of(0u32..=256_000),
            calls in proptest::option::of(1u32..=70_000),
        ) {
            let attenuated = parent
                .attenuate(&child)
                .expect("generated valid grants must attenuate cleanly");
            let req = PolicyRequest {
                required_capabilities: req_caps,
                data_classification: data_class,
                is_external_egress: egress,
                sensitive_masking_active: masking,
                tool_name: tool.as_deref(),
                tool_arg_bytes: arg_bytes,
                estimated_cost_micro_usd: cost,
                estimated_tokens: tokens,
                tool_call_count: calls.and_then(NonZeroU32::new),
            };
            let parent_allowed = evaluate_policy(&parent, &req, None).is_allowed();
            let child_allowed = evaluate_policy(&child, &req, None).is_allowed();
            let att_allowed = evaluate_policy(&attenuated, &req, None).is_allowed();
            // Exact meet property: attenuated grant allows iff BOTH parent and child allow.
            prop_assert_eq!(att_allowed, parent_allowed && child_allowed);
        }
    }
}
