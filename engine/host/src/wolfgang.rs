//! `wolfgang`: gateway orchestration adapter uniting the [`wolves`] policy kernel,
//! the [`beowulf`] enforcement and inspection engine, and the [`RlvrVerifier`] trait.
//!
//! Pure policy evaluation lives in [`wolves`] (`#![no_std]`), and deterministic
//! linear-time masking, scanning, and [`PolicyEnforcer`] execution live in [`beowulf`]
//! (`#![no_std]`). This module re-exports those contracts for `lupum` callers and adds
//! the async [`WolfgangSecurityVerifier`] adapter.

use loup::{ChatRequest, ChatResponse, ValidatedName, VerifierSignal};

use crate::verifier::{RlvrVerifier, VerifierFuture};

pub use crate::lupum_plugin::{
    CapabilityPlugin, DiscardedSettlement, LicensePolicy, ManifestError, OperationName,
    PLUGIN_ABI_VERSION, PendingSettlement, PluginError, PluginExecutionError, PluginId,
    PluginInvocationPermit, PluginLicense, PluginManifest, PluginOutput, PluginRegistry,
    PluginVersion, RegistrationHandle,
};
pub use beowulf::{
    AdmittedChatTurn, AdmittedDataEgress, AdmittedToolCall, EnforcementPermit,
    EnforcementRejection, EnforcerConfigError, JsonOutputError, PolicyEnforcer, WolfgangInspector,
    mask_sensitive_text, scan_exploits, scan_prompt_injection,
};
pub use wolves::{
    BoundedSecurityReport, BudgetCeiling, Capability, CapabilitySet, DEFAULT_MAX_SCAN_BYTES,
    DEFAULT_MAX_TOOL_ARG_BYTES, FindingCategory, MAX_BOUNDED_SECURITY_FINDINGS,
    MAX_BOUNDED_SECURITY_REDACTIONS, MAX_PRINCIPAL_ID_BYTES, MAX_SCAN_BYTES, MAX_TOOL_ARG_BYTES,
    MAX_TOOL_NAME_BYTES, MIN_SCAN_BYTES, MaskReport, PolicyDecision, PolicyGrant, PolicyRequest,
    PolicyViolation, PrincipalId, PrincipalIdError, RedactionRecord, SecurityAction,
    SecurityFinding, SecurityReport, SensitiveKind, Severity, ToolAccessMode, ToolPolicy,
    ToolPolicyError, WolfgangConfig, WolfgangConfigError, evaluate_policy,
};

/// Built-in [`RlvrVerifier`] evaluating model responses for leaked secrets, prompt-injection
/// echoes, or exploit payloads using [`WolfgangInspector`].
#[derive(Clone, Debug)]
pub struct WolfgangSecurityVerifier {
    id: ValidatedName,
    inspector: WolfgangInspector,
    check_sensitive: bool,
}

impl WolfgangSecurityVerifier {
    /// Creates a security verifier with validated `id` and policy `config`.
    pub fn new(id: ValidatedName, config: WolfgangConfig) -> Result<Self, WolfgangConfigError> {
        let check_sensitive = config.mask_sensitive;
        let inspector = WolfgangInspector::new(config)?;
        Ok(Self {
            id,
            inspector,
            check_sensitive,
        })
    }

    /// Convenience constructor with default ID `"wolfgang-security"` and strict detection enabled.
    pub fn default_strict() -> Self {
        Self::new(
            ValidatedName::new("wolfgang-security").expect("constant valid verifier name"),
            WolfgangConfig::strict_preset(),
        )
        .expect("default strict config is valid")
    }
}

impl RlvrVerifier for WolfgangSecurityVerifier {
    fn id(&self) -> &ValidatedName {
        &self.id
    }

    fn verify<'a>(
        &'a self,
        _request: &'a ChatRequest,
        response: &'a ChatResponse,
    ) -> VerifierFuture<'a> {
        let (_, mut report) = self.inspector.inspect_text(&response.content);
        if self.check_sensitive && !report.redactions.is_empty() {
            report.findings.push(SecurityFinding {
                category: FindingCategory::SensitiveExposure,
                rule_id: "sec.sensitive_output_leak",
                severity: Severity::Critical,
                message_index: None,
                summary: "model output contained sensitive credential or PII pattern",
            });
        }
        let passed = report.findings.is_empty();
        let score_bps = if passed { 10_000 } else { -10_000 };
        let detail = report.redacted_summary();
        let id = self.id.clone();
        Box::pin(async move { VerifierSignal::new(id, passed, score_bps, 2, detail) })
    }
}

/// Shared baseline credential/PII masker used by diagnostics and verifier sanitization even
/// when full request-blocking Wolfgang policies are disabled.
pub(crate) fn baseline_secret_masker() -> &'static WolfgangInspector {
    static MASKER: std::sync::OnceLock<WolfgangInspector> = std::sync::OnceLock::new();
    MASKER.get_or_init(|| {
        WolfgangInspector::new(WolfgangConfig {
            mask_sensitive: true,
            mask_responses: true,
            ..WolfgangConfig::default()
        })
        .expect("baseline wolfgang masker config is valid")
    })
}

/// Masks recognizable credentials, tokens, PEM blocks, JWTs, and payment cards from an
/// arbitrary diagnostic fragment or identifier.
pub(crate) fn mask_baseline_secrets(raw: &str) -> String {
    beowulf::mask_baseline_secrets(raw)
}

/// Bounds, secret-masks, and control-character-sanitizes diagnostic text for safe return
/// across HTTP JSON, SSE, and embedded Rust/Python/TypeScript/Ruby bindings.
pub(crate) fn bound_redacted_diagnostic(raw: &str, max_bytes: usize) -> String {
    beowulf::bound_redacted_diagnostic(raw, max_bytes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use wolves::DataClassification;

    #[test]
    fn wolfgang_config_and_policy_grant_serde_contracts_are_preserved() {
        let cfg: WolfgangConfig =
            serde_json::from_str(r#"{"mask_sensitive":true,"prompt_injection":"block"}"#)
                .expect("valid wolfgang config json");
        assert!(cfg.mask_sensitive);
        assert_eq!(cfg.prompt_injection, SecurityAction::Block);
        assert_eq!(cfg.max_scan_bytes, DEFAULT_MAX_SCAN_BYTES);

        assert!(
            serde_json::from_str::<WolfgangConfig>(r#"{"unknown_field":true}"#).is_err(),
            "WolfgangConfig must deny unknown fields"
        );
        assert!(
            serde_json::from_str::<PrincipalId>(r#""bad principal""#).is_err(),
            "PrincipalId deserialization must reject whitespace"
        );

        let grant = PolicyGrant {
            principal: PrincipalId::new("svc:gateway").unwrap(),
            capabilities: CapabilitySet::from_slice(&[
                Capability::ModelRoute,
                Capability::DataEgress,
            ]),
            max_egress_classification: DataClassification::Internal,
            tool_policy: ToolPolicy::allow_only(["ops_evaluate_slo"], 2048).unwrap(),
            budget: BudgetCeiling {
                max_cost_micro_usd: Some(25_000),
                max_tokens: Some(4_096),
                max_tool_calls: Some(2),
            },
        };
        let json = serde_json::to_string(&grant).expect("serialize grant");
        let parsed: PolicyGrant = serde_json::from_str(&json).expect("deserialize grant");
        assert_eq!(parsed, grant);
        assert!(json.contains(r#""model_route""#));
        assert!(json.contains(r#""data_egress""#));

        // Negative deserialization tests: misspelled limits and unexpected fields fail closed.
        assert!(
            serde_json::from_str::<BudgetCeiling>(r#"{"max_tool_call":1}"#).is_err(),
            "misspelled max_tool_calls in BudgetCeiling must fail closed"
        );
        assert!(
            serde_json::from_str::<ToolPolicy>(
                r#"{"mode":{"mode":"deny_all"},"max_arg_bytes":1024,"extra":true}"#
            )
            .is_err(),
            "unknown field in ToolPolicy must fail closed"
        );
        assert!(
            serde_json::from_str::<PolicyGrant>(
                r#"{"principal":"svc:x","capabilities":[],"max_egress_classification":"public","tool_policy":{"mode":{"mode":"deny_all"},"max_arg_bytes":1024},"budget":{},"extra":1}"#
            )
            .is_err(),
            "unknown field in PolicyGrant must fail closed"
        );
        // Nested ToolAccessMode objects must also deny unknown fields and invalid entries.
        for bad_mode in [
            r#"{"mode":"deny_all","extra":1}"#,
            r#"{"mode":"allow_list","tools":["ok"],"extra":1}"#,
            r#"{"mode":"deny_list","tools":["ok"],"extra":1}"#,
        ] {
            assert!(
                serde_json::from_str::<ToolAccessMode>(bad_mode).is_err(),
                "nested ToolAccessMode with extra field must fail closed: {bad_mode}"
            );
        }
        assert!(
            serde_json::from_str::<ToolPolicy>(
                r#"{"mode":{"mode":"deny_list","tools":["shell_exec "]},"max_arg_bytes":1024}"#
            )
            .is_err(),
            "deserialized ToolPolicy with whitespace denylist entry must fail closed"
        );
        assert!(
            serde_json::from_str::<ToolPolicy>(r#"{"mode":{"mode":"deny_all"},"max_arg_bytes":0}"#)
                .is_err(),
            "deserialized ToolPolicy with max_arg_bytes=0 must fail closed"
        );

        // Rejection JSON and Display never echo credential-shaped tool names.
        let enforcer = PolicyEnforcer::new(grant, WolfgangConfig::strict_preset()).unwrap();
        let cred_tool = "sk-proj-abcdefghijklmnopqrstuvwxyz123456";
        let rej = enforcer
            .enforce_tool_call(
                cred_tool,
                r#"{"x":1}"#,
                DataClassification::Internal,
                false,
                0,
            )
            .expect_err("denied credential-shaped tool must reject");
        let rej_json = serde_json::to_string(&rej).expect("serialize rejection");
        let rej_display = format!("{rej}");
        assert!(!rej_json.contains("sk-proj-"));
        assert!(!rej_json.contains("abcdefghijklmnopqrstuvwxyz"));
        assert!(!rej_display.contains("sk-proj-"));

        // Sanitized numeric payment card remains valid JSON parseable by serde_json.
        let pay_grant = PolicyGrant {
            principal: PrincipalId::new("svc:pay").unwrap(),
            capabilities: CapabilitySet::from_atom(Capability::ToolInvoke),
            max_egress_classification: DataClassification::Internal,
            tool_policy: ToolPolicy::allow_only(["pay"], 256).unwrap(),
            budget: BudgetCeiling::default(),
        };
        let pay_enforcer = PolicyEnforcer::new(pay_grant, WolfgangConfig::strict_preset()).unwrap();
        let permit = pay_enforcer
            .enforce_tool_call(
                "pay",
                r#"{"card":4111111111111111,"ok":true}"#,
                DataClassification::Internal,
                false,
                0,
            )
            .expect("numeric card masked to valid JSON string");
        let parsed_args: serde_json::Value =
            serde_json::from_str(permit.payload().arguments_json())
                .expect("sanitized tool arguments must be valid JSON");
        assert_eq!(parsed_args["card"], "[REDACTED:PAYMENT_CARD]");
        assert_eq!(parsed_args["ok"], true);
    }

    #[test]
    fn lupum_plugin_manifest_serde_and_ops_slo_capability_plugin_work_end_to_end() {
        use std::collections::BTreeSet;

        struct OpsSloPlugin {
            registration: RegistrationHandle,
        }

        impl CapabilityPlugin for OpsSloPlugin {
            fn invoke(
                &self,
                permit: PluginInvocationPermit,
            ) -> Result<String, PluginExecutionError> {
                let call = permit.consume_for(&self.registration)?;
                let (op, args_json, _) = call.into_parts();
                if op != "evaluate_slo" {
                    return Err(PluginExecutionError::UnsupportedOperation);
                }
                let req: crate::ops::SloEvaluateRequest = serde_json::from_str(&args_json)
                    .map_err(|_| PluginExecutionError::InvalidInput)?;
                let report = crate::ops::evaluate_slo(&req)
                    .map_err(|_| PluginExecutionError::ComputationFailed)?;
                serde_json::to_string(&report).map_err(|_| PluginExecutionError::EncodingFailed)
            }
        }

        // Manifest serde denies unknown fields, invalid ABI versions, and repeated capabilities > atom count.
        assert!(
            serde_json::from_str::<CapabilitySet>(
                r#"["domain_plugin","domain_plugin","domain_plugin","domain_plugin","domain_plugin","domain_plugin","domain_plugin","domain_plugin","domain_plugin"]"#
            )
            .is_err()
        );
        assert!(
            serde_json::from_str::<PluginManifest>(
                r#"{"plugin_id":"ops.slo","abi_version":"lupum:capability/plugin@0.1.2","version":"0.1.2","license":"mit_or_apache2","requested_capabilities":["domain_plugin","domain_plugin","domain_plugin","domain_plugin","domain_plugin","domain_plugin","domain_plugin","domain_plugin","tool_invoke"],"max_data_classification":"internal","operations":["evaluate_slo"],"max_payload_bytes":4096}"#
            )
            .is_err()
        );
        assert!(
            serde_json::from_str::<PluginManifest>(
                r#"{"plugin_id":"ops.slo","abi_version":"bad","version":"0.1.2","license":"mit_or_apache2","requested_capabilities":["domain_plugin","tool_invoke"],"max_data_classification":"internal","operations":["evaluate_slo"],"max_payload_bytes":4096}"#
            )
            .is_err()
        );
        assert!(
            serde_json::from_str::<PluginManifest>(
                r#"{"plugin_id":"ops.slo","abi_version":"lupum:capability/plugin@0.1.2","version":"0.1.2","license":"mit_or_apache2","requested_capabilities":["domain_plugin","tool_invoke"],"max_data_classification":"internal","operations":["evaluate_slo"],"max_payload_bytes":4096,"extra":true}"#
            )
            .is_err()
        );

        let mut ops = BTreeSet::new();
        ops.insert(OperationName::new("evaluate_slo").unwrap());
        let manifest = PluginManifest {
            plugin_id: PluginId::new("lupum.ops").unwrap(),
            abi_version: PLUGIN_ABI_VERSION.to_owned(),
            version: PluginVersion::new("0.1.2").unwrap(),
            license: PluginLicense::MitOrApache2,
            requested_capabilities: CapabilitySet::from_slice(&[
                Capability::DomainPlugin,
                Capability::ToolInvoke,
            ]),
            max_data_classification: DataClassification::Internal,
            operations: ops,
            max_payload_bytes: 16 * 1024,
            budget: BudgetCeiling {
                max_cost_micro_usd: None,
                max_tokens: None,
                max_tool_calls: Some(8),
            },
        };
        let manifest_json = serde_json::to_string(&manifest).expect("serialize manifest");
        let parsed_manifest: PluginManifest =
            serde_json::from_str(&manifest_json).expect("deserialize manifest");
        assert_eq!(parsed_manifest, manifest);

        let host_grant = PolicyGrant {
            principal: PrincipalId::new("host:lupum").unwrap(),
            capabilities: CapabilitySet::from_slice(&[
                Capability::DomainPlugin,
                Capability::ToolInvoke,
            ]),
            max_egress_classification: DataClassification::Internal,
            tool_policy: ToolPolicy {
                mode: ToolAccessMode::DenyList(BTreeSet::new()),
                max_arg_bytes: 16 * 1024,
            },
            budget: BudgetCeiling::default(),
        };
        let host = PolicyEnforcer::new(host_grant, WolfgangConfig::strict_preset()).unwrap();
        let mut registry = PluginRegistry::new(host, LicensePolicy::permissive_only());
        registry
            .register(manifest, |registration| {
                Box::new(OpsSloPlugin { registration })
            })
            .expect("register ops slo plugin");

        let out = registry
            .dispatch(
                &PluginId::new("lupum.ops").unwrap(),
                &OperationName::new("evaluate_slo").unwrap(),
                r#"{"service":"gateway","slo_target":0.999,"short_window_error_rate":0.015,"long_window_error_rate":0.008,"total_requests":100000,"failed_requests":120}"#,
                DataClassification::Internal,
                false,
                0,
            )
            .expect("dispatch ops.evaluate_slo through capability plugin");
        let parsed: serde_json::Value =
            serde_json::from_str(&out.payload_json).expect("valid slo report json");
        assert_eq!(parsed["service"], "gateway");
        assert!(parsed["fast_burn_rate"].as_f64().unwrap_or(0.0) > 1.0);
    }
}
