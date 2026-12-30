//! What a scanner has found, and its verdict, as values that never hold the secret itself.
//!
//! A scanner such as `beowulf` fills in a [`SecurityReport`]. It says where something was found and by which rule, and
//! where something was masked, but not what was there. [`evaluate`](crate::policy::evaluate) takes it along, and
//! refuses if the scanner has [blocked](SecurityReport::blocked) the text. A [`BoundedSecurityReport`] has only
//! the first of many entries, for the reply to whoever sent the text.
//!
//! ```
//! use wolves::policy::{CapabilitySet, DataClassification, PolicyGrant, PolicyRequest, PrincipalId, evaluate};
//! use wolves::security::{FindingCategory, SecurityFinding, SecurityReport, Severity};
//!
//! let report = SecurityReport {
//!     blocked: true,
//!     findings: vec![SecurityFinding {
//!         category: FindingCategory::PromptInjection,
//!         rule_id: "pi.override_instructions",
//!         severity: Severity::High,
//!         message_index: Some(0),
//!         summary: "asks to ignore previous instructions",
//!     }],
//!     ..SecurityReport::default()
//! };
//! assert_eq!(report.redacted_summary(), "blocked=true findings=[pi.override_instructions] redactions=0");
//!
//! let grant = PolicyGrant::deny_all(PrincipalId::new("ada")?);
//! let request = PolicyRequest::new(CapabilitySet::EMPTY, DataClassification::Public, false);
//! assert!(evaluate(&grant, &request, None).is_allowed());
//! assert!(!evaluate(&grant, &request, Some(&report)).is_allowed());
//! # Ok::<(), wolves::policy::PrincipalIdError>(())
//! ```

use alloc::{format, string::String, vec::Vec};

#[cfg(feature = "serde")]
use serde::{Deserialize, Serialize};

mod scanner;
pub use scanner::{RedactionRecord, SecurityAction, SensitiveKind};
// Not in the docs any more, and gone from here with 0.2.0.
#[doc(hidden)]
pub use scanner::{
    DEFAULT_MAX_SCAN_BYTES, MAX_SCAN_BYTES, MIN_SCAN_BYTES, MaskReport, WolfgangConfig,
    WolfgangConfigError,
};

/// Maximum findings embedded inside bounded HTTP error and autopilot halt security reports.
pub const MAX_BOUNDED_SECURITY_FINDINGS: usize = 32;
/// Maximum redaction records embedded inside bounded HTTP error and autopilot halt security reports.
pub const MAX_BOUNDED_SECURITY_REDACTIONS: usize = 32;
/// Maximum rule IDs formatted inside [`SecurityReport::redacted_summary`].
const MAX_SUMMARY_RULES: usize = 16;

/// Broad security category for a non-redaction finding.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[cfg_attr(feature = "serde", derive(Deserialize, Serialize))]
#[cfg_attr(feature = "serde", serde(rename_all = "snake_case"))]
pub enum FindingCategory {
    /// Prompt-injection heuristic match.
    PromptInjection,
    /// Positively identifiable exploit signature match.
    Exploit,
    /// Sensitive data observed (used when auditing responses without mutating them).
    SensitiveExposure,
}

impl FindingCategory {
    /// Returns `true` when a finding of this category marks its carrier
    /// [`Integrity::Untrusted`](crate::lineage::Integrity::Untrusted): the content tries to steer
    /// the agent rather than inform it.
    pub const fn impugns_integrity(self) -> bool {
        matches!(self, Self::PromptInjection | Self::Exploit)
    }
}

/// Finding severity level.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[cfg_attr(feature = "serde", derive(Deserialize, Serialize))]
#[cfg_attr(feature = "serde", serde(rename_all = "snake_case"))]
pub enum Severity {
    /// Low-confidence or informational finding.
    Low,
    /// Medium-severity heuristic signal.
    Medium,
    /// High-confidence security finding.
    High,
    /// Critical positively identifiable exploit or secret leak.
    Critical,
}

/// Structured, redacted security finding emitted during inspection.
#[derive(Clone, Debug, Eq, PartialEq)]
#[cfg_attr(feature = "serde", derive(Serialize))]
pub struct SecurityFinding {
    /// Security category.
    pub category: FindingCategory,
    /// Stable machine-readable rule identifier (for example `exp.jndi_log4shell`).
    pub rule_id: &'static str,
    /// Assigned severity.
    pub severity: Severity,
    /// Zero-based message index when inspecting a message list.
    #[cfg_attr(feature = "serde", serde(skip_serializing_if = "Option::is_none"))]
    pub message_index: Option<usize>,
    /// Redacted human-readable description (never includes raw secrets or exploit payloads).
    pub summary: &'static str,
}

/// Aggregate result of running security inspection over a payload or chat turn.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
#[cfg_attr(feature = "serde", derive(Serialize))]
pub struct SecurityReport {
    /// Whether policy configured `SecurityAction::Block` and at least one blocking finding matched.
    pub blocked: bool,
    /// Whether any message exceeded `max_scan_bytes` and was truncated at a UTF-8 boundary for scanning.
    pub scan_truncated: bool,
    /// All sensitive-data redactions performed.
    pub redactions: Vec<RedactionRecord>,
    /// All prompt-injection, exploit, or exposure findings detected.
    pub findings: Vec<SecurityFinding>,
}

impl SecurityReport {
    /// Returns a compact, bounded, redacted summary safe for HTTP errors and tracing logs.
    pub fn redacted_summary(&self) -> String {
        if self.findings.is_empty() {
            return format!("clean ({} redaction(s))", self.redactions.len());
        }
        let rules: Vec<&str> = self
            .findings
            .iter()
            .take(MAX_SUMMARY_RULES)
            .map(|f| f.rule_id)
            .collect();
        let omitted = self.findings.len().saturating_sub(MAX_SUMMARY_RULES);
        if omitted > 0 {
            format!(
                "blocked={} findings=[{},+{} more] redactions={}",
                self.blocked,
                rules.join(","),
                omitted,
                self.redactions.len()
            )
        } else {
            format!(
                "blocked={} findings=[{}] redactions={}",
                self.blocked,
                rules.join(","),
                self.redactions.len()
            )
        }
    }
}

/// Bounded, redacted projection of [`SecurityReport`] safe for HTTP error envelopes and
/// autopilot halt diagnostics so adversarial inputs with tens of thousands of redactions
/// cannot amplify HTTP error responses beyond client byte ceilings.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
#[cfg_attr(feature = "serde", derive(Serialize))]
pub struct BoundedSecurityReport {
    /// Whether policy configured `SecurityAction::Block` and at least one blocking finding matched.
    pub blocked: bool,
    /// Whether any message exceeded `max_scan_bytes` and was truncated at a UTF-8 boundary.
    pub scan_truncated: bool,
    /// Total sensitive-data redactions performed across the input.
    pub total_redactions: usize,
    /// Total prompt-injection, exploit, or exposure findings detected.
    pub total_findings: usize,
    /// Whether `redactions` was capped at [`MAX_BOUNDED_SECURITY_REDACTIONS`].
    pub redactions_truncated: bool,
    /// Whether `findings` was capped at [`MAX_BOUNDED_SECURITY_FINDINGS`].
    pub findings_truncated: bool,
    /// First `MAX_BOUNDED_SECURITY_REDACTIONS` sensitive-data redactions performed.
    pub redactions: Vec<RedactionRecord>,
    /// First `MAX_BOUNDED_SECURITY_FINDINGS` security findings detected.
    pub findings: Vec<SecurityFinding>,
}

impl BoundedSecurityReport {
    /// Projects `report` into a bounded HTTP-safe summary preserving total counts.
    pub fn from_report(report: &SecurityReport) -> Self {
        let total_redactions = report.redactions.len();
        let total_findings = report.findings.len();
        let redactions_truncated = total_redactions > MAX_BOUNDED_SECURITY_REDACTIONS;
        let findings_truncated = total_findings > MAX_BOUNDED_SECURITY_FINDINGS;
        Self {
            blocked: report.blocked,
            scan_truncated: report.scan_truncated,
            total_redactions,
            total_findings,
            redactions_truncated,
            findings_truncated,
            redactions: report
                .redactions
                .iter()
                .take(MAX_BOUNDED_SECURITY_REDACTIONS)
                .cloned()
                .collect(),
            findings: report
                .findings
                .iter()
                .take(MAX_BOUNDED_SECURITY_FINDINGS)
                .cloned()
                .collect(),
        }
    }
}
