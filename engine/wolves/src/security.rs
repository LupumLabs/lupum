//! Deterministic security policy configuration, finding taxonomy, and bounded report
//! projections shared between the `wolves` policy kernel and `beowulf` enforcer.

use alloc::{format, string::String, vec::Vec};
use core::fmt;

use crate::capability::DataClassification;

#[cfg(feature = "serde")]
use serde::{Deserialize, Serialize};

/// Minimum allowed scan ceiling in bytes.
pub const MIN_SCAN_BYTES: usize = 256;
/// Default scan ceiling per message or inspected payload (128 KiB).
pub const DEFAULT_MAX_SCAN_BYTES: usize = 128 * 1024;
/// Hard upper bound for `max_scan_bytes` (1 MiB).
pub const MAX_SCAN_BYTES: usize = 1024 * 1024;

/// Maximum findings embedded inside bounded HTTP error and autopilot halt security reports.
pub const MAX_BOUNDED_SECURITY_FINDINGS: usize = 32;
/// Maximum redaction records embedded inside bounded HTTP error and autopilot halt security reports.
pub const MAX_BOUNDED_SECURITY_REDACTIONS: usize = 32;
/// Maximum rule IDs formatted inside [`SecurityReport::redacted_summary`].
const MAX_SUMMARY_RULES: usize = 16;

/// Policy action applied when a security category produces one or more findings.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
#[cfg_attr(feature = "serde", derive(Deserialize, Serialize))]
#[cfg_attr(feature = "serde", serde(rename_all = "snake_case"))]
pub enum SecurityAction {
    /// Disable this inspection category.
    #[default]
    Off,
    /// Record findings for observability/verification without rejecting the request.
    Audit,
    /// Fail closed at the gateway ingress boundary when any finding matches.
    Block,
}

impl SecurityAction {
    /// Returns the stricter of two actions (`Block > Audit > Off`).
    pub const fn strictest(self, other: Self) -> Self {
        match (self, other) {
            (Self::Block, _) | (_, Self::Block) => Self::Block,
            (Self::Audit, _) | (_, Self::Audit) => Self::Audit,
            (Self::Off, Self::Off) => Self::Off,
        }
    }
}

/// Opt-in configuration for deterministic security inspection and masking.
#[derive(Clone, Debug, Eq, PartialEq)]
#[cfg_attr(feature = "serde", derive(Deserialize, Serialize))]
#[cfg_attr(feature = "serde", serde(deny_unknown_fields))]
pub struct WolfgangConfig {
    /// Mask credentials, private keys, JWTs, bearer tokens, payment cards, and US SSNs.
    #[cfg_attr(feature = "serde", serde(default))]
    pub mask_sensitive: bool,
    /// Also mask email addresses when `mask_sensitive` is enabled.
    #[cfg_attr(feature = "serde", serde(default))]
    pub mask_emails: bool,
    /// Apply sensitive-data masking to model responses as well as ingress messages.
    #[cfg_attr(feature = "serde", serde(default))]
    pub mask_responses: bool,
    /// Action when prompt-injection heuristics match ingress messages.
    #[cfg_attr(feature = "serde", serde(default))]
    pub prompt_injection: SecurityAction,
    /// Action when positively identifiable exploit signatures match ingress messages.
    #[cfg_attr(feature = "serde", serde(default))]
    pub exploit_scan: SecurityAction,
    /// Maximum UTF-8 prefix bytes scanned per message (`256..=1048576`).
    #[cfg_attr(feature = "serde", serde(default = "default_max_scan_bytes"))]
    pub max_scan_bytes: usize,
}

#[cfg(feature = "serde")]
const fn default_max_scan_bytes() -> usize {
    DEFAULT_MAX_SCAN_BYTES
}

impl Default for WolfgangConfig {
    fn default() -> Self {
        Self {
            mask_sensitive: false,
            mask_emails: false,
            mask_responses: false,
            prompt_injection: SecurityAction::Off,
            exploit_scan: SecurityAction::Off,
            max_scan_bytes: DEFAULT_MAX_SCAN_BYTES,
        }
    }
}

impl WolfgangConfig {
    /// Preset enabling sensitive-data masking and audit-only prompt-injection and exploit scanning.
    pub const fn audit_preset() -> Self {
        Self {
            mask_sensitive: true,
            mask_emails: false,
            mask_responses: true,
            prompt_injection: SecurityAction::Audit,
            exploit_scan: SecurityAction::Audit,
            max_scan_bytes: DEFAULT_MAX_SCAN_BYTES,
        }
    }

    /// Preset enabling sensitive-data masking and fail-closed blocking for prompt injection and exploits.
    pub const fn strict_preset() -> Self {
        Self {
            mask_sensitive: true,
            mask_emails: false,
            mask_responses: true,
            prompt_injection: SecurityAction::Block,
            exploit_scan: SecurityAction::Block,
            max_scan_bytes: DEFAULT_MAX_SCAN_BYTES,
        }
    }

    /// Validates configuration bounds before constructing an inspector.
    pub fn validate(&self) -> Result<(), WolfgangConfigError> {
        if !(MIN_SCAN_BYTES..=MAX_SCAN_BYTES).contains(&self.max_scan_bytes) {
            return Err(WolfgangConfigError::ScanLimitOutOfRange {
                max_scan_bytes: self.max_scan_bytes,
            });
        }
        Ok(())
    }

    /// Returns `true` when at least one inspection or masking stage is enabled.
    pub const fn is_active(&self) -> bool {
        self.mask_sensitive
            || !matches!(self.prompt_injection, SecurityAction::Off)
            || !matches!(self.exploit_scan, SecurityAction::Off)
    }

    /// Combines two configurations monotonically so the result is at least as strict as both.
    pub fn strictest(&self, other: &Self) -> Self {
        Self {
            mask_sensitive: self.mask_sensitive || other.mask_sensitive,
            mask_emails: self.mask_emails || other.mask_emails,
            mask_responses: self.mask_responses || other.mask_responses,
            prompt_injection: self.prompt_injection.strictest(other.prompt_injection),
            exploit_scan: self.exploit_scan.strictest(other.exploit_scan),
            max_scan_bytes: self
                .max_scan_bytes
                .max(other.max_scan_bytes)
                .clamp(MIN_SCAN_BYTES, MAX_SCAN_BYTES),
        }
    }
}

/// Errors returned while validating [`WolfgangConfig`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum WolfgangConfigError {
    /// `max_scan_bytes` fell outside `MIN_SCAN_BYTES..=MAX_SCAN_BYTES`.
    ScanLimitOutOfRange {
        /// Rejected value.
        max_scan_bytes: usize,
    },
}

impl fmt::Display for WolfgangConfigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ScanLimitOutOfRange { max_scan_bytes } => write!(
                f,
                "wolfgang.max_scan_bytes {max_scan_bytes} must be within {MIN_SCAN_BYTES}..={MAX_SCAN_BYTES}"
            ),
        }
    }
}

impl core::error::Error for WolfgangConfigError {}

/// Classification of masked sensitive data.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[cfg_attr(feature = "serde", derive(Deserialize, Serialize))]
#[cfg_attr(feature = "serde", serde(rename_all = "snake_case"))]
pub enum SensitiveKind {
    /// PEM-encoded private key block.
    PrivateKeyPem,
    /// Recognizable provider API key prefix (OpenAI, Anthropic, GitHub, Slack, Google, AWS, Stripe).
    ApiKey,
    /// Three-segment base64url JSON Web Token (`eyJ...`).
    Jwt,
    /// Inline HTTP `Bearer <token>` credential.
    BearerToken,
    /// Luhn-valid payment card number (13 to 19 digits).
    PaymentCard,
    /// Validated US Social Security Number format (`DDD-DD-DDDD`).
    UsSsn,
    /// Email address (masked only when `mask_emails` is enabled).
    Email,
}

impl SensitiveKind {
    /// Placeholder written in place of a masked span.
    pub const fn placeholder(self) -> &'static str {
        match self {
            Self::PrivateKeyPem => "[REDACTED:PRIVATE_KEY]",
            Self::ApiKey => "[REDACTED:API_KEY]",
            Self::Jwt => "[REDACTED:JWT]",
            Self::BearerToken => "[REDACTED:BEARER_TOKEN]",
            Self::PaymentCard => "[REDACTED:PAYMENT_CARD]",
            Self::UsSsn => "[REDACTED:US_SSN]",
            Self::Email => "[REDACTED:EMAIL]",
        }
    }

    /// Least classification of content in which a span of this kind was detected.
    ///
    /// Credentials are [`DataClassification::Restricted`] because a leaked secret grants
    /// authority, not just knowledge. Masking removes the span, not the classification:
    /// neighbouring material (a secret key beside its masked key id) may still carry it.
    pub const fn exposure_classification(self) -> DataClassification {
        match self {
            Self::PrivateKeyPem | Self::ApiKey | Self::Jwt | Self::BearerToken => {
                DataClassification::Restricted
            }
            Self::PaymentCard | Self::UsSsn => DataClassification::Confidential,
            Self::Email => DataClassification::Internal,
        }
    }
}

/// Metadata for one masked span; intentionally omits the raw sensitive bytes.
#[derive(Clone, Debug, Eq, PartialEq)]
#[cfg_attr(feature = "serde", derive(Serialize))]
pub struct RedactionRecord {
    /// Classification of the masked sensitive item.
    pub kind: SensitiveKind,
    /// Zero-based message index when inspecting a message list.
    #[cfg_attr(feature = "serde", serde(skip_serializing_if = "Option::is_none"))]
    pub message_index: Option<usize>,
    /// Byte offset in the original text where the masked span started.
    pub byte_offset: usize,
    /// Length in bytes of the original unredacted span.
    pub original_len: usize,
}

/// Output of sensitive-data masking on a single string.
#[derive(Clone, Debug, Eq, PartialEq)]
#[cfg_attr(feature = "serde", derive(Serialize))]
pub struct MaskReport {
    /// Text after all matched sensitive spans were replaced with typed placeholders.
    pub redacted_text: String,
    /// Ordered metadata describing each redaction applied.
    pub redactions: Vec<RedactionRecord>,
}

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
    /// [`Integrity::Untrusted`](crate::spoor::Integrity::Untrusted): the content tries to steer
    /// the agent rather than inform it.
    pub const fn impugns_integrity(self) -> bool {
        matches!(self, Self::PromptInjection | Self::Exploit)
    }
}

/// Finding severity level.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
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
