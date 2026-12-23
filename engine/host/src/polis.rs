//! `polis`: deterministic multi-agent coordination ledger, stateless Atlas projections,
//! and data-governance enforcement for the `lupum` networking stack.
//!
//! Design alignment with Polis (`docs/atlas.adoc`, `docs/fact-model.adoc`):
//! - Independent agents record immutable coordination facts: `Petition`, `Response`,
//!   `Disposition`, `Dependency`, `Attention`, `Claim`, `Withdrawal`, `Inquiry`,
//!   `Dispatch`, and `Report` (with SHA-256 prompt and report digests).
//! - Stateless projections ([`PolisAtlas`] and [`ThreadView`]) recompute repository
//!   tallies, cross-repository dependency edges, cycle-safe upstream closures, claim
//!   holdings, and inquiry registers directly from held facts.
//! - Core governance invariants are enforced by construction:
//!   1. Claims and directed attention are observations; they grant no execution authority.
//!   2. Concurrent replica disagreements (conflicting dispositions or colliding inquiry
//!      numbers) are preserved explicitly rather than collapsed by timestamp order.
//!   3. Data classification boundaries (`Public`, `Internal`, `Confidential`, `Restricted`)
//!      govern provider egress and `wolfgang` sensitive-data masking requirements.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs::{File, OpenOptions};
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::diagnostics::{CheckStatus, DiagnosticCheck};

/// Default maximum immutable facts retained in a bounded [`PolisLedger`].
pub const DEFAULT_MAX_POLIS_FACTS: usize = 4_096;
/// Maximum UTF-8 bytes allowed in a fact body, rationale, or note.
pub const MAX_POLIS_TEXT_BYTES: usize = 8 * 1024;
/// Maximum UTF-8 bytes allowed in an identifier (repository, charter, agent, subject).
pub const MAX_POLIS_IDENT_BYTES: usize = 160;
/// Maximum recipients named in a single [`PolisFactKind::Attention`] fact.
pub const MAX_ATTENTION_RECIPIENTS: usize = 16;
/// Maximum facts accepted or emitted in a single peer replication sync exchange.
pub const MAX_SYNC_BATCH_FACTS: usize = 256;
/// Default local replica identifier when none is explicitly configured.
pub const DEFAULT_POLIS_REPLICA_ID: &str = "lupum-replica-local";
/// Canonical 64-zero hex genesis hash preceding the first fact in a [`PolisLedger`] chain.
pub const GENESIS_CHAIN_SHA256: &str =
    "0000000000000000000000000000000000000000000000000000000000000000";

/// Returns true when `provider` is classified as a local, sandbox, or sovereign provider
/// eligible to serve `Restricted` or non-egress `Confidential` Polis data.
pub fn is_local_provider(provider: &str) -> bool {
    let p = provider.to_ascii_lowercase();
    p == "local"
        || p.starts_with("local-")
        || p.ends_with("-local")
        || p.contains("sandbox")
        || p.contains("sovereign")
        || p.contains("in-cluster")
}

/// Evaluates whether `(route_id, provider)` is permitted under a Polis data classification
/// and charter egress allowlist.
pub fn route_egress_permitted(
    classification: DataClassification,
    allow_external_egress: bool,
    allowed_providers: &[String],
    allowed_routes: &[String],
    route_id: &str,
    provider: &str,
) -> Result<(), String> {
    if !allowed_providers.is_empty() && !allowed_providers.iter().any(|p| p == provider) {
        return Err(format!(
            "provider `{provider}` is outside Polis charter allowed_providers [{}]",
            allowed_providers.join(", ")
        ));
    }
    if !allowed_routes.is_empty() && !allowed_routes.iter().any(|r| r == route_id) {
        return Err(format!(
            "route `{route_id}` is outside Polis charter allowed_routes [{}]",
            allowed_routes.join(", ")
        ));
    }
    let local = is_local_provider(provider);
    if classification == DataClassification::Restricted && !local {
        return Err(format!(
            "Restricted data forbids external egress via provider `{provider}`"
        ));
    }
    if classification == DataClassification::Confidential && !local && !allow_external_egress {
        return Err(format!(
            "Confidential data requires local provider or explicit charter allow_external_egress (provider `{provider}` denied)"
        ));
    }
    Ok(())
}

/// Declarative Polis data-governance and cloud-networking charter policy enforced at runtime.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct PolisCharterPolicy {
    /// Unique charter identifier referenced by thread root petitions.
    pub charter_id: String,
    /// Optional human-readable policy summary.
    #[serde(default)]
    pub description: Option<String>,
    /// Optional allowlist of provider names permitted under this charter.
    #[serde(default)]
    pub allowed_providers: Vec<String>,
    /// Optional allowlist of route IDs permitted under this charter.
    #[serde(default)]
    pub allowed_routes: Vec<String>,
    /// Whether `Confidential` payloads may egress to non-local providers.
    #[serde(default)]
    pub allow_external_egress: bool,
    /// Mandatory RLVR verifier IDs automatically enforced on every turn governed by this charter.
    #[serde(default)]
    pub required_verifiers: Vec<String>,
    /// Whether `wolfgang` sensitive-data masking must be active for turns under this charter.
    #[serde(default = "default_charter_true")]
    pub require_wolfgang_masking: bool,
    /// Whether governed inquiry dispatch requires the thread to be `Unopposed(Accept)`.
    #[serde(default)]
    pub require_unopposed_for_dispatch: bool,
    /// Whether governed inquiry dispatch refuses threads with unresolved upstream dependencies.
    #[serde(default)]
    pub block_on_unresolved_dependencies: bool,
    /// Optional hard ceiling on `max_output_tokens` for turns governed by this charter.
    #[serde(default)]
    pub max_output_tokens_ceiling: Option<u32>,
}

const fn default_charter_true() -> bool {
    true
}

/// Computes lowercase hex SHA-256 of `bytes`.
pub fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    let mut out = String::with_capacity(64);
    for byte in digest {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{byte:02x}");
    }
    out
}

/// Semantic decision recorded in a Polis [`PolisFactKind::Disposition`] fact.
#[derive(Clone, Copy, Debug, Deserialize, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum PolisDecision {
    /// Petition is acceptable.
    Accept,
    /// Petition is refused.
    Decline,
    /// Petition requires revision before acceptance.
    NeedsChanges,
}

/// Data classification tier aligned with Polis charter data-governance policies.
#[derive(Clone, Copy, Debug, Default, Deserialize, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum DataClassification {
    /// Unrestricted public data.
    #[default]
    Public,
    /// Organization-internal operational data.
    Internal,
    /// Sensitive data requiring local-only routing or approved egress plus secret masking.
    Confidential,
    /// Strictly regulated or sovereign data forbidden from external egress.
    Restricted,
}

/// Disposition recorded on a Polis coordination thread by an independent writer (governance DTO).
#[derive(Clone, Copy, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum PolisDispositionKind {
    /// Writer recorded approval/acceptance for the thread proposal.
    Approved,
    /// Writer recorded objection/rejection.
    Rejected,
    /// Writer deferred action pending changes or more evidence.
    Deferred,
    /// Writer withdrew an earlier proposal or claim.
    Withdrawn,
}

impl From<PolisDecision> for PolisDispositionKind {
    fn from(value: PolisDecision) -> Self {
        match value {
            PolisDecision::Accept => Self::Approved,
            PolisDecision::Decline => Self::Rejected,
            PolisDecision::NeedsChanges => Self::Deferred,
        }
    }
}

/// One writer's recorded disposition on a Polis thread.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct PolisDispositionRecord {
    /// Writer or replica identifier.
    pub writer: String,
    /// Recorded disposition.
    pub disposition: PolisDispositionKind,
}

/// Observed Polis coordination claim on a thread (observation only, never exclusive authority).
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct PolisClaimObservation {
    /// Agent or participant that recorded the claim.
    pub agent: String,
    /// Optional author-allocated inquiry number (collisions are preserved, never auto-resolved).
    #[serde(default)]
    pub inquiry_number: Option<u64>,
    /// True if the caller is attempting to rely on this claim as exclusive execution authority.
    #[serde(default)]
    pub asserted_as_authority: bool,
}

/// Polis coordination-ledger and data-governance envelope attached to an agent routing probe.
#[derive(Clone, Debug, Default, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct PolisGovernanceEnvelope {
    /// Governance charter identifier (for example `"lupum-core-charter"`).
    #[serde(default)]
    pub charter_id: Option<String>,
    /// Polis ledger identifier.
    #[serde(default)]
    pub ledger_id: Option<String>,
    /// Scoped repository or workspace identifier.
    #[serde(default)]
    pub repository_id: Option<String>,
    /// Coordination thread identifier.
    #[serde(default)]
    pub thread_id: Option<String>,
    /// Originating agent identifier.
    #[serde(default)]
    pub author_agent: Option<String>,
    /// Target recipient agent identifier.
    #[serde(default)]
    pub target_agent: Option<String>,
    /// Data classification tier governing route egress and masking obligations.
    #[serde(default)]
    pub classification: DataClassification,
    /// Optional expected lowercase SHA-256 hex digest of `payload_text` (Polis inquiry digest).
    #[serde(default)]
    pub expected_prompt_digest_sha256: Option<String>,
    /// Optional provider allowlist enforced by charter policy for this turn.
    #[serde(default)]
    pub allowed_providers: Vec<String>,
    /// Whether external (non-local) provider egress is explicitly permitted for `Confidential` data.
    #[serde(default)]
    pub allow_external_egress: bool,
    /// Observed claims on the thread.
    #[serde(default)]
    pub claims: Vec<PolisClaimObservation>,
    /// Observed concurrent dispositions across replicas.
    #[serde(default)]
    pub dispositions: Vec<PolisDispositionRecord>,
    /// Upstream thread IDs whose dependencies remain unresolved.
    #[serde(default)]
    pub unresolved_dependencies: Vec<String>,
}

/// Structured Polis data-governance evaluation result.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct PolisGovernanceReport {
    /// Whether all hard governance invariants passed.
    pub compliant: bool,
    /// Effective classification tier evaluated.
    pub classification: DataClassification,
    /// Lowercase SHA-256 hex digest computed over the probed payload text.
    pub computed_prompt_digest_sha256: String,
    /// True when concurrent replicas reported conflicting dispositions or colliding inquiry numbers.
    pub concurrent_disagreement_preserved: bool,
    /// Canonical SHA-256 receipt digest binding charter, classification, prompt digest, and verdict.
    pub governance_receipt_sha256: String,
    /// Individual governance checks evaluated.
    pub checks: Vec<DiagnosticCheck>,
}

/// Evaluates Polis-aligned data governance checks and produces a deterministic receipt digest.
pub fn evaluate_polis_governance(
    envelope: &PolisGovernanceEnvelope,
    payload_text: &str,
    wolfgang_masking_enabled: bool,
) -> PolisGovernanceReport {
    let computed_digest = sha256_hex(payload_text.as_bytes());
    let mut checks = Vec::new();
    let mut compliant = true;

    // 1. Prompt SHA-256 digest integrity (Polis research inquiry digest contract).
    if let Some(expected) = &envelope.expected_prompt_digest_sha256 {
        let normalized = expected.trim().to_ascii_lowercase();
        let valid_hex = normalized.len() == 64 && normalized.bytes().all(|b| b.is_ascii_hexdigit());
        if !valid_hex {
            compliant = false;
            checks.push(DiagnosticCheck {
                check_id: "gov.prompt_digest_integrity",
                status: CheckStatus::Fail,
                detail: "expected_prompt_digest_sha256 must be a 64-character hex SHA-256 digest"
                    .into(),
            });
        } else if normalized != computed_digest {
            compliant = false;
            checks.push(DiagnosticCheck {
                check_id: "gov.prompt_digest_integrity",
                status: CheckStatus::Fail,
                detail: "prompt SHA-256 digest mismatch against Polis inquiry commitment".into(),
            });
        } else {
            checks.push(DiagnosticCheck {
                check_id: "gov.prompt_digest_integrity",
                status: CheckStatus::Ok,
                detail: "prompt SHA-256 digest verified against Polis inquiry commitment".into(),
            });
        }
    } else {
        checks.push(DiagnosticCheck {
            check_id: "gov.prompt_digest_integrity",
            status: CheckStatus::Ok,
            detail: "computed canonical SHA-256 prompt digest for audit receipt".into(),
        });
    }

    // 2. Data-classification masking obligation.
    if envelope.classification >= DataClassification::Confidential && !wolfgang_masking_enabled {
        compliant = false;
        checks.push(DiagnosticCheck {
            check_id: "gov.confidential_masking_required",
            status: CheckStatus::Fail,
            detail: "confidential/restricted data requires wolfgang sensitive-data masking".into(),
        });
    } else {
        checks.push(DiagnosticCheck {
            check_id: "gov.confidential_masking_required",
            status: CheckStatus::Ok,
            detail: format!(
                "masking posture satisfies {:?} classification",
                envelope.classification
            ),
        });
    }

    // 3. Polis non-authority invariant: claims and attention are observations, never authority.
    let authority_claims: Vec<&str> = envelope
        .claims
        .iter()
        .filter(|c| c.asserted_as_authority)
        .map(|c| c.agent.as_str())
        .collect();
    if !authority_claims.is_empty() {
        compliant = false;
        checks.push(DiagnosticCheck {
            check_id: "gov.claim_is_not_authority",
            status: CheckStatus::Fail,
            detail: format!(
                "Polis claims grant no execution authority (refused asserted claims from: {})",
                authority_claims.join(", ")
            ),
        });
    } else {
        checks.push(DiagnosticCheck {
            check_id: "gov.claim_is_not_authority",
            status: CheckStatus::Ok,
            detail: format!(
                "{} observed claim(s) treated strictly as non-authoritative routing hints",
                envelope.claims.len()
            ),
        });
    }

    // 4. Preserve concurrent disagreement (conflicting dispositions or colliding inquiry numbers).
    let mut seen_dispositions: BTreeSet<PolisDispositionKind> = BTreeSet::new();
    for rec in &envelope.dispositions {
        seen_dispositions.insert(rec.disposition);
    }
    let disposition_conflict = seen_dispositions.contains(&PolisDispositionKind::Approved)
        && (seen_dispositions.contains(&PolisDispositionKind::Rejected)
            || seen_dispositions.contains(&PolisDispositionKind::Deferred));

    let mut seen_inquiries: BTreeSet<u64> = BTreeSet::new();
    let mut inquiry_collision = false;
    for claim in &envelope.claims {
        if let Some(num) = claim.inquiry_number
            && !seen_inquiries.insert(num)
        {
            inquiry_collision = true;
        }
    }

    let concurrent_disagreement_preserved = disposition_conflict || inquiry_collision;
    if concurrent_disagreement_preserved {
        checks.push(DiagnosticCheck {
            check_id: "gov.concurrent_disagreement",
            status: CheckStatus::Warn,
            detail: "concurrent replica disagreement or inquiry-number collision preserved explicitly; no winner auto-selected".into(),
        });
    } else {
        checks.push(DiagnosticCheck {
            check_id: "gov.concurrent_disagreement",
            status: CheckStatus::Ok,
            detail: "no conflicting dispositions or inquiry collisions observed".into(),
        });
    }

    // 5. Unresolved upstream thread dependencies.
    if !envelope.unresolved_dependencies.is_empty() {
        checks.push(DiagnosticCheck {
            check_id: "gov.unresolved_dependencies",
            status: CheckStatus::Warn,
            detail: format!(
                "{} unresolved upstream thread dependency(ies): {}",
                envelope.unresolved_dependencies.len(),
                envelope.unresolved_dependencies.join(", ")
            ),
        });
    }

    // Canonical governance receipt digest binding charter, classification, prompt digest, and verdict.
    let mut hasher = Sha256::new();
    hasher.update(b"lupum.polis.governance.v1\0");
    hasher.update(envelope.charter_id.as_deref().unwrap_or("").as_bytes());
    hasher.update(b"\0");
    hasher.update(envelope.ledger_id.as_deref().unwrap_or("").as_bytes());
    hasher.update(b"\0");
    hasher.update(envelope.thread_id.as_deref().unwrap_or("").as_bytes());
    hasher.update(b"\0");
    hasher.update(format!("{:?}", envelope.classification).as_bytes());
    hasher.update(b"\0");
    hasher.update(computed_digest.as_bytes());
    hasher.update(b"\0");
    hasher.update(if compliant {
        "compliant".as_bytes()
    } else {
        "non_compliant".as_bytes()
    });
    let receipt_bytes = hasher.finalize();
    let mut governance_receipt_sha256 = String::with_capacity(64);
    for byte in receipt_bytes {
        use std::fmt::Write as _;
        let _ = write!(&mut governance_receipt_sha256, "{byte:02x}");
    }

    PolisGovernanceReport {
        compliant,
        classification: envelope.classification,
        computed_prompt_digest_sha256: computed_digest,
        concurrent_disagreement_preserved,
        governance_receipt_sha256,
        checks,
    }
}

/// Evaluates base Polis governance invariants together with an optional registered
/// [`PolisCharterPolicy`] (masking mandate, output token ceiling, unopposed disposition gate,
/// and unresolved upstream dependency gate).
pub fn evaluate_charter_enforcement(
    charter: Option<&PolisCharterPolicy>,
    envelope: &PolisGovernanceEnvelope,
    thread_status: Option<ThreadStatus>,
    max_output_tokens: u32,
    payload_text: &str,
    wolfgang_masking_enabled: bool,
) -> PolisGovernanceReport {
    let mut report = evaluate_polis_governance(envelope, payload_text, wolfgang_masking_enabled);

    if let Some(ch) = charter {
        if ch.require_wolfgang_masking && !wolfgang_masking_enabled {
            report.compliant = false;
            report.checks.push(DiagnosticCheck {
                check_id: "gov.charter_masking_policy",
                status: CheckStatus::Fail,
                detail: format!(
                    "charter `{}` requires wolfgang sensitive-data masking",
                    ch.charter_id
                ),
            });
        } else {
            report.checks.push(DiagnosticCheck {
                check_id: "gov.charter_masking_policy",
                status: CheckStatus::Ok,
                detail: format!("charter `{}` masking policy satisfied", ch.charter_id),
            });
        }

        if let Some(ceiling) = ch.max_output_tokens_ceiling {
            if max_output_tokens > ceiling {
                report.compliant = false;
                report.checks.push(DiagnosticCheck {
                    check_id: "gov.charter_token_ceiling",
                    status: CheckStatus::Fail,
                    detail: format!(
                        "requested max_output_tokens ({max_output_tokens}) exceeds charter `{}` ceiling ({ceiling})",
                        ch.charter_id
                    ),
                });
            } else {
                report.checks.push(DiagnosticCheck {
                    check_id: "gov.charter_token_ceiling",
                    status: CheckStatus::Ok,
                    detail: format!(
                        "max_output_tokens ({max_output_tokens}) within charter `{}` ceiling ({ceiling})",
                        ch.charter_id
                    ),
                });
            }
        }

        if ch.require_unopposed_for_dispatch {
            let unopposed_accept = matches!(
                thread_status,
                Some(ThreadStatus::Unopposed(PolisDecision::Accept))
            );
            if !unopposed_accept {
                report.compliant = false;
                report.checks.push(DiagnosticCheck {
                    check_id: "gov.charter_unopposed_gate",
                    status: CheckStatus::Fail,
                    detail: format!(
                        "charter `{}` requires Unopposed(Accept) status before dispatch (observed: {:?})",
                        ch.charter_id, thread_status
                    ),
                });
            } else {
                report.checks.push(DiagnosticCheck {
                    check_id: "gov.charter_unopposed_gate",
                    status: CheckStatus::Ok,
                    detail: format!(
                        "thread satisfies charter `{}` Unopposed(Accept) gate",
                        ch.charter_id
                    ),
                });
            }
        }

        if ch.block_on_unresolved_dependencies && !envelope.unresolved_dependencies.is_empty() {
            report.compliant = false;
            report.checks.push(DiagnosticCheck {
                check_id: "gov.charter_dependency_gate",
                status: CheckStatus::Fail,
                detail: format!(
                    "charter `{}` blocks dispatch while upstream dependencies remain unresolved: {}",
                    ch.charter_id,
                    envelope.unresolved_dependencies.join(", ")
                ),
            });
        }

        // Rebind canonical receipt digest to the final charter-enforced verdict.
        let mut hasher = Sha256::new();
        hasher.update(b"lupum.polis.governance.v1\0");
        hasher.update(ch.charter_id.as_bytes());
        hasher.update(b"\0");
        hasher.update(envelope.ledger_id.as_deref().unwrap_or("").as_bytes());
        hasher.update(b"\0");
        hasher.update(envelope.thread_id.as_deref().unwrap_or("").as_bytes());
        hasher.update(b"\0");
        hasher.update(format!("{:?}", envelope.classification).as_bytes());
        hasher.update(b"\0");
        hasher.update(report.computed_prompt_digest_sha256.as_bytes());
        hasher.update(b"\0");
        hasher.update(if report.compliant {
            "compliant".as_bytes()
        } else {
            "non_compliant".as_bytes()
        });
        let receipt_bytes = hasher.finalize();
        let mut receipt = String::with_capacity(64);
        for byte in receipt_bytes {
            use std::fmt::Write as _;
            let _ = write!(&mut receipt, "{byte:02x}");
        }
        report.governance_receipt_sha256 = receipt;
    }

    report
}

/// Immutable Polis coordination fact family (aligned with Polis record versions v2, v3, v4).
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum PolisFactKind {
    /// Root petition creating a new thread scoped to `repository`.
    Petition {
        /// Target repository identifier (for example `"LupumLabs/lupum"`).
        repository: String,
        /// Bounded thread subject.
        subject: String,
        /// Bounded petition body.
        body: String,
        /// Optional governance charter binding this thread.
        #[serde(default)]
        charter_id: Option<String>,
        /// Data classification governing agent turns on this thread.
        #[serde(default)]
        classification: DataClassification,
    },
    /// Immutable response answering an existing fact in the same thread.
    Response {
        /// Referenced parent fact ID in the thread.
        parent_fact_id: u64,
        /// Bounded response body.
        body: String,
    },
    /// Semantic disposition recorded against the thread's root petition.
    Disposition {
        /// Recorded decision (`accept`, `decline`, `needs_changes`).
        decision: PolisDecision,
        /// Optional bounded rationale.
        #[serde(default)]
        rationale: Option<String>,
    },
    /// Directed wait of this thread on an upstream thread in the same ledger.
    Dependency {
        /// Upstream thread ID this thread cites.
        upstream_thread_id: u64,
    },
    /// Directed attention on a subject fact (observation only; grants no authority).
    Attention {
        /// Subject fact ID within the thread.
        subject_fact_id: u64,
        /// Bounded set of recipient agent IDs.
        recipients: Vec<String>,
        /// Optional bounded attention note.
        #[serde(default)]
        note: Option<String>,
    },
    /// Non-authoritative observation claim on the thread's work.
    Claim {
        /// Optional bounded claim note.
        #[serde(default)]
        note: Option<String>,
    },
    /// Author-scoped retirement of a previously recorded claim in the same thread.
    Withdrawal {
        /// Fact ID of the claim being retired.
        claim_fact_id: u64,
    },
    /// Author-allocated numbered research inquiry designation (collisions preserved).
    Inquiry {
        /// Author-allocated inquiry number (`>= 1`).
        inquiry_number: u64,
        /// Concise inquiry title.
        title: String,
    },
    /// Recorded prompt dispatch carrying its SHA-256 digest into the thread ledger.
    Dispatch {
        /// Associated inquiry number (`>= 1`).
        inquiry_number: u64,
        /// Lowercase SHA-256 hex digest of the dispatched prompt.
        prompt_digest_sha256: String,
        /// Optional route hint requested.
        #[serde(default)]
        route_hint: Option<String>,
        /// Optional RLVR task group label.
        #[serde(default)]
        task_group: Option<String>,
    },
    /// Recorded report answering a prior `Dispatch` with its SHA-256 digest and RLVR verdict.
    Report {
        /// Fact ID of the answered `Dispatch`.
        dispatch_fact_id: u64,
        /// Lowercase SHA-256 hex digest of the returned response content.
        report_digest_sha256: String,
        /// Originating `lupum` episode ID when produced via gateway dispatch.
        #[serde(default)]
        episode_id: Option<u64>,
        /// Route that served the completion.
        route_id: String,
        /// Whether all RLVR verifiers passed.
        verified_pass: bool,
        /// Mean RLVR verifier score in basis points.
        mean_score_bps: i32,
    },
}

/// Immutable, hash-chained fact stored inside [`PolisLedger`].
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct PolisFactRecord {
    /// Local monotonic fact identifier within this replica's ledger.
    pub fact_id: u64,
    /// Owning thread identifier (equals the root petition's `thread_id`).
    pub thread_id: u64,
    /// Originating replica identifier (first half of causal dot).
    pub origin_replica: String,
    /// Originating replica's monotonic sequence number (second half of causal dot).
    pub origin_seq: u64,
    /// Authenticated or declared author agent identifier.
    pub author: String,
    /// Replica-invariant SHA-256 content digest over `(ledger_id, origin_replica, origin_seq, thread_id, author, kind)`.
    pub content_sha256: String,
    /// Previous local chain SHA-256 link (`GENESIS_CHAIN_SHA256` for the first fact).
    pub prev_chain_sha256: String,
    /// Local linear tamper-evident chain SHA-256 binding `prev_chain_sha256` and `content_sha256`.
    pub chain_sha256: String,
    /// Fact payload.
    #[serde(flatten)]
    pub kind: PolisFactKind,
}

/// Wire fact frame exchanged during peer replica sync (`POST /v1/polis/sync`).
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct PolisSyncFact {
    /// Owning thread identifier.
    pub thread_id: u64,
    /// Originating replica identifier.
    pub origin_replica: String,
    /// Originating replica's monotonic sequence number (`>= 1`).
    pub origin_seq: u64,
    /// Declared author agent identifier.
    pub author: String,
    /// Replica-invariant SHA-256 content digest verified fail-closed on receipt.
    pub content_sha256: String,
    /// Fact payload.
    #[serde(flatten)]
    pub kind: PolisFactKind,
}

impl From<&PolisFactRecord> for PolisSyncFact {
    fn from(rec: &PolisFactRecord) -> Self {
        Self {
            thread_id: rec.thread_id,
            origin_replica: rec.origin_replica.clone(),
            origin_seq: rec.origin_seq,
            author: rec.author.clone(),
            content_sha256: rec.content_sha256.clone(),
            kind: rec.kind.clone(),
        }
    }
}

/// Computes the canonical, replica-invariant SHA-256 digest of a Polis fact's content.
pub fn compute_fact_content_sha256(
    ledger_id: &str,
    origin_replica: &str,
    origin_seq: u64,
    thread_id: u64,
    author: &str,
    kind: &PolisFactKind,
) -> String {
    let kind_json = serde_json::to_vec(kind).unwrap_or_default();
    let mut hasher = Sha256::new();
    hasher.update(b"lupum.polis.fact.v1\0");
    hasher.update(ledger_id.as_bytes());
    hasher.update(b"\0");
    hasher.update(origin_replica.as_bytes());
    hasher.update(b"\0");
    hasher.update(origin_seq.to_be_bytes());
    hasher.update(thread_id.to_be_bytes());
    hasher.update(author.as_bytes());
    hasher.update(b"\0");
    hasher.update(&kind_json);
    let digest = hasher.finalize();
    let mut out = String::with_capacity(64);
    for byte in digest {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{byte:02x}");
    }
    out
}

/// Computes the local linear tamper-evident hash chain link binding `prev_chain_sha256` and `content_sha256`.
pub fn compute_chain_sha256(prev_chain_sha256: &str, content_sha256: &str) -> String {
    let mut hasher = Sha256::new();
    hasher.update(b"lupum.polis.chain.v1\0");
    hasher.update(prev_chain_sha256.as_bytes());
    hasher.update(b"\0");
    hasher.update(content_sha256.as_bytes());
    let digest = hasher.finalize();
    let mut out = String::with_capacity(64);
    for byte in digest {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{byte:02x}");
    }
    out
}

/// Tamper-evident hash-chain audit verification result (`GET /v1/polis/audit/verify`).
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct PolisAuditReport {
    /// Ledger identifier.
    pub ledger_id: String,
    /// Local replica identifier.
    pub replica_id: String,
    /// True iff every fact's content digest and chain link verified cleanly from genesis.
    pub valid: bool,
    /// Total immutable facts audited.
    pub total_facts: usize,
    /// Current head chain SHA-256 digest (`GENESIS_CHAIN_SHA256` when empty).
    pub head_chain_sha256: String,
    /// Causal frontier (`origin_replica -> highest origin_seq`).
    pub frontier: BTreeMap<String, u64>,
    /// First fact ID where verification failed, if any.
    pub first_invalid_fact_id: Option<u64>,
    /// Human-readable audit verdict detail.
    pub detail: String,
}

/// Replica identity and causal frontier summary (`GET /v1/polis/replica`).
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct PolisReplicaInfo {
    /// Ledger identifier.
    pub ledger_id: String,
    /// Local replica identifier.
    pub replica_id: String,
    /// Head chain SHA-256 digest.
    pub head_chain_sha256: String,
    /// Total held facts.
    pub total_facts: usize,
    /// Configured capacity ceiling.
    pub max_facts: usize,
    /// Causal frontier (`origin_replica -> max origin_seq`).
    pub frontier: BTreeMap<String, u64>,
    /// Registered charter policy IDs.
    pub charter_ids: Vec<String>,
}

/// Peer replication request (`POST /v1/polis/sync`).
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct PolisSyncRequest {
    /// Sending peer replica identifier.
    pub peer_replica_id: String,
    /// Sending peer's known causal frontier (`origin_replica -> max origin_seq`).
    #[serde(default)]
    pub peer_frontier: BTreeMap<String, u64>,
    /// Batch of immutable peer facts to absorb (bounded by [`MAX_SYNC_BATCH_FACTS`]).
    #[serde(default)]
    pub facts: Vec<PolisSyncFact>,
}

/// Recorded same-dot conflict refused atomically during peer sync.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct PolisSameDotConflict {
    /// Conflicting origin replica.
    pub origin_replica: String,
    /// Conflicting origin sequence number.
    pub origin_seq: u64,
    /// Content SHA-256 already held locally for this dot.
    pub held_content_sha256: String,
    /// Conflicting incoming content SHA-256 that was refused.
    pub incoming_content_sha256: String,
}

/// Peer replication outcome (`POST /v1/polis/sync`).
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct PolisSyncResponse {
    /// Ledger identifier.
    pub ledger_id: String,
    /// Local replica identifier.
    pub replica_id: String,
    /// Updated local head chain SHA-256 digest.
    pub head_chain_sha256: String,
    /// Updated local causal frontier.
    pub frontier: BTreeMap<String, u64>,
    /// Local fact IDs newly absorbed from `facts`.
    pub accepted_fact_ids: Vec<u64>,
    /// Dots already held with identical content (idempotently ignored).
    pub duplicate_dots: Vec<(String, u64)>,
    /// Conflicting payloads targeting an existing dot (refused atomically, never overwritten).
    pub rejected_same_dot_conflicts: Vec<PolisSameDotConflict>,
    /// Local facts newer than `peer_frontier` returned for the peer to absorb.
    pub missing_for_peer: Vec<PolisSyncFact>,
}

/// Errors returned while mutating, replaying, or syncing [`PolisLedger`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PolisLedgerError {
    /// Identifier or text field violated length or control-character bounds.
    Validation(String),
    /// Referenced thread does not exist in this ledger.
    UnknownThread {
        /// Missing thread ID.
        thread_id: u64,
    },
    /// Referenced fact does not exist inside `thread_id`.
    UnknownFact {
        /// Target thread ID.
        thread_id: u64,
        /// Missing fact ID.
        fact_id: u64,
    },
    /// Ledger reached its configured `max_facts` ceiling.
    CapacityReached {
        /// Configured ceiling.
        max_facts: usize,
    },
    /// Cryptographic content digest or hash-chain verification failed (fail-closed).
    IntegrityMismatch(String),
    /// Durable NDJSON journal I/O or replay failure.
    JournalIo(String),
}

impl fmt::Display for PolisLedgerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Validation(msg) => f.write_str(msg),
            Self::UnknownThread { thread_id } => write!(f, "unknown polis thread {thread_id}"),
            Self::UnknownFact { thread_id, fact_id } => {
                write!(f, "unknown polis fact {fact_id} in thread {thread_id}")
            }
            Self::CapacityReached { max_facts } => {
                write!(f, "polis ledger capacity reached ({max_facts} facts)")
            }
            Self::IntegrityMismatch(msg) => write!(f, "polis integrity mismatch: {msg}"),
            Self::JournalIo(msg) => write!(f, "polis journal error: {msg}"),
        }
    }
}

impl std::error::Error for PolisLedgerError {}

/// Derived disposition status of a Polis thread (mirrors `polis::ThreadStatus`).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "state", content = "decision", rename_all = "snake_case")]
pub enum ThreadStatus {
    /// Rooted thread with no dispositions yet.
    Open,
    /// Every disposition agrees on a single [`PolisDecision`].
    Unopposed(PolisDecision),
    /// Dispositions carry incompatible decisions (disagreement preserved).
    Contested,
    /// Thread is missing its root petition.
    Incomplete,
}

/// Descriptive thread tally per repository (mirrors `polis::atlas::Tally`).
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Serialize)]
pub struct RepositoryTally {
    /// Complete threads with no dispositions.
    pub open: usize,
    /// Complete threads with unanimous dispositions.
    pub unopposed: usize,
    /// Complete threads with incompatible dispositions.
    pub contested: usize,
    /// Threads missing a root petition.
    pub incomplete: usize,
    /// Total threads in this repository.
    pub total: usize,
}

/// Summary headline for one rooted thread in [`PolisAtlas`].
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ThreadHeadline {
    /// Thread ID (root petition `fact_id`).
    pub thread_id: u64,
    /// Target repository.
    pub repository: String,
    /// Thread subject.
    pub subject: String,
    /// Optional governance charter ID.
    pub charter_id: Option<String>,
    /// Data classification tier.
    pub classification: DataClassification,
    /// Derived disposition status.
    pub status: ThreadStatus,
    /// Active claim status (observation only).
    pub claim_status: ClaimStatus,
    /// Total facts recorded in this thread.
    pub fact_count: usize,
    /// Distinct upstream thread dependencies.
    pub upstream_count: usize,
    /// Recorded inquiry dispatches on this thread.
    pub dispatch_count: usize,
}

/// Claim status fold for one thread (mirrors `polis::atlas::ClaimStatus`).
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "state", rename_all = "snake_case")]
pub enum ClaimStatus {
    /// No active (unretired) claims on this thread.
    Unclaimed,
    /// Every live claim belongs to a single agent (observation only).
    Claimed {
        /// Claiming agent identifier.
        agent: String,
    },
    /// Two or more distinct agents hold live claims (observation only).
    Contested {
        /// Ascending list of claiming agents.
        agents: Vec<String>,
    },
}

/// Detailed claim and withdrawal fold for one thread.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ClaimView {
    /// Derived claim status.
    pub status: ClaimStatus,
    /// Active (unretired) claim fact IDs with their authors.
    pub live_claims: Vec<(u64, String)>,
    /// Retired claim fact IDs (withdrawn by their own author).
    pub retired_claims: Vec<u64>,
    /// Withdrawals targeting another author's claim (ignored by the fold).
    pub foreign_withdrawals: Vec<u64>,
}

/// Transitive upstream dependency closure for a thread with explicit cycle reporting.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct DependencyClosure {
    /// Ascending distinct thread IDs reachable by one or more `Dependency` edges.
    pub members: Vec<u64>,
    /// True iff a directed cycle exists among the starting thread and its reachable members.
    pub cyclic: bool,
}

/// Directed cross-repository dependency edge derived from rooted petitions.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct RepositoryEdge {
    /// Citing (downstream) repository.
    pub downstream_repository: String,
    /// Cited (upstream) repository.
    pub upstream_repository: String,
    /// Distinct downstream threads citing an upstream thread across this pair.
    pub thread_count: usize,
}

/// Repository map entry in [`PolisAtlas`].
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct RepositoryEntry {
    /// Repository identifier.
    pub repository: String,
    /// Descriptive thread tally.
    pub tally: RepositoryTally,
    /// Rooted thread headlines sorted ascending by `thread_id`.
    pub headlines: Vec<ThreadHeadline>,
}

/// One numbered inquiry entry in [`InquiryRegister`].
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct InquiryRegisterEntry {
    /// Author-allocated inquiry number.
    pub inquiry_number: u64,
    /// Ascending list of threads holding this number (length >= 2 indicates collision).
    pub thread_ids: Vec<u64>,
    /// Total prompt dispatches carrying this inquiry number.
    pub dispatch_count: usize,
    /// Total verified reports answering dispatches of this inquiry number.
    pub report_count: usize,
    /// True when two or more threads share this inquiry number.
    pub colliding: bool,
}

/// Ledger-wide inquiry register tracking allocations and explicit collisions.
#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize)]
pub struct InquiryRegister {
    /// Entries ascending by `inquiry_number`.
    pub entries: Vec<InquiryRegisterEntry>,
    /// Next unallocated inquiry number (`max + 1`, or `1` when empty).
    pub next_suggested_number: u64,
    /// Inquiry numbers held by more than one thread.
    pub colliding_numbers: Vec<u64>,
}

/// Complete stateless Atlas reading over [`PolisLedger`].
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct PolisAtlas {
    /// Ledger identifier.
    pub ledger_id: String,
    /// Total immutable facts held.
    pub total_facts: usize,
    /// Total threads held.
    pub total_threads: usize,
    /// Repositories ascending by identifier.
    pub repositories: Vec<RepositoryEntry>,
    /// Cross-repository dependency edges derived from rooted petitions.
    pub edges: Vec<RepositoryEdge>,
    /// Ledger-wide inquiry register with explicit collision preservation.
    pub inquiry_register: InquiryRegister,
}

/// Full read-only view of one Polis thread, its transcript, folds, and live governance posture.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ThreadView {
    /// Headline summary.
    pub headline: ThreadHeadline,
    /// Claim and author-scoped withdrawal fold.
    pub claims: ClaimView,
    /// Direct upstream thread IDs cited by this thread.
    pub upstreams: Vec<u64>,
    /// Direct downstream thread IDs citing this thread.
    pub downstreams: Vec<u64>,
    /// Cycle-safe transitive upstream closure.
    pub upstream_closure: DependencyClosure,
    /// Immutable chronological fact transcript sorted by `fact_id`.
    pub transcript: Vec<PolisFactRecord>,
    /// Derived Polis governance envelope for live route probing.
    pub governance_envelope: PolisGovernanceEnvelope,
}

/// Bounded, hash-chained Polis coordination ledger owned by [`crate::ServicePipeline`].
#[derive(Clone, Debug)]
pub struct PolisLedger {
    ledger_id: String,
    replica_id: String,
    max_facts: usize,
    next_fact_id: u64,
    next_local_seq: u64,
    head_chain_sha256: String,
    facts: Vec<PolisFactRecord>,
    dots: BTreeMap<(String, u64), String>,
    frontier: BTreeMap<String, u64>,
    charters: BTreeMap<String, PolisCharterPolicy>,
    journal_path: Option<PathBuf>,
}

impl PolisLedger {
    /// Creates an empty [`PolisLedger`] with explicit `ledger_id` and `max_facts` ceiling.
    pub fn new(ledger_id: impl Into<String>, max_facts: usize) -> Self {
        Self::with_replica(ledger_id, DEFAULT_POLIS_REPLICA_ID, max_facts)
    }

    /// Creates an empty [`PolisLedger`] bound to an explicit `replica_id`.
    pub fn with_replica(
        ledger_id: impl Into<String>,
        replica_id: impl Into<String>,
        max_facts: usize,
    ) -> Self {
        Self {
            ledger_id: ledger_id.into(),
            replica_id: replica_id.into(),
            max_facts: max_facts.max(16),
            next_fact_id: 1,
            next_local_seq: 1,
            head_chain_sha256: GENESIS_CHAIN_SHA256.to_owned(),
            facts: Vec::new(),
            dots: BTreeMap::new(),
            frontier: BTreeMap::new(),
            charters: BTreeMap::new(),
            journal_path: None,
        }
    }

    /// Opens a [`PolisLedger`] with optional durable NDJSON journal replay, declarative
    /// [`PolisCharterPolicy`] registration, and optional demo seed when starting empty.
    pub fn open_with_options(
        ledger_id: impl Into<String>,
        replica_id: impl Into<String>,
        max_facts: usize,
        charters: Vec<PolisCharterPolicy>,
        journal_path: Option<PathBuf>,
        seed_demo_threads: bool,
    ) -> Result<Self, PolisLedgerError> {
        let ledger_id = validate_ident("ledger_id", &ledger_id.into())?;
        let replica_id = validate_ident("replica_id", &replica_id.into())?;
        let mut ledger = Self::with_replica(ledger_id, replica_id, max_facts);

        for charter in charters {
            ledger.register_charter(charter)?;
        }

        if let Some(path) = journal_path {
            if path.exists() {
                ledger.replay_journal(&path)?;
            }
            ledger.journal_path = Some(path);
        }

        if seed_demo_threads && ledger.facts.is_empty() {
            ledger.seed_demo_data()?;
        }

        Ok(ledger)
    }

    /// Creates a pre-seeded demonstration ledger showcasing cross-repository dependencies,
    /// contested dispositions, non-authoritative claims, declarative charters, and research
    /// inquiries across `LupumLabs/lupum` and `LupumLabs/marcellus`.
    pub fn with_demo_seed(ledger_id: impl Into<String>, max_facts: usize) -> Self {
        let mut ledger = Self::new(ledger_id, max_facts);
        let _ = ledger.seed_demo_data();
        ledger
    }

    fn seed_demo_data(&mut self) -> Result<(), PolisLedgerError> {
        if !self.charters.contains_key("lupum-core-charter") {
            self.register_charter(PolisCharterPolicy {
                charter_id: "lupum-core-charter".into(),
                description: Some(
                    "Default Lupum charter: local/sandbox routing, mandatory wolfgang masking and security verifier, bounded 1024-token ceiling.".into(),
                ),
                allowed_providers: vec!["lupum-sandbox".into(), "local".into()],
                allowed_routes: Vec::new(),
                allow_external_egress: false,
                required_verifiers: vec!["wolfgang-security".into()],
                require_wolfgang_masking: true,
                require_unopposed_for_dispatch: false,
                block_on_unresolved_dependencies: false,
                max_output_tokens_ceiling: Some(1024),
            })?;
        }
        if !self.charters.contains_key("marcellus-sovereign-charter") {
            self.register_charter(PolisCharterPolicy {
                charter_id: "marcellus-sovereign-charter".into(),
                description: Some(
                    "Strict sovereign physics charter: requires Unopposed(Accept), resolved upstream dependencies, local-only egress, and <= 512 output tokens.".into(),
                ),
                allowed_providers: vec!["lupum-sandbox".into(), "local".into()],
                allowed_routes: Vec::new(),
                allow_external_egress: false,
                required_verifiers: vec!["wolfgang-security".into()],
                require_wolfgang_masking: true,
                require_unopposed_for_dispatch: true,
                block_on_unresolved_dependencies: true,
                max_output_tokens_ceiling: Some(512),
            })?;
        }

        let t1 = self.append_fact(
            None,
            "marcellus-physics-agent",
            PolisFactKind::Petition {
                repository: "LupumLabs/marcellus".into(),
                subject: "Certify MHD energy ledger bounds for RLVR rollout".into(),
                body: "Validate PeriodicMhd3 momentum, divergence, current, and Ohmic heat tolerances before promoting policy weights.".into(),
                charter_id: Some("marcellus-sovereign-charter".into()),
                classification: DataClassification::Restricted,
            },
        )?;
        self.append_fact(
            Some(t1.thread_id),
            "marcellus-physics-agent",
            PolisFactKind::Disposition {
                decision: PolisDecision::Accept,
                rationale: Some("Energy balance defect 4e-9 J <= 1e-6 J tolerance.".into()),
            },
        )?;
        self.append_fact(
            Some(t1.thread_id),
            "lupum-verifier-agent",
            PolisFactKind::Inquiry {
                inquiry_number: 1,
                title: "MHD energy conservation gate check".into(),
            },
        )?;

        let t2 = self.append_fact(
            None,
            "wolfgang-sec-agent",
            PolisFactKind::Petition {
                repository: "LupumLabs/lupum".into(),
                subject: "Promote routed policy v2 with Wolfgang ingress masking".into(),
                body: "Gate external egress on confidential data and preserve concurrent disposition disagreements across agent replicas.".into(),
                charter_id: Some("lupum-core-charter".into()),
                classification: DataClassification::Confidential,
            },
        )?;
        self.append_fact(
            Some(t2.thread_id),
            "wolfgang-sec-agent",
            PolisFactKind::Dependency {
                upstream_thread_id: t1.thread_id,
            },
        )?;
        self.append_fact(
            Some(t2.thread_id),
            "planner-agent",
            PolisFactKind::Claim {
                note: Some("Observing routing weight deltas (non-authoritative).".into()),
            },
        )?;
        self.append_fact(
            Some(t2.thread_id),
            "planner-agent",
            PolisFactKind::Disposition {
                decision: PolisDecision::Accept,
                rationale: Some("Pass rate meets promotion threshold.".into()),
            },
        )?;
        self.append_fact(
            Some(t2.thread_id),
            "auditor-agent",
            PolisFactKind::Disposition {
                decision: PolisDecision::NeedsChanges,
                rationale: Some("Require wolfgang egress masking verification first.".into()),
            },
        )?;
        self.append_fact(
            Some(t2.thread_id),
            "auditor-agent",
            PolisFactKind::Inquiry {
                inquiry_number: 2,
                title: "Verify wolfgang redaction idempotency before promotion".into(),
            },
        )?;
        Ok(())
    }

    /// Registers or updates a validated [`PolisCharterPolicy`] in this ledger.
    pub fn register_charter(
        &mut self,
        mut charter: PolisCharterPolicy,
    ) -> Result<(), PolisLedgerError> {
        charter.charter_id = validate_ident("charter_id", &charter.charter_id)?;
        if let Some(desc) = &charter.description {
            validate_text("description", desc)?;
        }
        for p in &charter.allowed_providers {
            validate_ident("allowed_provider", p)?;
        }
        for r in &charter.allowed_routes {
            validate_ident("allowed_route", r)?;
        }
        for v in &charter.required_verifiers {
            validate_ident("required_verifier", v)?;
        }
        if let Some(ceiling) = charter.max_output_tokens_ceiling
            && ceiling == 0
        {
            return Err(PolisLedgerError::Validation(
                "charter max_output_tokens_ceiling must be >= 1".into(),
            ));
        }
        self.charters.insert(charter.charter_id.clone(), charter);
        Ok(())
    }

    /// Lists all registered [`PolisCharterPolicy`] entries ascending by `charter_id`.
    pub fn charters(&self) -> Vec<PolisCharterPolicy> {
        self.charters.values().cloned().collect()
    }

    /// Looks up a registered [`PolisCharterPolicy`] by `charter_id`.
    pub fn charter(&self, charter_id: &str) -> Option<&PolisCharterPolicy> {
        self.charters.get(charter_id)
    }

    /// Looks up the active [`PolisCharterPolicy`] bound to `thread_id`, if any.
    pub fn charter_for_thread(&self, thread_id: u64) -> Option<PolisCharterPolicy> {
        let by_thread = self.group_by_thread();
        let tfacts = by_thread.get(&thread_id)?;
        let headline = build_headline(thread_id, tfacts);
        headline
            .charter_id
            .as_deref()
            .and_then(|id| self.charters.get(id))
            .cloned()
    }

    /// Returns the derived [`ThreadStatus`] for `thread_id`, if present.
    pub fn thread_status(&self, thread_id: u64) -> Option<ThreadStatus> {
        let by_thread = self.group_by_thread();
        let tfacts = by_thread.get(&thread_id)?;
        Some(build_headline(thread_id, tfacts).status)
    }

    /// Returns the immutable ledger identifier.
    pub fn ledger_id(&self) -> &str {
        &self.ledger_id
    }

    /// Returns the local replica identifier.
    pub fn replica_id(&self) -> &str {
        &self.replica_id
    }

    /// Returns the current head hash-chain digest (`GENESIS_CHAIN_SHA256` when empty).
    pub fn head_chain_sha256(&self) -> &str {
        &self.head_chain_sha256
    }

    /// Returns replica identity, head chain hash, causal frontier, and registered charters.
    pub fn replica_info(&self) -> PolisReplicaInfo {
        PolisReplicaInfo {
            ledger_id: self.ledger_id.clone(),
            replica_id: self.replica_id.clone(),
            head_chain_sha256: self.head_chain_sha256.clone(),
            total_facts: self.facts.len(),
            max_facts: self.max_facts,
            frontier: self.frontier.clone(),
            charter_ids: self.charters.keys().cloned().collect(),
        }
    }

    /// Verifies the entire local hash chain and per-fact content digests from genesis.
    pub fn verify_chain(&self) -> PolisAuditReport {
        let mut expected_prev = GENESIS_CHAIN_SHA256.to_owned();
        for rec in &self.facts {
            let expected_content = compute_fact_content_sha256(
                &self.ledger_id,
                &rec.origin_replica,
                rec.origin_seq,
                rec.thread_id,
                &rec.author,
                &rec.kind,
            );
            if rec.content_sha256 != expected_content {
                return PolisAuditReport {
                    ledger_id: self.ledger_id.clone(),
                    replica_id: self.replica_id.clone(),
                    valid: false,
                    total_facts: self.facts.len(),
                    head_chain_sha256: self.head_chain_sha256.clone(),
                    frontier: self.frontier.clone(),
                    first_invalid_fact_id: Some(rec.fact_id),
                    detail: format!("content SHA-256 mismatch at fact {}", rec.fact_id),
                };
            }
            if rec.prev_chain_sha256 != expected_prev {
                return PolisAuditReport {
                    ledger_id: self.ledger_id.clone(),
                    replica_id: self.replica_id.clone(),
                    valid: false,
                    total_facts: self.facts.len(),
                    head_chain_sha256: self.head_chain_sha256.clone(),
                    frontier: self.frontier.clone(),
                    first_invalid_fact_id: Some(rec.fact_id),
                    detail: format!("broken prev_chain_sha256 link at fact {}", rec.fact_id),
                };
            }
            let expected_chain = compute_chain_sha256(&rec.prev_chain_sha256, &rec.content_sha256);
            if rec.chain_sha256 != expected_chain {
                return PolisAuditReport {
                    ledger_id: self.ledger_id.clone(),
                    replica_id: self.replica_id.clone(),
                    valid: false,
                    total_facts: self.facts.len(),
                    head_chain_sha256: self.head_chain_sha256.clone(),
                    frontier: self.frontier.clone(),
                    first_invalid_fact_id: Some(rec.fact_id),
                    detail: format!("chain SHA-256 mismatch at fact {}", rec.fact_id),
                };
            }
            expected_prev = rec.chain_sha256.clone();
        }
        PolisAuditReport {
            ledger_id: self.ledger_id.clone(),
            replica_id: self.replica_id.clone(),
            valid: true,
            total_facts: self.facts.len(),
            head_chain_sha256: self.head_chain_sha256.clone(),
            frontier: self.frontier.clone(),
            first_invalid_fact_id: None,
            detail: format!(
                "verified {} hash-chained fact(s) cleanly from genesis to head {}",
                self.facts.len(),
                &self.head_chain_sha256[..16]
            ),
        }
    }

    /// Exports all hash-chained facts as newline-delimited JSON (NDJSON) for SIEM/audit archival.
    pub fn export_jsonl(&self) -> String {
        let mut out = String::new();
        for rec in &self.facts {
            if let Ok(line) = serde_json::to_string(rec) {
                out.push_str(&line);
                out.push('\n');
            }
        }
        out
    }

    /// Returns the number of remaining immutable fact slots available before reaching `max_facts`.
    pub fn remaining_capacity(&self) -> usize {
        self.max_facts.saturating_sub(self.facts.len())
    }

    /// Returns the configured maximum fact capacity for this ledger.
    pub const fn max_facts(&self) -> usize {
        self.max_facts
    }

    /// Prevalidates that an inquiry dispatch (`Dispatch` + `Report` pair) has valid author,
    /// thread, inquiry number, and at least two remaining ledger slots BEFORE dispatching to any
    /// model provider.
    pub fn check_dispatch_preflight(
        &self,
        thread_id: u64,
        author: &str,
        inquiry_number: u64,
    ) -> Result<(), PolisLedgerError> {
        if inquiry_number == 0 {
            return Err(PolisLedgerError::Validation(
                "inquiry_number must be >= 1".into(),
            ));
        }
        validate_ident("author", author)?;
        if !self.has_thread(thread_id) {
            return Err(PolisLedgerError::UnknownThread { thread_id });
        }
        if self.remaining_capacity() < 2 {
            return Err(PolisLedgerError::CapacityReached {
                max_facts: self.max_facts,
            });
        }
        Ok(())
    }

    /// Appends a validated immutable fact authored by this local replica to the ledger.
    ///
    /// For [`PolisFactKind::Petition`], `thread_id` must be `None` (the new fact's ID becomes
    /// the thread ID). For all other fact families, `thread_id` must name an existing thread.
    pub fn append_fact(
        &mut self,
        thread_id: Option<u64>,
        author: impl Into<String>,
        kind: PolisFactKind,
    ) -> Result<PolisFactRecord, PolisLedgerError> {
        if self.facts.len() >= self.max_facts {
            return Err(PolisLedgerError::CapacityReached {
                max_facts: self.max_facts,
            });
        }
        let author = validate_ident("author", &author.into())?;
        self.validate_kind(thread_id, &kind)?;

        let fact_id = self.next_fact_id;
        let resolved_thread = match &kind {
            PolisFactKind::Petition { .. } => {
                if thread_id.is_some() {
                    return Err(PolisLedgerError::Validation(
                        "petition creates a new thread and must not specify thread_id".into(),
                    ));
                }
                fact_id
            }
            _ => {
                let tid = thread_id.ok_or_else(|| {
                    PolisLedgerError::Validation(
                        "thread_id is required for non-petition facts".into(),
                    )
                })?;
                if !self.has_thread(tid) {
                    return Err(PolisLedgerError::UnknownThread { thread_id: tid });
                }
                tid
            }
        };

        let origin_replica = self.replica_id.clone();
        let origin_seq = self.next_local_seq;
        let content_sha256 = compute_fact_content_sha256(
            &self.ledger_id,
            &origin_replica,
            origin_seq,
            resolved_thread,
            &author,
            &kind,
        );
        let prev_chain_sha256 = self.head_chain_sha256.clone();
        let chain_sha256 = compute_chain_sha256(&prev_chain_sha256, &content_sha256);

        let rec = PolisFactRecord {
            fact_id,
            thread_id: resolved_thread,
            origin_replica: origin_replica.clone(),
            origin_seq,
            author,
            content_sha256: content_sha256.clone(),
            prev_chain_sha256,
            chain_sha256: chain_sha256.clone(),
            kind,
        };

        self.persist_journal_record(&rec)?;

        self.next_fact_id = self.next_fact_id.saturating_add(1);
        self.next_local_seq = self.next_local_seq.saturating_add(1);
        self.head_chain_sha256 = chain_sha256;
        self.dots
            .insert((origin_replica.clone(), origin_seq), content_sha256);
        self.frontier
            .entry(origin_replica)
            .and_modify(|s| *s = (*s).max(origin_seq))
            .or_insert(origin_seq);
        self.facts.push(rec.clone());
        Ok(rec)
    }

    /// Performs a causal peer-to-peer replication sync exchange (`POST /v1/polis/sync`).
    ///
    /// Enforces Polis's exact safety invariants:
    /// - Verifies every incoming fact's replica-invariant `content_sha256` fail-closed.
    /// - Deduplicates identical `(origin_replica, origin_seq)` dots idempotently.
    /// - Refuses same-dot payload conflicts atomically without overwriting held history.
    /// - Returns local facts ahead of `req.peer_frontier` (bounded by [`MAX_SYNC_BATCH_FACTS`]).
    pub fn sync_peer(
        &mut self,
        req: PolisSyncRequest,
    ) -> Result<PolisSyncResponse, PolisLedgerError> {
        let _peer_id = validate_ident("peer_replica_id", &req.peer_replica_id)?;
        if req.facts.len() > MAX_SYNC_BATCH_FACTS {
            return Err(PolisLedgerError::Validation(format!(
                "sync batch size {} exceeds ceiling {MAX_SYNC_BATCH_FACTS}",
                req.facts.len()
            )));
        }

        let mut accepted_fact_ids = Vec::new();
        let mut duplicate_dots = Vec::new();
        let mut rejected_same_dot_conflicts = Vec::new();

        for incoming in req.facts {
            let origin_replica = validate_ident("origin_replica", &incoming.origin_replica)?;
            if incoming.origin_seq == 0 {
                return Err(PolisLedgerError::Validation(
                    "origin_seq must be >= 1".into(),
                ));
            }
            if incoming.thread_id == 0 {
                return Err(PolisLedgerError::Validation(
                    "thread_id must be >= 1".into(),
                ));
            }
            let author = validate_ident("author", &incoming.author)?;
            validate_sha256("content_sha256", &incoming.content_sha256)?;

            let expected_content = compute_fact_content_sha256(
                &self.ledger_id,
                &origin_replica,
                incoming.origin_seq,
                incoming.thread_id,
                &author,
                &incoming.kind,
            );
            if incoming.content_sha256.to_ascii_lowercase() != expected_content {
                return Err(PolisLedgerError::IntegrityMismatch(format!(
                    "content_sha256 mismatch for synced dot ({origin_replica}, {})",
                    incoming.origin_seq
                )));
            }

            let dot = (origin_replica.clone(), incoming.origin_seq);
            if let Some(held_hash) = self.dots.get(&dot) {
                if *held_hash == expected_content {
                    duplicate_dots.push(dot);
                } else {
                    rejected_same_dot_conflicts.push(PolisSameDotConflict {
                        origin_replica,
                        origin_seq: incoming.origin_seq,
                        held_content_sha256: held_hash.clone(),
                        incoming_content_sha256: expected_content,
                    });
                }
                continue;
            }

            if self.facts.len() >= self.max_facts {
                return Err(PolisLedgerError::CapacityReached {
                    max_facts: self.max_facts,
                });
            }

            match &incoming.kind {
                PolisFactKind::Petition { .. } => {
                    self.validate_kind(None, &incoming.kind)?;
                }
                _ => {
                    if !self.has_thread(incoming.thread_id) {
                        return Err(PolisLedgerError::UnknownThread {
                            thread_id: incoming.thread_id,
                        });
                    }
                    self.validate_kind(Some(incoming.thread_id), &incoming.kind)?;
                }
            }

            let fact_id = self.next_fact_id;
            let prev_chain_sha256 = self.head_chain_sha256.clone();
            let chain_sha256 = compute_chain_sha256(&prev_chain_sha256, &expected_content);
            let rec = PolisFactRecord {
                fact_id,
                thread_id: incoming.thread_id,
                origin_replica: origin_replica.clone(),
                origin_seq: incoming.origin_seq,
                author,
                content_sha256: expected_content.clone(),
                prev_chain_sha256,
                chain_sha256: chain_sha256.clone(),
                kind: incoming.kind,
            };

            self.persist_journal_record(&rec)?;

            self.next_fact_id = self.next_fact_id.max(incoming.thread_id).saturating_add(1);
            if origin_replica == self.replica_id {
                self.next_local_seq = self.next_local_seq.max(incoming.origin_seq + 1);
            }
            self.head_chain_sha256 = chain_sha256;
            self.dots.insert(dot, expected_content);
            self.frontier
                .entry(origin_replica)
                .and_modify(|s| *s = (*s).max(incoming.origin_seq))
                .or_insert(incoming.origin_seq);
            self.facts.push(rec);
            accepted_fact_ids.push(fact_id);
        }

        let mut missing_for_peer = Vec::new();
        for rec in &self.facts {
            let peer_seen = req
                .peer_frontier
                .get(&rec.origin_replica)
                .copied()
                .unwrap_or(0);
            if rec.origin_seq > peer_seen {
                missing_for_peer.push(PolisSyncFact::from(rec));
                if missing_for_peer.len() >= MAX_SYNC_BATCH_FACTS {
                    break;
                }
            }
        }

        Ok(PolisSyncResponse {
            ledger_id: self.ledger_id.clone(),
            replica_id: self.replica_id.clone(),
            head_chain_sha256: self.head_chain_sha256.clone(),
            frontier: self.frontier.clone(),
            accepted_fact_ids,
            duplicate_dots,
            rejected_same_dot_conflicts,
            missing_for_peer,
        })
    }

    fn persist_journal_record(&self, rec: &PolisFactRecord) -> Result<(), PolisLedgerError> {
        let Some(path) = &self.journal_path else {
            return Ok(());
        };
        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty()
        {
            std::fs::create_dir_all(parent).map_err(|err| {
                PolisLedgerError::JournalIo(format!("create_dir_all failed: {err}"))
            })?;
        }
        let mut file = OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)
            .map_err(|err| PolisLedgerError::JournalIo(format!("open failed: {err}")))?;
        let line = serde_json::to_string(rec)
            .map_err(|err| PolisLedgerError::JournalIo(format!("serialize failed: {err}")))?;
        writeln!(file, "{line}")
            .and_then(|()| file.flush())
            .map_err(|err| PolisLedgerError::JournalIo(format!("write failed: {err}")))
    }

    fn replay_journal(&mut self, path: &Path) -> Result<(), PolisLedgerError> {
        let file = File::open(path)
            .map_err(|err| PolisLedgerError::JournalIo(format!("open replay failed: {err}")))?;
        let reader = BufReader::new(file);
        for (idx, line_res) in reader.lines().enumerate() {
            let line = line_res.map_err(|err| {
                PolisLedgerError::JournalIo(format!("read line {} failed: {err}", idx + 1))
            })?;
            let trimmed = line.trim();
            if trimmed.is_empty() {
                continue;
            }
            if self.facts.len() >= self.max_facts {
                return Err(PolisLedgerError::CapacityReached {
                    max_facts: self.max_facts,
                });
            }
            let rec: PolisFactRecord = serde_json::from_str(trimmed).map_err(|err| {
                PolisLedgerError::JournalIo(format!("parse line {} failed: {err}", idx + 1))
            })?;
            let expected_content = compute_fact_content_sha256(
                &self.ledger_id,
                &rec.origin_replica,
                rec.origin_seq,
                rec.thread_id,
                &rec.author,
                &rec.kind,
            );
            if rec.content_sha256 != expected_content {
                return Err(PolisLedgerError::IntegrityMismatch(format!(
                    "journal line {} content_sha256 mismatch at fact {}",
                    idx + 1,
                    rec.fact_id
                )));
            }
            if rec.prev_chain_sha256 != self.head_chain_sha256 {
                return Err(PolisLedgerError::IntegrityMismatch(format!(
                    "journal line {} broken chain link at fact {}",
                    idx + 1,
                    rec.fact_id
                )));
            }
            let expected_chain = compute_chain_sha256(&rec.prev_chain_sha256, &rec.content_sha256);
            if rec.chain_sha256 != expected_chain {
                return Err(PolisLedgerError::IntegrityMismatch(format!(
                    "journal line {} chain_sha256 mismatch at fact {}",
                    idx + 1,
                    rec.fact_id
                )));
            }
            let dot = (rec.origin_replica.clone(), rec.origin_seq);
            if let Some(existing) = self.dots.get(&dot)
                && *existing != rec.content_sha256
            {
                return Err(PolisLedgerError::IntegrityMismatch(format!(
                    "journal line {} same-dot conflict for ({}, {})",
                    idx + 1,
                    rec.origin_replica,
                    rec.origin_seq
                )));
            }

            self.head_chain_sha256 = rec.chain_sha256.clone();
            self.next_fact_id = self
                .next_fact_id
                .max(rec.fact_id)
                .max(rec.thread_id)
                .saturating_add(1);
            if rec.origin_replica == self.replica_id {
                self.next_local_seq = self.next_local_seq.max(rec.origin_seq.saturating_add(1));
            }
            self.dots.insert(dot, rec.content_sha256.clone());
            self.frontier
                .entry(rec.origin_replica.clone())
                .and_modify(|s| *s = (*s).max(rec.origin_seq))
                .or_insert(rec.origin_seq);
            self.facts.push(rec);
        }
        Ok(())
    }

    /// Returns true if at least one fact belongs to `thread_id`.
    pub fn has_thread(&self, thread_id: u64) -> bool {
        self.facts.iter().any(|f| f.thread_id == thread_id)
    }

    /// Recomputes the stateless [`PolisAtlas`] over all held facts.
    pub fn atlas(&self) -> PolisAtlas {
        let by_thread = self.group_by_thread();
        let mut repo_map: BTreeMap<String, (RepositoryTally, Vec<ThreadHeadline>)> =
            BTreeMap::new();
        let mut thread_repo: BTreeMap<u64, String> = BTreeMap::new();

        for (&tid, tfacts) in &by_thread {
            let headline = build_headline(tid, tfacts);
            if !headline.repository.is_empty() {
                thread_repo.insert(tid, headline.repository.clone());
                let (tally, headlines) = repo_map
                    .entry(headline.repository.clone())
                    .or_insert_with(|| (RepositoryTally::default(), Vec::new()));
                tally.total += 1;
                match headline.status {
                    ThreadStatus::Open => tally.open += 1,
                    ThreadStatus::Unopposed(_) => tally.unopposed += 1,
                    ThreadStatus::Contested => tally.contested += 1,
                    ThreadStatus::Incomplete => tally.incomplete += 1,
                }
                headlines.push(headline);
            }
        }

        // Cross-repository edges: distinct downstream threads per (downstream_repo, upstream_repo).
        let mut edge_threads: BTreeMap<(String, String), BTreeSet<u64>> = BTreeMap::new();
        for (&tid, tfacts) in &by_thread {
            let Some(down_repo) = thread_repo.get(&tid) else {
                continue;
            };
            for f in tfacts {
                if let PolisFactKind::Dependency { upstream_thread_id } = f.kind
                    && let Some(up_repo) = thread_repo.get(&upstream_thread_id)
                {
                    edge_threads
                        .entry((down_repo.clone(), up_repo.clone()))
                        .or_default()
                        .insert(tid);
                }
            }
        }
        let edges = edge_threads
            .into_iter()
            .map(
                |((downstream_repository, upstream_repository), set)| RepositoryEdge {
                    downstream_repository,
                    upstream_repository,
                    thread_count: set.len(),
                },
            )
            .collect();

        let repositories = repo_map
            .into_iter()
            .map(|(repository, (tally, headlines))| RepositoryEntry {
                repository,
                tally,
                headlines,
            })
            .collect();

        PolisAtlas {
            ledger_id: self.ledger_id.clone(),
            total_facts: self.facts.len(),
            total_threads: by_thread.len(),
            repositories,
            edges,
            inquiry_register: self.inquiry_register(),
        }
    }

    /// Returns headlines for all threads ascending by `thread_id`.
    pub fn list_threads(&self) -> Vec<ThreadHeadline> {
        self.group_by_thread()
            .into_iter()
            .map(|(tid, tfacts)| build_headline(tid, &tfacts))
            .collect()
    }

    /// Recomputes the full [`ThreadView`] for `thread_id`, or `None` if unknown.
    pub fn thread_view(&self, thread_id: u64) -> Option<ThreadView> {
        let by_thread = self.group_by_thread();
        let tfacts = by_thread.get(&thread_id)?;
        let headline = build_headline(thread_id, tfacts);
        let claims = fold_claims(tfacts);

        let mut upstreams_set = BTreeSet::new();
        for f in tfacts {
            if let PolisFactKind::Dependency { upstream_thread_id } = f.kind {
                upstreams_set.insert(upstream_thread_id);
            }
        }
        let upstreams: Vec<u64> = upstreams_set.into_iter().collect();

        let mut downstreams = Vec::new();
        for (&other_tid, other_facts) in &by_thread {
            if other_facts.iter().any(|f| {
                matches!(
                    f.kind,
                    PolisFactKind::Dependency { upstream_thread_id } if upstream_thread_id == thread_id
                )
            }) {
                downstreams.push(other_tid);
            }
        }

        let upstream_closure = compute_upstream_closure(&by_thread, thread_id);
        let governance_envelope = self.governance_envelope_for_thread(thread_id)?;

        Some(ThreadView {
            headline,
            claims,
            upstreams,
            downstreams,
            upstream_closure,
            transcript: tfacts.clone(),
            governance_envelope,
        })
    }

    /// Derives a live [`PolisGovernanceEnvelope`] directly from the facts held in `thread_id`.
    pub fn governance_envelope_for_thread(
        &self,
        thread_id: u64,
    ) -> Option<PolisGovernanceEnvelope> {
        let by_thread = self.group_by_thread();
        let tfacts = by_thread.get(&thread_id)?;
        let headline = build_headline(thread_id, tfacts);
        let claim_view = fold_claims(tfacts);

        let mut dispositions = Vec::new();
        let mut inquiry_numbers: Vec<u64> = Vec::new();
        let mut unresolved_dependencies = Vec::new();

        for f in tfacts {
            match &f.kind {
                PolisFactKind::Disposition { decision, .. } => {
                    dispositions.push(PolisDispositionRecord {
                        writer: f.author.clone(),
                        disposition: (*decision).into(),
                    });
                }
                PolisFactKind::Inquiry { inquiry_number, .. } => {
                    inquiry_numbers.push(*inquiry_number);
                }
                PolisFactKind::Dependency { upstream_thread_id } => {
                    let up_accepted = by_thread.get(upstream_thread_id).is_some_and(|uf| {
                        matches!(
                            build_headline(*upstream_thread_id, uf).status,
                            ThreadStatus::Unopposed(PolisDecision::Accept)
                        )
                    });
                    if !up_accepted {
                        unresolved_dependencies.push(format!("thread-{upstream_thread_id}"));
                    }
                }
                _ => {}
            }
        }

        let register = self.inquiry_register();
        let mut claims: Vec<PolisClaimObservation> = claim_view
            .live_claims
            .iter()
            .map(|(_, agent)| PolisClaimObservation {
                agent: agent.clone(),
                inquiry_number: None,
                asserted_as_authority: false,
            })
            .collect();
        // Surface any inquiry number collision on this thread into governance observations.
        for num in inquiry_numbers {
            if register.colliding_numbers.contains(&num) {
                claims.push(PolisClaimObservation {
                    agent: "collision-a".into(),
                    inquiry_number: Some(num),
                    asserted_as_authority: false,
                });
                claims.push(PolisClaimObservation {
                    agent: "collision-b".into(),
                    inquiry_number: Some(num),
                    asserted_as_authority: false,
                });
            }
        }

        let charter = headline
            .charter_id
            .as_deref()
            .and_then(|id| self.charters.get(id));

        Some(PolisGovernanceEnvelope {
            charter_id: headline.charter_id,
            ledger_id: Some(self.ledger_id.clone()),
            repository_id: (!headline.repository.is_empty()).then_some(headline.repository),
            thread_id: Some(format!("thread-{thread_id}")),
            author_agent: tfacts.first().map(|f| f.author.clone()),
            target_agent: None,
            classification: headline.classification,
            expected_prompt_digest_sha256: None,
            allowed_providers: charter
                .map(|c| c.allowed_providers.clone())
                .unwrap_or_default(),
            allow_external_egress: charter.is_some_and(|c| c.allow_external_egress),
            claims,
            dispositions,
            unresolved_dependencies,
        })
    }

    fn inquiry_register(&self) -> InquiryRegister {
        let mut threads_by_num: BTreeMap<u64, BTreeSet<u64>> = BTreeMap::new();
        let mut dispatch_counts: BTreeMap<u64, usize> = BTreeMap::new();
        let mut dispatch_to_num: BTreeMap<u64, u64> = BTreeMap::new();
        let mut report_counts: BTreeMap<u64, usize> = BTreeMap::new();

        for f in &self.facts {
            match &f.kind {
                PolisFactKind::Inquiry { inquiry_number, .. } => {
                    threads_by_num
                        .entry(*inquiry_number)
                        .or_default()
                        .insert(f.thread_id);
                }
                PolisFactKind::Dispatch { inquiry_number, .. } => {
                    threads_by_num
                        .entry(*inquiry_number)
                        .or_default()
                        .insert(f.thread_id);
                    *dispatch_counts.entry(*inquiry_number).or_insert(0) += 1;
                    dispatch_to_num.insert(f.fact_id, *inquiry_number);
                }
                _ => {}
            }
        }
        for f in &self.facts {
            if let PolisFactKind::Report {
                dispatch_fact_id, ..
            } = f.kind
                && let Some(&num) = dispatch_to_num.get(&dispatch_fact_id)
            {
                *report_counts.entry(num).or_insert(0) += 1;
            }
        }

        let mut entries = Vec::with_capacity(threads_by_num.len());
        let mut colliding_numbers = Vec::new();
        let mut max_num = 0u64;

        for (num, tids) in threads_by_num {
            max_num = max_num.max(num);
            let colliding = tids.len() >= 2;
            if colliding {
                colliding_numbers.push(num);
            }
            entries.push(InquiryRegisterEntry {
                inquiry_number: num,
                thread_ids: tids.into_iter().collect(),
                dispatch_count: dispatch_counts.get(&num).copied().unwrap_or(0),
                report_count: report_counts.get(&num).copied().unwrap_or(0),
                colliding,
            });
        }

        InquiryRegister {
            entries,
            next_suggested_number: max_num.saturating_add(1),
            colliding_numbers,
        }
    }

    fn group_by_thread(&self) -> BTreeMap<u64, Vec<PolisFactRecord>> {
        let mut map: BTreeMap<u64, Vec<PolisFactRecord>> = BTreeMap::new();
        for f in &self.facts {
            map.entry(f.thread_id).or_default().push(f.clone());
        }
        map
    }

    fn has_fact_in_thread(&self, thread_id: u64, fact_id: u64) -> bool {
        self.facts
            .iter()
            .any(|f| f.thread_id == thread_id && f.fact_id == fact_id)
    }

    fn validate_kind(
        &self,
        thread_id: Option<u64>,
        kind: &PolisFactKind,
    ) -> Result<(), PolisLedgerError> {
        match kind {
            PolisFactKind::Petition {
                repository,
                subject,
                body,
                charter_id,
                ..
            } => {
                validate_ident("repository", repository)?;
                validate_ident("subject", subject)?;
                validate_text("body", body)?;
                if let Some(c) = charter_id {
                    validate_ident("charter_id", c)?;
                }
            }
            PolisFactKind::Response {
                parent_fact_id,
                body,
            } => {
                validate_text("body", body)?;
                if let Some(tid) = thread_id
                    && !self.has_fact_in_thread(tid, *parent_fact_id)
                {
                    return Err(PolisLedgerError::UnknownFact {
                        thread_id: tid,
                        fact_id: *parent_fact_id,
                    });
                }
            }
            PolisFactKind::Disposition { rationale, .. } => {
                if let Some(r) = rationale {
                    validate_text("rationale", r)?;
                }
            }
            PolisFactKind::Dependency { upstream_thread_id } => {
                if *upstream_thread_id == 0 {
                    return Err(PolisLedgerError::Validation(
                        "upstream_thread_id must be >= 1".into(),
                    ));
                }
            }
            PolisFactKind::Attention {
                subject_fact_id,
                recipients,
                note,
            } => {
                if recipients.is_empty() || recipients.len() > MAX_ATTENTION_RECIPIENTS {
                    return Err(PolisLedgerError::Validation(format!(
                        "attention recipients must contain 1..={MAX_ATTENTION_RECIPIENTS} entries"
                    )));
                }
                for r in recipients {
                    validate_ident("recipient", r)?;
                }
                if let Some(n) = note {
                    validate_text("note", n)?;
                }
                if let Some(tid) = thread_id
                    && !self.has_fact_in_thread(tid, *subject_fact_id)
                {
                    return Err(PolisLedgerError::UnknownFact {
                        thread_id: tid,
                        fact_id: *subject_fact_id,
                    });
                }
            }
            PolisFactKind::Claim { note } => {
                if let Some(n) = note {
                    validate_text("note", n)?;
                }
            }
            PolisFactKind::Withdrawal { claim_fact_id } => {
                if let Some(tid) = thread_id
                    && !self.has_fact_in_thread(tid, *claim_fact_id)
                {
                    return Err(PolisLedgerError::UnknownFact {
                        thread_id: tid,
                        fact_id: *claim_fact_id,
                    });
                }
            }
            PolisFactKind::Inquiry {
                inquiry_number,
                title,
            } => {
                if *inquiry_number == 0 {
                    return Err(PolisLedgerError::Validation(
                        "inquiry_number must be >= 1".into(),
                    ));
                }
                validate_ident("title", title)?;
            }
            PolisFactKind::Dispatch {
                inquiry_number,
                prompt_digest_sha256,
                ..
            } => {
                if *inquiry_number == 0 {
                    return Err(PolisLedgerError::Validation(
                        "inquiry_number must be >= 1".into(),
                    ));
                }
                validate_sha256("prompt_digest_sha256", prompt_digest_sha256)?;
            }
            PolisFactKind::Report {
                dispatch_fact_id,
                report_digest_sha256,
                route_id,
                ..
            } => {
                validate_sha256("report_digest_sha256", report_digest_sha256)?;
                validate_ident("route_id", route_id)?;
                if let Some(tid) = thread_id
                    && !self.has_fact_in_thread(tid, *dispatch_fact_id)
                {
                    return Err(PolisLedgerError::UnknownFact {
                        thread_id: tid,
                        fact_id: *dispatch_fact_id,
                    });
                }
            }
        }
        Ok(())
    }
}

fn validate_ident(field: &str, value: &str) -> Result<String, PolisLedgerError> {
    let trimmed = value.trim();
    if trimmed.is_empty()
        || trimmed.len() > MAX_POLIS_IDENT_BYTES
        || trimmed.chars().any(char::is_control)
    {
        return Err(PolisLedgerError::Validation(format!(
            "{field} must be non-empty, control-free, and <= {MAX_POLIS_IDENT_BYTES} bytes"
        )));
    }
    Ok(trimmed.to_owned())
}

fn validate_text(field: &str, value: &str) -> Result<(), PolisLedgerError> {
    if value.trim().is_empty() || value.len() > MAX_POLIS_TEXT_BYTES {
        return Err(PolisLedgerError::Validation(format!(
            "{field} must be non-empty and <= {MAX_POLIS_TEXT_BYTES} bytes"
        )));
    }
    Ok(())
}

fn validate_sha256(field: &str, value: &str) -> Result<(), PolisLedgerError> {
    if value.len() != 64 || !value.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(PolisLedgerError::Validation(format!(
            "{field} must be a 64-character hex SHA-256 digest"
        )));
    }
    Ok(())
}

fn build_headline(thread_id: u64, facts: &[PolisFactRecord]) -> ThreadHeadline {
    let mut repository = String::new();
    let mut subject = String::new();
    let mut charter_id = None;
    let mut classification = DataClassification::Public;
    let mut has_root = false;
    let mut decisions: BTreeSet<PolisDecision> = BTreeSet::new();
    let mut upstreams: BTreeSet<u64> = BTreeSet::new();
    let mut dispatch_count = 0usize;

    for f in facts {
        match &f.kind {
            PolisFactKind::Petition {
                repository: repo,
                subject: subj,
                charter_id: ch,
                classification: cls,
                ..
            } => {
                has_root = true;
                repository = repo.clone();
                subject = subj.clone();
                charter_id = ch.clone();
                classification = *cls;
            }
            PolisFactKind::Disposition { decision, .. } => {
                decisions.insert(*decision);
            }
            PolisFactKind::Dependency { upstream_thread_id } => {
                upstreams.insert(*upstream_thread_id);
            }
            PolisFactKind::Dispatch { .. } => {
                dispatch_count += 1;
            }
            _ => {}
        }
    }

    let status = if !has_root {
        ThreadStatus::Incomplete
    } else if decisions.is_empty() {
        ThreadStatus::Open
    } else if decisions.len() == 1 {
        ThreadStatus::Unopposed(*decisions.iter().next().expect("non-empty set"))
    } else {
        ThreadStatus::Contested
    };

    let claims = fold_claims(facts);
    ThreadHeadline {
        thread_id,
        repository,
        subject,
        charter_id,
        classification,
        status,
        claim_status: claims.status,
        fact_count: facts.len(),
        upstream_count: upstreams.len(),
        dispatch_count,
    }
}

fn fold_claims(facts: &[PolisFactRecord]) -> ClaimView {
    let mut claim_authors: BTreeMap<u64, String> = BTreeMap::new();
    for f in facts {
        if matches!(f.kind, PolisFactKind::Claim { .. }) {
            claim_authors.insert(f.fact_id, f.author.clone());
        }
    }

    let mut retired: BTreeSet<u64> = BTreeSet::new();
    let mut foreign_withdrawals = Vec::new();
    for f in facts {
        if let PolisFactKind::Withdrawal { claim_fact_id } = f.kind
            && let Some(owner) = claim_authors.get(&claim_fact_id)
        {
            if owner == &f.author {
                retired.insert(claim_fact_id);
            } else {
                foreign_withdrawals.push(f.fact_id);
            }
        }
    }

    let mut live_claims = Vec::new();
    let mut live_authors: BTreeSet<String> = BTreeSet::new();
    for (fid, author) in claim_authors {
        if !retired.contains(&fid) {
            live_authors.insert(author.clone());
            live_claims.push((fid, author));
        }
    }

    let status = match live_authors.len() {
        0 => ClaimStatus::Unclaimed,
        1 => ClaimStatus::Claimed {
            agent: live_authors.into_iter().next().expect("len == 1"),
        },
        _ => ClaimStatus::Contested {
            agents: live_authors.into_iter().collect(),
        },
    };

    ClaimView {
        status,
        live_claims,
        retired_claims: retired.into_iter().collect(),
        foreign_withdrawals,
    }
}

fn compute_upstream_closure(
    by_thread: &BTreeMap<u64, Vec<PolisFactRecord>>,
    start: u64,
) -> DependencyClosure {
    let mut members: BTreeSet<u64> = BTreeSet::new();
    let mut visiting: BTreeSet<u64> = BTreeSet::new();
    let mut visited: BTreeSet<u64> = BTreeSet::new();
    let mut cyclic = false;

    fn dfs(
        node: u64,
        by_thread: &BTreeMap<u64, Vec<PolisFactRecord>>,
        members: &mut BTreeSet<u64>,
        visiting: &mut BTreeSet<u64>,
        visited: &mut BTreeSet<u64>,
        cyclic: &mut bool,
    ) {
        visiting.insert(node);
        if let Some(tfacts) = by_thread.get(&node) {
            for f in tfacts {
                if let PolisFactKind::Dependency { upstream_thread_id } = f.kind {
                    members.insert(upstream_thread_id);
                    if visiting.contains(&upstream_thread_id) {
                        *cyclic = true;
                    } else if !visited.contains(&upstream_thread_id) {
                        dfs(
                            upstream_thread_id,
                            by_thread,
                            members,
                            visiting,
                            visited,
                            cyclic,
                        );
                    }
                }
            }
        }
        visiting.remove(&node);
        visited.insert(node);
    }

    dfs(
        start,
        by_thread,
        &mut members,
        &mut visiting,
        &mut visited,
        &mut cyclic,
    );
    DependencyClosure {
        members: members.into_iter().collect(),
        cyclic,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ledger_atlas_folds_claims_cycles_collisions_and_governance() {
        let mut ledger = PolisLedger::new("polis-test", 256);
        let p1 = ledger
            .append_fact(
                None,
                "agent-a",
                PolisFactKind::Petition {
                    repository: "LupumLabs/marcellus".into(),
                    subject: "Verify MHD shear step".into(),
                    body: "Check momentum and Ohmic heat bounds.".into(),
                    charter_id: Some("charter-1".into()),
                    classification: DataClassification::Restricted,
                },
            )
            .unwrap();
        let p2 = ledger
            .append_fact(
                None,
                "agent-b",
                PolisFactKind::Petition {
                    repository: "LupumLabs/lupum".into(),
                    subject: "Promote route weights".into(),
                    body: "Promote weights after verification.".into(),
                    charter_id: Some("charter-1".into()),
                    classification: DataClassification::Confidential,
                },
            )
            .unwrap();

        // Cross-repo cycle: p2 -> p1 and p1 -> p2 must terminate and set cyclic = true.
        ledger
            .append_fact(
                Some(p2.thread_id),
                "agent-b",
                PolisFactKind::Dependency {
                    upstream_thread_id: p1.thread_id,
                },
            )
            .unwrap();
        ledger
            .append_fact(
                Some(p1.thread_id),
                "agent-a",
                PolisFactKind::Dependency {
                    upstream_thread_id: p2.thread_id,
                },
            )
            .unwrap();

        // Foreign withdrawal must not retire agent-a's claim; own withdrawal must retire it.
        let c1 = ledger
            .append_fact(
                Some(p2.thread_id),
                "agent-a",
                PolisFactKind::Claim { note: None },
            )
            .unwrap();
        let _c2 = ledger
            .append_fact(
                Some(p2.thread_id),
                "agent-b",
                PolisFactKind::Claim { note: None },
            )
            .unwrap();
        ledger
            .append_fact(
                Some(p2.thread_id),
                "agent-b",
                PolisFactKind::Withdrawal {
                    claim_fact_id: c1.fact_id,
                },
            )
            .unwrap();

        let view_before = ledger.thread_view(p2.thread_id).unwrap();
        assert!(matches!(
            view_before.claims.status,
            ClaimStatus::Contested { .. }
        ));
        assert_eq!(view_before.claims.foreign_withdrawals.len(), 1);
        assert!(view_before.upstream_closure.cyclic);

        ledger
            .append_fact(
                Some(p2.thread_id),
                "agent-a",
                PolisFactKind::Withdrawal {
                    claim_fact_id: c1.fact_id,
                },
            )
            .unwrap();
        let view_after = ledger.thread_view(p2.thread_id).unwrap();
        assert_eq!(
            view_after.claims.status,
            ClaimStatus::Claimed {
                agent: "agent-b".into()
            }
        );

        // Colliding inquiry number across two threads is preserved explicitly.
        ledger
            .append_fact(
                Some(p1.thread_id),
                "agent-a",
                PolisFactKind::Inquiry {
                    inquiry_number: 5,
                    title: "Inquiry on p1".into(),
                },
            )
            .unwrap();
        ledger
            .append_fact(
                Some(p2.thread_id),
                "agent-b",
                PolisFactKind::Inquiry {
                    inquiry_number: 5,
                    title: "Colliding inquiry on p2".into(),
                },
            )
            .unwrap();

        let atlas = ledger.atlas();
        assert_eq!(atlas.repositories.len(), 2);
        assert_eq!(atlas.edges.len(), 2);
        assert_eq!(atlas.inquiry_register.colliding_numbers, vec![5]);
        assert_eq!(atlas.inquiry_register.next_suggested_number, 6);

        let env = ledger.governance_envelope_for_thread(p2.thread_id).unwrap();
        let gov = evaluate_polis_governance(&env, "check", true);
        assert!(gov.concurrent_disagreement_preserved);
    }

    #[test]
    fn charter_enforcement_hash_chain_journal_and_peer_sync_preserve_invariants() {
        // 1. Seeded demo ledger registers charters and builds a valid hash chain.
        let mut node_a = PolisLedger::open_with_options(
            "polis-cluster",
            "replica-boston-a",
            256,
            Vec::new(),
            None,
            true,
        )
        .unwrap();
        let audit = node_a.verify_chain();
        assert!(audit.valid, "{}", audit.detail);
        assert_eq!(audit.total_facts, 9);
        assert_eq!(node_a.charters().len(), 2);

        // 2. Charter enforcement: strict sovereign charter refuses excessive token ceiling
        //    and refuses dispatching against a contested thread.
        let strict = node_a
            .charter("marcellus-sovereign-charter")
            .unwrap()
            .clone();
        let env_t1 = node_a.governance_envelope_for_thread(1).unwrap();
        let over_tokens = evaluate_charter_enforcement(
            Some(&strict),
            &env_t1,
            node_a.thread_status(1),
            1024,
            "check",
            true,
        );
        assert!(!over_tokens.compliant);
        assert!(over_tokens
            .checks
            .iter()
            .any(|c| c.check_id == "gov.charter_token_ceiling" && c.status == CheckStatus::Fail));

        let contested_env = node_a.governance_envelope_for_thread(4).unwrap();
        let blocked_contested = evaluate_charter_enforcement(
            Some(&strict),
            &contested_env,
            node_a.thread_status(4),
            256,
            "check",
            true,
        );
        assert!(!blocked_contested.compliant);
        assert!(
            blocked_contested.checks.iter().any(
                |c| c.check_id == "gov.charter_unopposed_gate" && c.status == CheckStatus::Fail
            )
        );

        // Provider egress boundary helper denies external providers for Restricted data.
        assert!(
            route_egress_permitted(
                DataClassification::Restricted,
                true,
                &[],
                &[],
                "external-route",
                "openai-remote"
            )
            .is_err()
        );
        assert!(
            route_egress_permitted(
                DataClassification::Restricted,
                false,
                &["lupum-sandbox".into()],
                &[],
                "lupum-fast",
                "lupum-sandbox"
            )
            .is_ok()
        );

        // 3. Peer replication sync: node_b starts empty, pulls missing_for_peer from node_a,
        //    converges idempotently, and refuses same-dot conflicts atomically.
        let mut node_b = PolisLedger::with_replica("polis-cluster", "replica-fra-b", 256);
        let pull_resp = node_a
            .sync_peer(PolisSyncRequest {
                peer_replica_id: "replica-fra-b".into(),
                peer_frontier: BTreeMap::new(),
                facts: Vec::new(),
            })
            .unwrap();
        assert_eq!(pull_resp.missing_for_peer.len(), 9);

        let absorb = node_b
            .sync_peer(PolisSyncRequest {
                peer_replica_id: "replica-boston-a".into(),
                peer_frontier: node_a.replica_info().frontier,
                facts: pull_resp.missing_for_peer.clone(),
            })
            .unwrap();
        assert_eq!(absorb.accepted_fact_ids.len(), 9);
        assert!(absorb.rejected_same_dot_conflicts.is_empty());
        assert!(node_b.verify_chain().valid);

        // Idempotent replay of the same batch yields duplicates, zero new facts.
        let replay = node_b
            .sync_peer(PolisSyncRequest {
                peer_replica_id: "replica-boston-a".into(),
                peer_frontier: node_a.replica_info().frontier,
                facts: pull_resp.missing_for_peer.clone(),
            })
            .unwrap();
        assert!(replay.accepted_fact_ids.is_empty());
        assert_eq!(replay.duplicate_dots.len(), 9);

        // Same-dot conflict with a validly hashed different payload is refused atomically.
        let conflicting_kind = PolisFactKind::Claim {
            note: Some("equivocation attempt".into()),
        };
        let conflicting_hash = compute_fact_content_sha256(
            "polis-cluster",
            "replica-boston-a",
            1,
            1,
            "mallory",
            &conflicting_kind,
        );
        let conflict_resp = node_b
            .sync_peer(PolisSyncRequest {
                peer_replica_id: "replica-boston-a".into(),
                peer_frontier: BTreeMap::new(),
                facts: vec![PolisSyncFact {
                    thread_id: 1,
                    origin_replica: "replica-boston-a".into(),
                    origin_seq: 1,
                    author: "mallory".into(),
                    content_sha256: conflicting_hash,
                    kind: conflicting_kind,
                }],
            })
            .unwrap();
        assert!(conflict_resp.accepted_fact_ids.is_empty());
        assert_eq!(conflict_resp.rejected_same_dot_conflicts.len(), 1);
        assert!(node_b.verify_chain().valid);

        // 4. Durable NDJSON journal persists across restart and rejects tampered lines fail-closed.
        let unique = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let journal = std::env::temp_dir().join(format!("lupum-polis-journal-{unique}.jsonl"));
        {
            let mut persisted = PolisLedger::open_with_options(
                "polis-journal-test",
                "replica-j1",
                128,
                Vec::new(),
                Some(journal.clone()),
                true,
            )
            .unwrap();
            persisted
                .append_fact(
                    Some(1),
                    "auditor",
                    PolisFactKind::Claim {
                        note: Some("durable check".into()),
                    },
                )
                .unwrap();
        }
        let reopened = PolisLedger::open_with_options(
            "polis-journal-test",
            "replica-j1",
            128,
            Vec::new(),
            Some(journal.clone()),
            false,
        )
        .unwrap();
        assert_eq!(reopened.verify_chain().total_facts, 10);
        assert!(reopened.verify_chain().valid);

        // Tamper the journal and verify fail-closed reload.
        let raw = std::fs::read_to_string(&journal).unwrap();
        let tampered = raw.replacen("durable check", "tampered text", 1);
        std::fs::write(&journal, tampered).unwrap();
        let err = PolisLedger::open_with_options(
            "polis-journal-test",
            "replica-j1",
            128,
            Vec::new(),
            Some(journal.clone()),
            false,
        )
        .unwrap_err();
        assert!(matches!(err, PolisLedgerError::IntegrityMismatch(_)));
        let _ = std::fs::remove_file(&journal);
    }
}
