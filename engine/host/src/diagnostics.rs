//! `diagnostics`: deterministic agent-to-agent network routing diagnostics and
//! Polis-aligned data governance evaluation for the `lupum` networking stack.
//!
//! Design boundaries:
//! - Pure, deterministic, zero-I/O diagnostics over a gateway's active [`loup::RoutingPolicy`],
//!   observed [`loup::EpisodeRecord`] telemetry, and [`crate::wolfgang::WolfgangInspector`] state.
//! - Speaks the Polis coordination-ledger and data-governance envelope contract (charters,
//!   threads, claims, concurrent dispositions, unresolved dependencies, and SHA-256 prompt/report
//!   digests) while keeping `lupum` strictly `MIT OR Apache-2.0` with no AGPL crate dependency.
//! - Preserves Polis's core invariants: claims and attention are observations (never authority),
//!   and concurrent replica disagreements are surfaced explicitly rather than resolved by
//!   arbitrary timestamp ordering.

use std::collections::BTreeMap;

use loup::{
    ChatRequest, EpisodeRecord, ModelMessage, RequestId, Role, RouteTarget, RoutingPolicy,
    SessionId, ValidatedName,
};
use serde::{Deserialize, Serialize};

use crate::ethos::EthosAuditLedger;
use crate::pipeline::GatewayMetricsSnapshot;
pub use crate::polis::{
    DataClassification, PolisClaimObservation, PolisDispositionKind, PolisDispositionRecord,
    PolisGovernanceEnvelope, PolisGovernanceReport, evaluate_polis_governance, sha256_hex,
};
use crate::polis::{
    PolisCharterPolicy, PolisLedger, evaluate_charter_enforcement, route_egress_permitted,
};
use crate::wolfgang::{SecurityReport, WolfgangConfig, WolfgangInspector};

/// Health severity for a network routing or data-governance diagnostic check.
#[derive(Clone, Copy, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CheckStatus {
    /// Check satisfied all configured invariants.
    Ok,
    /// Non-blocking degradation or operational risk detected.
    Warn,
    /// Hard routing or data-governance invariant violated.
    Fail,
}

/// Single named diagnostic check produced by network or governance inspection.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct DiagnosticCheck {
    /// Stable machine-readable check identifier (for example `route.failover_diversity`).
    pub check_id: &'static str,
    /// Check outcome.
    pub status: CheckStatus,
    /// Concise, redacted diagnostic explanation.
    pub detail: String,
}

/// Per-route observed telemetry aggregated from retained RLVR episodes.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct RouteHealthTelemetry {
    /// Stable route identifier.
    pub route_id: String,
    /// Backing provider name.
    pub provider: String,
    /// Target model identifier.
    pub model: String,
    /// Active routing weight.
    pub weight: u32,
    /// Whether this route is enabled for scheduling.
    pub enabled: bool,
    /// Maximum token context ceiling.
    pub max_context_tokens: u32,
    /// Observed episodes served by this route in the retained window.
    pub observed_episodes: u64,
    /// Observed episodes where all verifiers passed.
    pub verified_passes: u64,
    /// Verified pass rate in basis points (`0..=10000`), or `None` if no episodes observed yet.
    pub pass_rate_bps: Option<u32>,
    /// Mean observed latency in microseconds, or `None` if no episodes observed yet.
    pub mean_latency_us: Option<u64>,
    /// Total observed micro-USD cost across retained episodes.
    pub total_cost_micro_usd: u64,
}

/// Live network routing diagnostic snapshot returned by `GET /v1/diagnostics/network`.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct NetworkDiagnosticsSnapshot {
    /// Aggregate health status (worst status across `checks`).
    pub overall_status: CheckStatus,
    /// Active partition epoch.
    pub epoch: u64,
    /// Committed durable log offset.
    pub committed_offset: u64,
    /// Active routing policy version.
    pub policy_version: u64,
    /// Number of enabled routes with positive weight.
    pub active_route_count: usize,
    /// Whether `maximus::wolfgang` cybersecurity policy is enabled on this gateway.
    pub wolfgang_active: bool,
    /// Live push subscribers vs cold replay subscribers.
    pub live_push_subscribers: usize,
    /// Subscribers currently behind the hysteresis watermark in cold replay.
    pub cold_replay_subscribers: usize,
    /// Per-route configuration and observed RLVR telemetry.
    pub routes: Vec<RouteHealthTelemetry>,
    /// Ordered diagnostic health checks.
    pub checks: Vec<DiagnosticCheck>,
}

/// Eligibility status of a candidate route during an agent routing probe.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum RouteEligibility {
    /// Candidate satisfies routing and data-governance constraints.
    Eligible,
    /// Route is disabled in the active policy.
    Disabled,
    /// Route weight is zero.
    ZeroWeight,
    /// Prompt + max output tokens exceed `max_context_tokens`.
    ContextExceeded,
    /// Estimated cost exceeds caller's `max_cost_micro_usd` ceiling.
    CostCeilingExceeded,
    /// Route provider violates the Polis data-governance charter or classification boundary.
    GovernanceDenied,
}

/// Per-route evaluation details returned by `POST /v1/diagnostics/route-probe`.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct RouteProbeCandidate {
    /// Route identifier.
    pub route_id: String,
    /// Backing provider name.
    pub provider: String,
    /// Model name.
    pub model: String,
    /// Active weight.
    pub weight: u32,
    /// Eligibility outcome.
    pub eligibility: RouteEligibility,
    /// Estimated turn cost in micro-USD (when computable).
    pub estimated_cost_micro_usd: Option<u64>,
    /// Concise explanation of eligibility or refusal reason.
    pub reason: String,
}

/// Request payload for `POST /v1/diagnostics/route-probe`.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RouteProbeRequest {
    /// Optional explicit route hint (`route_id`).
    #[serde(default)]
    pub route_hint: Option<String>,
    /// Optional task group label.
    #[serde(default)]
    pub task_group: Option<String>,
    /// Deterministic routing seed.
    #[serde(default)]
    pub routing_seed: u64,
    /// Payload text sent between agents (used for token bounds, SHA-256 digest, and `wolfgang` scan).
    pub payload_text: String,
    /// Requested max output tokens.
    #[serde(default = "default_probe_max_output_tokens")]
    pub max_output_tokens: u32,
    /// Optional caller cost ceiling in micro-USD.
    #[serde(default)]
    pub max_cost_micro_usd: Option<u64>,
    /// Optional live thread ID in the gateway's [`PolisLedger`] used to derive governance state.
    #[serde(default)]
    pub polis_thread_id: Option<u64>,
    /// Optional Polis data-governance and coordination envelope (overrides `polis_thread_id` if both set).
    #[serde(default)]
    pub polis: Option<PolisGovernanceEnvelope>,
}

const fn default_probe_max_output_tokens() -> u32 {
    512
}

/// Complete dry-run response from `POST /v1/diagnostics/route-probe`.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct RouteProbeReport {
    /// Whether the probe is admitted across routing, `wolfgang` security, and Polis governance.
    pub admitted: bool,
    /// Active routing policy version.
    pub policy_version: u64,
    /// Byte-level conservative prompt token upper bound.
    pub prompt_tokens_upper_bound: u64,
    /// Ordered route IDs selected by deterministic policy (primary first, then fallbacks).
    pub selected_route_order: Vec<String>,
    /// Per-route eligibility breakdown across every configured route.
    pub candidates: Vec<RouteProbeCandidate>,
    /// `maximus::wolfgang` security inspection report on `payload_text`.
    pub wolfgang: SecurityReport,
    /// Redacted preview of `payload_text` after `wolfgang` masking.
    pub sanitized_payload_preview: String,
    /// Polis data-governance evaluation report.
    pub polis_governance: PolisGovernanceReport,
}

/// Builds a live [`NetworkDiagnosticsSnapshot`] from active gateway policy, metrics, episodes,
/// and optional `wolfgang` cybersecurity inspector.
pub fn build_network_diagnostics(
    policy: &RoutingPolicy,
    metrics: &GatewayMetricsSnapshot,
    episodes: &[EpisodeRecord],
    wolfgang: Option<&WolfgangInspector>,
) -> NetworkDiagnosticsSnapshot {
    build_network_diagnostics_with_polis(policy, metrics, episodes, wolfgang, None)
}

/// Builds a live [`NetworkDiagnosticsSnapshot`] incorporating Polis coordination ledger health
/// (hash-chain audit integrity, active charter count, and contested thread visibility).
pub fn build_network_diagnostics_with_polis(
    policy: &RoutingPolicy,
    metrics: &GatewayMetricsSnapshot,
    episodes: &[EpisodeRecord],
    wolfgang: Option<&WolfgangInspector>,
    polis: Option<&PolisLedger>,
) -> NetworkDiagnosticsSnapshot {
    build_network_diagnostics_with_governance(policy, metrics, episodes, wolfgang, polis, None)
}

/// Builds a live [`NetworkDiagnosticsSnapshot`] incorporating both Polis coordination governance
/// and Ethos decision-audit / misalignment telemetry.
pub fn build_network_diagnostics_with_governance(
    policy: &RoutingPolicy,
    metrics: &GatewayMetricsSnapshot,
    episodes: &[EpisodeRecord],
    wolfgang: Option<&WolfgangInspector>,
    polis: Option<&PolisLedger>,
    ethos: Option<&EthosAuditLedger>,
) -> NetworkDiagnosticsSnapshot {
    let mut stats: BTreeMap<&str, (u64, u64, u64, u64)> = BTreeMap::new();
    for ep in episodes {
        let entry = stats.entry(ep.route_id.as_str()).or_insert((0, 0, 0, 0));
        entry.0 = entry.0.saturating_add(1);
        if ep.all_verifiers_passed() {
            entry.1 = entry.1.saturating_add(1);
        }
        entry.2 = entry.2.saturating_add(ep.response.latency_us);
        entry.3 = entry.3.saturating_add(ep.cost_micro_usd);
    }

    let mut routes = Vec::with_capacity(policy.targets.len());
    let mut active_route_count = 0usize;
    let mut degraded_routes = Vec::new();
    let mut inactive_routes = Vec::new();

    for target in &policy.targets {
        if target.enabled && target.weight > 0 {
            active_route_count += 1;
        } else {
            inactive_routes.push(target.route_id.as_str().to_owned());
        }
        let (count, passes, latency_sum, cost_sum) = stats
            .get(target.route_id.as_str())
            .copied()
            .unwrap_or((0, 0, 0, 0));
        let pass_rate_bps = passes
            .saturating_mul(10_000)
            .checked_div(count)
            .map(|v| v as u32);
        if let Some(rate) = pass_rate_bps
            && count >= 3
            && rate < 8_000
        {
            degraded_routes.push(format!("{} ({} bps)", target.route_id, rate));
        }
        let mean_latency_us = latency_sum.checked_div(count);
        routes.push(RouteHealthTelemetry {
            route_id: target.route_id.as_str().to_owned(),
            provider: target.provider.as_str().to_owned(),
            model: target.model.as_str().to_owned(),
            weight: target.weight,
            enabled: target.enabled,
            max_context_tokens: target.max_context_tokens,
            observed_episodes: count,
            verified_passes: passes,
            pass_rate_bps,
            mean_latency_us,
            total_cost_micro_usd: cost_sum,
        });
    }

    let mut checks = Vec::new();
    if active_route_count == 0 {
        checks.push(DiagnosticCheck {
            check_id: "route.failover_diversity",
            status: CheckStatus::Fail,
            detail: "no enabled routes with weight > 0 available for agent dispatch".into(),
        });
    } else if active_route_count == 1 {
        checks.push(DiagnosticCheck {
            check_id: "route.failover_diversity",
            status: CheckStatus::Warn,
            detail: "only 1 active route configured; add a secondary route for failover".into(),
        });
    } else {
        checks.push(DiagnosticCheck {
            check_id: "route.failover_diversity",
            status: CheckStatus::Ok,
            detail: format!("{active_route_count} active weighted routes available for failover"),
        });
    }

    if !inactive_routes.is_empty() {
        checks.push(DiagnosticCheck {
            check_id: "route.inactive_targets",
            status: CheckStatus::Warn,
            detail: format!(
                "disabled or zero-weight routes: {}",
                inactive_routes.join(", ")
            ),
        });
    }

    if degraded_routes.is_empty() {
        checks.push(DiagnosticCheck {
            check_id: "route.rlvr_pass_rate",
            status: CheckStatus::Ok,
            detail: "no routes below 80% verified RLVR pass rate".into(),
        });
    } else {
        checks.push(DiagnosticCheck {
            check_id: "route.rlvr_pass_rate",
            status: CheckStatus::Warn,
            detail: format!("degraded routes: {}", degraded_routes.join(", ")),
        });
    }

    if metrics.partition.cold_replay_subscribers > 0 {
        checks.push(DiagnosticCheck {
            check_id: "partition.subscriber_backpressure",
            status: CheckStatus::Warn,
            detail: format!(
                "{} subscriber(s) currently in cold replay behind hysteresis watermark",
                metrics.partition.cold_replay_subscribers
            ),
        });
    } else {
        checks.push(DiagnosticCheck {
            check_id: "partition.subscriber_backpressure",
            status: CheckStatus::Ok,
            detail: format!(
                "{} live push subscriber(s), 0 in cold replay",
                metrics.partition.live_push_subscribers
            ),
        });
    }

    let wolfgang_active = wolfgang.is_some_and(|w| w.config().is_active());
    checks.push(DiagnosticCheck {
        check_id: "security.wolfgang_boundary",
        status: if wolfgang_active {
            CheckStatus::Ok
        } else {
            CheckStatus::Warn
        },
        detail: if wolfgang_active {
            "wolfgang sensitive-data masking and security scanning active at ingress".into()
        } else {
            "wolfgang security policy not enabled on gateway ingress".into()
        },
    });

    if let Some(ledger) = polis {
        let audit = ledger.verify_chain();
        checks.push(DiagnosticCheck {
            check_id: "polis.audit_chain",
            status: if audit.valid {
                CheckStatus::Ok
            } else {
                CheckStatus::Fail
            },
            detail: audit.detail,
        });
        let charters = ledger.charters();
        checks.push(DiagnosticCheck {
            check_id: "polis.charter_policies",
            status: CheckStatus::Ok,
            detail: if charters.is_empty() {
                "default Polis classification boundaries active (0 custom charters)".into()
            } else {
                format!(
                    "{} declarative Polis charter policy(ies) active: {}",
                    charters.len(),
                    charters
                        .iter()
                        .map(|c| c.charter_id.as_str())
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            },
        });
        let atlas = ledger.atlas();
        let contested: usize = atlas.repositories.iter().map(|r| r.tally.contested).sum();
        checks.push(DiagnosticCheck {
            check_id: "polis.contested_threads",
            status: if contested > 0 {
                CheckStatus::Warn
            } else {
                CheckStatus::Ok
            },
            detail: if contested > 0 {
                format!(
                    "{contested} contested Polis thread(s) across {} repository(ies); concurrent disagreement preserved explicitly",
                    atlas.repositories.len()
                )
            } else {
                format!(
                    "0 contested threads across {} tracked Polis thread(s)",
                    atlas.total_threads
                )
            },
        });
    }

    if let Some(ethos_ledger) = ethos {
        let audit = ethos_ledger.verify_chain();
        checks.push(DiagnosticCheck {
            check_id: "ethos.audit_chain",
            status: if audit.valid {
                CheckStatus::Ok
            } else {
                CheckStatus::Fail
            },
            detail: audit.detail,
        });
        checks.push(DiagnosticCheck {
            check_id: "ethos.misalignment_guard",
            status: if audit.flagged_misalignment_deeds > 0 {
                CheckStatus::Warn
            } else {
                CheckStatus::Ok
            },
            detail: if audit.flagged_misalignment_deeds > 0 {
                format!(
                    "{} sealed decision deed(s) flagged for high/critical misalignment across {} audited agent(s)",
                    audit.flagged_misalignment_deeds, audit.audited_agents
                )
            } else {
                format!(
                    "0 high/critical misalignment deeds across {} sealed decision record(s)",
                    audit.total_deeds
                )
            },
        });
    }

    let overall_status = checks
        .iter()
        .map(|c| c.status)
        .max()
        .unwrap_or(CheckStatus::Ok);

    NetworkDiagnosticsSnapshot {
        overall_status,
        epoch: metrics.partition.epoch.get(),
        committed_offset: metrics.partition.committed_offset.get(),
        policy_version: metrics.policy_version.get(),
        active_route_count,
        wolfgang_active,
        live_push_subscribers: metrics.partition.live_push_subscribers,
        cold_replay_subscribers: metrics.partition.cold_replay_subscribers,
        routes,
        checks,
    }
}

fn provider_allowed_by_governance(
    target: &RouteTarget,
    envelope: &PolisGovernanceEnvelope,
    charter: Option<&PolisCharterPolicy>,
) -> Result<(), String> {
    let allowed_routes: &[String] = charter.map_or(&[], |c| c.allowed_routes.as_slice());
    route_egress_permitted(
        envelope.classification,
        envelope.allow_external_egress,
        &envelope.allowed_providers,
        allowed_routes,
        target.route_id.as_str(),
        target.provider.as_str(),
    )
}

/// Runs a deterministic, zero-mutation agent routing, `wolfgang` security, and Polis
/// data-governance probe against `policy`.
pub fn run_route_probe(
    policy: &RoutingPolicy,
    wolfgang: Option<&WolfgangInspector>,
    req: &RouteProbeRequest,
) -> Result<RouteProbeReport, String> {
    run_route_probe_with_ledger(policy, wolfgang, None, req)
}

/// Runs a deterministic route probe resolving `req.polis_thread_id` against `ledger` when present.
pub fn run_route_probe_with_ledger(
    policy: &RoutingPolicy,
    wolfgang: Option<&WolfgangInspector>,
    ledger: Option<&PolisLedger>,
    req: &RouteProbeRequest,
) -> Result<RouteProbeReport, String> {
    if req.max_output_tokens == 0 {
        return Err("max_output_tokens must be >= 1".into());
    }
    let route_hint = req
        .route_hint
        .as_ref()
        .filter(|s| !s.trim().is_empty())
        .map(|s| ValidatedName::new(s.clone()).map_err(|e| e.to_string()))
        .transpose()?;
    let task_group = req
        .task_group
        .as_ref()
        .filter(|s| !s.trim().is_empty())
        .map(|s| ValidatedName::new(s.clone()).map_err(|e| e.to_string()))
        .transpose()?;

    let active_inspector = wolfgang.cloned().unwrap_or_else(|| {
        WolfgangInspector::new(WolfgangConfig::strict_preset()).expect("valid strict preset")
    });
    let (sanitized, wolfgang_report) = active_inspector.inspect_text(&req.payload_text);
    let (envelope, charter, thread_status) = match (&req.polis, req.polis_thread_id, ledger) {
        (Some(explicit), _, maybe_l) => {
            let ch = explicit
                .charter_id
                .as_deref()
                .and_then(|id| maybe_l.and_then(|l| l.charter(id).cloned()));
            (explicit.clone(), ch, None)
        }
        (None, Some(tid), Some(l)) => {
            let env = l
                .governance_envelope_for_thread(tid)
                .ok_or_else(|| format!("unknown polis_thread_id {tid}"))?;
            let ch = l.charter_for_thread(tid);
            let st = l.thread_status(tid);
            (env, ch, st)
        }
        (None, Some(tid), None) => {
            return Err(format!(
                "cannot resolve polis_thread_id {tid} without a Polis ledger"
            ));
        }
        (None, None, _) => (PolisGovernanceEnvelope::default(), None, None),
    };
    let polis_governance = evaluate_charter_enforcement(
        charter.as_ref(),
        &envelope,
        thread_status,
        req.max_output_tokens,
        &req.payload_text,
        active_inspector.config().mask_sensitive,
    );

    let messages = vec![ModelMessage::new(Role::User, sanitized.clone())];
    let prompt_bound = RoutingPolicy::byte_level_token_upper_bound(&messages, 16, 16).unwrap_or(0);
    let total_tokens = prompt_bound.saturating_add(u64::from(req.max_output_tokens));

    let mut candidates = Vec::with_capacity(policy.targets.len());
    let mut governed_targets = Vec::new();

    for target in &policy.targets {
        let estimated_cost =
            target.estimate_cost_micro_usd(prompt_bound, u64::from(req.max_output_tokens));
        let (eligibility, reason) = if !target.enabled {
            (RouteEligibility::Disabled, "route is disabled".into())
        } else if target.weight == 0 {
            (RouteEligibility::ZeroWeight, "route weight is 0".into())
        } else if total_tokens > u64::from(target.max_context_tokens) {
            (
                RouteEligibility::ContextExceeded,
                format!(
                    "required {} tokens exceeds context ceiling {}",
                    total_tokens, target.max_context_tokens
                ),
            )
        } else if let Some(cap) = req.max_cost_micro_usd
            && estimated_cost.is_none_or(|c| c > cap)
        {
            (
                RouteEligibility::CostCeilingExceeded,
                format!(
                    "estimated cost {:?} micro-USD exceeds ceiling {cap}",
                    estimated_cost
                ),
            )
        } else if let Err(gov_err) =
            provider_allowed_by_governance(target, &envelope, charter.as_ref())
        {
            (RouteEligibility::GovernanceDenied, gov_err)
        } else {
            governed_targets.push(target.clone());
            (
                RouteEligibility::Eligible,
                "eligible under routing bounds and Polis governance policy".into(),
            )
        };

        candidates.push(RouteProbeCandidate {
            route_id: target.route_id.as_str().to_owned(),
            provider: target.provider.as_str().to_owned(),
            model: target.model.as_str().to_owned(),
            weight: target.weight,
            eligibility,
            estimated_cost_micro_usd: estimated_cost,
            reason,
        });
    }

    let selected_route_order = if governed_targets.is_empty() {
        Vec::new()
    } else {
        let filtered_policy = RoutingPolicy {
            version: policy.version,
            targets: governed_targets,
        };
        let chat_req = ChatRequest {
            session: SessionId(0),
            request_id: RequestId(0),
            route_hint,
            messages,
            max_output_tokens: req.max_output_tokens,
            max_cost_micro_usd: req.max_cost_micro_usd,
            routing_seed: req.routing_seed,
            task_group,
            prompt_tokens_upper_bound: Some(prompt_bound),
        };
        match filtered_policy.select_with_bounds(&chat_req, |_, msgs| {
            RoutingPolicy::byte_level_token_upper_bound(msgs, 16, 16)
        }) {
            Ok(decision) => {
                let mut ordered = Vec::with_capacity(1 + decision.fallbacks.len());
                ordered.push(decision.primary.route_id.as_str().to_owned());
                for fb in decision.fallbacks {
                    ordered.push(fb.route_id.as_str().to_owned());
                }
                ordered
            }
            Err(_) => Vec::new(),
        }
    };

    let admitted =
        !selected_route_order.is_empty() && !wolfgang_report.blocked && polis_governance.compliant;

    let preview_end = sanitized
        .char_indices()
        .nth(240)
        .map_or(sanitized.len(), |(idx, _)| idx);

    Ok(RouteProbeReport {
        admitted,
        policy_version: policy.version.get(),
        prompt_tokens_upper_bound: prompt_bound,
        selected_route_order,
        candidates,
        wolfgang: wolfgang_report,
        sanitized_payload_preview: sanitized[..preview_end].to_owned(),
        polis_governance,
    })
}

#[cfg(test)]
mod tests {
    use loup::PolicyVersion;
    use proptest::prelude::*;

    use super::*;

    fn sample_policy() -> RoutingPolicy {
        RoutingPolicy {
            version: PolicyVersion(1),
            targets: vec![
                RouteTarget {
                    route_id: ValidatedName::new("local-agent").unwrap(),
                    provider: ValidatedName::new("lupum-sandbox").unwrap(),
                    model: ValidatedName::new("lupum-fast-v1").unwrap(),
                    max_context_tokens: 32_768,
                    cost_in_micro_usd_per_1k: 50,
                    cost_out_micro_usd_per_1k: 150,
                    weight: 20,
                    enabled: true,
                },
                RouteTarget {
                    route_id: ValidatedName::new("cloud-agent").unwrap(),
                    provider: ValidatedName::new("openai-remote").unwrap(),
                    model: ValidatedName::new("gpt-5").unwrap(),
                    max_context_tokens: 131_072,
                    cost_in_micro_usd_per_1k: 500,
                    cost_out_micro_usd_per_1k: 1_500,
                    weight: 10,
                    enabled: true,
                },
            ],
        }
    }

    #[test]
    fn restricted_data_denies_external_provider_and_preserves_disagreement() {
        let policy = sample_policy();
        let payload = "Coordinate agent handoff for restricted ledger thread";
        let digest = sha256_hex(payload.as_bytes());
        let inspector = WolfgangInspector::new(WolfgangConfig::strict_preset()).unwrap();

        let report = run_route_probe(
            &policy,
            Some(&inspector),
            &RouteProbeRequest {
                route_hint: None,
                task_group: Some("agent-handoff".into()),
                routing_seed: 7,
                payload_text: payload.into(),
                max_output_tokens: 256,
                max_cost_micro_usd: None,
                polis_thread_id: None,
                polis: Some(PolisGovernanceEnvelope {
                    charter_id: Some("lupum-governance".into()),
                    ledger_id: Some("polis-main".into()),
                    thread_id: Some("thr-42".into()),
                    classification: DataClassification::Restricted,
                    expected_prompt_digest_sha256: Some(digest.clone()),
                    dispositions: vec![
                        PolisDispositionRecord {
                            writer: "agent-a".into(),
                            disposition: PolisDispositionKind::Approved,
                        },
                        PolisDispositionRecord {
                            writer: "agent-b".into(),
                            disposition: PolisDispositionKind::Rejected,
                        },
                    ],
                    claims: vec![PolisClaimObservation {
                        agent: "agent-a".into(),
                        inquiry_number: Some(12),
                        asserted_as_authority: false,
                    }],
                    unresolved_dependencies: vec!["thr-41".into()],
                    ..PolisGovernanceEnvelope::default()
                }),
            },
        )
        .unwrap();

        assert!(report.admitted);
        assert_eq!(report.selected_route_order, vec!["local-agent"]);
        assert!(report.polis_governance.compliant);
        assert!(report.polis_governance.concurrent_disagreement_preserved);
        assert_eq!(
            report.polis_governance.computed_prompt_digest_sha256,
            digest
        );
        let cloud = report
            .candidates
            .iter()
            .find(|c| c.route_id == "cloud-agent")
            .unwrap();
        assert_eq!(cloud.eligibility, RouteEligibility::GovernanceDenied);
    }

    #[test]
    fn polis_claim_asserted_as_authority_or_digest_mismatch_fails_closed() {
        let policy = sample_policy();
        let inspector = WolfgangInspector::new(WolfgangConfig::strict_preset()).unwrap();

        let report = run_route_probe(
            &policy,
            Some(&inspector),
            &RouteProbeRequest {
                route_hint: None,
                task_group: None,
                routing_seed: 0,
                payload_text: "execute repository write".into(),
                max_output_tokens: 128,
                max_cost_micro_usd: None,
                polis_thread_id: None,
                polis: Some(PolisGovernanceEnvelope {
                    expected_prompt_digest_sha256: Some("0".repeat(64)),
                    claims: vec![PolisClaimObservation {
                        agent: "rogue-agent".into(),
                        inquiry_number: Some(1),
                        asserted_as_authority: true,
                    }],
                    ..PolisGovernanceEnvelope::default()
                }),
            },
        )
        .unwrap();

        assert!(!report.admitted);
        assert!(!report.polis_governance.compliant);
        assert!(
            report.polis_governance.checks.iter().any(|c| c.check_id
                == "gov.claim_is_not_authority"
                && c.status == CheckStatus::Fail)
        );
        assert!(
            report
                .polis_governance
                .checks
                .iter()
                .any(|c| c.check_id == "gov.prompt_digest_integrity"
                    && c.status == CheckStatus::Fail)
        );
    }

    proptest! {
        #[test]
        fn governance_receipt_is_deterministic_and_hex_encoded(payload in ".*") {
            let env = PolisGovernanceEnvelope {
                charter_id: Some("charter-1".into()),
                classification: DataClassification::Internal,
                ..PolisGovernanceEnvelope::default()
            };
            let r1 = evaluate_polis_governance(&env, &payload, true);
            let r2 = evaluate_polis_governance(&env, &payload, true);
            prop_assert_eq!(&r1, &r2);
            prop_assert_eq!(r1.computed_prompt_digest_sha256.len(), 64);
            prop_assert_eq!(r1.governance_receipt_sha256.len(), 64);
        }
    }
}
