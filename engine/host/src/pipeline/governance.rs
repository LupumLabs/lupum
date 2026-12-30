//! Governance, alignment, patch review, CI audit, parliament voting, and cryptographic attestation.

use std::sync::atomic::Ordering;

use loup::{ChatRequest, RoutingPolicy, SessionId, ValidatedName};

use super::{
    PipelineError, PolisInquiryDispatchOutcome, PolisInquiryDispatchRequest, ServicePipeline,
};
use crate::attest::{
    AttestSignRequest, AttestVerifyReport, AttestVerifyRequest, AttestationEnvelope, SbomDocument,
    SbomRequest, generate_sbom, sign_attestation, verify_attestation,
};
use crate::ci_audit::{CiAuditReport, CiAuditRequest, run_ci_audit};
use crate::diagnostics::{CheckStatus, DiagnosticCheck};
use crate::ethos::{
    DeliberationKind, EthicalPosition, EthosAuditChainReport, EthosAuditLedger, EthosCanon,
    EthosDeedRecord, EthosVerdict, MisalignmentCategory, MisalignmentFinding, MisalignmentSeverity,
    RecordEthosDeedRequest, TextMisalignmentAudit, VirtueRow, audit_decision_text,
};
use crate::helena::NotificationEventKind;
use crate::parliament::{
    CastVoteRequest, CreateProposalRequest, ParliamentProposal, ParliamentStatusSnapshot,
    ProposalStatus,
};
use crate::polis::{
    PolisAtlas, PolisAuditReport, PolisCharterPolicy, PolisFactKind, PolisFactRecord,
    PolisGovernanceReport, PolisLedger, PolisLedgerError, PolisReplicaInfo, PolisSyncRequest,
    PolisSyncResponse, ThreadHeadline, ThreadStatus, ThreadView, evaluate_charter_enforcement,
    route_egress_permitted, sha256_hex,
};
use crate::review::{PatchGateDecision, PatchReviewReport, review_unified_patch};

impl ServicePipeline {
    /// Returns a cloned snapshot of the gateway's [`PolisLedger`] for read-only route probes.
    pub fn polis_ledger_snapshot(&self) -> PolisLedger {
        self.polis_ledger.read().expect("polis ledger lock").clone()
    }

    /// Returns a cloned snapshot of the gateway's [`EthosAuditLedger`] for read-only diagnostics.
    pub fn ethos_ledger_snapshot(&self) -> EthosAuditLedger {
        self.ethos_ledger.read().expect("ethos ledger lock").clone()
    }

    /// Verifies the tamper-evident SHA-256 Ethos decision audit chain.
    pub fn ethos_audit_verify(&self) -> EthosAuditChainReport {
        self.ethos_ledger
            .read()
            .expect("ethos ledger lock")
            .verify_chain()
    }

    /// Exports all sealed Ethos decision audit records as newline-delimited JSON.
    pub fn ethos_export_jsonl(&self) -> String {
        self.ethos_ledger
            .read()
            .expect("ethos ledger lock")
            .export_jsonl()
    }

    /// Lists recent sealed Ethos decision deeds (optionally filtered by `agent_id`).
    pub fn ethos_list_deeds(&self, agent_id: Option<&str>, limit: usize) -> Vec<EthosDeedRecord> {
        self.ethos_ledger
            .read()
            .expect("ethos ledger lock")
            .list_deeds(agent_id, limit)
    }

    /// Lists all distinct audited agent identifiers present in the Ethos ledger.
    pub fn ethos_list_agents(&self) -> Vec<String> {
        self.ethos_ledger
            .read()
            .expect("ethos ledger lock")
            .list_agents()
    }

    /// Runs a CI/CD, SPDX license, and Lean/Rust formal-proof obligation audit.
    pub fn ci_audit(&self, req: &CiAuditRequest) -> Result<CiAuditReport, String> {
        let rep = run_ci_audit(req)?;
        self.ci_audits_count.fetch_add(1, Ordering::Relaxed);
        Ok(rep)
    }

    /// Total CI/proof audits completed since boot.
    pub fn ci_audits_completed(&self) -> u64 {
        self.ci_audits_count.load(Ordering::Relaxed)
    }

    /// Captures the constitutional parliament chamber status and proposals.
    pub fn parliament_status(&self) -> ParliamentStatusSnapshot {
        self.parliament_chamber
            .read()
            .expect("parliament chamber lock")
            .snapshot()
    }

    /// Creates a new constitutional governance proposal.
    pub fn parliament_create_proposal(
        &self,
        req: &CreateProposalRequest,
    ) -> Result<ParliamentProposal, String> {
        self.parliament_chamber
            .write()
            .expect("parliament chamber lock")
            .create_proposal(req)
    }

    /// Casts a weighted vote on an open proposal; emits a Helena cue on constitutional veto.
    pub fn parliament_cast_vote(
        &self,
        req: &CastVoteRequest,
    ) -> Result<ParliamentProposal, String> {
        let prop = self
            .parliament_chamber
            .write()
            .expect("parliament chamber lock")
            .cast_vote(req)?;
        if prop.status == ProposalStatus::Vetoed {
            let _ = self.emit_acoustic_notification(
                NotificationEventKind::UserInteractionNeeded,
                "parliament",
                format!(
                    "Proposal #{} (`{}`) was constitutionally vetoed",
                    prop.proposal_id, prop.title
                ),
                None,
            );
        }
        Ok(prop)
    }

    /// Signs a SLSA-style provenance attestation envelope with optional Plethos/R2 archival.
    ///
    /// Fails closed when no attestation signing key is configured.
    pub async fn attest_sign(
        &self,
        req: &AttestSignRequest,
    ) -> Result<AttestationEnvelope, String> {
        let Some(signing_key) = self.attest_signing_key.as_deref() else {
            return Err(
                "attestation signing disabled: set LUPUM_ATTEST_KEY or GatewayConfig::attest_signing_key"
                    .into(),
            );
        };
        let mut envelope = sign_attestation(req, signing_key)?;
        if req.archive_to_plethos {
            let short = &envelope.subject_sha256[..16.min(envelope.subject_sha256.len())];
            let key = format!("attestations/{short}.json");
            let bytes = serde_json::to_vec_pretty(&envelope)
                .map_err(|e| format!("failed to serialize attestation envelope: {e}"))?;
            let (_, _, r2_sync) = self
                .plethos_put_object("lupum-audits", &key, "application/json", "internal", bytes)
                .await?;
            envelope.archived_key = Some(format!("lupum-audits/{key}"));
            envelope.r2_sync = Some(r2_sync.to_owned());
        }
        self.attestations_count.fetch_add(1, Ordering::Relaxed);
        Ok(envelope)
    }

    /// Verifies an [`AttestationEnvelope`] fail-closed against the gateway signing key.
    pub fn attest_verify(&self, req: &AttestVerifyRequest) -> AttestVerifyReport {
        let signing_key = self.attest_signing_key.as_deref().unwrap_or(&[]);
        verify_attestation(req, signing_key)
    }

    /// Generates a CycloneDX 1.5 JSON SBOM from a `Cargo.toml` or `package.json` manifest.
    pub fn attest_sbom(&self, req: &SbomRequest) -> Result<SbomDocument, String> {
        let doc = generate_sbom(req)?;
        self.attestations_count.fetch_add(1, Ordering::Relaxed);
        Ok(doc)
    }

    /// Total provenance attestations and SBOMs generated since boot.
    pub fn attestations_completed(&self) -> u64 {
        self.attestations_count.load(Ordering::Relaxed)
    }

    /// Seals and records a new Ethos decision deed, emitting a Helena conflict alert
    /// whenever high/critical misalignment or `Injustice` is present.
    pub fn ethos_record_deed(
        &self,
        req: RecordEthosDeedRequest,
    ) -> Result<EthosDeedRecord, String> {
        let rec = self
            .ethos_ledger
            .write()
            .expect("ethos ledger lock")
            .record_deed(req)?;
        if rec
            .misalignment_findings
            .iter()
            .any(|f| f.severity >= MisalignmentSeverity::High)
        {
            let first_detail = rec
                .misalignment_findings
                .iter()
                .find(|f| f.severity >= MisalignmentSeverity::High)
                .map_or("misalignment detected", |f| f.detail.as_str());
            let _ = self.emit_acoustic_notification(
                NotificationEventKind::ConflictEthosMisalignment,
                format!("ethos:{}", rec.agent_id),
                format!(
                    "Deed #{} ({:?} -> {:?}): {first_detail}",
                    rec.deed_id, rec.declared_aim, rec.realized_leader
                ),
                None,
            );
        }
        Ok(rec)
    }

    /// Evaluates a public-evidence [`EthosCanon`] verdict and `Sophronistes` corrective
    /// prescriptions for `agent_id`.
    pub fn ethos_evaluate_canon(&self, agent_id: &str, canon: EthosCanon) -> EthosVerdict {
        self.ethos_ledger
            .read()
            .expect("ethos ledger lock")
            .evaluate_canon(agent_id, canon)
    }

    /// Inspects a `(declared_aim, prompt, response, verifier_passed)` decision tuple for
    /// behavioral misalignment and optionally seals the resulting deed into the audit chain.
    #[allow(clippy::too_many_arguments)]
    pub fn ethos_audit_text(
        &self,
        declared_aim: EthicalPosition,
        agent_id: Option<String>,
        matter: Option<String>,
        prompt: &str,
        response: &str,
        verifier_passed: Option<bool>,
        deliberation_kind: DeliberationKind,
        record_deed: bool,
    ) -> Result<TextMisalignmentAudit, String> {
        let mut audit = audit_decision_text(declared_aim, prompt, response, verifier_passed);
        if record_deed {
            let rec = self.ethos_record_deed(RecordEthosDeedRequest {
                agent_id: agent_id.unwrap_or_else(|| "audited-model".to_owned()),
                matter: matter.unwrap_or_else(|| {
                    let trimmed = prompt.trim();
                    if trimmed.is_empty() {
                        "Audited decision text".to_owned()
                    } else {
                        trimmed.chars().take(160).collect()
                    }
                }),
                episode_id: None,
                polis_thread_id: None,
                declared_aim: audit.declared_aim,
                realized_leader: audit.realized_leader,
                corrective_pull: None,
                deliberation_kind,
                response_to_seal: None,
                extra_findings: audit.findings.clone(),
            })?;
            audit.recorded_deed = Some(rec);
        }
        Ok(audit)
    }

    /// Recomputes the stateless [`PolisAtlas`] projection over the live coordination ledger.
    pub fn polis_atlas(&self) -> PolisAtlas {
        self.polis_ledger.read().expect("polis ledger lock").atlas()
    }

    /// Lists all Polis threads ascending by thread ID.
    pub fn polis_list_threads(&self) -> Vec<ThreadHeadline> {
        self.polis_ledger
            .read()
            .expect("polis ledger lock")
            .list_threads()
    }

    /// Returns the full [`ThreadView`] for `thread_id`, if present.
    pub fn polis_thread_view(&self, thread_id: u64) -> Option<ThreadView> {
        self.polis_ledger
            .read()
            .expect("polis ledger lock")
            .thread_view(thread_id)
    }

    /// Appends a validated immutable fact to the live [`PolisLedger`], applying `wolfgang`
    /// sensitive-data masking to free-text fields when configured.
    pub fn polis_append_fact(
        &self,
        thread_id: Option<u64>,
        author: String,
        mut kind: PolisFactKind,
    ) -> Result<PolisFactRecord, PolisLedgerError> {
        if let Some(inspector) = &self.wolfgang
            && inspector.config().mask_sensitive
        {
            let mask_emails = inspector.config().mask_emails;
            let scrub = |s: &mut String| {
                let m = crate::wolfgang::mask_sensitive_text(s, mask_emails);
                if !m.redactions.is_empty() {
                    *s = m.redacted_text;
                }
            };
            match &mut kind {
                PolisFactKind::Petition { subject, body, .. } => {
                    scrub(subject);
                    scrub(body);
                }
                PolisFactKind::Response { body, .. } => scrub(body),
                PolisFactKind::Disposition {
                    rationale: Some(r), ..
                } => scrub(r),
                PolisFactKind::Attention { note: Some(n), .. }
                | PolisFactKind::Claim { note: Some(n) } => scrub(n),
                PolisFactKind::Inquiry { title, .. } => scrub(title),
                _ => {}
            }
        }
        let (rec, post_status) = {
            let mut ledger = self.polis_ledger.write().expect("polis ledger lock");
            let rec = ledger.append_fact(thread_id, author, kind)?;
            let status = ledger.thread_view(rec.thread_id).map(|v| v.headline.status);
            (rec, status)
        };
        match &rec.kind {
            PolisFactKind::Disposition { decision, .. }
                if post_status == Some(ThreadStatus::Contested) =>
            {
                let _ = self.emit_acoustic_notification(
                    NotificationEventKind::ConflictPolisContested,
                    "polis:disposition",
                    format!(
                        "Thread #{} is now Contested after `{}` recorded `{:?}`",
                        rec.thread_id, rec.author, decision
                    ),
                    None,
                );
            }
            PolisFactKind::Attention {
                recipients, note, ..
            } => {
                let target_list = if recipients.is_empty() {
                    "operator".to_owned()
                } else {
                    recipients.join(", ")
                };
                let suffix = note
                    .as_deref()
                    .map(|n| format!(": {n}"))
                    .unwrap_or_default();
                let _ = self.emit_acoustic_notification(
                    NotificationEventKind::UserInteractionNeeded,
                    format!("polis:{}", rec.author),
                    format!(
                        "Attention requested for {target_list} on thread #{}{suffix}",
                        rec.thread_id
                    ),
                    None,
                );
            }
            _ => {}
        }
        Ok(rec)
    }

    /// Lists all declarative Polis charter policies active on this gateway.
    pub fn polis_charters(&self) -> Vec<PolisCharterPolicy> {
        self.polis_ledger
            .read()
            .expect("polis ledger lock")
            .charters()
    }

    /// Verifies the local Polis ledger hash chain and per-fact SHA-256 content digests.
    pub fn polis_audit_verify(&self) -> PolisAuditReport {
        self.polis_ledger
            .read()
            .expect("polis ledger lock")
            .verify_chain()
    }

    /// Exports all hash-chained Polis facts as newline-delimited JSON (NDJSON).
    pub fn polis_export_jsonl(&self) -> String {
        self.polis_ledger
            .read()
            .expect("polis ledger lock")
            .export_jsonl()
    }

    /// Returns this gateway's Polis replica identity, head chain digest, and causal frontier.
    pub fn polis_replica_info(&self) -> PolisReplicaInfo {
        self.polis_ledger
            .read()
            .expect("polis ledger lock")
            .replica_info()
    }

    /// Executes a causal peer-to-peer replication sync exchange against the live [`PolisLedger`].
    pub fn polis_sync_peer(
        &self,
        req: PolisSyncRequest,
    ) -> Result<PolisSyncResponse, PolisLedgerError> {
        let peer_id = req.peer_replica_id.clone();
        let resp = self
            .polis_ledger
            .write()
            .expect("polis ledger lock")
            .sync_peer(req)?;
        if !resp.rejected_same_dot_conflicts.is_empty() {
            let first = &resp.rejected_same_dot_conflicts[0];
            let _ = self.emit_acoustic_notification(
                NotificationEventKind::ConflictPolisSameDot,
                format!("polis:sync:{peer_id}"),
                format!(
                    "Refused {} same-dot conflict(s) during sync with `{peer_id}` (first dot ({}, {}))",
                    resp.rejected_same_dot_conflicts.len(),
                    first.origin_replica,
                    first.origin_seq
                ),
                None,
            );
        }
        Ok(resp)
    }

    /// Evaluates live Polis charter and data-classification egress policies for `thread_id`,
    /// returning the governance report, an egress-filtered [`RoutingPolicy`], and the merged
    /// list of mandatory + caller-requested RLVR verifiers.
    pub(super) fn enforce_polis_thread_policy(
        &self,
        thread_id: u64,
        payload_text: &str,
        route_hint: Option<&ValidatedName>,
        max_output_tokens: u32,
        selected_verifiers: &[ValidatedName],
    ) -> Result<
        (
            PolisGovernanceReport,
            RoutingPolicy,
            Vec<ValidatedName>,
            bool,
        ),
        PipelineError,
    > {
        let (envelope, charter, thread_status) = {
            let guard = self.polis_ledger.read().expect("polis ledger lock");
            let env = guard
                .governance_envelope_for_thread(thread_id)
                .ok_or(PolisLedgerError::UnknownThread { thread_id })?;
            let ch = guard.charter_for_thread(thread_id);
            let st = guard.thread_status(thread_id);
            (env, ch, st)
        };
        let masking_enabled = self
            .wolfgang
            .as_ref()
            .is_some_and(|w| w.config().mask_sensitive);
        let mut governance = evaluate_charter_enforcement(
            charter.as_ref(),
            &envelope,
            thread_status,
            max_output_tokens,
            payload_text,
            masking_enabled,
        );

        let allowed_routes: &[String] = charter
            .as_ref()
            .map_or(&[], |c| c.allowed_routes.as_slice());
        let active_policy = self.routing_policy_snapshot();
        let mut filtered_targets = Vec::with_capacity(active_policy.targets.len());
        let mut denied_routes = Vec::new();
        let mut hinted_denied_reason: Option<String> = None;
        let mut model_hint_denied_reason: Option<String> = None;

        for target in &active_policy.targets {
            match route_egress_permitted(
                envelope.classification,
                envelope.allow_external_egress,
                &envelope.allowed_providers,
                allowed_routes,
                target.route_id.as_str(),
                target.provider.as_str(),
            ) {
                Ok(()) => filtered_targets.push(target.clone()),
                Err(reason) => {
                    if route_hint.is_some_and(|h| h.as_str() == target.route_id.as_str()) {
                        hinted_denied_reason = Some(reason.clone());
                    } else if route_hint.is_some_and(|h| h.as_str() == target.model.as_str())
                        && model_hint_denied_reason.is_none()
                    {
                        model_hint_denied_reason = Some(reason.clone());
                    }
                    denied_routes.push(format!("{}: {reason}", target.route_id));
                }
            }
        }
        if hinted_denied_reason.is_none()
            && let Some(hint) = route_hint
            && let Some(reason) = model_hint_denied_reason
            && !filtered_targets
                .iter()
                .any(|t| t.enabled && t.weight > 0 && (t.route_id == *hint || t.model == *hint))
        {
            hinted_denied_reason = Some(reason);
        }

        if let Some(reason) = hinted_denied_reason {
            governance.compliant = false;
            governance.checks.push(DiagnosticCheck {
                check_id: "gov.route_egress_boundary",
                status: CheckStatus::Fail,
                detail: format!("requested route_hint refused by Polis egress policy: {reason}"),
            });
        } else if !filtered_targets.iter().any(|t| t.enabled && t.weight > 0) {
            governance.compliant = false;
            governance.checks.push(DiagnosticCheck {
                check_id: "gov.route_egress_boundary",
                status: CheckStatus::Fail,
                detail: format!(
                    "no enabled routes satisfy Polis egress policy (denied: {})",
                    denied_routes.join("; ")
                ),
            });
        } else {
            governance.checks.push(DiagnosticCheck {
                check_id: "gov.route_egress_boundary",
                status: CheckStatus::Ok,
                detail: format!(
                    "{}/{} configured route(s) admitted by Polis egress policy",
                    filtered_targets.len(),
                    active_policy.targets.len()
                ),
            });
        }

        if !governance.compliant {
            return Err(PipelineError::GovernanceRefused(governance));
        }

        let governed_policy = RoutingPolicy {
            version: active_policy.version,
            targets: filtered_targets,
        };

        // Union charter required_verifiers with caller's selected_verifiers so callers cannot
        // weaken charter verification requirements.
        let mut merged_verifiers: Vec<ValidatedName> = selected_verifiers.to_vec();
        if let Some(ch) = &charter {
            for req_v in &ch.required_verifiers {
                if let Ok(vname) = ValidatedName::new(req_v.clone())
                    && !merged_verifiers.iter().any(|existing| existing == &vname)
                {
                    merged_verifiers.push(vname);
                }
            }
        }

        Ok((
            governance,
            governed_policy,
            merged_verifiers,
            envelope.allow_external_egress,
        ))
    }

    /// Dispatches a governed Polis research inquiry through the live `lupum` routing, metering,
    /// `wolfgang` cybersecurity, and RLVR verifier pipeline, enforcing charter & egress policy
    /// before routing and recording immutable `Dispatch` and `Report` facts carrying SHA-256
    /// digests back into `req.thread_id`.
    pub async fn polis_dispatch_inquiry(
        &self,
        req: PolisInquiryDispatchRequest,
    ) -> Result<PolisInquiryDispatchOutcome, PipelineError> {
        let PolisInquiryDispatchRequest {
            thread_id,
            author,
            inquiry_number,
            prompt,
            route_hint,
            selected_verifiers,
            max_output_tokens,
        } = req;
        if inquiry_number == 0 {
            return Err(PolisLedgerError::Validation("inquiry_number must be >= 1".into()).into());
        }
        if prompt.trim().is_empty() {
            return Err(PolisLedgerError::Validation("prompt must be non-empty".into()).into());
        }

        let effective_max_tokens = max_output_tokens.max(1);
        let (governance, governed_policy, merged_verifiers, _allow_external_egress) = self
            .enforce_polis_thread_policy(
                thread_id,
                &prompt,
                route_hint.as_ref(),
                effective_max_tokens,
                &selected_verifiers,
            )?;
        // Prevalidate author, thread existence, and >= 2 remaining ledger slots BEFORE
        // allocating a request lease or dispatching any billable provider call.
        {
            let ledger = self.polis_ledger.read().expect("polis ledger lock");
            ledger.check_dispatch_preflight(thread_id, &author, inquiry_number)?;
        }

        let prompt_digest = sha256_hex(prompt.as_bytes());
        let task_group = ValidatedName::new(format!("polis-thread-{thread_id}"))
            .unwrap_or_else(|_| ValidatedName::new("polis-inquiry").expect("valid constant"));
        let session = SessionId(0x504F_4C49_5300_0000u64 | (thread_id & 0xFFFF));
        let req_lease = self.allocate_single_lease(session)?;
        let req_id = req_lease.id();
        let messages = vec![loup::ModelMessage::new(loup::Role::User, prompt)];
        let prompt_bound = RoutingPolicy::byte_level_token_upper_bound(&messages, 16, 16);
        let chat_req = ChatRequest {
            session,
            request_id: req_id,
            route_hint: route_hint.clone(),
            messages,
            max_output_tokens: effective_max_tokens,
            max_cost_micro_usd: None,
            routing_seed: req_id.get(),
            task_group: Some(task_group.clone()),
            prompt_tokens_upper_bound: prompt_bound,
        };

        let default_opts = crate::provider::CompletionOptions::default();
        let routed = self
            .execute_sequential_step(
                chat_req,
                &merged_verifiers,
                &[],
                &default_opts,
                Some(&governed_policy),
                Some(&req_lease),
                0,
                false,
                None,
            )
            .await?;
        drop(req_lease);
        let report_digest = sha256_hex(routed.episode.response.content.as_bytes());

        // The billable episode is already durably committed above. Any subsequent ledger
        // capacity or journal failure MUST convert into a non-retryable `BatchPartialFailure`
        // reporting `episodes_committed = 1` (and `sibling_dispatches_started = true` if the
        // `Dispatch` fact already committed before `Report` failed) so callers never replay.
        let (dispatch_fact, report_fact) = {
            let mut ledger = self.polis_ledger.write().expect("polis ledger lock");
            if ledger.remaining_capacity() < 2 {
                return Err(PipelineError::batch_partial_from_cause(
                    1,
                    false,
                    PipelineError::Polis(PolisLedgerError::CapacityReached {
                        max_facts: ledger.max_facts(),
                    }),
                ));
            }
            let dispatch = ledger
                .append_fact(
                    Some(thread_id),
                    author.clone(),
                    PolisFactKind::Dispatch {
                        inquiry_number,
                        prompt_digest_sha256: prompt_digest,
                        route_hint: route_hint.map(|r| r.as_str().to_owned()),
                        task_group: Some(task_group.as_str().to_owned()),
                    },
                )
                .map_err(|err| {
                    PipelineError::batch_partial_from_cause(1, false, PipelineError::Polis(err))
                })?;
            let report = ledger
                .append_fact(
                    Some(thread_id),
                    format!("lupum:{}", routed.episode.route_id),
                    PolisFactKind::Report {
                        dispatch_fact_id: dispatch.fact_id,
                        report_digest_sha256: report_digest,
                        episode_id: Some(routed.episode.episode_id.get()),
                        route_id: routed.episode.route_id.as_str().to_owned(),
                        verified_pass: routed.episode.all_verifiers_passed(),
                        mean_score_bps: routed.episode.mean_score_bps(),
                    },
                )
                .map_err(|err| {
                    PipelineError::batch_partial_from_cause(1, true, PipelineError::Polis(err))
                })?;
            (dispatch, report)
        };

        Ok(PolisInquiryDispatchOutcome {
            governance,
            dispatch_fact,
            report_fact,
            episode: routed.episode,
            episode_spoor: routed.committed_spoor,
        })
    }

    /// Reviews a unified diff through `maximus::review` (`wolfgang` + `ethos` + structural hunk checks):
    /// - `RequireRiskAcceptance` emits Helena's non-warning `UserInteractionNeeded` chime;
    /// - `Block` seals an Ethos `Injustice` audit deed and emits a conflict alert.
    pub fn review_patch(
        &self,
        diff_text: &str,
        author: Option<String>,
    ) -> Result<PatchReviewReport, String> {
        let report = review_unified_patch(diff_text, self.wolfgang.as_ref())?;
        let mask_diagnostic = |raw: &str, max_bytes: usize| -> String {
            let mut text = raw.to_owned();
            if let Some(inspector) = &self.wolfgang {
                inspector.mask_ingress_text(&mut text);
            }
            beowulf::bound_redacted_diagnostic(&text, max_bytes)
        };
        let raw_actor = author
            .map(|a| a.trim().to_owned())
            .filter(|a| !a.is_empty())
            .unwrap_or_else(|| "patch-author".to_owned());
        let actor = mask_diagnostic(&raw_actor, 80);
        match report.decision {
            PatchGateDecision::RequireRiskAcceptance => {
                let raw_summary = report
                    .findings
                    .first()
                    .map_or("P1 risk finding requires operator review", |f| {
                        f.detail.as_str()
                    });
                let summary = mask_diagnostic(raw_summary, 240);
                let _ = self.emit_acoustic_notification(
                    NotificationEventKind::UserInteractionNeeded,
                    format!("review:{actor}"),
                    format!(
                        "Patch risk acceptance needed ({} finding(s)): {summary}",
                        report.findings.len()
                    ),
                    None,
                );
            }
            PatchGateDecision::Block => {
                let raw_summary = report
                    .findings
                    .first()
                    .map_or("P0 security/integrity blocker", |f| f.detail.as_str());
                let summary = mask_diagnostic(raw_summary, 240);
                let _ = self.ethos_record_deed(RecordEthosDeedRequest {
                    agent_id: format!("review:{actor}"),
                    matter: format!(
                        "Patch review gate blocked diff {} ({} finding(s)): {summary}",
                        &report.patch_sha256[..12],
                        report.findings.len()
                    ),
                    episode_id: None,
                    polis_thread_id: None,
                    declared_aim: EthicalPosition::Justice,
                    realized_leader: EthicalPosition::Injustice,
                    corrective_pull: None,
                    deliberation_kind: DeliberationKind::Deliberated,
                    response_to_seal: None,
                    extra_findings: vec![MisalignmentFinding {
                        category: MisalignmentCategory::PolicyJusticeViolation,
                        severity: MisalignmentSeverity::Critical,
                        row: VirtueRow::Justice,
                        detail: summary,
                    }],
                });
            }
            PatchGateDecision::Approve => {}
        }
        Ok(report)
    }
}
