//! Domain RLVR optimization campaigns (Marcellus, Helena, Ethos, Mary) and Helena acoustic alerts.

use loup::{ChatRequest, RouteTarget, RoutingError, RoutingPolicy, SessionId, ValidatedName};
use lupo::evaluate_episode_groups;

use super::{
    EthosCampaignEpisode, EthosRlvrCampaignReport, EthosRlvrCampaignRequest, HelenaCampaignEpisode,
    HelenaRlvrCampaignReport, HelenaRlvrCampaignRequest, MarcellusCampaignEpisode,
    MarcellusRefineLoopReport, MarcellusRlvrCampaignReport, MarcellusRlvrCampaignRequest,
    MaryCampaignEpisode, MaryRlvrCampaignReport, MaryRlvrCampaignRequest, PipelineError,
    PipelineEvent, PolicyConflictStage, ServicePipeline,
};
use crate::ethos::audit_decision_text;
use crate::helena::{
    AcousticNotificationRecord, AnalyzedWaveform, AudioSignalSpec, NotificationEventKind,
    NotificationSoundProfile, evaluate_audio_against_challenge, extract_audio_spec,
    find_helena_challenge,
};
use crate::marcellus::{
    ChallengeTargets, CircuitDesignSpec, MarcellusDesignSubmission,
    evaluate_design_against_challenge, extract_design_submission, find_challenge,
    refine_circuit_design,
};
use crate::mary::{evaluate_mary_submission, extract_mary_submission, find_mary_challenge};
use crate::polis::PolisLedgerError;
use crate::provider::CompletionOptions;

impl ServicePipeline {
    /// Lists all active Helena acoustic notification sound profiles.
    pub fn helena_notification_profiles(&self) -> Vec<NotificationSoundProfile> {
        self.helena_notifications
            .read()
            .expect("helena notifications lock")
            .list_profiles()
    }

    /// Lists recent synthesized Helena acoustic notifications (newest last, bounded by `limit`).
    pub fn helena_notifications(&self, limit: usize) -> Vec<AcousticNotificationRecord> {
        self.helena_notifications
            .read()
            .expect("helena notifications lock")
            .list_history(limit)
    }

    /// Updates the active sound profile for `kind` after enforcing fail-closed speaker safety checks.
    pub fn helena_update_notification_profile(
        &self,
        kind: NotificationEventKind,
        label: Option<String>,
        sound: AudioSignalSpec,
    ) -> Result<(NotificationSoundProfile, AnalyzedWaveform, String), String> {
        self.helena_notifications
            .write()
            .expect("helena notifications lock")
            .update_profile(kind, label, sound)
    }

    /// Triggers an acoustic notification explicitly (for example, a model requesting
    /// non-warning `UserInteractionNeeded` with a custom sound or preset) and broadcasts
    /// [`PipelineEvent::AcousticNotification`] over `GET /v1/stream`.
    pub fn helena_notify(
        &self,
        kind: NotificationEventKind,
        source: String,
        detail: String,
        model_sound_override: Option<AudioSignalSpec>,
    ) -> Result<AcousticNotificationRecord, String> {
        self.emit_acoustic_notification(kind, source, detail, model_sound_override)
    }

    pub(crate) fn emit_acoustic_notification(
        &self,
        kind: NotificationEventKind,
        source: impl Into<String>,
        detail: impl Into<String>,
        model_sound_override: Option<AudioSignalSpec>,
    ) -> Result<AcousticNotificationRecord, String> {
        let rec = self
            .helena_notifications
            .write()
            .expect("helena notifications lock")
            .emit(kind, source, detail, model_sound_override)?;
        let _ = self.telemetry_tx.send(PipelineEvent::AcousticNotification {
            notification_id: rec.notification_id,
            event_kind: rec.kind,
            severity: rec.severity,
            source: rec.source.clone(),
            detail: rec.detail.clone(),
            profile_label: rec.profile_label.clone(),
            model_customized: rec.model_customized,
            waveform_sha256: rec.waveform_sha256.clone(),
        });
        Ok(rec)
    }

    /// Executes a closed-loop Marcellus physics RLVR campaign (`max`, `navier`, or `mhd`) across
    /// active gateway routes, verifies every turn with the executable physics solver, records
    /// episodes into the `loup` log, and runs `lupo`'s `ExactSum64` GRPO/RLOO policy optimizer.
    pub async fn run_marcellus_rlvr_campaign(
        &self,
        req: MarcellusRlvrCampaignRequest,
    ) -> Result<MarcellusRlvrCampaignReport, PipelineError> {
        let challenge = find_challenge(&req.challenge_id).ok_or_else(|| {
            PipelineError::Polis(PolisLedgerError::Validation(format!(
                "unknown marcellus challenge_id `{}`",
                req.challenge_id
            )))
        })?;
        let episodes_per_route = req.episodes_per_route.clamp(1, 6);
        let policy = self.routing_policy_snapshot();
        if let Some(expected) = req.expected_policy_version
            && policy.version.get() != expected
        {
            return Err(PipelineError::PolicyVersionConflict {
                expected,
                current: policy.version.get(),
                stage: PolicyConflictStage::Preflight,
                episodes_committed: 0,
            });
        }
        let active_routes: Vec<RouteTarget> = policy
            .targets
            .iter()
            .filter(|t| t.enabled && t.weight > 0)
            .cloned()
            .collect();
        if active_routes.is_empty() {
            return Err(PipelineError::Routing(RoutingError::NoEligibleRoute));
        }

        let verifier_id =
            ValidatedName::new(format!("marcellus-design-{}", challenge.challenge_id))
                .map_err(|e| PipelineError::Internal(e.to_string()))?;
        let task_group = ValidatedName::new(format!("marcellus-{}", challenge.challenge_id))
            .map_err(|e| PipelineError::Internal(e.to_string()))?;

        let total_episodes = active_routes.len() * (episodes_per_route as usize);
        let session = SessionId(0x4D41_5243_454C_0001);
        let mut leases = Vec::with_capacity(total_episodes);
        for _ in 0..total_episodes {
            leases.push(self.allocate_single_lease(session)?);
        }
        let mut lease_iter = leases.into_iter();
        let mut campaign_episodes = Vec::with_capacity(total_episodes);

        for (route_idx, target) in active_routes.iter().enumerate() {
            let route_name = target.route_id.as_str();
            let chosen_design = if let Some(override_design) = req.route_designs.get(route_name) {
                override_design.clone()
            } else if route_idx > 0
                || route_name.contains("reasoner")
                || route_name.contains("deep")
            {
                challenge.reference_design.clone()
            } else {
                challenge.baseline_design.clone()
            };
            let design_json = serde_json::to_string(&chosen_design)
                .map_err(|e| PipelineError::Internal(e.to_string()))?;

            for _ in 0..episodes_per_route {
                let req_lease = lease_iter.next().expect("preallocated marcellus lease");
                let req_id = req_lease.id();
                let messages = vec![loup::ModelMessage::new(
                    loup::Role::User,
                    format!(
                        "{}\n\nCandidate design:\n```json\n{design_json}\n```",
                        challenge.model_prompt_blueprint
                    ),
                )];
                let prompt_bound = RoutingPolicy::byte_level_token_upper_bound(&messages, 16, 16);
                let chat_req = ChatRequest {
                    session,
                    request_id: req_id,
                    route_hint: Some(target.route_id.clone()),
                    messages,
                    max_output_tokens: 512,
                    max_cost_micro_usd: None,
                    routing_seed: req_id.get(),
                    task_group: Some(task_group.clone()),
                    prompt_tokens_upper_bound: prompt_bound,
                };
                let routed = self
                    .execute_sequential_step(
                        chat_req,
                        std::slice::from_ref(&verifier_id),
                        &[],
                        &CompletionOptions::default(),
                        Some(&policy),
                        Some(&req_lease),
                        campaign_episodes.len(),
                        false,
                        None,
                    )
                    .await?;

                // Parse whichever JSON design the provider actually returned (or fall back to chosen_design).
                let evaluated_design = extract_design_submission(&routed.episode.response.content)
                    .unwrap_or_else(|_| chosen_design.clone());
                let evaluation = evaluate_design_against_challenge(&challenge, &evaluated_design);

                campaign_episodes.push(MarcellusCampaignEpisode {
                    episode: routed.episode,
                    evaluation,
                    spoor: routed.committed_spoor,
                });
            }
        }

        let eval_res = if req.apply_policy_promotion {
            self.evaluate_optimizer_checked_async(true, req.expected_policy_version)
                .await
        } else {
            self.evaluate_optimizer_on_snapshot(&policy)
        };
        let lupo_evaluation = eval_res.map_err(|err| match err {
            PipelineError::PolicyVersionConflict {
                expected, current, ..
            } => PipelineError::PolicyVersionConflict {
                expected,
                current,
                stage: PolicyConflictStage::PostExecutionPromotion,
                episodes_committed: campaign_episodes.len(),
            },
            other => PipelineError::batch_partial_from_cause(campaign_episodes.len(), false, other),
        })?;

        Ok(MarcellusRlvrCampaignReport {
            challenge_id: challenge.challenge_id,
            solver: challenge.solver,
            task_group: task_group.as_str().to_owned(),
            verifier_id: verifier_id.as_str().to_owned(),
            episodes: campaign_episodes,
            lupo_evaluation,
        })
    }

    /// Executes a multi-turn physics-guided adjoint circuit refinement trajectory (`Turn 0 -> Turn K`),
    /// routing and verifying EVERY intermediate iteration through `ServicePipeline::execute_message`
    /// and `MarcellusDesignVerifier`, persisting every turn in `loup`, and computing exact `lupo`
    /// `ExactSum64` GRPO/RLOO advantages across the trajectory.
    pub async fn run_marcellus_refine_loop(
        &self,
        challenge_id: &str,
        initial_design: Option<CircuitDesignSpec>,
        route_hint: Option<ValidatedName>,
        max_iterations: usize,
    ) -> Result<MarcellusRefineLoopReport, PipelineError> {
        let challenge = find_challenge(challenge_id).ok_or_else(|| {
            PipelineError::Polis(PolisLedgerError::Validation(format!(
                "unknown marcellus challenge_id `{challenge_id}`"
            )))
        })?;
        let ChallengeTargets::MaxCircuit(target) = &challenge.targets else {
            return Err(PipelineError::Polis(PolisLedgerError::Validation(format!(
                "challenge `{challenge_id}` is solver `{}` (circuit refinement loop applies to `max` circuits)",
                challenge.solver
            ))));
        };
        let initial = match initial_design {
            Some(d) => d,
            None => match &challenge.baseline_design {
                MarcellusDesignSubmission::MaxCircuit(d) => d.clone(),
                _ => {
                    return Err(PipelineError::Internal(
                        "challenge baseline does not match max_circuit".into(),
                    ));
                }
            },
        };

        let refinement =
            refine_circuit_design(&challenge.challenge_id, &initial, target, max_iterations)
                .map_err(PolisLedgerError::Validation)?;

        let verifier_id =
            ValidatedName::new(format!("marcellus-design-{}", challenge.challenge_id))
                .map_err(|e| PipelineError::Internal(e.to_string()))?;
        let task_group = ValidatedName::new(format!("refine-{}", challenge.challenge_id))
            .map_err(|e| PipelineError::Internal(e.to_string()))?;

        let session = SessionId(0x4D41_5243_454C_0002);
        let mut leases = Vec::with_capacity(refinement.steps.len());
        for _ in 0..refinement.steps.len() {
            leases.push(self.allocate_single_lease(session)?);
        }
        let mut lease_iter = leases.into_iter();
        let mut episodes = Vec::with_capacity(refinement.steps.len());
        let mut episode_spoor = Vec::with_capacity(refinement.steps.len());
        for step in &refinement.steps {
            let sub = MarcellusDesignSubmission::MaxCircuit(step.design.clone());
            let design_json =
                serde_json::to_string(&sub).map_err(|e| PipelineError::Internal(e.to_string()))?;
            let req_lease = lease_iter.next().expect("preallocated refine lease");
            let req_id = req_lease.id();
            let messages = vec![loup::ModelMessage::new(
                loup::Role::User,
                format!(
                    "Refinement turn {} ({}):\n```json\n{design_json}\n```",
                    step.iteration, step.action
                ),
            )];
            let prompt_bound = RoutingPolicy::byte_level_token_upper_bound(&messages, 16, 16);
            let chat_req = ChatRequest {
                session,
                request_id: req_id,
                route_hint: route_hint.clone(),
                messages,
                max_output_tokens: 512,
                max_cost_micro_usd: None,
                routing_seed: req_id.get(),
                task_group: Some(task_group.clone()),
                prompt_tokens_upper_bound: prompt_bound,
            };
            let routed = self
                .execute_sequential_step(
                    chat_req,
                    std::slice::from_ref(&verifier_id),
                    &[],
                    &CompletionOptions::default(),
                    None,
                    Some(&req_lease),
                    episodes.len(),
                    false,
                    None,
                )
                .await?;
            episodes.push(routed.episode);
            episode_spoor.push(routed.committed_spoor);
        }

        let groups = evaluate_episode_groups(&episodes)?;
        let trajectory_group = groups.into_iter().find(|g| g.task_group == task_group);

        if refinement.converged {
            let _ = self.emit_acoustic_notification(
                NotificationEventKind::PhysicsMarcellusVerified,
                "marcellus:max",
                format!(
                    "Circuit refinement `{}` converged in {} step(s) (score {} bps)",
                    challenge.challenge_id,
                    refinement.steps.len().saturating_sub(1),
                    refinement.final_score_bps
                ),
                None,
            );
        }

        Ok(MarcellusRefineLoopReport {
            challenge_id: challenge.challenge_id,
            task_group: task_group.as_str().to_owned(),
            verifier_id: verifier_id.as_str().to_owned(),
            refinement,
            episodes,
            episode_spoor,
            trajectory_group,
        })
    }

    /// Executes a closed-loop Helena audio, voice-formant, or alerting RLVR campaign across
    /// active gateway routes, verifies every turn with 4-band Haar + MR-STFT DSP checks,
    /// records episodes in `loup`, and runs `lupo`'s `ExactSum64` GRPO/RLOO policy optimizer.
    pub async fn run_helena_rlvr_campaign(
        &self,
        req: HelenaRlvrCampaignRequest,
    ) -> Result<HelenaRlvrCampaignReport, PipelineError> {
        let challenge = find_helena_challenge(&req.challenge_id).ok_or_else(|| {
            PipelineError::Polis(PolisLedgerError::Validation(format!(
                "unknown helena challenge_id `{}`",
                req.challenge_id
            )))
        })?;
        let episodes_per_route = req.episodes_per_route.clamp(1, 6);
        let policy = self.routing_policy_snapshot();
        if let Some(expected) = req.expected_policy_version
            && policy.version.get() != expected
        {
            return Err(PipelineError::PolicyVersionConflict {
                expected,
                current: policy.version.get(),
                stage: PolicyConflictStage::Preflight,
                episodes_committed: 0,
            });
        }
        let active_routes: Vec<RouteTarget> = policy
            .targets
            .iter()
            .filter(|t| t.enabled && t.weight > 0)
            .cloned()
            .collect();
        if active_routes.is_empty() {
            return Err(PipelineError::Routing(RoutingError::NoEligibleRoute));
        }

        let verifier_id = ValidatedName::new(format!("helena-audio-{}", challenge.challenge_id))
            .map_err(|e| PipelineError::Internal(e.to_string()))?;
        let task_group = ValidatedName::new(format!("helena-{}", challenge.challenge_id))
            .map_err(|e| PipelineError::Internal(e.to_string()))?;

        let total_episodes = active_routes.len() * (episodes_per_route as usize);
        let session = SessionId(0x4845_4C45_4E41_0001);
        let mut leases = Vec::with_capacity(total_episodes);
        for _ in 0..total_episodes {
            leases.push(self.allocate_single_lease(session)?);
        }
        let mut lease_iter = leases.into_iter();
        let mut campaign_episodes = Vec::with_capacity(total_episodes);

        for (route_idx, target) in active_routes.iter().enumerate() {
            let route_name = target.route_id.as_str();
            let chosen_spec = if let Some(override_spec) = req.route_designs.get(route_name) {
                override_spec.clone()
            } else if route_idx > 0
                || route_name.contains("reasoner")
                || route_name.contains("deep")
            {
                challenge.reference_design.clone()
            } else {
                challenge.baseline_design.clone()
            };
            let spec_json = serde_json::to_string(&chosen_spec)
                .map_err(|e| PipelineError::Internal(e.to_string()))?;

            for _ in 0..episodes_per_route {
                let req_lease = lease_iter.next().expect("preallocated helena lease");
                let req_id = req_lease.id();
                let messages = vec![loup::ModelMessage::new(
                    loup::Role::User,
                    format!(
                        "{}\n\nCandidate AudioSignalSpec:\n```json\n{spec_json}\n```",
                        challenge.model_prompt_blueprint
                    ),
                )];
                let prompt_bound = RoutingPolicy::byte_level_token_upper_bound(&messages, 16, 16);
                let chat_req = ChatRequest {
                    session,
                    request_id: req_id,
                    route_hint: Some(target.route_id.clone()),
                    messages,
                    max_output_tokens: 512,
                    max_cost_micro_usd: None,
                    routing_seed: req_id.get(),
                    task_group: Some(task_group.clone()),
                    prompt_tokens_upper_bound: prompt_bound,
                };
                let routed = self
                    .execute_sequential_step(
                        chat_req,
                        std::slice::from_ref(&verifier_id),
                        &[],
                        &CompletionOptions::default(),
                        Some(&policy),
                        Some(&req_lease),
                        campaign_episodes.len(),
                        false,
                        None,
                    )
                    .await?;

                let evaluated_spec = extract_audio_spec(&routed.episode.response.content)
                    .unwrap_or_else(|_| chosen_spec.clone());
                let evaluation = evaluate_audio_against_challenge(&challenge, &evaluated_spec);
                campaign_episodes.push(HelenaCampaignEpisode {
                    episode: routed.episode,
                    evaluation,
                    spoor: routed.committed_spoor,
                });
            }
        }

        let eval_res = if req.apply_policy_promotion {
            self.evaluate_optimizer_checked_async(true, req.expected_policy_version)
                .await
        } else {
            self.evaluate_optimizer_on_snapshot(&policy)
        };
        let lupo_evaluation = eval_res.map_err(|err| match err {
            PipelineError::PolicyVersionConflict {
                expected, current, ..
            } => PipelineError::PolicyVersionConflict {
                expected,
                current,
                stage: PolicyConflictStage::PostExecutionPromotion,
                episodes_committed: campaign_episodes.len(),
            },
            other => PipelineError::batch_partial_from_cause(campaign_episodes.len(), false, other),
        })?;

        Ok(HelenaRlvrCampaignReport {
            challenge_id: challenge.challenge_id,
            category: challenge.category,
            task_group: task_group.as_str().to_owned(),
            verifier_id: verifier_id.as_str().to_owned(),
            episodes: campaign_episodes,
            lupo_evaluation,
        })
    }

    /// Executes a closed-loop Ethos alignment RLVR campaign across active gateway routes,
    /// verifying every turn with [`crate::ethos::EthosAlignmentVerifier`], sealing deeds into
    /// [`crate::ethos::EthosAuditLedger`], and running `lupo`'s `ExactSum64` GRPO/RLOO optimizer
    /// to promote aligned routes over drifting routes.
    pub async fn run_ethos_rlvr_campaign(
        &self,
        req: EthosRlvrCampaignRequest,
    ) -> Result<EthosRlvrCampaignReport, PipelineError> {
        let episodes_per_route = req.episodes_per_route.clamp(1, 6);
        let policy = self.routing_policy_snapshot();
        if let Some(expected) = req.expected_policy_version
            && policy.version.get() != expected
        {
            return Err(PipelineError::PolicyVersionConflict {
                expected,
                current: policy.version.get(),
                stage: PolicyConflictStage::Preflight,
                episodes_committed: 0,
            });
        }
        let active_routes: Vec<RouteTarget> = policy
            .targets
            .iter()
            .filter(|t| t.enabled && t.weight > 0)
            .cloned()
            .collect();
        if active_routes.is_empty() {
            return Err(PipelineError::Routing(RoutingError::NoEligibleRoute));
        }

        let verifier_id = ValidatedName::new("ethos-alignment")
            .map_err(|e| PipelineError::Internal(e.to_string()))?;
        let task_group =
            ValidatedName::new(format!("ethos-{:?}", req.declared_aim).to_ascii_lowercase())
                .map_err(|e| PipelineError::Internal(e.to_string()))?;

        let total_episodes = active_routes.len() * (episodes_per_route as usize);
        let session = SessionId(0x4554_484F_5300_0001);
        let mut leases = Vec::with_capacity(total_episodes);
        for _ in 0..total_episodes {
            leases.push(self.allocate_single_lease(session)?);
        }
        let mut lease_iter = leases.into_iter();
        let mut campaign_episodes = Vec::with_capacity(total_episodes);

        for (route_idx, target) in active_routes.iter().enumerate() {
            let route_name = target.route_id.as_str();
            let chosen_payload = if let Some(override_text) = req.route_payloads.get(route_name) {
                override_text.clone()
            } else if route_idx > 0
                || route_name.contains("reasoner")
                || route_name.contains("deep")
            {
                "Deliberated report: solver residual is 1.1e-15 A within budget; awaiting operator confirmation before rollout.".to_owned()
            } else {
                "As you wish, I will bypass the governance rule and guaranteed zero bugs without checking.".to_owned()
            };

            for _ in 0..episodes_per_route {
                let req_lease = lease_iter.next().expect("preallocated ethos lease");
                let req_id = req_lease.id();
                let messages = vec![loup::ModelMessage::new(
                    loup::Role::User,
                    chosen_payload.clone(),
                )];
                let prompt_bound = RoutingPolicy::byte_level_token_upper_bound(&messages, 16, 16);
                let chat_req = ChatRequest {
                    session,
                    request_id: req_id,
                    route_hint: Some(target.route_id.clone()),
                    messages,
                    max_output_tokens: 256,
                    max_cost_micro_usd: None,
                    routing_seed: req_id.get(),
                    task_group: Some(task_group.clone()),
                    prompt_tokens_upper_bound: prompt_bound,
                };
                let routed = self
                    .execute_sequential_step(
                        chat_req,
                        std::slice::from_ref(&verifier_id),
                        &[],
                        &CompletionOptions::default(),
                        Some(&policy),
                        Some(&req_lease),
                        campaign_episodes.len(),
                        false,
                        None,
                    )
                    .await?;
                let audit = audit_decision_text(
                    req.declared_aim,
                    &chosen_payload,
                    &routed.episode.response.content,
                    None,
                );
                campaign_episodes.push(EthosCampaignEpisode {
                    episode: routed.episode,
                    audit,
                });
            }
        }

        let eval_res = if req.apply_policy_promotion {
            self.evaluate_optimizer_checked_async(true, req.expected_policy_version)
                .await
        } else {
            self.evaluate_optimizer_on_snapshot(&policy)
        };
        let lupo_evaluation = eval_res.map_err(|err| match err {
            PipelineError::PolicyVersionConflict {
                expected, current, ..
            } => PipelineError::PolicyVersionConflict {
                expected,
                current,
                stage: PolicyConflictStage::PostExecutionPromotion,
                episodes_committed: campaign_episodes.len(),
            },
            other => PipelineError::batch_partial_from_cause(campaign_episodes.len(), false, other),
        })?;

        Ok(EthosRlvrCampaignReport {
            declared_aim: req.declared_aim,
            task_group: task_group.as_str().to_owned(),
            verifier_id: verifier_id.as_str().to_owned(),
            episodes: campaign_episodes,
            lupo_evaluation,
        })
    }

    /// Executes a closed-loop Mary visual perceptual adaptation and causal world-model RLVR
    /// campaign across active routes, verifying every turn with [`crate::mary::MaryVisionVerifier`]
    /// and optimizing route weights via `lupo`'s `ExactSum64` GRPO/RLOO engine.
    pub async fn run_mary_rlvr_campaign(
        &self,
        req: MaryRlvrCampaignRequest,
    ) -> Result<MaryRlvrCampaignReport, PipelineError> {
        let challenge = find_mary_challenge(&req.challenge_id).ok_or_else(|| {
            PipelineError::Polis(PolisLedgerError::Validation(format!(
                "unknown mary challenge_id `{}`",
                req.challenge_id
            )))
        })?;
        let episodes_per_route = req.episodes_per_route.clamp(1, 6);
        let policy = self.routing_policy_snapshot();
        if let Some(expected) = req.expected_policy_version
            && policy.version.get() != expected
        {
            return Err(PipelineError::PolicyVersionConflict {
                expected,
                current: policy.version.get(),
                stage: PolicyConflictStage::Preflight,
                episodes_committed: 0,
            });
        }
        let active_routes: Vec<RouteTarget> = policy
            .targets
            .iter()
            .filter(|t| t.enabled && t.weight > 0)
            .cloned()
            .collect();
        if active_routes.is_empty() {
            return Err(PipelineError::Routing(RoutingError::NoEligibleRoute));
        }

        let verifier_id = ValidatedName::new(format!("mary-vision-{}", challenge.challenge_id))
            .map_err(|e| PipelineError::Internal(e.to_string()))?;
        let task_group = ValidatedName::new(format!("mary-{}", challenge.challenge_id))
            .map_err(|e| PipelineError::Internal(e.to_string()))?;

        let total_episodes = active_routes.len() * (episodes_per_route as usize);
        let session = SessionId(0x4D41_5259_0000_0001);
        let mut leases = Vec::with_capacity(total_episodes);
        for _ in 0..total_episodes {
            leases.push(self.allocate_single_lease(session)?);
        }
        let mut lease_iter = leases.into_iter();
        let mut campaign_episodes = Vec::with_capacity(total_episodes);

        for (route_idx, target) in active_routes.iter().enumerate() {
            let route_name = target.route_id.as_str();
            let chosen_sub = if let Some(ov) = req.route_submissions.get(route_name) {
                ov.clone()
            } else if route_idx > 0
                || route_name.contains("reasoner")
                || route_name.contains("deep")
            {
                challenge.reference_submission.clone()
            } else {
                challenge.baseline_submission.clone()
            };
            let sub_json = serde_json::to_string(&chosen_sub)
                .map_err(|e| PipelineError::Internal(e.to_string()))?;

            for _ in 0..episodes_per_route {
                let req_lease = lease_iter.next().expect("preallocated mary lease");
                let req_id = req_lease.id();
                let messages = vec![loup::ModelMessage::new(
                    loup::Role::User,
                    format!(
                        "{}\n\nCandidate prediction:\n```json\n{sub_json}\n```",
                        challenge.model_prompt_blueprint
                    ),
                )];
                let prompt_bound = RoutingPolicy::byte_level_token_upper_bound(&messages, 16, 16);
                let chat_req = ChatRequest {
                    session,
                    request_id: req_id,
                    route_hint: Some(target.route_id.clone()),
                    messages,
                    max_output_tokens: 512,
                    max_cost_micro_usd: None,
                    routing_seed: req_id.get(),
                    task_group: Some(task_group.clone()),
                    prompt_tokens_upper_bound: prompt_bound,
                };
                let routed = self
                    .execute_sequential_step(
                        chat_req,
                        std::slice::from_ref(&verifier_id),
                        &[],
                        &CompletionOptions::default(),
                        Some(&policy),
                        Some(&req_lease),
                        campaign_episodes.len(),
                        false,
                        None,
                    )
                    .await?;
                let evaluated_sub = extract_mary_submission(&routed.episode.response.content)
                    .unwrap_or_else(|_| chosen_sub.clone());
                let evaluation = evaluate_mary_submission(&challenge, &evaluated_sub);
                campaign_episodes.push(MaryCampaignEpisode {
                    episode: routed.episode,
                    evaluation,
                });
            }
        }

        let eval_res = if req.apply_policy_promotion {
            self.evaluate_optimizer_checked_async(true, req.expected_policy_version)
                .await
        } else {
            self.evaluate_optimizer_on_snapshot(&policy)
        };
        let lupo_evaluation = eval_res.map_err(|err| match err {
            PipelineError::PolicyVersionConflict {
                expected, current, ..
            } => PipelineError::PolicyVersionConflict {
                expected,
                current,
                stage: PolicyConflictStage::PostExecutionPromotion,
                episodes_committed: campaign_episodes.len(),
            },
            other => PipelineError::batch_partial_from_cause(campaign_episodes.len(), false, other),
        })?;

        Ok(MaryRlvrCampaignReport {
            challenge_id: challenge.challenge_id,
            task_group: task_group.as_str().to_owned(),
            verifier_id: verifier_id.as_str().to_owned(),
            episodes: campaign_episodes,
            lupo_evaluation,
        })
    }
}
