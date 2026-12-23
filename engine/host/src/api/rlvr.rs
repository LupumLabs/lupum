//! Domain RLVR campaign and design-evaluation endpoints: Marcellus, Helena, and Mary.

use std::collections::BTreeMap;

use axum::Json;
use axum::extract::State;
use axum::http::header::{CONTENT_TYPE, ETAG};
use axum::http::{HeaderMap, StatusCode};
use axum::response::{IntoResponse, Response};
use serde::{Deserialize, Serialize};

use super::{
    ApiError, DetailedGroupAdvantageDto, EpisodeDto, GateFindingCounts, GateOutcome, GateVerdict,
    GatedResponse, LupumJson, LupumPath, LupumQuery, POLICY_ETAG_HEADER, PolicyEvaluationDto,
    default_campaign_episodes_per_route, detailed_group_dto, parse_optional_name,
    policy_etag_header, resolve_expected_policy_version,
};
use crate::helena::{
    AcousticNotificationRecord, AlertEventKind, AnalyzedWaveform, AudioRefinementReport,
    AudioSignalSpec, HelenaAudioEvaluation, HelenaChallenge, InteractionChimePreset,
    NotificationEventKind, NotificationSoundProfile, analyze_audio_design,
    builtin_helena_challenges, encode_base64, evaluate_audio_against_challenge,
    find_helena_challenge, refine_audio_design, synthesize_operational_alert,
};
use crate::marcellus::{
    ChallengeTargets, CircuitDesignSpec, CircuitRefinementReport, CircuitTargetSpec,
    MarcellusChallenge, MarcellusDesignEvaluation, MarcellusDesignSubmission, builtin_challenges,
    evaluate_design_with_targets, find_challenge, refine_circuit_design,
};
use crate::mary::{
    AdaptationPhase, CausalTrajectoryStep, CausalWorldState, ColorAdaptationReport,
    InterventionStep, MaryPredictionSubmission, MaryVisionChallenge, MaryVisionEvaluation,
    RgbColor, builtin_mary_challenges, evaluate_color_adaptation, evaluate_mary_submission,
    find_mary_challenge, simulate_causal_world,
};
use crate::pipeline::{
    HelenaRlvrCampaignRequest, MarcellusRlvrCampaignRequest, MaryRlvrCampaignRequest,
    ServicePipeline,
};

#[derive(Debug, Serialize)]
pub(super) struct MarcellusChallengesResponse {
    count: usize,
    challenges: Vec<MarcellusChallenge>,
}

pub(super) async fn get_marcellus_challenges() -> Json<MarcellusChallengesResponse> {
    let challenges = builtin_challenges();
    Json(MarcellusChallengesResponse {
        count: challenges.len(),
        challenges,
    })
}

const fn default_include_wav_base64() -> bool {
    true
}

pub(super) async fn get_marcellus_challenge(
    LupumPath(id): LupumPath<String>,
) -> Result<Json<MarcellusChallenge>, ApiError> {
    find_challenge(&id).map(Json).ok_or_else(|| {
        ApiError::new(
            StatusCode::NOT_FOUND,
            "marcellus_challenge_not_found",
            format!("unknown marcellus challenge `{id}`"),
        )
    })
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PostMarcellusDesignEvaluateRequest {
    #[serde(default)]
    challenge_id: Option<String>,
    #[serde(default)]
    custom_targets: Option<ChallengeTargets>,
    design: MarcellusDesignSubmission,
}

fn marcellus_gate(eval: &MarcellusDesignEvaluation) -> GateVerdict {
    let failed = eval.checks.iter().filter(|c| !c.passed).count();
    let passed_count = eval.checks.len().saturating_sub(failed);
    let outcome = if eval.passed {
        GateOutcome::Pass
    } else {
        GateOutcome::Block
    };
    let summary = if eval.passed {
        format!(
            "Marcellus {} verification passed ({passed_count}/{} checks, {} bps)",
            eval.solver,
            eval.checks.len(),
            eval.score_bps
        )
    } else {
        format!(
            "Marcellus {} verification failed ({failed}/{} checks failed, {} bps)",
            eval.solver,
            eval.checks.len(),
            eval.score_bps
        )
    };
    GateVerdict {
        outcome,
        score_bps: Some(eval.score_bps),
        findings: GateFindingCounts {
            blocker: failed,
            warn: 0,
            info: passed_count,
        },
        digest_sha256: None,
        summary,
    }
}

pub(super) async fn post_marcellus_design_evaluate(
    LupumJson(body): LupumJson<PostMarcellusDesignEvaluateRequest>,
) -> Result<Json<GatedResponse<MarcellusDesignEvaluation>>, ApiError> {
    let eval = if let Some(custom) = &body.custom_targets {
        let label = body
            .challenge_id
            .as_deref()
            .unwrap_or("custom-physics-target");
        evaluate_design_with_targets(label, Some(custom), &body.design)
    } else if let Some(cid) = &body.challenge_id {
        let challenge = find_challenge(cid).ok_or_else(|| {
            ApiError::bad_request(format!("unknown marcellus challenge_id `{cid}`"))
        })?;
        evaluate_design_with_targets(
            &challenge.challenge_id,
            Some(&challenge.targets),
            &body.design,
        )
    } else {
        evaluate_design_with_targets("standalone-conservation-solve", None, &body.design)
    };
    let gate = marcellus_gate(&eval);
    Ok(Json(GatedResponse { gate, body: eval }))
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PostMarcellusDesignRefineRequest {
    #[serde(default)]
    challenge_id: Option<String>,
    #[serde(default)]
    custom_targets: Option<CircuitTargetSpec>,
    design: CircuitDesignSpec,
    #[serde(default = "default_refine_iterations")]
    max_iterations: usize,
}

const fn default_refine_iterations() -> usize {
    10
}

pub(super) async fn post_marcellus_design_refine(
    LupumJson(body): LupumJson<PostMarcellusDesignRefineRequest>,
) -> Result<Json<CircuitRefinementReport>, ApiError> {
    let (label, target) = if let Some(custom) = body.custom_targets {
        (
            body.challenge_id
                .unwrap_or_else(|| "custom-circuit-refine".to_owned()),
            custom,
        )
    } else if let Some(cid) = body.challenge_id {
        let ch = find_challenge(&cid).ok_or_else(|| {
            ApiError::bad_request(format!("unknown marcellus challenge_id `{cid}`"))
        })?;
        let ChallengeTargets::MaxCircuit(ct) = ch.targets else {
            return Err(ApiError::bad_request(format!(
                "challenge `{cid}` is not a `max` circuit challenge"
            )));
        };
        (ch.challenge_id, ct)
    } else {
        return Err(ApiError::bad_request(
            "provide either challenge_id or custom_targets for circuit refinement",
        ));
    };
    let report = refine_circuit_design(&label, &body.design, &target, body.max_iterations)
        .map_err(ApiError::bad_request)?;
    Ok(Json(report))
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PostMarcellusRlvrRefineLoopRequest {
    challenge_id: String,
    #[serde(default)]
    initial_design: Option<CircuitDesignSpec>,
    #[serde(default)]
    route_hint: Option<String>,
    #[serde(default = "default_refine_iterations")]
    max_iterations: usize,
}

#[derive(Debug, Serialize)]
pub(super) struct PostMarcellusRlvrRefineLoopResponse {
    challenge_id: String,
    task_group: String,
    verifier_id: String,
    refinement: CircuitRefinementReport,
    episodes: Vec<EpisodeDto>,
    trajectory_group: Option<DetailedGroupAdvantageDto>,
}

pub(super) async fn post_marcellus_rlvr_refine_loop(
    State(pipeline): State<ServicePipeline>,
    LupumJson(body): LupumJson<PostMarcellusRlvrRefineLoopRequest>,
) -> Result<Json<PostMarcellusRlvrRefineLoopResponse>, ApiError> {
    let route_hint = parse_optional_name(body.route_hint)?;
    let report = pipeline
        .run_marcellus_refine_loop(
            &body.challenge_id,
            body.initial_design,
            route_hint,
            body.max_iterations,
        )
        .await?;
    Ok(Json(PostMarcellusRlvrRefineLoopResponse {
        challenge_id: report.challenge_id,
        task_group: report.task_group,
        verifier_id: report.verifier_id,
        refinement: report.refinement,
        episodes: report
            .episodes
            .iter()
            .zip(report.episode_spoor.iter())
            .map(|(ep, spoor)| EpisodeDto::from_with_spoor(&pipeline, ep, spoor.as_ref()))
            .collect(),
        trajectory_group: report.trajectory_group.map(detailed_group_dto),
    }))
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PostMarcellusRlvrRunRequest {
    challenge_id: String,
    #[serde(default = "default_campaign_episodes_per_route")]
    episodes_per_route: u32,
    #[serde(default)]
    apply_policy_promotion: bool,
    #[serde(default)]
    route_designs: BTreeMap<String, MarcellusDesignSubmission>,
    #[serde(default)]
    expected_policy_version: Option<u64>,
}

#[derive(Debug, Serialize)]
pub(super) struct MarcellusCampaignEpisodeDto {
    episode: EpisodeDto,
    evaluation: MarcellusDesignEvaluation,
}

#[derive(Debug, Serialize)]
pub(super) struct PostMarcellusRlvrRunResponse {
    challenge_id: String,
    solver: String,
    task_group: String,
    verifier_id: String,
    episodes: Vec<MarcellusCampaignEpisodeDto>,
    policy_evaluation: PolicyEvaluationDto,
}

pub(super) async fn post_marcellus_rlvr_run(
    State(pipeline): State<ServicePipeline>,
    headers: HeaderMap,
    LupumJson(body): LupumJson<PostMarcellusRlvrRunRequest>,
) -> Result<impl IntoResponse, ApiError> {
    let expected_policy_version =
        resolve_expected_policy_version(&headers, body.expected_policy_version)?;
    if body.episodes_per_route == 0 || body.episodes_per_route > 6 {
        return Err(ApiError::bad_request("episodes_per_route must be in 1..=6"));
    }
    let report = pipeline
        .run_marcellus_rlvr_campaign(MarcellusRlvrCampaignRequest {
            challenge_id: body.challenge_id,
            episodes_per_route: body.episodes_per_route,
            apply_policy_promotion: body.apply_policy_promotion,
            route_designs: body.route_designs,
            expected_policy_version,
        })
        .await?;

    let policy_evaluation = PolicyEvaluationDto::from(report.lupo_evaluation);
    let etag = policy_etag_header(policy_evaluation.active_policy_version);

    Ok((
        [(ETAG, etag.clone()), (POLICY_ETAG_HEADER, etag)],
        Json(PostMarcellusRlvrRunResponse {
            challenge_id: report.challenge_id,
            solver: report.solver,
            task_group: report.task_group,
            verifier_id: report.verifier_id,
            episodes: report
                .episodes
                .into_iter()
                .map(|e| MarcellusCampaignEpisodeDto {
                    episode: EpisodeDto::from_with_spoor(&pipeline, &e.episode, e.spoor.as_ref()),
                    evaluation: e.evaluation,
                })
                .collect(),
            policy_evaluation,
        }),
    ))
}

#[derive(Debug, Serialize)]
pub(super) struct HelenaChallengesResponse {
    count: usize,
    challenges: Vec<HelenaChallenge>,
}

pub(super) async fn get_helena_challenges() -> Json<HelenaChallengesResponse> {
    let challenges = builtin_helena_challenges();
    Json(HelenaChallengesResponse {
        count: challenges.len(),
        challenges,
    })
}

pub(super) async fn get_helena_challenge(
    LupumPath(id): LupumPath<String>,
) -> Result<Json<HelenaChallenge>, ApiError> {
    find_helena_challenge(&id).map(Json).ok_or_else(|| {
        ApiError::new(
            StatusCode::NOT_FOUND,
            "helena_challenge_not_found",
            format!("unknown helena challenge `{id}`"),
        )
    })
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PostHelenaDesignEvaluateRequest {
    challenge_id: String,
    design: AudioSignalSpec,
    #[serde(default = "default_include_wav_base64")]
    include_wav_base64: bool,
}

#[derive(Debug, Serialize)]
pub(super) struct PostHelenaDesignEvaluateResponse {
    gate: GateVerdict,
    evaluation: HelenaAudioEvaluation,
    #[serde(skip_serializing_if = "Option::is_none")]
    wav_base64: Option<String>,
}

pub(super) async fn post_helena_design_evaluate(
    LupumJson(body): LupumJson<PostHelenaDesignEvaluateRequest>,
) -> Result<Json<PostHelenaDesignEvaluateResponse>, ApiError> {
    let challenge = find_helena_challenge(&body.challenge_id).ok_or_else(|| {
        ApiError::bad_request(format!(
            "unknown helena challenge_id `{}`",
            body.challenge_id
        ))
    })?;
    let evaluation = evaluate_audio_against_challenge(&challenge, &body.design);
    let failed = evaluation.checks.iter().filter(|c| !c.passed).count();
    let passed_count = evaluation.checks.len().saturating_sub(failed);
    let gate = GateVerdict {
        outcome: if evaluation.passed {
            GateOutcome::Pass
        } else {
            GateOutcome::Block
        },
        score_bps: Some(evaluation.score_bps),
        findings: GateFindingCounts {
            blocker: failed,
            warn: 0,
            info: passed_count,
        },
        digest_sha256: None,
        summary: if evaluation.passed {
            format!(
                "Helena DSP verification passed ({passed_count}/{} checks, {} bps)",
                evaluation.checks.len(),
                evaluation.score_bps
            )
        } else {
            format!(
                "Helena DSP verification failed ({failed}/{} checks failed, {} bps)",
                evaluation.checks.len(),
                evaluation.score_bps
            )
        },
    };
    let wav_base64 = if body.include_wav_base64 {
        analyze_audio_design(&body.design, None)
            .ok()
            .map(|(_, _, wav)| encode_base64(&wav))
    } else {
        None
    };
    Ok(Json(PostHelenaDesignEvaluateResponse {
        gate,
        evaluation,
        wav_base64,
    }))
}

pub(super) async fn post_helena_design_wav(
    LupumJson(spec): LupumJson<AudioSignalSpec>,
) -> Result<Response, ApiError> {
    let (_, _, wav_bytes) = analyze_audio_design(&spec, None).map_err(ApiError::bad_request)?;
    Ok((StatusCode::OK, [(CONTENT_TYPE, "audio/wav")], wav_bytes).into_response())
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PostHelenaDesignRefineRequest {
    challenge_id: String,
    design: AudioSignalSpec,
    #[serde(default = "default_helena_refine_iters")]
    max_iterations: usize,
    #[serde(default = "default_include_wav_base64")]
    include_wav_base64: bool,
}

const fn default_helena_refine_iters() -> usize {
    6
}

#[derive(Debug, Serialize)]
pub(super) struct PostHelenaDesignRefineResponse {
    report: AudioRefinementReport,
    #[serde(skip_serializing_if = "Option::is_none")]
    final_wav_base64: Option<String>,
}

pub(super) async fn post_helena_design_refine(
    LupumJson(body): LupumJson<PostHelenaDesignRefineRequest>,
) -> Result<Json<PostHelenaDesignRefineResponse>, ApiError> {
    let challenge = find_helena_challenge(&body.challenge_id).ok_or_else(|| {
        ApiError::bad_request(format!(
            "unknown helena challenge_id `{}`",
            body.challenge_id
        ))
    })?;
    let report = refine_audio_design(&challenge, &body.design, body.max_iterations)
        .map_err(ApiError::bad_request)?;
    let final_wav_base64 = if body.include_wav_base64 {
        analyze_audio_design(&report.final_design, None)
            .ok()
            .map(|(_, _, wav)| encode_base64(&wav))
    } else {
        None
    };
    Ok(Json(PostHelenaDesignRefineResponse {
        report,
        final_wav_base64,
    }))
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PostHelenaAlertRequest {
    event_kind: AlertEventKind,
    #[serde(default = "default_include_wav_base64")]
    include_wav_base64: bool,
}

#[derive(Debug, Serialize)]
pub(super) struct PostHelenaAlertResponse {
    event_kind: AlertEventKind,
    summary: String,
    design: AudioSignalSpec,
    analyzed: AnalyzedWaveform,
    #[serde(skip_serializing_if = "Option::is_none")]
    wav_base64: Option<String>,
}

pub(super) async fn post_helena_alert_synthesize(
    LupumJson(body): LupumJson<PostHelenaAlertRequest>,
) -> Result<Json<PostHelenaAlertResponse>, ApiError> {
    let out = synthesize_operational_alert(body.event_kind).map_err(ApiError::bad_request)?;
    Ok(Json(PostHelenaAlertResponse {
        event_kind: out.event_kind,
        summary: out.summary,
        design: out.design,
        analyzed: out.analyzed,
        wav_base64: body.include_wav_base64.then_some(out.wav_base64),
    }))
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PostHelenaRlvrRunRequest {
    challenge_id: String,
    #[serde(default = "default_campaign_episodes_per_route")]
    episodes_per_route: u32,
    #[serde(default)]
    apply_policy_promotion: bool,
    #[serde(default)]
    route_designs: BTreeMap<String, AudioSignalSpec>,
    #[serde(default)]
    expected_policy_version: Option<u64>,
}

#[derive(Debug, Serialize)]
pub(super) struct HelenaCampaignEpisodeDto {
    episode: EpisodeDto,
    evaluation: HelenaAudioEvaluation,
}

#[derive(Debug, Serialize)]
pub(super) struct PostHelenaRlvrRunResponse {
    challenge_id: String,
    category: String,
    task_group: String,
    verifier_id: String,
    episodes: Vec<HelenaCampaignEpisodeDto>,
    policy_evaluation: PolicyEvaluationDto,
}

pub(super) async fn post_helena_rlvr_run(
    State(pipeline): State<ServicePipeline>,
    headers: HeaderMap,
    LupumJson(body): LupumJson<PostHelenaRlvrRunRequest>,
) -> Result<impl IntoResponse, ApiError> {
    let expected_policy_version =
        resolve_expected_policy_version(&headers, body.expected_policy_version)?;
    if body.episodes_per_route == 0 || body.episodes_per_route > 6 {
        return Err(ApiError::bad_request("episodes_per_route must be in 1..=6"));
    }
    let report = pipeline
        .run_helena_rlvr_campaign(HelenaRlvrCampaignRequest {
            challenge_id: body.challenge_id,
            episodes_per_route: body.episodes_per_route,
            apply_policy_promotion: body.apply_policy_promotion,
            route_designs: body.route_designs,
            expected_policy_version,
        })
        .await?;

    let policy_evaluation = PolicyEvaluationDto::from(report.lupo_evaluation);
    let etag = policy_etag_header(policy_evaluation.active_policy_version);

    Ok((
        [(ETAG, etag.clone()), (POLICY_ETAG_HEADER, etag)],
        Json(PostHelenaRlvrRunResponse {
            challenge_id: report.challenge_id,
            category: report.category,
            task_group: report.task_group,
            verifier_id: report.verifier_id,
            episodes: report
                .episodes
                .into_iter()
                .map(|e| HelenaCampaignEpisodeDto {
                    episode: EpisodeDto::from_with_spoor(&pipeline, &e.episode, e.spoor.as_ref()),
                    evaluation: e.evaluation,
                })
                .collect(),
            policy_evaluation,
        }),
    ))
}
#[derive(Debug, Deserialize)]
pub(super) struct NotificationsQuery {
    #[serde(default = "default_notifications_limit")]
    limit: usize,
}

const fn default_notifications_limit() -> usize {
    32
}

#[derive(Debug, Serialize)]
pub(super) struct InteractionChimePresetDto {
    preset: InteractionChimePreset,
    label: &'static str,
    sound: AudioSignalSpec,
}

#[derive(Debug, Serialize)]
pub(super) struct HelenaNotificationsResponse {
    profiles: Vec<NotificationSoundProfile>,
    interaction_presets: Vec<InteractionChimePresetDto>,
    history: Vec<AcousticNotificationRecord>,
}

pub(super) async fn get_helena_notifications(
    State(pipeline): State<ServicePipeline>,
    LupumQuery(query): LupumQuery<NotificationsQuery>,
) -> Json<HelenaNotificationsResponse> {
    let interaction_presets = vec![
        InteractionChimePresetDto {
            preset: InteractionChimePreset::WarmMarimbaChime,
            label: "Warm Marimba Chime (C5-G5 fifth)",
            sound: InteractionChimePreset::WarmMarimbaChime.into_spec(),
        },
        InteractionChimePresetDto {
            preset: InteractionChimePreset::SoftVoiceHum,
            label: "Soft Voice Hum (G3 formant + G4)",
            sound: InteractionChimePreset::SoftVoiceHum.into_spec(),
        },
        InteractionChimePresetDto {
            preset: InteractionChimePreset::GentleBellDuo,
            label: "Gentle Bell Duo (D5-A5-D6)",
            sound: InteractionChimePreset::GentleBellDuo.into_spec(),
        },
    ];
    Json(HelenaNotificationsResponse {
        profiles: pipeline.helena_notification_profiles(),
        interaction_presets,
        history: pipeline.helena_notifications(query.limit.clamp(1, 128)),
    })
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PostHelenaNotificationProfileRequest {
    kind: NotificationEventKind,
    #[serde(default)]
    label: Option<String>,
    #[serde(default)]
    preset: Option<InteractionChimePreset>,
    #[serde(default)]
    sound: Option<AudioSignalSpec>,
}

#[derive(Debug, Serialize)]
pub(super) struct PostHelenaNotificationProfileResponse {
    profile: NotificationSoundProfile,
    analyzed: AnalyzedWaveform,
    wav_base64: String,
}

pub(super) async fn post_helena_notification_profile(
    State(pipeline): State<ServicePipeline>,
    LupumJson(req): LupumJson<PostHelenaNotificationProfileRequest>,
) -> Result<Json<PostHelenaNotificationProfileResponse>, ApiError> {
    let sound = match (req.sound, req.preset) {
        (Some(custom), _) => custom,
        (None, Some(preset)) => preset.into_spec(),
        (None, None) => {
            return Err(ApiError::bad_request(
                "provide either `sound` (AudioSignalSpec) or `preset` (warm_marimba_chime | soft_voice_hum | gentle_bell_duo)",
            ));
        }
    };
    let (profile, analyzed, wav_base64) = pipeline
        .helena_update_notification_profile(req.kind, req.label, sound)
        .map_err(ApiError::bad_request)?;
    Ok(Json(PostHelenaNotificationProfileResponse {
        profile,
        analyzed,
        wav_base64,
    }))
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PostHelenaNotifyRequest {
    kind: NotificationEventKind,
    #[serde(default = "default_notify_source")]
    source: String,
    detail: String,
    #[serde(default)]
    preset: Option<InteractionChimePreset>,
    #[serde(default)]
    model_sound: Option<AudioSignalSpec>,
}

fn default_notify_source() -> String {
    String::from("model")
}

pub(super) async fn post_helena_notify(
    State(pipeline): State<ServicePipeline>,
    LupumJson(req): LupumJson<PostHelenaNotifyRequest>,
) -> Result<Json<AcousticNotificationRecord>, ApiError> {
    let override_sound = match (req.model_sound, req.preset) {
        (Some(custom), _) => Some(custom),
        (None, Some(preset)) => Some(preset.into_spec()),
        (None, None) => None,
    };
    let record = pipeline
        .helena_notify(req.kind, req.source, req.detail, override_sound)
        .map_err(ApiError::bad_request)?;
    Ok(Json(record))
}

#[derive(Debug, Serialize)]
pub(super) struct MaryChallengesResponse {
    count: usize,
    challenges: Vec<MaryVisionChallenge>,
}

pub(super) async fn get_mary_challenges() -> Json<MaryChallengesResponse> {
    let challenges = builtin_mary_challenges();
    Json(MaryChallengesResponse {
        count: challenges.len(),
        challenges,
    })
}

pub(super) async fn get_mary_challenge(
    LupumPath(id): LupumPath<String>,
) -> Result<Json<MaryVisionChallenge>, ApiError> {
    find_mary_challenge(&id).map(Json).ok_or_else(|| {
        ApiError::new(
            StatusCode::NOT_FOUND,
            "mary_challenge_not_found",
            format!("unknown mary challenge `{id}`"),
        )
    })
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PostMaryColorAdaptRequest {
    #[serde(default = "default_mary_phase")]
    initial_phase: AdaptationPhase,
    stimulus: RgbColor,
    #[serde(default = "default_mary_steps")]
    steps: u8,
    #[serde(default = "default_circadian_hour")]
    circadian_hour_bin: u8,
}

const fn default_mary_phase() -> AdaptationPhase {
    AdaptationPhase::Bleary
}
const fn default_mary_steps() -> u8 {
    2
}
const fn default_circadian_hour() -> u8 {
    14
}

pub(super) async fn post_mary_color_adapt(
    LupumJson(req): LupumJson<PostMaryColorAdaptRequest>,
) -> Json<ColorAdaptationReport> {
    Json(evaluate_color_adaptation(
        req.initial_phase,
        req.stimulus,
        req.steps,
        req.circadian_hour_bin,
    ))
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PostMaryWorldSimulateRequest {
    initial_state: CausalWorldState,
    #[serde(default)]
    interventions: Vec<InterventionStep>,
}

#[derive(Debug, Serialize)]
pub(super) struct PostMaryWorldSimulateResponse {
    steps: Vec<CausalTrajectoryStep>,
}

pub(super) async fn post_mary_world_simulate(
    LupumJson(req): LupumJson<PostMaryWorldSimulateRequest>,
) -> Result<Json<PostMaryWorldSimulateResponse>, ApiError> {
    let steps = simulate_causal_world(req.initial_state, &req.interventions)
        .map_err(ApiError::bad_request)?;
    Ok(Json(PostMaryWorldSimulateResponse { steps }))
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PostMaryEvaluateRequest {
    challenge_id: String,
    submission: MaryPredictionSubmission,
}

pub(super) async fn post_mary_evaluate(
    LupumJson(req): LupumJson<PostMaryEvaluateRequest>,
) -> Result<Json<GatedResponse<MaryVisionEvaluation>>, ApiError> {
    let challenge = find_mary_challenge(&req.challenge_id).ok_or_else(|| {
        ApiError::bad_request(format!("unknown mary challenge_id `{}`", req.challenge_id))
    })?;
    let eval = evaluate_mary_submission(&challenge, &req.submission);
    let failed = eval.checks.iter().filter(|c| !c.passed).count();
    let passed_count = eval.checks.len().saturating_sub(failed);
    let gate = GateVerdict {
        outcome: if eval.passed {
            GateOutcome::Pass
        } else {
            GateOutcome::Block
        },
        score_bps: Some(eval.score_bps),
        findings: GateFindingCounts {
            blocker: failed,
            warn: 0,
            info: passed_count,
        },
        digest_sha256: None,
        summary: if eval.passed {
            format!(
                "Mary vision evaluation passed ({passed_count}/{} checks, {} bps)",
                eval.checks.len(),
                eval.score_bps
            )
        } else {
            format!(
                "Mary vision evaluation failed ({failed}/{} checks failed, {} bps)",
                eval.checks.len(),
                eval.score_bps
            )
        },
    };
    Ok(Json(GatedResponse { gate, body: eval }))
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PostMaryRlvrRunRequest {
    challenge_id: String,
    #[serde(default = "default_campaign_episodes_per_route")]
    episodes_per_route: u32,
    #[serde(default)]
    route_submissions: BTreeMap<String, MaryPredictionSubmission>,
    #[serde(default)]
    apply_policy_promotion: bool,
    #[serde(default)]
    expected_policy_version: Option<u64>,
}

#[derive(Debug, Serialize)]
pub(super) struct MaryCampaignEpisodeDto {
    episode_id: u64,
    route_id: String,
    model: String,
    verified_pass: bool,
    mean_score_bps: i32,
    evaluation: MaryVisionEvaluation,
}

#[derive(Debug, Serialize)]
pub(super) struct PostMaryRlvrRunResponse {
    challenge_id: String,
    task_group: String,
    verifier_id: String,
    episodes: Vec<MaryCampaignEpisodeDto>,
    policy_evaluation: PolicyEvaluationDto,
}

pub(super) async fn post_mary_rlvr_run(
    State(pipeline): State<ServicePipeline>,
    headers: HeaderMap,
    LupumJson(req): LupumJson<PostMaryRlvrRunRequest>,
) -> Result<impl IntoResponse, ApiError> {
    let expected_policy_version =
        resolve_expected_policy_version(&headers, req.expected_policy_version)?;
    if req.episodes_per_route == 0 || req.episodes_per_route > 6 {
        return Err(ApiError::bad_request("episodes_per_route must be in 1..=6"));
    }
    let report = pipeline
        .run_mary_rlvr_campaign(MaryRlvrCampaignRequest {
            challenge_id: req.challenge_id,
            episodes_per_route: req.episodes_per_route,
            route_submissions: req.route_submissions,
            apply_policy_promotion: req.apply_policy_promotion,
            expected_policy_version,
        })
        .await?;
    let policy_evaluation = PolicyEvaluationDto::from(report.lupo_evaluation);
    let etag = policy_etag_header(policy_evaluation.active_policy_version);
    Ok((
        [(ETAG, etag.clone()), (POLICY_ETAG_HEADER, etag)],
        Json(PostMaryRlvrRunResponse {
            challenge_id: report.challenge_id,
            task_group: report.task_group,
            verifier_id: report.verifier_id,
            episodes: report
                .episodes
                .into_iter()
                .map(|e| MaryCampaignEpisodeDto {
                    episode_id: e.episode.episode_id.get(),
                    route_id: e.episode.route_id.as_str().to_owned(),
                    model: e.episode.response.model.as_str().to_owned(),
                    verified_pass: e.episode.all_verifiers_passed(),
                    mean_score_bps: e.episode.mean_score_bps(),
                    evaluation: e.evaluation,
                })
                .collect(),
            policy_evaluation,
        }),
    ))
}
