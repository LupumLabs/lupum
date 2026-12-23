//! Versioned WAL payload for committed RLVR episodes.
//!
//! Every `RecordKind::EpisodeRecord` frame appended by [`crate::pipeline::ServicePipeline`]
//! carries one [`EPISODE_FRAME_FORMAT`] JSON document so the bounded in-memory episode cache and
//! `lupo` cohort evidence (`eligible_routes`, `routing_seed`) can be rebuilt after restart.
//!
//! Schema lifecycle:
//! - While Lupum is pre-1.0 with no external WAL consumers, [`EPISODE_FRAME_FORMAT`]
//!   (`"lupum.episode.v1"`) is the sole active format tag and optional metadata fields (such as
//!   `spoor`) evolve in-place via `#[serde(default, skip_serializing_if = "Option::is_none")]`.
//! - Earlier `lupum.episode.v1` frames that omit `spoor` remain readable and fail closed
//!   conservatively on deduplicated replay.
//! - Unknown format tags (including future tags like `"lupum.episode.v2"`) fail closed as
//!   [`FrameDecodeError::UnknownFormat`].
//!
//! Invariants:
//! - identity (partition, offset, session, request ID) lives only in the durable record header;
//!   the frame never restates it except inside the legacy request summary, which must agree;
//! - the episode ID is derived from the committed offset ([`episode_id_for_offset`]), so
//!   rehydration reproduces it without a separate counter;
//! - a frame whose episode body would exceed the record bound is written without a body and is
//!   never rehydrated; its request still commits and deduplicates normally.

use std::collections::BTreeSet;
use std::fmt;

use loup::pipeline::{MAX_SCORE_BPS, MIN_SCORE_BPS};
use loup::{
    ChatRequest, ChatResponse, DurableLogRecord, EpisodeId, EpisodeRecord, Offset, PipelineStage,
    PolicyVersion, RecordKind, StageTrace, TokenUsage, ValidatedName, VerifierSignal,
};
use serde::{Deserialize, Serialize};

/// Format tag of the current episode frame schema.
pub(crate) const EPISODE_FRAME_FORMAT: &str = "lupum.episode.v1";

/// Episode IDs are the 1-based commit position: `log_offset + 1`.
pub(crate) fn episode_id_for_offset(offset: Offset) -> Option<EpisodeId> {
    offset.get().checked_add(1).map(EpisodeId)
}

/// Pre-masking `wolves::spoor` provenance captured at episode commit time so deduplicated
/// WAL replays retain the original sensitivity, integrity, and sources even after Wolfgang
/// masks secrets out of the committed response or verifier diagnostics.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EpisodeSpoorProvenance {
    /// Committed `wolves::spoor` trail snapshot captured prior to response masking.
    pub trail: crate::tools::AgentSpoorSnapshot,
    /// Number of strict upward transitions recorded on the trail prior to commit.
    pub rises: u32,
}

/// Episode content fixed before durable commit, plus the routing inputs `lupo` replays.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct PendingEpisode {
    pub(crate) task_group: Option<ValidatedName>,
    pub(crate) policy_version: PolicyVersion,
    pub(crate) route_id: ValidatedName,
    pub(crate) response: ChatResponse,
    pub(crate) cost_micro_usd: u64,
    pub(crate) verifiers: Vec<VerifierSignal>,
    /// Stage traces measured before the durable append.
    pub(crate) stages: Vec<StageTrace>,
    pub(crate) eligible_routes: BTreeSet<ValidatedName>,
    pub(crate) routing_seed: u64,
    pub(crate) spoor: Option<EpisodeSpoorProvenance>,
}

/// Episode rebuilt from (or about to be cached alongside) one committed frame.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct CommittedEpisode {
    pub(crate) record: EpisodeRecord,
    pub(crate) eligible_routes: BTreeSet<ValidatedName>,
    pub(crate) routing_seed: u64,
    pub(crate) spoor: Option<EpisodeSpoorProvenance>,
}

impl PendingEpisode {
    /// Binds pending content to its durable record identity.
    pub(crate) fn commit(
        self,
        header: &FrameHeader,
        post_commit_stages: impl IntoIterator<Item = StageTrace>,
    ) -> Option<CommittedEpisode> {
        let mut stages = self.stages;
        stages.extend(post_commit_stages);
        Some(CommittedEpisode {
            record: EpisodeRecord {
                episode_id: episode_id_for_offset(header.offset)?,
                partition: header.partition,
                log_offset: header.offset,
                session: header.session,
                request_id: header.request_id,
                task_group: self.task_group,
                policy_version: self.policy_version,
                route_id: self.route_id,
                response: self.response,
                cost_micro_usd: self.cost_micro_usd,
                verifiers: self.verifiers,
                stages,
            },
            eligible_routes: self.eligible_routes,
            routing_seed: self.routing_seed,
            spoor: self.spoor,
        })
    }
}

/// Durable identity of one committed record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct FrameHeader {
    pub(crate) partition: loup::PartitionId,
    pub(crate) offset: Offset,
    pub(crate) session: loup::SessionId,
    pub(crate) request_id: loup::RequestId,
}

impl From<&DurableLogRecord> for FrameHeader {
    fn from(record: &DurableLogRecord) -> Self {
        Self {
            partition: record.partition,
            offset: record.offset,
            session: record.session,
            request_id: record.request_id,
        }
    }
}

/// Why a committed record could not be rehydrated into an episode.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum FrameDecodeError {
    /// Record kind is not `EpisodeRecord`.
    NotEpisodeRecord,
    /// Payload predates [`EPISODE_FRAME_FORMAT`] (request summary only).
    Legacy,
    /// Payload names an unsupported frame format.
    UnknownFormat(String),
    /// Frame was committed without an episode body (body exceeded the record bound).
    BodyElided,
    /// Payload is not valid frame JSON.
    Malformed(String),
    /// Summary identity disagrees with the durable record header.
    IdentityMismatch,
    /// A field failed domain validation.
    InvalidField(&'static str),
}

impl fmt::Display for FrameDecodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotEpisodeRecord => f.write_str("record kind is not EpisodeRecord"),
            Self::Legacy => f.write_str("legacy request-summary payload without episode body"),
            Self::UnknownFormat(format) => write!(f, "unsupported episode frame format {format:?}"),
            Self::BodyElided => f.write_str("episode body elided at commit"),
            Self::Malformed(detail) => write!(f, "malformed episode frame: {detail}"),
            Self::IdentityMismatch => {
                f.write_str("episode frame summary disagrees with record header")
            }
            Self::InvalidField(field) => write!(f, "invalid episode frame field {field}"),
        }
    }
}

impl std::error::Error for FrameDecodeError {}

/// Ingress request summary, the whole payload of pre-[`EPISODE_FRAME_FORMAT`] frames; kept
/// verbatim inside every frame for log consumers.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct RequestSummary {
    session: u64,
    request_id: u64,
    route_hint: Option<String>,
    task_group: Option<String>,
    message_count: usize,
    max_output_tokens: u32,
}

impl RequestSummary {
    pub(crate) fn of(req: &ChatRequest) -> Self {
        Self {
            session: req.session.get(),
            request_id: req.request_id.get(),
            route_hint: req.route_hint.as_ref().map(|n| n.as_str().to_owned()),
            task_group: req.task_group.as_ref().map(|n| n.as_str().to_owned()),
            message_count: req.messages.len(),
            max_output_tokens: req.max_output_tokens,
        }
    }
}

fn deserialize_present_nullable<'de, D, T>(deserializer: D) -> Result<Option<Option<T>>, D::Error>
where
    D: serde::Deserializer<'de>,
    T: Deserialize<'de>,
{
    Option::<T>::deserialize(deserializer).map(Some)
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct FrameDto {
    format: String,
    request: RequestSummary,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    verified_pass: Option<bool>,
    /// Outer `Option` distinguishes an omitted `"episode"` key (`None`, rejected in
    /// `decode_raw_frame`) from an explicit `"episode": null` elided frame (`Some(None)`).
    #[serde(default, deserialize_with = "deserialize_present_nullable")]
    episode: Option<Option<EpisodeBodyDto>>,
}

#[derive(Deserialize)]
struct FormatProbe {
    format: serde_json::Value,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct EpisodeBodyDto {
    task_group: Option<String>,
    policy_version: u64,
    route_id: String,
    response: ResponseDto,
    cost_micro_usd: u64,
    verifiers: Vec<VerifierDto>,
    stages: Vec<StageDto>,
    eligible_routes: Vec<String>,
    routing_seed: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    spoor: Option<EpisodeSpoorProvenance>,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ResponseDto {
    provider: String,
    model: String,
    content: String,
    prompt_tokens: u64,
    completion_tokens: u64,
    cached_tokens: u64,
    latency_us: u64,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct VerifierDto {
    verifier_id: String,
    passed: bool,
    score_bps: i32,
    cost_work: u64,
    detail: String,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct StageDto {
    stage: StageName,
    elapsed_us: u64,
    work_units: u64,
    succeeded: bool,
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum StageName {
    Ingress,
    LogAppend,
    Route,
    Execute,
    Verify,
    Record,
    Egress,
}

impl From<PipelineStage> for StageName {
    fn from(stage: PipelineStage) -> Self {
        match stage {
            PipelineStage::Ingress => Self::Ingress,
            PipelineStage::LogAppend => Self::LogAppend,
            PipelineStage::Route => Self::Route,
            PipelineStage::Execute => Self::Execute,
            PipelineStage::Verify => Self::Verify,
            PipelineStage::Record => Self::Record,
            PipelineStage::Egress => Self::Egress,
        }
    }
}

impl From<StageName> for PipelineStage {
    fn from(stage: StageName) -> Self {
        match stage {
            StageName::Ingress => Self::Ingress,
            StageName::LogAppend => Self::LogAppend,
            StageName::Route => Self::Route,
            StageName::Execute => Self::Execute,
            StageName::Verify => Self::Verify,
            StageName::Record => Self::Record,
            StageName::Egress => Self::Egress,
        }
    }
}

impl EpisodeBodyDto {
    fn of(ep: &PendingEpisode) -> Self {
        Self {
            task_group: ep.task_group.as_ref().map(|n| n.as_str().to_owned()),
            policy_version: ep.policy_version.get(),
            route_id: ep.route_id.as_str().to_owned(),
            response: ResponseDto {
                provider: ep.response.provider.as_str().to_owned(),
                model: ep.response.model.as_str().to_owned(),
                content: ep.response.content.clone(),
                prompt_tokens: ep.response.usage.prompt_tokens,
                completion_tokens: ep.response.usage.completion_tokens,
                cached_tokens: ep.response.usage.cached_tokens,
                latency_us: ep.response.latency_us,
            },
            cost_micro_usd: ep.cost_micro_usd,
            verifiers: ep
                .verifiers
                .iter()
                .map(|v| VerifierDto {
                    verifier_id: v.verifier_id.as_str().to_owned(),
                    passed: v.passed,
                    score_bps: v.score_bps(),
                    cost_work: v.cost_work,
                    detail: v.detail.clone(),
                })
                .collect(),
            stages: ep
                .stages
                .iter()
                .map(|s| StageDto {
                    stage: s.stage.into(),
                    elapsed_us: s.elapsed_us,
                    work_units: s.work_units,
                    succeeded: s.succeeded,
                })
                .collect(),
            eligible_routes: ep
                .eligible_routes
                .iter()
                .map(|n| n.as_str().to_owned())
                .collect(),
            routing_seed: ep.routing_seed,
            spoor: ep.spoor.clone(),
        }
    }

    fn into_pending(self) -> Result<PendingEpisode, FrameDecodeError> {
        let name = |raw: String, field: &'static str| {
            ValidatedName::new(raw).map_err(|_| FrameDecodeError::InvalidField(field))
        };
        let verifiers = self
            .verifiers
            .into_iter()
            .map(|v| {
                if !(MIN_SCORE_BPS..=MAX_SCORE_BPS).contains(&v.score_bps) {
                    return Err(FrameDecodeError::InvalidField("verifiers.score_bps"));
                }
                Ok(VerifierSignal::new(
                    name(v.verifier_id, "verifiers.verifier_id")?,
                    v.passed,
                    v.score_bps,
                    v.cost_work,
                    v.detail,
                ))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let eligible_routes = self
            .eligible_routes
            .into_iter()
            .map(|raw| name(raw, "eligible_routes"))
            .collect::<Result<BTreeSet<_>, _>>()?;
        if let Some(ref prov) = self.spoor
            && prov.trail.to_spoor().is_none()
        {
            return Err(FrameDecodeError::InvalidField("spoor.trail.sources"));
        }
        Ok(PendingEpisode {
            task_group: self
                .task_group
                .map(|raw| name(raw, "task_group"))
                .transpose()?,
            policy_version: PolicyVersion(self.policy_version),
            route_id: name(self.route_id, "route_id")?,
            response: ChatResponse {
                provider: name(self.response.provider, "response.provider")?,
                model: name(self.response.model, "response.model")?,
                content: self.response.content,
                usage: TokenUsage {
                    prompt_tokens: self.response.prompt_tokens,
                    completion_tokens: self.response.completion_tokens,
                    cached_tokens: self.response.cached_tokens,
                },
                latency_us: self.response.latency_us,
            },
            cost_micro_usd: self.cost_micro_usd,
            verifiers,
            stages: self
                .stages
                .into_iter()
                .map(|s| StageTrace {
                    stage: s.stage.into(),
                    elapsed_us: s.elapsed_us,
                    work_units: s.work_units,
                    succeeded: s.succeeded,
                })
                .collect(),
            eligible_routes,
            routing_seed: self.routing_seed,
            spoor: self.spoor,
        })
    }
}

/// Canonical verification pass predicate matching `loup::EpisodeRecord::all_verifiers_passed`.
///
/// An episode with zero verifiers is unverified and MUST NOT count as passing.
#[inline]
pub(crate) fn verifiers_all_passed(verifiers: &[VerifierSignal]) -> bool {
    !verifiers.is_empty() && verifiers.iter().all(|v| v.passed)
}

/// Outcome of inspecting a durable log record for verified-pass metric accounting.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DecodedVerifiedPass {
    /// Non-episode record or episode whose verification pass bit is definitively known.
    Known(bool),
    /// Recognized historical episode frame (legacy pre-`lupum.episode.v1` request summary or
    /// pre-v0.1.2 body-elided `lupum.episode.v1` frame lacking the `verified_pass` header).
    /// Verification outcome is unavailable; callers advance past the record conservatively
    /// without counting a pass.
    HistoricalUnknown,
}

/// Encodes the frame for `request`, embedding `episode` only if the whole frame fits within
/// `max_record_bytes`. Returns the payload and whether the episode body was embedded.
///
/// Full frames emit `lupum.episode.v1` with optional `spoor` provenance when present (omitting
/// `verified_pass`). Only body-elided frames persist the explicit `verified_pass` summary bit.
pub(crate) fn encode_frame(
    request: RequestSummary,
    episode: &PendingEpisode,
    max_record_bytes: usize,
) -> (Vec<u8>, bool) {
    let full = FrameDto {
        format: EPISODE_FRAME_FORMAT.to_owned(),
        request: request.clone(),
        verified_pass: None,
        episode: Some(Some(EpisodeBodyDto::of(episode))),
    };
    let full_bytes = serde_json::to_vec(&full).expect("episode frame serializes");
    if full_bytes.len() <= max_record_bytes {
        return (full_bytes, true);
    }
    let elided_with_pass = FrameDto {
        format: EPISODE_FRAME_FORMAT.to_owned(),
        request,
        verified_pass: Some(verifiers_all_passed(&episode.verifiers)),
        episode: Some(None),
    };
    let elided_bytes = serde_json::to_vec(&elided_with_pass).expect("episode frame serializes");
    if elided_bytes.len() <= max_record_bytes {
        return (elided_bytes, false);
    }
    // Tight `max_record_bytes` boundary that fits the historical body-elided header without
    // `verified_pass`: fall back cleanly so oversized episodes still commit and deduplicate.
    let legacy_elided = FrameDto {
        verified_pass: None,
        ..elided_with_pass
    };
    (
        serde_json::to_vec(&legacy_elided).expect("episode frame serializes"),
        false,
    )
}

enum RawDecodedFrame {
    V1(Box<FrameDto>),
    Legacy,
}

fn decode_raw_frame(record: &DurableLogRecord) -> Result<RawDecodedFrame, FrameDecodeError> {
    match serde_json::from_slice::<FrameDto>(&record.payload) {
        Ok(frame) if frame.format == EPISODE_FRAME_FORMAT => {
            if frame.request.session != record.session.get()
                || frame.request.request_id != record.request_id.get()
            {
                return Err(FrameDecodeError::IdentityMismatch);
            }
            if frame.episode.is_none() {
                return Err(FrameDecodeError::Malformed(
                    "missing field `episode`".to_owned(),
                ));
            }
            Ok(RawDecodedFrame::V1(Box::new(frame)))
        }
        Ok(frame) => Err(FrameDecodeError::UnknownFormat(frame.format)),
        Err(err) => {
            if let Ok(summary) = serde_json::from_slice::<RequestSummary>(&record.payload) {
                if summary.session != record.session.get()
                    || summary.request_id != record.request_id.get()
                {
                    return Err(FrameDecodeError::IdentityMismatch);
                }
                return Ok(RawDecodedFrame::Legacy);
            }
            if let Ok(probe) = serde_json::from_slice::<FormatProbe>(&record.payload) {
                match probe.format {
                    serde_json::Value::String(ref fmt) if fmt == EPISODE_FRAME_FORMAT => {}
                    other => return Err(FrameDecodeError::UnknownFormat(other.to_string())),
                }
            }
            Err(FrameDecodeError::Malformed(err.to_string()))
        }
    }
}

/// Decodes only the verified-pass outcome for a committed record, distinguishing:
/// - known outcomes (full frames, modern body-elided frames, and non-episode records),
/// - recognized historical frames lacking verification evidence ([`DecodedVerifiedPass::HistoricalUnknown`]),
/// - corrupt, duplicate-keyed, missing-episode, identity-mismatched, or unsupported-format frames (explicit `Err`).
pub(crate) fn decode_verified_pass(
    record: &DurableLogRecord,
) -> Result<DecodedVerifiedPass, FrameDecodeError> {
    if record.kind != RecordKind::EpisodeRecord {
        return Ok(DecodedVerifiedPass::Known(false));
    }
    match decode_raw_frame(record)? {
        RawDecodedFrame::Legacy => Ok(DecodedVerifiedPass::HistoricalUnknown),
        RawDecodedFrame::V1(frame) => {
            let episode = frame
                .episode
                .ok_or_else(|| FrameDecodeError::Malformed("missing field `episode`".to_owned()))?;
            if let Some(body) = episode {
                let pending = body.into_pending()?;
                return Ok(DecodedVerifiedPass::Known(verifiers_all_passed(
                    &pending.verifiers,
                )));
            }
            match frame.verified_pass {
                Some(passed) => Ok(DecodedVerifiedPass::Known(passed)),
                None => Ok(DecodedVerifiedPass::HistoricalUnknown),
            }
        }
    }
}

/// Decodes a committed record into the episode it recorded.
pub(crate) fn decode_frame(
    record: &DurableLogRecord,
) -> Result<CommittedEpisode, FrameDecodeError> {
    if record.kind != RecordKind::EpisodeRecord {
        return Err(FrameDecodeError::NotEpisodeRecord);
    }
    match decode_raw_frame(record)? {
        RawDecodedFrame::Legacy => Err(FrameDecodeError::Legacy),
        RawDecodedFrame::V1(frame) => {
            let body = frame
                .episode
                .ok_or_else(|| FrameDecodeError::Malformed("missing field `episode`".to_owned()))?
                .ok_or(FrameDecodeError::BodyElided)?;
            body.into_pending()?
                .commit(&FrameHeader::from(record), [])
                .ok_or(FrameDecodeError::InvalidField("offset"))
        }
    }
}

#[cfg(test)]
mod tests {
    use loup::{Epoch, ModelMessage, PartitionId, RequestId, Role, SessionId};
    use proptest::prelude::*;

    use super::*;

    fn name(raw: &str) -> ValidatedName {
        ValidatedName::new(raw).unwrap()
    }

    fn request(session: u64, request_id: u64) -> ChatRequest {
        ChatRequest {
            session: SessionId(session),
            request_id: RequestId(request_id),
            route_hint: None,
            task_group: Some(name("g1")),
            messages: vec![ModelMessage {
                role: Role::User,
                content: "hello".into(),
            }],
            max_output_tokens: 64,
            prompt_tokens_upper_bound: None,
            max_cost_micro_usd: None,
            routing_seed: 7,
        }
    }

    fn pending(content: String, scores: &[(bool, i32)], seed: u64) -> PendingEpisode {
        PendingEpisode {
            task_group: Some(name("g1")),
            policy_version: PolicyVersion(3),
            route_id: name("fast"),
            response: ChatResponse {
                provider: name("local"),
                model: name("m1"),
                content,
                usage: TokenUsage {
                    prompt_tokens: 11,
                    completion_tokens: 22,
                    cached_tokens: 3,
                },
                latency_us: 99,
            },
            cost_micro_usd: 42,
            verifiers: scores
                .iter()
                .enumerate()
                .map(|(i, &(passed, bps))| {
                    VerifierSignal::new(name(&format!("v{i}")), passed, bps, 1, "detail")
                })
                .collect(),
            stages: vec![StageTrace {
                stage: PipelineStage::Verify,
                elapsed_us: 5,
                work_units: 2,
                succeeded: true,
            }],
            eligible_routes: [name("deep"), name("fast")].into_iter().collect(),
            routing_seed: seed,
            spoor: None,
        }
    }

    fn record(offset: u64, req: &ChatRequest, payload: Vec<u8>) -> DurableLogRecord {
        DurableLogRecord {
            partition: PartitionId(0),
            offset: Offset(offset),
            epoch: Epoch(1),
            session: req.session,
            request_id: req.request_id,
            kind: RecordKind::EpisodeRecord,
            workspace_cas: None,
            payload,
        }
    }

    #[test]
    fn oversized_body_is_elided_and_never_rehydrated() {
        let req = request(1, 1);
        let ep = pending("x".repeat(4_096), &[(true, 10_000)], 0);
        let (payload, embedded) = encode_frame(RequestSummary::of(&req), &ep, 1_024);
        assert!(!embedded);
        assert!(payload.len() <= 1_024);
        assert_eq!(
            decode_frame(&record(0, &req, payload)),
            Err(FrameDecodeError::BodyElided)
        );
    }

    #[test]
    fn legacy_unknown_and_mismatched_frames_are_rejected() {
        let req = request(5, 9);
        let legacy = serde_json::to_vec(&RequestSummary::of(&req)).unwrap();
        assert_eq!(
            decode_frame(&record(0, &req, legacy)),
            Err(FrameDecodeError::Legacy)
        );
        let future = br#"{"format":"lupum.episode.v2"}"#.to_vec();
        assert!(matches!(
            decode_frame(&record(0, &req, future)),
            Err(FrameDecodeError::UnknownFormat(_))
        ));
        let (payload, _) = encode_frame(
            RequestSummary::of(&req),
            &pending("ok".into(), &[], 1),
            usize::MAX,
        );
        let other = request(5, 10);
        assert_eq!(
            decode_frame(&record(0, &other, payload.clone())),
            Err(FrameDecodeError::IdentityMismatch)
        );
        let mut wrong_kind = record(0, &req, payload);
        wrong_kind.kind = RecordKind::PolicyUpdate;
        assert_eq!(
            decode_frame(&wrong_kind),
            Err(FrameDecodeError::NotEpisodeRecord)
        );
        let bad_name = String::from_utf8(
            encode_frame(
                RequestSummary::of(&req),
                &pending("ok".into(), &[], 1),
                usize::MAX,
            )
            .0,
        )
        .unwrap()
        .replace("\"route_id\":\"fast\"", "\"route_id\":\"\"");
        assert_eq!(
            decode_frame(&record(0, &req, bad_name.into_bytes())),
            Err(FrameDecodeError::InvalidField("route_id"))
        );
    }

    proptest! {
        #[test]
        fn committed_episode_round_trips_through_the_frame(
            offset in 0u64..u64::MAX,
            session in any::<u64>(),
            request_id in any::<u64>(),
            content in ".{0,64}",
            scores in proptest::collection::vec((any::<bool>(), MIN_SCORE_BPS..=MAX_SCORE_BPS), 0..4),
            seed in any::<u64>(),
        ) {
            let req = request(session, request_id);
            let ep = pending(content, &scores, seed);
            let (payload, embedded) = encode_frame(RequestSummary::of(&req), &ep, usize::MAX);
            prop_assert!(embedded);
            let rec = record(offset, &req, payload);
            let expected = ep.commit(&FrameHeader::from(&rec), []).unwrap();
            prop_assert_eq!(decode_frame(&rec), Ok(expected));
        }
    }

    #[test]
    fn elided_frame_preserves_verified_pass_bit_and_rejects_corrupt_payload() {
        let req = request(7, 11);
        let pass_ep = pending("X".repeat(2048), &[(true, 10_000)], 1);
        let (pass_payload, embedded) = encode_frame(RequestSummary::of(&req), &pass_ep, 512);
        assert!(!embedded);
        let pass_rec = record(0, &req, pass_payload);
        assert_eq!(decode_frame(&pass_rec), Err(FrameDecodeError::BodyElided));
        assert_eq!(
            decode_verified_pass(&pass_rec),
            Ok(DecodedVerifiedPass::Known(true))
        );

        let fail_ep = pending("Y".repeat(2048), &[(false, 0)], 2);
        let (fail_payload, embedded) = encode_frame(RequestSummary::of(&req), &fail_ep, 512);
        assert!(!embedded);
        let fail_rec = record(1, &req, fail_payload);
        assert_eq!(
            decode_verified_pass(&fail_rec),
            Ok(DecodedVerifiedPass::Known(false))
        );

        // Zero verifiers MUST NOT count as passing in either full or body-elided frames.
        let unverified_full_ep = pending("ok".into(), &[], 3);
        let (full_unverified_payload, full_embedded) =
            encode_frame(RequestSummary::of(&req), &unverified_full_ep, usize::MAX);
        assert!(full_embedded);
        assert_eq!(
            decode_verified_pass(&record(2, &req, full_unverified_payload)),
            Ok(DecodedVerifiedPass::Known(false))
        );
        let unverified_elided_ep = pending("Z".repeat(2048), &[], 4);
        let (elided_unverified_payload, elided_embedded) =
            encode_frame(RequestSummary::of(&req), &unverified_elided_ep, 512);
        assert!(!elided_embedded);
        assert_eq!(
            decode_verified_pass(&record(3, &req, elided_unverified_payload)),
            Ok(DecodedVerifiedPass::Known(false))
        );

        // Recognized pre-v0.1.2 body-elided v1 frame (no `verified_pass` key) and legacy
        // RequestSummary frame classify as HistoricalUnknown rather than corrupt.
        let pre_change_elided = serde_json::to_vec(&serde_json::json!({
            "format": EPISODE_FRAME_FORMAT,
            "request": RequestSummary::of(&req),
            "episode": null
        }))
        .unwrap();
        assert_eq!(
            decode_verified_pass(&record(4, &req, pre_change_elided)),
            Ok(DecodedVerifiedPass::HistoricalUnknown)
        );
        let legacy_summary = serde_json::to_vec(&RequestSummary::of(&req)).unwrap();
        assert_eq!(
            decode_verified_pass(&record(5, &req, legacy_summary)),
            Ok(DecodedVerifiedPass::HistoricalUnknown)
        );

        // Corrupt JSON, arbitrary objects without format, unknown formats, and identity
        // mismatches fail closed.
        let corrupt_rec = record(6, &req, b"{not-valid-json".to_vec());
        assert!(decode_verified_pass(&corrupt_rec).is_err());
        let bogus_obj = record(7, &req, br#"{"unexpected":true}"#.to_vec());
        assert!(decode_verified_pass(&bogus_obj).is_err());
        let other = request(7, 999);
        let mismatched_legacy = serde_json::to_vec(&RequestSummary::of(&other)).unwrap();
        assert_eq!(
            decode_verified_pass(&record(8, &req, mismatched_legacy)),
            Err(FrameDecodeError::IdentityMismatch)
        );
    }

    #[test]
    fn full_frame_omits_verified_pass_and_enforces_exact_size_boundaries() {
        let req = request(12, 34);
        let ep = pending("exact-boundary-content".into(), &[(true, 10_000)], 7);
        let (full_bytes, embedded) = encode_frame(RequestSummary::of(&req), &ep, usize::MAX);
        assert!(embedded);

        // Full frames omit the redundant `verified_pass` header (derived from `episode.verifiers`).
        let parsed_val: serde_json::Value = serde_json::from_slice(&full_bytes).unwrap();
        assert_eq!(parsed_val["format"], EPISODE_FRAME_FORMAT);
        assert!(
            parsed_val.get("verified_pass").is_none(),
            "full frame must omit redundant verified_pass field: {parsed_val}"
        );
        let decoded = decode_frame(&record(0, &req, full_bytes.clone())).unwrap();
        assert_eq!(decoded.record.session, SessionId(12));

        // Exact size boundary: `max_record_bytes == full_bytes.len()` keeps the full body,
        // while `full_bytes.len() - 1` elides the body and emits `verified_pass: true`.
        let (exact_fit, exact_embedded) =
            encode_frame(RequestSummary::of(&req), &ep, full_bytes.len());
        assert!(exact_embedded);
        assert_eq!(exact_fit, full_bytes);
        assert_eq!(
            decode_verified_pass(&record(0, &req, exact_fit)),
            Ok(DecodedVerifiedPass::Known(true))
        );

        let (elided_bytes, elided_embedded) =
            encode_frame(RequestSummary::of(&req), &ep, full_bytes.len() - 1);
        assert!(!elided_embedded);
        let elided_val: serde_json::Value = serde_json::from_slice(&elided_bytes).unwrap();
        assert_eq!(elided_val["verified_pass"], serde_json::json!(true));
        assert!(elided_val["episode"].is_null());
        assert_eq!(
            decode_verified_pass(&record(1, &req, elided_bytes.clone())),
            Ok(DecodedVerifiedPass::Known(true))
        );

        // Exact elided-with-verified_pass size boundary vs tighter historical elided boundary:
        // when `max_record_bytes == elided_bytes.len()`, `verified_pass` is preserved;
        // when `max_record_bytes == elided_bytes.len() - 1`, encode_frame falls back to the
        // smaller historical elided header (omitting `verified_pass`) so oversized episodes still
        // commit and deduplicate cleanly.
        let (exact_elided, exact_elided_embedded) =
            encode_frame(RequestSummary::of(&req), &ep, elided_bytes.len());
        assert!(!exact_elided_embedded);
        assert_eq!(exact_elided, elided_bytes);

        let (tight_elided, tight_elided_embedded) =
            encode_frame(RequestSummary::of(&req), &ep, elided_bytes.len() - 1);
        assert!(!tight_elided_embedded);
        assert!(
            tight_elided.len() < elided_bytes.len(),
            "tight fallback elided frame ({} B) must fit inside tighter bound ({} B)",
            tight_elided.len(),
            elided_bytes.len() - 1
        );
        let tight_val: serde_json::Value = serde_json::from_slice(&tight_elided).unwrap();
        assert!(tight_val.get("verified_pass").is_none());
        assert!(tight_val["episode"].is_null());
        assert_eq!(
            decode_verified_pass(&record(2, &req, tight_elided)),
            Ok(DecodedVerifiedPass::HistoricalUnknown)
        );
    }

    #[test]
    fn decode_verified_pass_rejects_duplicate_keys_and_missing_episode_field() {
        let req = request(19, 77);
        let req_json = serde_json::to_string(&RequestSummary::of(&req)).unwrap();

        // Duplicate `verified_pass` keys on an elided v1 frame must fail closed rather than
        // letting serde_json::Value silently pick the last key.
        let dup_verified_pass = format!(
            r#"{{"format":"lupum.episode.v1","request":{req_json},"episode":null,"verified_pass":false,"verified_pass":true}}"#
        );
        assert!(
            matches!(
                decode_verified_pass(&record(10, &req, dup_verified_pass.into_bytes())),
                Err(FrameDecodeError::Malformed(_))
            ),
            "duplicate verified_pass key must fail closed"
        );

        // Missing `episode` key on a v1 frame must fail closed instead of treating it as elided.
        let missing_episode =
            format!(r#"{{"format":"lupum.episode.v1","request":{req_json},"verified_pass":true}}"#);
        assert!(
            matches!(
                decode_verified_pass(&record(11, &req, missing_episode.into_bytes())),
                Err(FrameDecodeError::Malformed(_))
            ),
            "v1 frame omitting episode key must fail closed"
        );

        // Duplicate `format` key must also fail closed.
        let dup_format = format!(
            r#"{{"format":"other","format":"lupum.episode.v1","request":{req_json},"episode":null,"verified_pass":true}}"#
        );
        assert!(
            matches!(
                decode_verified_pass(&record(12, &req, dup_format.into_bytes())),
                Err(FrameDecodeError::Malformed(_))
            ),
            "duplicate format key must fail closed"
        );
    }

    #[test]
    fn spoor_provenance_round_trips_in_v1_and_rejects_invalid_sources_or_unknown_fields() {
        let req = request(23, 91);
        let base_ep = pending("plain output".into(), &[(true, 10_000)], 5);
        let (plain_bytes, plain_embedded) =
            encode_frame(RequestSummary::of(&req), &base_ep, usize::MAX);
        assert!(plain_embedded);
        let plain_val: serde_json::Value = serde_json::from_slice(&plain_bytes).unwrap();
        assert_eq!(plain_val["format"], EPISODE_FRAME_FORMAT);
        assert!(plain_val["episode"].get("spoor").is_none());
        let plain_decoded = decode_frame(&record(0, &req, plain_bytes)).unwrap();
        assert!(plain_decoded.spoor.is_none());

        let mut ep = base_ep;
        ep.spoor = Some(EpisodeSpoorProvenance {
            trail: crate::tools::AgentSpoorSnapshot {
                confidentiality: wolves::DataClassification::Restricted,
                integrity: wolves::Integrity::Untrusted,
                sources: vec![1, 42],
            },
            rises: 2,
        });
        let (bytes, embedded) = encode_frame(RequestSummary::of(&req), &ep, usize::MAX);
        assert!(embedded);
        let parsed: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(parsed["format"], EPISODE_FRAME_FORMAT);
        let decoded = decode_frame(&record(0, &req, bytes.clone())).unwrap();
        assert_eq!(decoded.spoor, ep.spoor);
        assert_eq!(
            decode_verified_pass(&record(0, &req, bytes)),
            Ok(DecodedVerifiedPass::Known(true))
        );

        // Unknown fields inside `spoor` or nested `spoor.trail` must fail closed.
        let mut extra_spoor = parsed.clone();
        extra_spoor["episode"]["spoor"]["unexpected"] = serde_json::json!(true);
        assert!(matches!(
            decode_frame(&record(1, &req, serde_json::to_vec(&extra_spoor).unwrap())),
            Err(FrameDecodeError::Malformed(_))
        ));

        let mut extra_trail = parsed.clone();
        extra_trail["episode"]["spoor"]["trail"]["unexpected"] = serde_json::json!(true);
        assert!(matches!(
            decode_frame(&record(2, &req, serde_json::to_vec(&extra_trail).unwrap())),
            Err(FrameDecodeError::Malformed(_))
        ));

        // Retagging a complete provenance-bearing frame as `lupum.episode.v2` must be rejected
        // as UnknownFormat by both full and verified-pass decoders.
        let mut retagged_v2 = parsed.clone();
        retagged_v2["format"] = serde_json::json!("lupum.episode.v2");
        let retagged_bytes = serde_json::to_vec(&retagged_v2).unwrap();
        assert!(matches!(
            decode_frame(&record(3, &req, retagged_bytes.clone())),
            Err(FrameDecodeError::UnknownFormat(_))
        ));
        assert!(matches!(
            decode_verified_pass(&record(3, &req, retagged_bytes)),
            Err(FrameDecodeError::UnknownFormat(_))
        ));

        // Out-of-range source index (>= 128) must fail closed on decode.
        let mut bad_src = parsed;
        bad_src["episode"]["spoor"]["trail"]["sources"] = serde_json::json!([128]);
        let bad_bytes = serde_json::to_vec(&bad_src).unwrap();
        assert_eq!(
            decode_frame(&record(4, &req, bad_bytes)),
            Err(FrameDecodeError::InvalidField("spoor.trail.sources"))
        );
    }
}
