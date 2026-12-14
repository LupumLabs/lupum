//! Versioned WAL payload for committed RLVR episodes.
//!
//! Every `RecordKind::EpisodeRecord` frame appended by [`crate::pipeline::ServicePipeline`]
//! carries one [`EPISODE_FRAME_FORMAT`] JSON document so the bounded in-memory episode cache and
//! `lupo` cohort evidence (`eligible_routes`, `routing_seed`) can be rebuilt after restart.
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
}

/// Episode rebuilt from (or about to be cached alongside) one committed frame.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct CommittedEpisode {
    pub(crate) record: EpisodeRecord,
    pub(crate) eligible_routes: BTreeSet<ValidatedName>,
    pub(crate) routing_seed: u64,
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

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct FrameDto {
    format: String,
    request: RequestSummary,
    episode: Option<EpisodeBodyDto>,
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
        })
    }
}

/// Encodes the frame for `request`, embedding `episode` only if the whole frame fits within
/// `max_record_bytes`. Returns the payload and whether the episode body was embedded.
pub(crate) fn encode_frame(
    request: RequestSummary,
    episode: &PendingEpisode,
    max_record_bytes: usize,
) -> (Vec<u8>, bool) {
    let full = FrameDto {
        format: EPISODE_FRAME_FORMAT.to_owned(),
        request,
        episode: Some(EpisodeBodyDto::of(episode)),
    };
    let bytes = serde_json::to_vec(&full).expect("episode frame serializes");
    if bytes.len() <= max_record_bytes {
        return (bytes, true);
    }
    let elided = FrameDto {
        episode: None,
        ..full
    };
    (
        serde_json::to_vec(&elided).expect("episode frame serializes"),
        false,
    )
}

/// Decodes a committed record into the episode it recorded.
pub(crate) fn decode_frame(
    record: &DurableLogRecord,
) -> Result<CommittedEpisode, FrameDecodeError> {
    if record.kind != RecordKind::EpisodeRecord {
        return Err(FrameDecodeError::NotEpisodeRecord);
    }
    let value: serde_json::Value = serde_json::from_slice(&record.payload)
        .map_err(|err| FrameDecodeError::Malformed(err.to_string()))?;
    match value.get("format") {
        None => return Err(FrameDecodeError::Legacy),
        Some(serde_json::Value::String(format)) if format == EPISODE_FRAME_FORMAT => {}
        Some(other) => return Err(FrameDecodeError::UnknownFormat(other.to_string())),
    }
    let frame: FrameDto = serde_json::from_value(value)
        .map_err(|err| FrameDecodeError::Malformed(err.to_string()))?;
    if frame.request.session != record.session.get()
        || frame.request.request_id != record.request_id.get()
    {
        return Err(FrameDecodeError::IdentityMismatch);
    }
    let body = frame.episode.ok_or(FrameDecodeError::BodyElided)?;
    body.into_pending()?
        .commit(&FrameHeader::from(record), [])
        .ok_or(FrameDecodeError::InvalidField("offset"))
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
}
