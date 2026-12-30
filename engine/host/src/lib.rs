//! The LUPUM HTTP gateway and CLI.
//!
//! The base library re-exports the standalone [`lupum`] framework and
//! [`maximum`] components.
//! Enable `gateway` for the `lupum` CLI, Axum router, provider adapters,
//! storage, and the 0.1.x registry. A library import never opens a listener.

#![cfg_attr(not(feature = "gateway"), no_std)]
#![forbid(unsafe_code)]

pub use lupum;
pub use maximum;

#[cfg(feature = "gateway")]
pub use {beowulf, hce, loopem, loup, lupe, lupo, wolves};

#[cfg(feature = "gateway")]
pub mod api;
#[cfg(feature = "gateway")]
pub mod atlantic;
#[cfg(feature = "gateway")]
pub mod attest;
#[cfg(feature = "gateway")]
pub mod builder;
#[cfg(feature = "gateway")]
pub use maximum::audit::ci_audit;
#[cfg(feature = "gateway")]
pub mod config;
#[cfg(feature = "gateway")]
pub mod diagnostics;
#[cfg(feature = "gateway")]
mod episode_frame;
#[cfg(feature = "gateway")]
pub mod ethos;
#[cfg(feature = "gateway")]
pub mod eval;
#[cfg(feature = "gateway")]
pub mod fabric;
#[cfg(feature = "gateway")]
pub use maximum::finance;
#[cfg(feature = "gateway")]
pub mod helena;
#[cfg(feature = "gateway")]
mod journal;
#[cfg(feature = "gateway")]
pub mod kalos;
#[cfg(feature = "gateway")]
pub mod lupum_plugin;
#[cfg(feature = "gateway")]
pub mod marcellus;
#[cfg(feature = "gateway")]
pub mod mary;
#[cfg(feature = "gateway")]
pub mod mcp;
#[cfg(feature = "gateway")]
pub mod ops;
#[cfg(feature = "gateway")]
pub mod parliament;
#[cfg(feature = "gateway")]
pub mod pipeline;
#[cfg(feature = "gateway")]
pub mod plethos;
#[cfg(feature = "gateway")]
pub mod polis;
#[cfg(feature = "gateway")]
pub mod provider;
#[cfg(feature = "gateway")]
pub mod review;
#[cfg(feature = "gateway")]
pub use maximum::search;
#[cfg(feature = "gateway")]
pub mod storage;
#[cfg(feature = "gateway")]
pub use maximum::tabular;
#[cfg(feature = "gateway")]
pub mod tools;
#[cfg(feature = "gateway")]
pub mod verifier;
#[cfg(feature = "gateway")]
pub mod wolfgang;

#[cfg(feature = "gateway")]
pub use api::build_router;
#[cfg(feature = "gateway")]
pub use atlantic::{
    ActuationState, AtlanticCoordinator, AtlanticFleetSnapshot, BuoyHorizonScore, BuoyReplayReport,
    BuoyReplayRequest, CoastalStationSnapshot, ComplexPair, ResolveInDoubtRequest,
    StationActuateOutcome, StationActuateRequest, StationActuationRecord, StationReconcileOutcome,
    StationReconcileRequest, StokesModeRequest, StokesModeSolution, run_buoy_replay,
    solve_stokes_mode,
};
#[cfg(feature = "gateway")]
pub use attest::{
    AttestSignRequest, AttestVerifyReport, AttestVerifyRequest, AttestationEnvelope,
    MerkleProofStep, SbomComponent, SbomDocument, SbomRequest, generate_sbom, sign_attestation,
    verify_attestation,
};
#[cfg(feature = "gateway")]
pub use builder::{
    AgentBuilder, AutopilotBuilder, EvalBuilder, LupumBuilder, RolloutBuilder, RouteBuilder,
    TurnBuilder,
};
#[cfg(feature = "gateway")]
pub use ci_audit::{
    CiArtifactKind, CiAuditFinding, CiAuditPolicy, CiAuditReport, CiAuditRequest,
    CiFindingSeverity, CiVerdict, MAX_CI_AUDIT_BYTES, run_ci_audit,
};
#[cfg(feature = "gateway")]
pub use config::{
    CargoModeSpec, ConfigError, GatewayFileConfig, OptimizerSpec, ProviderSpec, ProxyConfigOptions,
    RouteSpec, StorageSpec, VerifierSpec, WorkBudgetSpec,
};
#[cfg(feature = "gateway")]
pub use diagnostics::{
    CheckStatus, DiagnosticCheck, NetworkDiagnosticsSnapshot, RouteEligibility,
    RouteHealthTelemetry, RouteProbeCandidate, RouteProbeReport, RouteProbeRequest,
    build_network_diagnostics, build_network_diagnostics_with_governance,
    build_network_diagnostics_with_polis, run_route_probe, run_route_probe_with_ledger,
};
#[cfg(feature = "gateway")]
pub use ethos::{
    CatalogueRowSummary, CorrectiveAdvice, CountingRule, DEFAULT_ADVISER_MEMORY,
    DEFAULT_MAX_ETHOS_DEEDS, DeedSealInput, DeliberationKind, DisclosedLean,
    ETHOS_GENESIS_CHAIN_SHA256, EthicalPosition, EthicalState, EthosAlignmentVerifier,
    EthosAuditChainReport, EthosAuditLedger, EthosCanon, EthosDeedRecord, EthosVerdict,
    MisalignmentCategory, MisalignmentFinding, MisalignmentSeverity, PullDirection,
    RecordEthosDeedRequest, TextMisalignmentAudit, VirtueRow, VirtueRowEvidence,
    audit_decision_text, builtin_ethos_catalogue, compute_deed_seal_sha256,
    compute_ethos_chain_sha256, disclose_lean_from_deed, validate_pull_for_aim,
};
#[cfg(feature = "gateway")]
pub use eval::{
    EvalCase, EvalCaseOutcome, EvalMessage, EvalRouteLeaderboardRow, EvalSuiteReport,
    EvalSuiteRequest, MAX_EVAL_CASES, MAX_EVAL_CONCURRENCY, MAX_EVAL_ROUTES, resolve_cost_ceiling,
    usd_to_micro_usd,
};
#[cfg(feature = "gateway")]
pub use fabric::{
    FabricLinkAdvert, FabricLinkToggleRequest, FabricMedium, FabricPath, FabricRouteRequest,
    FabricRouteResponse, FabricRouter, FabricTopologySnapshot,
};
#[cfg(feature = "gateway")]
pub use finance::{
    AccountingCheck, FinancialAnalysisReport, FinancialAnalysisRequest, FinancialPeriod,
    FundamentalRatios, ValuationSensitivityCell, analyze_financials, builtin_financial_sample,
};
#[cfg(feature = "gateway")]
pub use helena::{
    AcousticNotificationRecord, AlertEventKind, AnalyzedWaveform, AudioCheck, AudioComponentSpec,
    AudioRefinementReport, AudioRefinementStep, AudioSignalSpec, AudioTargetSpec,
    FrequencyPeakTarget, HaarEnergyProfile, HelenaAlertOutcome, HelenaAudioEvaluation,
    HelenaAudioVerifier, HelenaChallenge, HelenaNotificationEngine, InteractionChimePreset,
    MrStftMetrics, NotificationEventKind, NotificationSeverity, NotificationSoundProfile,
    SpectralPeak, analyze_audio_design, analyze_haar4_profile, builtin_helena_challenges,
    compute_mr_stft_distance, encode_base64, encode_wav_pcm16, evaluate_audio_against_challenge,
    evaluate_audio_against_targets, extract_audio_spec, find_helena_challenge, refine_audio_design,
    synthesize_operational_alert, synthesize_waveform_samples, validate_notification_sound,
};
#[cfg(feature = "gateway")]
pub use kalos::{
    KALOS_DISPLAY_MAX_AXIS, KALOS_DISPLAY_MAX_PIXELS, KALOS_SHADER_MODES, KalosArchiveReceipt,
    KalosClaimGrade, KalosDocumentFormat, KalosDocumentReport, KalosDocumentRequest,
    KalosDocxMetadata, KalosHeading, KalosImageMetadata, KalosMathSummary, KalosMediaReport,
    KalosMediaRequest, KalosMp4Box, KalosMp4Metadata, KalosMp4Track, KalosPdfMetadata,
    KalosSampleDescriptor, KalosStatusSnapshot, KalosTelemetry, MAX_KALOS_DOCUMENT_BYTES,
    MAX_KALOS_MEDIA_BYTES, analyze_document, analyze_media, analyze_media_bytes,
    builtin_kalos_samples, builtin_typst_sample_text,
};
#[cfg(feature = "gateway")]
pub use lupum_plugin::{
    BuiltPluginRegistration, CapabilityPlugin, LicensePolicy, OperationName, PLUGIN_ABI_VERSION,
    PluginError, PluginExecutionError, PluginId, PluginInvocationPermit, PluginLicense,
    PluginManifest, PluginOutput, PluginRegistry, PluginVersion, PreparedPluginDispatch,
    PreparedPluginRegistration, RegistrationHandle, RemovedPlugin,
};
#[cfg(feature = "gateway")]
pub use marcellus::{
    Axis3, ChallengeTargets, CircuitDesignSpec, CircuitFaceSpec, CircuitNode,
    CircuitRefinementReport, CircuitTargetSpec, CurrentTarget, FaceSensitivity, MarcellusChallenge,
    MarcellusDesignEvaluation, MarcellusDesignSubmission, MarcellusDesignVerifier,
    MhdChannelDesignSpec, MhdTargetSpec, NavierTargetSpec, NavierTransportDesignSpec, PhysicsCheck,
    RefinementStep, SolvedCircuitState, SolvedFace, SolvedMhdState, SolvedNavierState,
    SolvedPhysicsState, VoltageTarget, builtin_challenges, evaluate_design_against_challenge,
    evaluate_design_with_targets, extract_design_submission, find_challenge, refine_circuit_design,
    solve_circuit_design, solve_mhd_channel, solve_navier_transport,
};
#[cfg(feature = "gateway")]
pub use mary::{
    AdaptationPhase, CausalObservation, CausalTrajectoryStep, CausalWorldState, CircadianPhase,
    ColorAdaptationReport, InterventionStep, MAX_SPARSE_NODES, MAX_WORLD_MODEL_STEPS, MaryCheck,
    MaryPredictionSubmission, MaryVisionChallenge, MaryVisionEvaluation, MaryVisionVerifier,
    RgbColor, SparseNeighborEdge, SparseRoutingAudit, SparseRoutingCertificate, SparseRoutingRow,
    builtin_mary_challenges, evaluate_color_adaptation, evaluate_mary_submission,
    extract_mary_submission, find_mary_challenge, rgb_profile_after, simulate_causal_world,
    verify_sparse_routing_certificate,
};
#[cfg(feature = "gateway")]
pub use mcp::{
    MCP_PROTOCOL_VERSION, McpError, McpRequest, McpResponse, handle_mcp_json, handle_mcp_request,
};
#[cfg(feature = "gateway")]
pub use ops::{
    ChaosDrillReport, ChaosDrillRequest, ChaosDrillStep, ChaosScenario, SloEvaluateReport,
    SloEvaluateRequest, SloSeverity, evaluate_slo, run_chaos_drill,
};
#[cfg(feature = "gateway")]
pub use parliament::{
    CastVoteRequest, CreateProposalRequest, ParliamentChamber, ParliamentMember,
    ParliamentProposal, ParliamentStatusSnapshot, ProposalStatus, RecordedVote, VoteChoice,
};
#[cfg(feature = "gateway")]
pub use pipeline::{
    AllocatedRequestId, AnalyticsBreakdownRow, AnalyticsSnapshot, AutopilotReconcileReport,
    AutopilotReconcileWithResumeReport, AutopilotRunReport, AutopilotRunRequest, CampaignError,
    CampaignStatus, CircuitBreakerConfig, CircuitHealthSummary, CircuitState,
    DEFAULT_CIRCUIT_COOLDOWN_MS, DEFAULT_CIRCUIT_FAILURE_THRESHOLD, DEFAULT_LATENCY_WINDOW,
    DEFAULT_MAX_CONCURRENT_PLUGIN_CALLS, EpisodeQuery, EpisodeQueryPage, EpisodeSpoorProvenance,
    EpisodeWithSpoor, EpisodeWithSpoorPage, EthosCampaignEpisode, EthosConfig,
    EthosRlvrCampaignReport, EthosRlvrCampaignRequest, GatewayConfig, GatewayMetricsSnapshot,
    GovernedAutoReport, GovernedRunError, HelenaCampaignEpisode, HelenaRlvrCampaignReport,
    HelenaRlvrCampaignRequest, MarcellusCampaignEpisode, MarcellusRefineLoopReport,
    MarcellusRlvrCampaignReport, MarcellusRlvrCampaignRequest, MaryCampaignEpisode,
    MaryRlvrCampaignReport, MaryRlvrCampaignRequest, OptimizerEvaluation,
    PendingBillingSessionView, PipelineError, PipelineEvent, PluginDispatchError,
    PluginInvokeRequest, PolicyHistoryRecord, PolicyRouteSnapshot, PolisConfig,
    PolisInquiryDispatchOutcome, PolisInquiryDispatchRequest, ReconcileBilledAttempt,
    RolloutCohortReport, RolloutCohortRequest, RouteCircuitStatus, RoutePatch, RouteTelemetryView,
    RoutedOutcome, ServicePipeline, WalReplayGroupSummary, WalReplayReport,
    build_recovery_snapshot, default_plugin_host_grant, replay_wal_directory, response_preview,
};
#[cfg(feature = "gateway")]
pub use plethos::{
    CacheOutcome, DEFAULT_BUCKETS, DEFAULT_CACHE_MAX_BYTES, DEFAULT_CACHE_MAX_ENTRIES,
    DEFAULT_CACHE_TTL_SECS, DEFAULT_MAX_OBJECT_BYTES, DEFAULT_MAX_PLETHOS_OBJECTS,
    DEFAULT_PLETHOS_STATION_ID, ListObjectsResult, MAX_PLETHOS_EVENTS, PlethosArchiveEvent,
    PlethosBucketSummary, PlethosCacheTelemetry, PlethosConfig, PlethosEventKind, PlethosObject,
    PlethosObjectMeta, PlethosObjectStore, PlethosSynopsisReport, R2Client, R2RemoteConfig,
    SigV4Headers, compute_capability_token, compute_multiset_synopsis, format_sigv4_timestamps,
    hmac_sha256, render_list_buckets_xml, render_list_objects_v2_xml, sign_aws_sigv4,
    validate_bucket_name, validate_object_key,
};
#[cfg(feature = "gateway")]
pub use polis::{
    ClaimStatus, ClaimView, DataClassification, DependencyClosure, InquiryRegister,
    InquiryRegisterEntry, PolisAtlas, PolisAuditReport, PolisCharterPolicy, PolisClaimObservation,
    PolisDecision, PolisDispositionKind, PolisDispositionRecord, PolisFactKind, PolisFactRecord,
    PolisGovernanceEnvelope, PolisGovernanceReport, PolisLedger, PolisLedgerError,
    PolisReplicaInfo, PolisSameDotConflict, PolisSyncFact, PolisSyncRequest, PolisSyncResponse,
    RepositoryEdge, RepositoryEntry, RepositoryTally, ThreadHeadline, ThreadStatus, ThreadView,
    compute_chain_sha256, compute_fact_content_sha256, evaluate_charter_enforcement,
    evaluate_polis_governance, is_local_provider, route_egress_permitted, sha256_hex,
};
#[cfg(feature = "gateway")]
pub use provider::{
    AnthropicConfig, AnthropicProvider, CompletionOptions, DeterministicLocalProvider,
    GeminiConfig, GeminiProvider, ModelProvider, OpenAiCompatibleConfig, OpenAiCompatibleProvider,
    ProviderCompletion, ProviderError, ProviderRegistry, ResponseFormat, RouteAttemptTelemetry,
    StreamDelta, ToolCall, ToolChoice, ToolDefinition,
};
#[cfg(feature = "gateway")]
pub use review::{
    MAX_PATCH_BYTES, PatchGateDecision, PatchReviewFinding, PatchReviewReport, PatchReviewVerifier,
    ReviewSeverity, review_unified_patch,
};
#[cfg(feature = "gateway")]
pub use search::{
    DEFAULT_SEARCH_TOP_K, MAX_SEARCH_DOC_BYTES, MAX_SEARCH_DOCS, MAX_SEARCH_TOP_K,
    SearchDocSummary, SearchDocument, SearchEngine, SearchHit, SearchIndexOutcome,
    SearchIndexRequest, SearchQueryRequest, SearchQueryResponse, SearchStatsSnapshot, TermIdf,
};
#[cfg(feature = "gateway")]
pub use storage::{
    AsyncPartitionStorage, FilePartitionStorage, MemoryPartitionStorage, WalOpenError,
};
#[cfg(feature = "gateway")]
pub use tabular::{
    ColumnProfile, GroupAggregateRow, MAX_TABULAR_BYTES, MAX_TABULAR_ROWS, TabularAnalyzeReport,
    TabularAnalyzeRequest, analyze_tabular, builtin_tabular_sample,
};
#[cfg(feature = "gateway")]
pub use tools::{
    AgentHaltReason, AgentRunReport, AgentRunRequest, AgentSpoorSnapshot, AgentStepRecord,
    AgentToolInvocationRecord, DEFAULT_AGENT_MAX_STEPS, DEFAULT_AGENT_MAX_TOOL_CALLS,
    MAX_AGENT_STEPS, MAX_AGENT_TOOL_CALLS, MAX_TOOL_OUTPUT_BYTES, ToolDescriptor, ToolFuture,
    ToolHandler, ToolRegistry, ToolSpoorProfile, builtin_tool_definitions,
    builtin_tool_spoor_profile, label_json_value_for_spoor, label_text_for_spoor,
};
#[cfg(feature = "gateway")]
pub use verifier::{
    CargoVerifier, CargoVerifierConfig, CargoVerifyMode, ContainsTokenVerifier,
    INLINE_VERIFIER_KINDS, InlineVerifierSpec, JsonObjectKeysVerifier, LeanProofVerifier,
    LeanVerifierConfig, MAX_VERIFIER_CHILDREN, MAX_VERIFIER_NESTING_DEPTH, MarcellusPhysicsConfig,
    MarcellusPhysicsReceipt, MarcellusPhysicsVerifier, NonEmptyResponseVerifier,
    PhysicsReceiptBounds, PhysicsSolverKind, RlvrVerifier, VerifierDescriptor, VerifierRegistry,
    VerifyRule, WeightedVerifierRule, extract_json_object, extract_lean_source,
    find_forbidden_lean_token, parse_libtest_counts, parse_verify_rules_json, split_verify_rules,
};
#[cfg(feature = "gateway")]
pub use wolfgang::{
    AdmittedChatTurn, AdmittedDataEgress, AdmittedToolCall, EnforcementPermit,
    EnforcementRejection, EnforcerConfigError, FindingCategory, MaskReport, PolicyDecision,
    PolicyEnforcer, PolicyGrant, PolicyRequest, PolicyViolation, RedactionRecord, SecurityAction,
    SecurityFinding, SecurityReport, SensitiveKind, Severity, WolfgangConfig, WolfgangConfigError,
    WolfgangInspector, WolfgangSecurityVerifier, mask_sensitive_text, scan_exploits,
    scan_prompt_injection,
};
#[cfg(feature = "gateway")]
pub use wolves::DataClassification as PolicyDataClassification;
#[cfg(feature = "gateway")]
pub use wolves::spoor::{
    Clearance, FlowDenial, FlowViolation, Integrity, Raiser, Reach, Rise, SourceId, SourceSet,
    Spoor, Trail,
};

/// Compiles the Rust examples in the README.
#[cfg(all(doctest, feature = "gateway"))]
#[doc = include_str!("../README.md")]
struct ReadmeExamples;
