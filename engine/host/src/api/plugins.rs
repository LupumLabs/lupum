//! HTTP endpoints for inspecting and invoking capability-gated [`crate::lupum_plugin`] plugins.
//!
//! Preserves raw JSON request and response payloads via [`serde_json::value::RawValue`] so
//! `beowulf` enforces exact duplicate-key rejection and precision-preserving JSON sanitization
//! without intermediate `serde_json::Value` normalization.
//!
//! Trust boundary note: `classification` and `is_external_egress` are caller-declared hints;
//! plugin implementations must honor the admitted `is_external_egress` flag and hosts must not
//! rely on untrusted callers to downgrade the sensitivity classification of host-owned data.

use crate::lupum_plugin::{
    LicensePolicy, OperationName, PluginError, PluginExecutionError, PluginId, PluginLicense,
    PluginManifest,
};
use axum::Json;
use axum::extract::State;
use axum::http::{HeaderMap, StatusCode};
use serde::{Deserialize, Serialize};
use serde_json::value::RawValue;
use wolves::{BoundedSecurityReport, DataClassification};

use super::{ApiError, LupumJson, LupumPath};
use crate::pipeline::{PluginDispatchError, PluginInvokeRequest, ServicePipeline};

#[derive(Debug, Serialize)]
#[serde(tag = "mode", rename_all = "snake_case")]
enum LicensePolicyDto {
    AllowAll,
    AllowOnly { allowed: Vec<PluginLicense> },
}

impl From<LicensePolicy> for LicensePolicyDto {
    fn from(policy: LicensePolicy) -> Self {
        match policy {
            LicensePolicy::AllowAll => Self::AllowAll,
            LicensePolicy::AllowOnly(set) => Self::AllowOnly {
                allowed: set.into_iter().collect(),
            },
        }
    }
}

#[derive(Debug, Serialize)]
pub(super) struct ListPluginsResponse {
    license_policy: LicensePolicyDto,
    count: usize,
    plugins: Vec<PluginManifest>,
}

fn default_empty_object_raw() -> Box<RawValue> {
    RawValue::from_string("{}".to_owned()).expect("valid static empty JSON object")
}

const fn default_plugin_classification() -> DataClassification {
    DataClassification::Internal
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PostPluginInvokeRequest {
    operation: String,
    #[serde(default = "default_empty_object_raw")]
    payload: Box<RawValue>,
    #[serde(default = "default_plugin_classification")]
    classification: DataClassification,
    #[serde(default)]
    is_external_egress: bool,
}

#[derive(Debug, Serialize)]
pub(super) struct PluginInvokeResponse {
    plugin_id: String,
    operation: String,
    payload: Box<RawValue>,
    input_redactions: usize,
    output_redactions: usize,
    input_security: BoundedSecurityReport,
    output_security: BoundedSecurityReport,
    is_external_egress: bool,
}

pub(super) async fn get_plugins(
    State(pipeline): State<ServicePipeline>,
) -> Json<ListPluginsResponse> {
    let plugins = pipeline.list_plugins();
    let count = plugins.len();
    let license_policy = pipeline.plugin_license_policy().into();
    Json(ListPluginsResponse {
        license_policy,
        count,
        plugins,
    })
}

fn extract_plugin_session_scope(headers: &HeaderMap) -> Result<Option<String>, ApiError> {
    let bad = |m: &str| ApiError::new(StatusCode::BAD_REQUEST, "invalid_session_header", m);
    let mut vals = headers.get_all("x-lupum-session").iter();
    let Some(first) = vals.next() else {
        return Ok(None);
    };
    if vals.next().is_some() {
        return Err(bad("duplicate x-lupum-session headers are not permitted"));
    }
    let raw = first
        .to_str()
        .map_err(|_| bad("x-lupum-session must be valid UTF-8"))?;
    if raw.is_empty() || raw.len() > 128 || raw.chars().any(|c| c.is_control() || c.is_whitespace())
    {
        return Err(bad(
            "x-lupum-session must be 1..=128 non-whitespace, non-control characters",
        ));
    }
    Ok(Some(raw.to_owned()))
}

pub(super) async fn post_plugin_invoke(
    State(pipeline): State<ServicePipeline>,
    headers: HeaderMap,
    LupumPath(raw_plugin_id): LupumPath<String>,
    LupumJson(req): LupumJson<PostPluginInvokeRequest>,
) -> Result<Json<PluginInvokeResponse>, ApiError> {
    let session_scope = extract_plugin_session_scope(&headers)?;
    let plugin_id = PluginId::new(&raw_plugin_id).map_err(|err| {
        ApiError::new(
            StatusCode::BAD_REQUEST,
            "invalid_plugin_identifier",
            err.to_string(),
        )
    })?;
    let operation = OperationName::new(&req.operation).map_err(|err| {
        ApiError::new(
            StatusCode::BAD_REQUEST,
            "invalid_operation_name",
            err.to_string(),
        )
    })?;
    let payload_json = req.payload.get().to_owned();
    let invoke_req = PluginInvokeRequest {
        plugin_id: plugin_id.clone(),
        operation: operation.clone(),
        payload_json,
        classification: req.classification,
        is_external_egress: req.is_external_egress,
        prior_calls: 0,
    };
    let output = pipeline
        .invoke_plugin_http_async(invoke_req, session_scope.as_deref())
        .await
        .map_err(plugin_dispatch_error_to_api_error)?;
    let raw_payload = RawValue::from_string(output.payload_json).map_err(|_| {
        ApiError::new(
            StatusCode::BAD_GATEWAY,
            "plugin_output_invalid_json",
            "plugin emitted output that could not be serialized as JSON",
        )
    })?;
    Ok(Json(PluginInvokeResponse {
        plugin_id: plugin_id.as_str().to_owned(),
        operation: operation.as_str().to_owned(),
        payload: raw_payload,
        input_redactions: output.input_redactions,
        output_redactions: output.output_redactions,
        input_security: output.input_security,
        output_security: output.output_security,
        is_external_egress: output.is_external_egress,
    }))
}

fn plugin_dispatch_error_to_api_error(err: PluginDispatchError) -> ApiError {
    match err {
        PluginDispatchError::Overloaded { max_concurrent } => ApiError::new(
            StatusCode::SERVICE_UNAVAILABLE,
            "plugin_host_overloaded",
            format!(
                "plugin execution concurrency ceiling ({max_concurrent}) reached before dispatch"
            ),
        )
        .with_retryable(true)
        .with_retry_after_ms(250)
        .with_hint("Retry after backoff; the plugin was not invoked"),
        PluginDispatchError::Plugin(plugin_err) => plugin_error_to_api_error(plugin_err),
    }
}

fn plugin_error_to_api_error(err: PluginError) -> ApiError {
    match err {
        PluginError::Manifest(e) => ApiError::new(
            StatusCode::BAD_REQUEST,
            "invalid_plugin_identifier",
            e.to_string(),
        ),
        PluginError::EnforcerConfig(e) => ApiError::new(
            StatusCode::INTERNAL_SERVER_ERROR,
            "plugin_enforcer_error",
            e.to_string(),
        ),
        PluginError::LicenseRejected { .. } => ApiError::new(
            StatusCode::FORBIDDEN,
            "plugin_license_rejected",
            err.to_string(),
        ),
        PluginError::DuplicatePlugin => {
            ApiError::new(StatusCode::CONFLICT, "duplicate_plugin", err.to_string())
        }
        PluginError::RegistryMismatch => ApiError::new(
            StatusCode::INTERNAL_SERVER_ERROR,
            "plugin_registry_mismatch",
            err.to_string(),
        ),
        PluginError::MissingMandatoryCapabilities { .. } => ApiError::new(
            StatusCode::FORBIDDEN,
            "plugin_missing_capabilities",
            err.to_string(),
        ),
        PluginError::UnknownPlugin => {
            ApiError::new(StatusCode::NOT_FOUND, "plugin_not_found", err.to_string())
                .with_hint("Inspect registered plugins via GET /v1/plugins")
        }
        PluginError::UndeclaredOperation => ApiError::new(
            StatusCode::BAD_REQUEST,
            "plugin_undeclared_operation",
            err.to_string(),
        )
        .with_hint("Inspect declared operations for this plugin via GET /v1/plugins"),
        PluginError::PolicyDenied(rej) => {
            ApiError::new(StatusCode::FORBIDDEN, "plugin_policy_denied", rej.summary())
                .with_wolfgang(rej.security)
        }
        PluginError::ExecutionFailed(exec_err) => {
            // Post-dispatch execution errors (including ResourceExhausted) must default to
            // non-retryable because the plugin has already been invoked and external effects
            // cannot be assumed absent.
            let status = match exec_err {
                PluginExecutionError::InvalidInput | PluginExecutionError::UnsupportedOperation => {
                    StatusCode::BAD_REQUEST
                }
                PluginExecutionError::UnauthorizedRegistration => StatusCode::FORBIDDEN,
                PluginExecutionError::ResourceExhausted => StatusCode::SERVICE_UNAVAILABLE,
                PluginExecutionError::ComputationFailed
                | PluginExecutionError::EncodingFailed
                | PluginExecutionError::InternalError => StatusCode::INTERNAL_SERVER_ERROR,
            };
            ApiError::new(status, "plugin_execution_failed", exec_err.to_string())
                .with_retryable(false)
        }
        PluginError::OutputTooLarge { .. } => ApiError::new(
            StatusCode::BAD_GATEWAY,
            "plugin_output_too_large",
            err.to_string(),
        ),
        PluginError::OutputInvalidJson => ApiError::new(
            StatusCode::BAD_GATEWAY,
            "plugin_output_invalid_json",
            err.to_string(),
        ),
        PluginError::OutputSecurityBlocked(sec) => ApiError::new(
            StatusCode::FORBIDDEN,
            "plugin_output_security_blocked",
            format!(
                "plugin output blocked by security policy (findings={}, redactions={})",
                sec.total_findings, sec.total_redactions
            ),
        )
        .with_wolfgang(sec),
        PluginError::OutputMaskingRequired => ApiError::new(
            StatusCode::FORBIDDEN,
            "plugin_output_masking_required",
            err.to_string(),
        ),
    }
}
