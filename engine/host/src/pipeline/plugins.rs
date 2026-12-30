//! Capability-gated [`crate::lupum_plugin::PluginRegistry`] integration for [`ServicePipeline`].
//!
//! Host defaults enforce least privilege, lock-free execution, and license separation:
//! - [`LicensePolicy::permissive_only`] admits MIT/Apache-2.0 plugins unless the host
//!   explicitly widens [`super::GatewayConfig::plugin_license_policy`];
//! - [`default_plugin_host_grant`] grants only `DomainPlugin` and `ToolInvoke` (no
//!   `DataEgress` until explicitly opted in via [`super::GatewayConfig::plugin_host_grant`]);
//! - when [`super::GatewayConfig::wolfgang`] is unset, plugin input/output inspection still
//!   defaults to [`WolfgangConfig::strict_preset`] so secrets are masked and exploit/prompt
//!   injections fail closed;
//! - plugin factories and [`CapabilityPlugin::invoke`] callbacks always execute outside
//!   registry locks so reentrant calls cannot deadlock and callback panics cannot poison
//!   registry state;
//! - async plugin invocations are bounded by a shared semaphore whose owned permit moves into
//!   the blocking closure so disconnected callers cannot leak execution capacity.
//!
//! Trust boundary note: plugin implementations must honor
//! [`wolves::DataClassification`] and [`beowulf::AdmittedToolCall::is_external_egress`];
//! untrusted HTTP callers cannot establish authoritative sensitivity classifications for
//! host-owned data.

use std::collections::BTreeSet;
use std::fmt;
use std::sync::Arc;

use crate::lupum_plugin::{
    CapabilityPlugin, LicensePolicy, OperationName, PluginError, PluginExecutionError, PluginId,
    PluginManifest, PluginOutput, PluginRegistry, RegistrationHandle,
};
use beowulf::PolicyEnforcer;
use wolves::{
    BudgetCeiling, Capability, CapabilitySet, DEFAULT_MAX_TOOL_ARG_BYTES, DataClassification,
    PolicyGrant, PrincipalId, ToolAccessMode, ToolPolicy, WolfgangConfig,
};

use super::{GatewayConfig, PipelineError, ServicePipeline};

/// Default hard bound on concurrent blocking plugin invocations dispatched via
/// [`ServicePipeline::invoke_plugin_async`].
pub const DEFAULT_MAX_CONCURRENT_PLUGIN_CALLS: usize = 16;

/// Least-privilege default host [`PolicyGrant`] governing registered capability plugins.
///
/// Permits in-process domain plugin operations up to [`DEFAULT_MAX_TOOL_ARG_BYTES`] and
/// [`DataClassification::Confidential`] without granting external network egress
/// ([`Capability::DataEgress`]). Hosts that permit plugins to perform external egress must
/// explicitly install a wider grant via [`GatewayConfig::plugin_host_grant`] or
/// [`crate::LupumBuilder::plugin_host_grant`].
pub fn default_plugin_host_grant() -> PolicyGrant {
    PolicyGrant {
        principal: PrincipalId::new("lupum-host").expect("valid static host principal"),
        capabilities: CapabilitySet::from_slice(&[
            Capability::DomainPlugin,
            Capability::ToolInvoke,
        ]),
        max_egress_classification: DataClassification::Confidential,
        tool_policy: ToolPolicy {
            mode: ToolAccessMode::DenyList(BTreeSet::new()),
            max_arg_bytes: DEFAULT_MAX_TOOL_ARG_BYTES,
        },
        budget: BudgetCeiling::default(),
    }
}

pub(crate) fn validate_plugin_concurrency_limit(limit: usize) -> Result<usize, PipelineError> {
    if limit == 0 || limit > tokio::sync::Semaphore::MAX_PERMITS {
        return Err(PipelineError::InvalidInput(format!(
            "max_concurrent_plugin_calls {limit} must be within 1..={}",
            tokio::sync::Semaphore::MAX_PERMITS
        )));
    }
    Ok(limit)
}

pub(crate) fn build_plugin_registry(
    config: &GatewayConfig,
) -> Result<PluginRegistry, PipelineError> {
    validate_plugin_concurrency_limit(config.max_concurrent_plugin_calls)?;
    let wolfgang_cfg = config
        .wolfgang
        .clone()
        .unwrap_or_else(WolfgangConfig::strict_preset);
    let host_grant = config
        .plugin_host_grant
        .clone()
        .unwrap_or_else(default_plugin_host_grant);
    let enforcer = PolicyEnforcer::new(host_grant, wolfgang_cfg)
        .map_err(|err| PipelineError::InvalidInput(format!("invalid plugin host policy: {err}")))?;
    Ok(PluginRegistry::new(
        enforcer,
        config.plugin_license_policy.clone(),
    ))
}

/// Typed host dispatch error separating pre-dispatch concurrency overload (safe to retry)
/// from policy, validation, or post-dispatch plugin execution errors.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PluginDispatchError {
    /// Host plugin concurrency limit was reached before dispatch; the plugin was not invoked
    /// and retrying after backoff is safe.
    Overloaded {
        /// Configured concurrency ceiling.
        max_concurrent: usize,
    },
    /// Registry policy, validation, or plugin execution failure.
    Plugin(PluginError),
}

impl fmt::Display for PluginDispatchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Overloaded { max_concurrent } => write!(
                f,
                "plugin execution concurrency ceiling ({max_concurrent}) reached; retry later"
            ),
            Self::Plugin(err) => write!(f, "{err}"),
        }
    }
}

impl std::error::Error for PluginDispatchError {}

impl From<PluginError> for PluginDispatchError {
    fn from(value: PluginError) -> Self {
        Self::Plugin(value)
    }
}

/// Validated invocation request submitted to [`ServicePipeline::invoke_plugin`] or
/// [`ServicePipeline::invoke_plugin_async`].
///
/// [`fmt::Debug`] deliberately redacts `payload_json` to its byte length so diagnostic logging
/// cannot accidentally disclose raw unsanitized credentials.
#[derive(Clone, Eq, PartialEq)]
pub struct PluginInvokeRequest {
    /// Validated registered plugin identifier.
    pub plugin_id: PluginId,
    /// Validated declared operation identifier.
    pub operation: OperationName,
    /// Raw UTF-8 RFC 8259 JSON payload forwarded verbatim through [`PolicyEnforcer`].
    pub payload_json: String,
    /// Sensitivity classification of the payload (defaults to [`DataClassification::Internal`]).
    pub classification: DataClassification,
    /// `true` when the invocation crosses an external network or third-party boundary.
    pub is_external_egress: bool,
    /// Prior invocations already performed in the enclosing loop (for per-loop call ceilings).
    pub prior_calls: u16,
}

impl fmt::Debug for PluginInvokeRequest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PluginInvokeRequest")
            .field("plugin_id", &self.plugin_id)
            .field("operation", &self.operation)
            .field("payload_bytes", &self.payload_json.len())
            .field("classification", &self.classification)
            .field("is_external_egress", &self.is_external_egress)
            .field("prior_calls", &self.prior_calls)
            .finish()
    }
}

impl PluginInvokeRequest {
    /// Constructs an internal, non-egress invocation request for `(plugin_id, operation)`.
    pub fn new(
        plugin_id: PluginId,
        operation: OperationName,
        payload_json: impl Into<String>,
    ) -> Self {
        Self {
            plugin_id,
            operation,
            payload_json: payload_json.into(),
            classification: DataClassification::Internal,
            is_external_egress: false,
            prior_calls: 0,
        }
    }
}

impl ServicePipeline {
    /// Registers a capability-gated [`CapabilityPlugin`] with manifest validation, license
    /// boundary enforcement, capability attenuation, and opaque [`RegistrationHandle`] minting.
    ///
    /// Executes `build` strictly outside the registry lock so reentrant registry queries inside
    /// `build` never deadlock and a panicking factory never poisons the registry.
    pub fn register_plugin<F>(&self, manifest: PluginManifest, build: F) -> Result<(), PluginError>
    where
        F: FnOnce(RegistrationHandle) -> Box<dyn CapabilityPlugin>,
    {
        let prepared = {
            let guard = self.plugins.read().expect("plugin registry lock");
            guard.prepare_registration(manifest)?
        };
        let built = prepared.build(build);
        let commit_res = {
            let mut guard = self.plugins.write().expect("plugin registry lock");
            guard.commit_registration(built)
        };
        match commit_res {
            Ok(()) => Ok(()),
            Err(boxed) => {
                // Drop rejected plugin strictly outside the registry write guard so a reentrant
                // or panicking Drop implementation cannot deadlock or poison the lock.
                let (err, rejected) = *boxed;
                drop(rejected);
                Err(err)
            }
        }
    }

    /// Returns the authoritative host [`PolicyGrant`] governing plugins, agent tools, and MCP
    /// tool execution, falling back to [`default_plugin_host_grant`] when unconfigured.
    pub(crate) fn effective_plugin_host_grant(&self) -> PolicyGrant {
        self.config
            .plugin_host_grant
            .clone()
            .unwrap_or_else(default_plugin_host_grant)
    }

    /// Lists all registered plugin manifests in deterministic [`PluginId`] order.
    pub fn list_plugins(&self) -> Vec<PluginManifest> {
        self.plugins
            .read()
            .expect("plugin registry lock")
            .list_manifests()
            .into_iter()
            .cloned()
            .collect()
    }

    /// Removes `plugin_id` from the registry and drops the removed plugin strictly outside the
    /// registry write lock. Returns `true` if a plugin was removed.
    pub fn unregister_plugin(&self, plugin_id: &PluginId) -> bool {
        let removed = {
            let mut guard = self.plugins.write().expect("plugin registry lock");
            guard.unregister(plugin_id)
        };
        let existed = removed.is_some();
        drop(removed);
        existed
    }

    /// Removes all registered plugins and drops them strictly outside the registry write lock.
    /// Returns the number of removed plugins.
    pub fn clear_plugins(&self) -> usize {
        let removed = {
            let mut guard = self.plugins.write().expect("plugin registry lock");
            guard.clear()
        };
        let count = removed.len();
        drop(removed);
        count
    }

    /// Returns the active [`LicensePolicy`] enforced by this pipeline's plugin registry.
    pub fn plugin_license_policy(&self) -> LicensePolicy {
        self.plugins
            .read()
            .expect("plugin registry lock")
            .license_policy()
            .clone()
    }

    /// Synchronously validates and dispatches one capability-gated plugin invocation.
    ///
    /// Releases the shared registry read lock before invoking [`CapabilityPlugin::invoke`] so
    /// reentrant plugin callbacks cannot deadlock on registry mutations and plugin panics cannot
    /// poison the registry lock.
    pub fn invoke_plugin(&self, req: &PluginInvokeRequest) -> Result<PluginOutput, PluginError> {
        let prepared = {
            let guard = self.plugins.read().expect("plugin registry lock");
            guard.prepare_dispatch(
                &req.plugin_id,
                &req.operation,
                &req.payload_json,
                req.classification,
                req.is_external_egress,
                req.prior_calls,
            )?
        };
        prepared.execute()
    }

    /// Bounded async wrapper over [`Self::invoke_plugin`] offloading synchronous plugin
    /// execution onto Tokio's blocking pool under a shared concurrency semaphore.
    ///
    /// Rejects excess calls immediately before dispatch with
    /// [`PluginDispatchError::Overloaded`]. The owned semaphore permit moves into the blocking
    /// task so cancelling or dropping the returned future cannot release execution capacity
    /// before the running plugin finishes.
    pub async fn invoke_plugin_async(
        &self,
        req: PluginInvokeRequest,
    ) -> Result<PluginOutput, PluginDispatchError> {
        let max_concurrent = self.config.max_concurrent_plugin_calls;
        let permit = Arc::clone(&self.plugin_concurrency_sem)
            .try_acquire_owned()
            .map_err(|_| PluginDispatchError::Overloaded { max_concurrent })?;
        let pipeline = self.clone();
        let result = tokio::task::spawn_blocking(move || {
            let _permit = permit;
            pipeline.invoke_plugin(&req)
        })
        .await
        .map_err(|_| {
            PluginDispatchError::Plugin(PluginError::ExecutionFailed(
                PluginExecutionError::InternalError,
            ))
        })?;
        result.map_err(PluginDispatchError::Plugin)
    }
}
