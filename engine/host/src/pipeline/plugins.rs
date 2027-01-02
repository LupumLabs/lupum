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
use std::time::{Duration, Instant};

use crate::lupum_plugin::registry::{DispatchCancelGate, DispatchGuards};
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

/// Default wall-clock execution timeout for async blocking plugin invocations.
pub const DEFAULT_PLUGIN_EXECUTION_TIMEOUT: Duration = Duration::from_secs(30);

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
    let mut registry = PluginRegistry::new(enforcer, config.plugin_license_policy.clone());
    registry.set_max_concurrent_per_plugin((config.max_concurrent_plugin_calls / 2).max(1));
    Ok(registry)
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

    /// Returns the host-owned per-session (or rolling-window) monotonic call counter across
    /// all MCP tool invocations without acquiring the plugin registry lock.
    pub(crate) fn peek_host_tool_calls(&self, scope: Option<&str>) -> u64 {
        self.host_scoped_calls.peek_prior(scope)
    }

    pub(crate) fn try_reserve_host_tool_call(
        &self,
        scope: Option<&str>,
        limit: Option<u16>,
    ) -> Result<(), (u32, u16)> {
        self.host_scoped_calls.try_reserve(scope, 0, limit)
    }

    /// Synchronously validates and dispatches one capability-gated plugin invocation.
    ///
    /// Releases the shared registry read lock before invoking [`CapabilityPlugin::invoke`] so
    /// reentrant plugin callbacks cannot deadlock on registry mutations and plugin panics cannot
    /// poison the registry lock.
    pub fn invoke_plugin(&self, req: &PluginInvokeRequest) -> Result<PluginOutput, PluginError> {
        self.invoke_plugin_inner(req, DispatchGuards::default())
    }

    fn invoke_plugin_inner(
        &self,
        req: &PluginInvokeRequest,
        guards: DispatchGuards<'_>,
    ) -> Result<PluginOutput, PluginError> {
        let prepared = {
            let guard = self.plugins.read().unwrap_or_else(|e| e.into_inner());
            if guards
                .cancel_gate
                .is_some_and(DispatchCancelGate::is_cancelled_or_expired)
            {
                return Err(PluginError::ExecutionFailed(
                    PluginExecutionError::ResourceExhausted,
                ));
            }
            guard.prepare_dispatch_checked(
                &req.plugin_id,
                &req.operation,
                &req.payload_json,
                req.classification,
                req.is_external_egress,
                req.prior_calls,
                guards,
            )?
        };
        prepared.execute()
    }

    fn classify_http_plugin_payload(
        &self,
        payload_json: &str,
        requested: DataClassification,
    ) -> DataClassification {
        let host_grant = self.effective_plugin_host_grant();
        let detected = if payload_json.len() <= host_grant.tool_policy.max_arg_bytes {
            let spoor_cfg = self
                .wolfgang_inspector()
                .map_or_else(WolfgangConfig::audit_preset, |i| {
                    i.config().strictest(&WolfgangConfig::audit_preset())
                });
            let spoor_inspector = crate::wolfgang::WolfgangInspector::new(spoor_cfg)
                .unwrap_or_else(|_| {
                    crate::wolfgang::WolfgangInspector::new(WolfgangConfig::audit_preset())
                        .expect("static audit preset is always valid")
                });
            match serde_json::from_str::<serde_json::Value>(payload_json) {
                Ok(val) => {
                    let cls = crate::tools::label_json_value_for_spoor(&val, &spoor_inspector)
                        .confidentiality();
                    crate::mcp::drop_json_value_iteratively(val);
                    cls
                }
                // Fail closed on unparseable Value (e.g. out-of-range 1e400 or deep nesting).
                Err(_) => DataClassification::Restricted,
            }
        } else {
            DataClassification::Restricted
        };
        requested.max(DataClassification::Internal).max(detected)
    }

    /// Bounded async wrapper over [`Self::invoke_plugin`] offloading synchronous plugin
    /// execution onto Tokio's blocking pool under a shared concurrency semaphore and a
    /// bounded wall-clock execution timeout ([`DEFAULT_PLUGIN_EXECUTION_TIMEOUT`]).
    ///
    /// Requires an active Tokio time driver (`enable_time()`). Rejects excess calls immediately
    /// before dispatch with [`PluginDispatchError::Overloaded`]. Queued blocking tasks that time
    /// out or are cancelled abort before consuming call budget or running side effects;
    /// already-running synchronous plugin callbacks cannot be forcibly killed, retain their owned
    /// semaphore permits until completion so execution capacity cannot leak, and return
    /// [`PluginExecutionError::ResourceExhausted`] on timeout even if the callback already
    /// produced side effects before exiting.
    pub async fn invoke_plugin_async(
        &self,
        req: PluginInvokeRequest,
    ) -> Result<PluginOutput, PluginDispatchError> {
        self.invoke_plugin_async_with_timeout(req, DEFAULT_PLUGIN_EXECUTION_TIMEOUT)
            .await
    }

    /// Bounded async plugin dispatch with an explicit caller-supplied wall-clock timeout.
    ///
    /// Requires an active Tokio time driver. Queued tasks abort before execution; running sync
    /// callbacks retain permits until return and report [`PluginExecutionError::ResourceExhausted`]
    /// if they exceed `timeout`, even if side effects already occurred.
    pub async fn invoke_plugin_async_with_timeout(
        &self,
        req: PluginInvokeRequest,
        timeout: Duration,
    ) -> Result<PluginOutput, PluginDispatchError> {
        self.invoke_plugin_async_inner(req, timeout, false, false, None)
            .await
    }

    pub(crate) async fn invoke_plugin_http_async(
        &self,
        req: PluginInvokeRequest,
        session_scope: Option<&str>,
    ) -> Result<PluginOutput, PluginDispatchError> {
        self.invoke_plugin_async_inner(
            req,
            DEFAULT_PLUGIN_EXECUTION_TIMEOUT,
            true,
            true,
            Some(session_scope),
        )
        .await
    }

    async fn invoke_plugin_async_inner(
        &self,
        mut req: PluginInvokeRequest,
        timeout: Duration,
        force_output_masking: bool,
        classify_http_payload: bool,
        budget_scope: Option<Option<&str>>,
    ) -> Result<PluginOutput, PluginDispatchError> {
        let exhausted = || {
            Err(PluginDispatchError::Plugin(PluginError::ExecutionFailed(
                PluginExecutionError::ResourceExhausted,
            )))
        };
        let Some(deadline) = (!timeout.is_zero())
            .then(|| Instant::now().checked_add(timeout))
            .flatten()
        else {
            return exhausted();
        };
        // Verify Tokio's time driver is available BEFORE acquiring permits or spawning any
        // blocking callback so runtimes built without `enable_time()` fail closed cleanly
        // with a typed error instead of panicking after starting plugin work.
        let mut timer = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut pinned = Box::pin(tokio::time::sleep_until(tokio::time::Instant::from_std(
                deadline,
            )));
            let mut cx = std::task::Context::from_waker(std::task::Waker::noop());
            let poll = std::future::Future::poll(pinned.as_mut(), &mut cx);
            (pinned, poll)
        })) {
            Ok((_, std::task::Poll::Ready(()))) => return exhausted(),
            Ok((pinned, std::task::Poll::Pending)) => pinned,
            Err(_) => {
                return Err(PluginDispatchError::Plugin(PluginError::ExecutionFailed(
                    PluginExecutionError::InternalError,
                )));
            }
        };
        let max_concurrent = self.config.max_concurrent_plugin_calls;
        // Acquire both the plugin's per-ID registration snapshot (including its semaphore) and
        // per-plugin permit BEFORE taking a global slot or spawning a blocking worker so one
        // plugin can never exhaust global permits under write-lock contention.
        let slot = match self.plugins.try_read() {
            Ok(guard) => guard.plugin_concurrency_semaphore(&req.plugin_id),
            Err(std::sync::TryLockError::Poisoned(e)) => {
                e.into_inner().plugin_concurrency_semaphore(&req.plugin_id)
            }
            Err(std::sync::TryLockError::WouldBlock) => self.plugin_generations.get(&req.plugin_id),
        };
        let Some((captured_reg_id, plugin_sem, plugin_lim)) = slot else {
            return Err(PluginDispatchError::Plugin(PluginError::UnknownPlugin));
        };
        let plugin_permit =
            plugin_sem
                .try_acquire_owned()
                .map_err(|_| PluginDispatchError::Overloaded {
                    max_concurrent: plugin_lim,
                })?;
        let global_permit = Arc::clone(&self.plugin_concurrency_sem)
            .try_acquire_owned()
            .map_err(|_| PluginDispatchError::Overloaded { max_concurrent })?;

        struct CancelOnDrop(
            Arc<DispatchCancelGate>,
            tokio::task::JoinHandle<(Result<PluginOutput, PluginDispatchError>, Instant)>,
            bool,
        );
        impl Drop for CancelOnDrop {
            fn drop(&mut self) {
                if self.2 {
                    self.0.cancel();
                    self.1.abort();
                }
            }
        }
        let cancel_gate = Arc::new(DispatchCancelGate::new(deadline));
        let (worker_gate, pipeline) = (Arc::clone(&cancel_gate), self.clone());
        let owned_scope = budget_scope.map(|opt| opt.map(str::to_owned));
        let handle = tokio::task::spawn_blocking(move || {
            let (_g, _p) = (global_permit, plugin_permit);
            if worker_gate.is_cancelled_or_expired() {
                return (
                    Err(PluginDispatchError::Plugin(PluginError::ExecutionFailed(
                        PluginExecutionError::ResourceExhausted,
                    ))),
                    Instant::now(),
                );
            }
            if classify_http_payload {
                req.classification =
                    pipeline.classify_http_plugin_payload(&req.payload_json, req.classification);
                if worker_gate.is_cancelled_or_expired() {
                    return (
                        Err(PluginDispatchError::Plugin(PluginError::ExecutionFailed(
                            PluginExecutionError::ResourceExhausted,
                        ))),
                        Instant::now(),
                    );
                }
            }
            let guards = DispatchGuards {
                force_output_masking,
                expected_registration_id: Some(captured_reg_id),
                budget_scope: owned_scope.as_ref().map(|opt| opt.as_deref()),
                cancel_gate: Some(worker_gate.as_ref()),
            };
            let out = pipeline
                .invoke_plugin_inner(&req, guards)
                .map_err(PluginDispatchError::Plugin);
            (out, Instant::now())
        });
        let mut guard = CancelOnDrop(cancel_gate, handle, true);
        tokio::select! {
            biased;
            joined = &mut guard.1 => match joined {
                Ok((res, completed_at)) => {
                    guard.2 = false;
                    if completed_at >= deadline {
                        exhausted()
                    } else {
                        res
                    }
                }
                Err(_) => {
                    guard.2 = false;
                    Err(PluginDispatchError::Plugin(PluginError::ExecutionFailed(
                        PluginExecutionError::InternalError,
                    )))
                }
            },
            () = &mut timer => {
                guard.0.cancel();
                exhausted()
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lupum_plugin::{
        PLUGIN_ABI_VERSION, PluginInvocationPermit, PluginLicense, PluginVersion,
    };
    use std::sync::atomic::{AtomicUsize, Ordering};

    struct CountingPlugin(RegistrationHandle, Arc<AtomicUsize>);
    impl CapabilityPlugin for CountingPlugin {
        fn invoke(&self, permit: PluginInvocationPermit) -> Result<String, PluginExecutionError> {
            let _call = permit.consume_for(&self.0)?;
            self.1.fetch_add(1, Ordering::SeqCst);
            Ok(r#"{"ok":true}"#.to_owned())
        }
    }

    struct PingTool;
    impl crate::tools::ToolHandler for PingTool {
        fn definition(&self) -> crate::ToolDefinition {
            crate::ToolDefinition {
                name: "ping_ok".to_owned(),
                description: None,
                parameters: serde_json::json!({}),
            }
        }
        fn execute<'a>(&'a self, _: serde_json::Value) -> crate::tools::ToolFuture<'a> {
            Box::pin(async { Ok(serde_json::json!({"pong": true})) })
        }
    }

    #[tokio::test]
    async fn registry_contention_bounds_workers_preserves_budget_and_never_stalls_mcp() {
        let mut hg = default_plugin_host_grant();
        hg.budget.max_tool_calls = Some(4);
        let pipe = ServicePipeline::builder()
            .local_provider("l", "ok")
            .route("r", "l", "v")
            .add()
            .plugin_host_grant(hg)
            .max_concurrent_plugin_calls(2)
            .build()
            .unwrap();
        pipe.register_tool(Arc::new(PingTool));
        let calls = Arc::new(AtomicUsize::new(0));
        let peer_calls = Arc::new(AtomicUsize::new(0));
        let mk_manifest = |id: &str| PluginManifest {
            abi_version: PLUGIN_ABI_VERSION.to_owned(),
            plugin_id: PluginId::new(id).unwrap(),
            version: PluginVersion::new("0.1.0").unwrap(),
            license: PluginLicense::MitOrApache2,
            requested_capabilities: CapabilitySet::from_slice(&[
                Capability::DomainPlugin,
                Capability::ToolInvoke,
            ]),
            max_data_classification: DataClassification::Confidential,
            operations: BTreeSet::from([OperationName::new("run").unwrap()]),
            max_payload_bytes: 1024,
            budget: BudgetCeiling {
                max_tool_calls: Some(1),
                ..Default::default()
            },
        };
        let c = Arc::clone(&calls);
        pipe.register_plugin(mk_manifest("a.contend"), move |h| {
            Box::new(CountingPlugin(h, c))
        })
        .unwrap();
        let pc = Arc::clone(&peer_calls);
        pipe.register_plugin(mk_manifest("a.peer"), move |h| {
            Box::new(CountingPlugin(h, pc))
        })
        .unwrap();

        let mk_req = || {
            PluginInvokeRequest::new(
                PluginId::new("a.contend").unwrap(),
                OperationName::new("run").unwrap(),
                "{}",
            )
        };
        let mk_peer_req = || {
            PluginInvokeRequest::new(
                PluginId::new("a.peer").unwrap(),
                OperationName::new("run").unwrap(),
                "{}",
            )
        };
        let (locked_tx, locked_rx) = std::sync::mpsc::channel();
        let (release_tx, release_rx) = std::sync::mpsc::channel();
        let lock_pipe = pipe.clone();
        let holder = std::thread::spawn(move || {
            let _write_lock = lock_pipe.plugins.write().unwrap();
            let _ = locked_tx.send(());
            let _ = release_rx.recv_timeout(Duration::from_secs(5));
        });
        locked_rx.recv_timeout(Duration::from_secs(2)).unwrap();

        // Under contention, per-plugin isolation (limit=1 for max_concurrent=2) bounds
        // `a.contend` to 1 permit BEFORE queueing so a 2nd `a.contend` call immediately gets
        // Overloaded(1) and leaves the remaining global permit available for unrelated `a.peer`.
        let t0 = Instant::now();
        let res1 = pipe
            .invoke_plugin_async_inner(
                mk_req(),
                Duration::from_millis(50),
                true,
                false,
                Some(Some("s_contend")),
            )
            .await;
        assert_eq!(
            res1,
            Err(PluginDispatchError::Plugin(PluginError::ExecutionFailed(
                PluginExecutionError::ResourceExhausted
            )))
        );
        assert_eq!(
            pipe.invoke_plugin_async_inner(
                mk_req(),
                Duration::from_millis(50),
                true,
                false,
                Some(Some("s_contend")),
            )
            .await,
            Err(PluginDispatchError::Overloaded { max_concurrent: 1 })
        );
        assert!(t0.elapsed() < Duration::from_millis(800));

        // Queue unrelated `a.peer` onto the remaining global permit while write lock is held.
        let mut peer_fut =
            Box::pin(pipe.invoke_plugin_async_with_timeout(mk_peer_req(), Duration::from_secs(5)));
        let mut cx = std::task::Context::from_waker(std::task::Waker::noop());
        assert!(std::future::Future::poll(peer_fut.as_mut(), &mut cx).is_pending());

        // Unrelated MCP calls never acquire the plugin registry lock, so MCP admission +
        // host budget reservation completes immediately on this single-worker Tokio runtime
        // even while the plugin registry write lock is held.
        let mcp_req = serde_json::json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "tools/call",
            "params": {
                "name": "ping_ok",
                "arguments": {},
                "_meta": {"session_id": "mcp_contend"}
            }
        })
        .to_string();
        let t_mcp = Instant::now();
        let mcp_out = tokio::time::timeout(
            Duration::from_millis(300),
            crate::mcp::handle_mcp_json(&pipe, &mcp_req),
        )
        .await
        .expect("MCP must not stall on contended plugin registry");
        assert!(
            t_mcp.elapsed() < Duration::from_millis(300),
            "MCP stalled synchronously on plugin registry lock: {:?}",
            t_mcp.elapsed()
        );
        assert!(
            mcp_out.contains("pong"),
            "unexpected mcp response: {mcp_out}"
        );

        let _ = release_tx.send(());
        holder.join().unwrap();

        // Unrelated `a.peer` was admitted during contention and completes cleanly after unlock.
        assert!(peer_fut.await.is_ok());
        assert_eq!(peer_calls.load(Ordering::SeqCst), 1);

        // Wait for the two cancelled blocking readers to exit cleanly and drop their permits.
        let mut recovered = None;
        for _ in 0..40 {
            match pipe
                .invoke_plugin_http_async(mk_req(), Some("s_contend"))
                .await
            {
                Err(PluginDispatchError::Overloaded { .. }) => {
                    tokio::time::sleep(Duration::from_millis(10)).await;
                }
                other => {
                    recovered = Some(other);
                    break;
                }
            }
        }
        // Cancelled calls spent zero budget and ran zero callbacks for "s_contend".
        assert!(recovered.expect("permits released").is_ok());
        assert_eq!(calls.load(Ordering::SeqCst), 1);
        let denied = pipe
            .invoke_plugin_http_async(mk_req(), Some("s_contend"))
            .await;
        assert!(matches!(
            denied,
            Err(PluginDispatchError::Plugin(PluginError::PolicyDenied(_)))
        ));
    }

    #[test]
    fn async_plugin_dispatch_fails_closed_without_time_driver_and_runs_zero_callbacks() {
        let pipe = ServicePipeline::builder()
            .local_provider("l", "ok")
            .route("r", "l", "v")
            .add()
            .build()
            .unwrap();
        let calls = Arc::new(AtomicUsize::new(0));
        let manifest = PluginManifest {
            abi_version: PLUGIN_ABI_VERSION.to_owned(),
            plugin_id: PluginId::new("a.notime").unwrap(),
            version: PluginVersion::new("0.1.0").unwrap(),
            license: PluginLicense::MitOrApache2,
            requested_capabilities: CapabilitySet::from_slice(&[
                Capability::DomainPlugin,
                Capability::ToolInvoke,
            ]),
            max_data_classification: DataClassification::Confidential,
            operations: BTreeSet::from([OperationName::new("run").unwrap()]),
            max_payload_bytes: 1024,
            budget: BudgetCeiling::default(),
        };
        let c = Arc::clone(&calls);
        pipe.register_plugin(manifest, move |h| Box::new(CountingPlugin(h, c)))
            .unwrap();

        let rt = tokio::runtime::Builder::new_current_thread()
            .build()
            .unwrap();
        let req = PluginInvokeRequest::new(
            PluginId::new("a.notime").unwrap(),
            OperationName::new("run").unwrap(),
            "{}",
        );
        let res = rt.block_on(pipe.invoke_plugin_async(req));
        assert_eq!(
            res,
            Err(PluginDispatchError::Plugin(PluginError::ExecutionFailed(
                PluginExecutionError::InternalError
            )))
        );
        assert_eq!(calls.load(Ordering::SeqCst), 0);
    }

    #[tokio::test]
    async fn contended_replacement_race_runs_neither_generation() {
        let pipe = ServicePipeline::builder()
            .local_provider("l", "ok")
            .route("r", "l", "v")
            .add()
            .max_concurrent_plugin_calls(2)
            .build()
            .unwrap();
        let gen1_calls = Arc::new(AtomicUsize::new(0));
        let gen2_calls = Arc::new(AtomicUsize::new(0));
        let mk_manifest = || PluginManifest {
            abi_version: PLUGIN_ABI_VERSION.to_owned(),
            plugin_id: PluginId::new("a.contend_swap").unwrap(),
            version: PluginVersion::new("0.1.0").unwrap(),
            license: PluginLicense::MitOrApache2,
            requested_capabilities: CapabilitySet::from_slice(&[
                Capability::DomainPlugin,
                Capability::ToolInvoke,
            ]),
            max_data_classification: DataClassification::Confidential,
            operations: BTreeSet::from([OperationName::new("run").unwrap()]),
            max_payload_bytes: 1024,
            budget: BudgetCeiling::default(),
        };
        let c1 = Arc::clone(&gen1_calls);
        pipe.register_plugin(mk_manifest(), move |h| Box::new(CountingPlugin(h, c1)))
            .unwrap();

        let (locked_tx, locked_rx) = std::sync::mpsc::channel();
        let (swap_tx, swap_rx) = std::sync::mpsc::channel();
        let lock_pipe = pipe.clone();
        let c2 = Arc::clone(&gen2_calls);
        let holder = std::thread::spawn(move || {
            let mut write_guard = lock_pipe.plugins.write().unwrap();
            let _ = locked_tx.send(());
            let _ = swap_rx.recv_timeout(Duration::from_secs(5));
            let removed = write_guard.unregister(&PluginId::new("a.contend_swap").unwrap());
            write_guard
                .register(mk_manifest(), move |h| Box::new(CountingPlugin(h, c2)))
                .unwrap();
            drop(write_guard);
            drop(removed);
        });
        locked_rx.recv_timeout(Duration::from_secs(2)).unwrap();

        // Poll once while `plugins.write()` is held so `try_read()` hits `WouldBlock` and queues
        // on the contended path bound to gen 1's registration_id before the swap commits.
        let req = PluginInvokeRequest::new(
            PluginId::new("a.contend_swap").unwrap(),
            OperationName::new("run").unwrap(),
            "{}",
        );
        let mut fut = Box::pin(pipe.invoke_plugin_async_with_timeout(req, Duration::from_secs(5)));
        let mut cx = std::task::Context::from_waker(std::task::Waker::noop());
        assert!(std::future::Future::poll(fut.as_mut(), &mut cx).is_pending());

        let _ = swap_tx.send(());
        holder.join().unwrap();

        let res = fut.await;
        assert!(
            matches!(
                res,
                Err(PluginDispatchError::Plugin(PluginError::PolicyDenied(_)))
            ),
            "contended replacement must be rejected, got {res:?}"
        );
        assert_eq!(gen1_calls.load(Ordering::SeqCst), 0);
        assert_eq!(gen2_calls.load(Ordering::SeqCst), 0);
    }

    #[tokio::test]
    async fn delayed_await_rejects_late_plugin_completion_past_deadline() {
        struct SlowSignalPlugin {
            handle: RegistrationHandle,
            sleep_for: Duration,
            done_tx: std::sync::Mutex<Option<std::sync::mpsc::Sender<()>>>,
            completed: Arc<std::sync::atomic::AtomicBool>,
        }
        impl CapabilityPlugin for SlowSignalPlugin {
            fn invoke(
                &self,
                permit: PluginInvocationPermit,
            ) -> Result<String, PluginExecutionError> {
                let _call = permit.consume_for(&self.handle)?;
                std::thread::sleep(self.sleep_for);
                self.completed.store(true, Ordering::SeqCst);
                if let Some(tx) = self.done_tx.lock().unwrap().take() {
                    let _ = tx.send(());
                }
                Ok(r#"{"late":true}"#.to_owned())
            }
        }

        let pipe = ServicePipeline::builder()
            .local_provider("l", "ok")
            .route("r", "l", "v")
            .add()
            .max_concurrent_plugin_calls(1)
            .build()
            .unwrap();
        let (done_tx, done_rx) = std::sync::mpsc::channel();
        let completed = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let manifest = PluginManifest {
            abi_version: PLUGIN_ABI_VERSION.to_owned(),
            plugin_id: PluginId::new("a.late").unwrap(),
            version: PluginVersion::new("0.1.0").unwrap(),
            license: PluginLicense::MitOrApache2,
            requested_capabilities: CapabilitySet::from_slice(&[
                Capability::DomainPlugin,
                Capability::ToolInvoke,
            ]),
            max_data_classification: DataClassification::Confidential,
            operations: BTreeSet::from([OperationName::new("run").unwrap()]),
            max_payload_bytes: 1024,
            budget: BudgetCeiling::default(),
        };
        let done_flag = Arc::clone(&completed);
        pipe.register_plugin(manifest, move |handle| {
            Box::new(SlowSignalPlugin {
                handle,
                sleep_for: Duration::from_millis(80),
                done_tx: std::sync::Mutex::new(Some(done_tx)),
                completed: done_flag,
            })
        })
        .unwrap();

        let req = PluginInvokeRequest::new(
            PluginId::new("a.late").unwrap(),
            OperationName::new("run").unwrap(),
            "{}",
        );
        let mut fut =
            Box::pin(pipe.invoke_plugin_async_with_timeout(req, Duration::from_millis(30)));
        let mut cx = std::task::Context::from_waker(std::task::Waker::noop());
        assert!(std::future::Future::poll(fut.as_mut(), &mut cx).is_pending());

        // Block the awaiting thread until AFTER both the 30ms deadline and the 80ms callback have
        // completed so both select! branches are ready simultaneously on the next poll.
        done_rx.recv_timeout(Duration::from_secs(2)).unwrap();
        std::thread::sleep(Duration::from_millis(25));

        let res = fut.await;
        assert_eq!(
            res,
            Err(PluginDispatchError::Plugin(PluginError::ExecutionFailed(
                PluginExecutionError::ResourceExhausted
            )))
        );
        assert!(completed.load(Ordering::SeqCst));
    }

    #[tokio::test]
    async fn replacement_preserves_per_plugin_semaphore_while_timed_out_callback_runs() {
        struct GatePlugin {
            handle: RegistrationHandle,
            entered_tx: std::sync::Mutex<Option<std::sync::mpsc::Sender<()>>>,
            release_rx: std::sync::Mutex<std::sync::mpsc::Receiver<()>>,
        }
        impl CapabilityPlugin for GatePlugin {
            fn invoke(
                &self,
                permit: PluginInvocationPermit,
            ) -> Result<String, PluginExecutionError> {
                let _call = permit.consume_for(&self.handle)?;
                if let Some(tx) = self.entered_tx.lock().unwrap().take() {
                    let _ = tx.send(());
                }
                let _ = self
                    .release_rx
                    .lock()
                    .unwrap()
                    .recv_timeout(Duration::from_secs(5));
                Ok(r#"{"done":true}"#.to_owned())
            }
        }

        // max_concurrent=2 -> per_plugin_limit=1.
        let pipe = ServicePipeline::builder()
            .local_provider("l", "ok")
            .route("r", "l", "v")
            .add()
            .max_concurrent_plugin_calls(2)
            .build()
            .unwrap();
        let mk_manifest = |id: &str| PluginManifest {
            abi_version: PLUGIN_ABI_VERSION.to_owned(),
            plugin_id: PluginId::new(id).unwrap(),
            version: PluginVersion::new("0.1.0").unwrap(),
            license: PluginLicense::MitOrApache2,
            requested_capabilities: CapabilitySet::from_slice(&[
                Capability::DomainPlugin,
                Capability::ToolInvoke,
            ]),
            max_data_classification: DataClassification::Confidential,
            operations: BTreeSet::from([OperationName::new("run").unwrap()]),
            max_payload_bytes: 1024,
            budget: BudgetCeiling::default(),
        };
        let (entered_tx, entered_rx) = std::sync::mpsc::channel();
        let (release_tx, release_rx) = std::sync::mpsc::channel();
        let healthy_calls = Arc::new(AtomicUsize::new(0));
        let gen2_calls = Arc::new(AtomicUsize::new(0));
        pipe.register_plugin(mk_manifest("a.slow"), move |handle| {
            Box::new(GatePlugin {
                handle,
                entered_tx: std::sync::Mutex::new(Some(entered_tx)),
                release_rx: std::sync::Mutex::new(release_rx),
            })
        })
        .unwrap();
        let hc = Arc::clone(&healthy_calls);
        pipe.register_plugin(mk_manifest("a.healthy"), move |h| {
            Box::new(CountingPlugin(h, hc))
        })
        .unwrap();

        let slow_req = || {
            PluginInvokeRequest::new(
                PluginId::new("a.slow").unwrap(),
                OperationName::new("run").unwrap(),
                "{}",
            )
        };
        let healthy_req = PluginInvokeRequest::new(
            PluginId::new("a.healthy").unwrap(),
            OperationName::new("run").unwrap(),
            "{}",
        );

        let timed = pipe
            .invoke_plugin_async_with_timeout(slow_req(), Duration::from_millis(40))
            .await;
        assert_eq!(
            timed,
            Err(PluginDispatchError::Plugin(PluginError::ExecutionFailed(
                PluginExecutionError::ResourceExhausted
            )))
        );
        entered_rx.recv_timeout(Duration::from_secs(2)).unwrap();

        // Replace `a.slow` while gen 1's timed-out callback still holds its permit: gen 2 MUST
        // inherit the same per-plugin semaphore (Overloaded(1)) so `a.healthy` is never starved.
        assert!(pipe.unregister_plugin(&PluginId::new("a.slow").unwrap()));
        let g2c = Arc::clone(&gen2_calls);
        pipe.register_plugin(mk_manifest("a.slow"), move |h| {
            Box::new(CountingPlugin(h, g2c))
        })
        .unwrap();
        assert_eq!(
            pipe.invoke_plugin_async(slow_req()).await,
            Err(PluginDispatchError::Overloaded { max_concurrent: 1 })
        );
        assert!(pipe.invoke_plugin_async(healthy_req).await.is_ok());
        assert_eq!(healthy_calls.load(Ordering::SeqCst), 1);
        assert_eq!(gen2_calls.load(Ordering::SeqCst), 0);

        // Once gen 1 finishes and drops its permit, gen 2 immediately admits cleanly.
        let _ = release_tx.send(());
        let mut admitted = false;
        for _ in 0..40 {
            match pipe.invoke_plugin_async(slow_req()).await {
                Err(PluginDispatchError::Overloaded { .. }) => {
                    tokio::time::sleep(Duration::from_millis(10)).await;
                }
                Ok(_) => {
                    admitted = true;
                    break;
                }
                Err(other) => panic!("unexpected gen 2 error after drain: {other:?}"),
            }
        }
        assert!(admitted && gen2_calls.load(Ordering::SeqCst) == 1);
    }

    #[tokio::test]
    async fn http_classification_runs_off_event_loop_after_admission() {
        let pipe = ServicePipeline::builder()
            .local_provider("l", "ok")
            .route("r", "l", "v")
            .add()
            .max_concurrent_plugin_calls(2)
            .build()
            .unwrap();
        pipe.register_tool(Arc::new(PingTool));
        let calls = Arc::new(AtomicUsize::new(0));
        let manifest = PluginManifest {
            abi_version: PLUGIN_ABI_VERSION.to_owned(),
            plugin_id: PluginId::new("a.cls").unwrap(),
            version: PluginVersion::new("0.1.0").unwrap(),
            license: PluginLicense::MitOrApache2,
            requested_capabilities: CapabilitySet::from_slice(&[
                Capability::DomainPlugin,
                Capability::ToolInvoke,
            ]),
            max_data_classification: DataClassification::Confidential,
            operations: BTreeSet::from([OperationName::new("run").unwrap()]),
            max_payload_bytes: 64 * 1024,
            budget: BudgetCeiling::default(),
        };
        let c = Arc::clone(&calls);
        pipe.register_plugin(manifest, move |h| Box::new(CountingPlugin(h, c)))
            .unwrap();

        // Unknown plugin rejects immediately without classifying a large wide JSON payload.
        let wide_items: Vec<String> = (0..1_500).map(|i| format!(r#""item_{i}""#)).collect();
        let wide_payload = format!(r#"{{"items":[{}]}}"#, wide_items.join(","));
        let unknown_req = PluginInvokeRequest::new(
            PluginId::new("a.missing").unwrap(),
            OperationName::new("run").unwrap(),
            wide_payload.clone(),
        );
        assert_eq!(
            pipe.invoke_plugin_http_async(unknown_req, None).await,
            Err(PluginDispatchError::Plugin(PluginError::UnknownPlugin))
        );

        // Concurrent classification-heavy HTTP calls run in the blocking pool without stalling
        // an unrelated MCP request on this single-worker Tokio runtime.
        let (started_tx, started_rx) = std::sync::mpsc::channel();
        let p1 = pipe.clone();
        let p2 = pipe.clone();
        let wp1 = wide_payload.clone();
        let j1 = tokio::spawn(async move {
            let _ = started_tx.send(());
            let req = PluginInvokeRequest::new(
                PluginId::new("a.cls").unwrap(),
                OperationName::new("run").unwrap(),
                wp1,
            );
            p1.invoke_plugin_http_async(req, Some("cls_s1")).await
        });
        let j2 = tokio::spawn(async move {
            let req = PluginInvokeRequest::new(
                PluginId::new("a.cls").unwrap(),
                OperationName::new("run").unwrap(),
                wide_payload,
            );
            p2.invoke_plugin_http_async(req, Some("cls_s2")).await
        });
        // Yield until the spawned task has actually entered `invoke_plugin_http_async` and
        // dispatched classification onto the blocking pool before measuring MCP latency.
        while started_rx.try_recv().is_err() {
            tokio::task::yield_now().await;
        }
        tokio::task::yield_now().await;
        let mcp_req = serde_json::json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "tools/call",
            "params": { "name": "ping_ok", "arguments": {} }
        })
        .to_string();
        let t_mcp = Instant::now();
        let mcp_out = tokio::time::timeout(
            Duration::from_millis(300),
            crate::mcp::handle_mcp_json(&pipe, &mcp_req),
        )
        .await
        .expect("event loop stalled during HTTP plugin payload classification");
        assert!(t_mcp.elapsed() < Duration::from_millis(300));
        assert!(mcp_out.contains("pong"));
        let (r1, r2) = (j1.await.unwrap(), j2.await.unwrap());
        assert!(r1.is_ok() || matches!(r1, Err(PluginDispatchError::Overloaded { .. })));
        assert!(r2.is_ok() || matches!(r2, Err(PluginDispatchError::Overloaded { .. })));
    }
}
