//! The gateway's versioned manifest and registration boundary.
//! Import these types together. The 0.1.3 standalone crate defined a
//! distinct Rust trait, and `lupum-plugin` 0.1.4+ binds `lupum` operations.
//!
//! ```rust
//! use std::collections::BTreeSet;
//! use maximus::lupum_plugin::{
//!     CapabilityPlugin, LicensePolicy, OperationName, PLUGIN_ABI_VERSION, PluginExecutionError,
//!     PluginId, PluginInvocationPermit, PluginLicense, PluginManifest, PluginRegistry, PluginVersion,
//!     RegistrationHandle,
//!     beowulf::PolicyEnforcer,
//!     wolves::{
//!         BudgetCeiling, Capability, CapabilitySet, DEFAULT_MAX_TOOL_ARG_BYTES, DataClassification,
//!         PolicyGrant, PrincipalId, ToolAccessMode, ToolPolicy, WolfgangConfig,
//!     },
//! };
//!
//! struct EchoPlugin(RegistrationHandle);
//!
//! impl CapabilityPlugin for EchoPlugin {
//!     fn invoke(&self, permit: PluginInvocationPermit) -> Result<String, PluginExecutionError> {
//!         let call = permit.consume_for(&self.0)?;
//!         let (op, args, _) = call.into_parts();
//!         Ok(format!(r#"{{"op":"{op}","echo":{args}}}"#))
//!     }
//! }
//!
//! let host_grant = PolicyGrant {
//!     principal: PrincipalId::new("lupum-host").unwrap(),
//!     capabilities: CapabilitySet::from_slice(&[Capability::DomainPlugin, Capability::ToolInvoke]),
//!     max_egress_classification: DataClassification::Confidential,
//!     tool_policy: ToolPolicy {
//!         mode: ToolAccessMode::DenyList(BTreeSet::new()),
//!         max_arg_bytes: DEFAULT_MAX_TOOL_ARG_BYTES,
//!     },
//!     budget: BudgetCeiling::default(),
//! };
//! let enforcer = PolicyEnforcer::new(host_grant, WolfgangConfig::strict_preset()).unwrap();
//! let mut registry = PluginRegistry::new(enforcer, LicensePolicy::permissive_only());
//!
//! let manifest = PluginManifest {
//!     abi_version: PLUGIN_ABI_VERSION.to_owned(),
//!     plugin_id: PluginId::new("lupum.ops:slo-v1").unwrap(),
//!     version: PluginVersion::new("0.1.2").unwrap(),
//!     license: PluginLicense::MitOrApache2,
//!     requested_capabilities: CapabilitySet::from_slice(&[
//!         Capability::DomainPlugin,
//!         Capability::ToolInvoke,
//!     ]),
//!     max_data_classification: DataClassification::Internal,
//!     operations: BTreeSet::from([OperationName::new("echo").unwrap()]),
//!     max_payload_bytes: 4_096,
//!     budget: BudgetCeiling::default(),
//! };
//!
//! registry
//!     .register(manifest, |handle| Box::new(EchoPlugin(handle)))
//!     .unwrap();
//!
//! let out = registry
//!     .dispatch(
//!         &PluginId::new("lupum.ops:slo-v1").unwrap(),
//!         &OperationName::new("echo").unwrap(),
//!         r#"{"ok":true}"#,
//!         DataClassification::Internal,
//!         false,
//!         0,
//!     )
//!     .unwrap();
//! assert_eq!(out.payload_json, r#"{"op":"echo","echo":{"ok":true}}"#);
//! ```

pub use beowulf;
pub use wolves;

pub mod manifest;
pub mod registry;
pub mod settlement;

pub use manifest::{
    MAX_DECLARED_OPERATIONS, MAX_OPERATION_NAME_BYTES, MAX_PLUGIN_ID_BYTES,
    MAX_PLUGIN_PAYLOAD_BYTES, MAX_PLUGIN_VERSION_BYTES, ManifestError, OperationName,
    OperationNameError, PLUGIN_ABI_VERSION, PluginId, PluginIdError, PluginLicense, PluginManifest,
    PluginVersion, PluginVersionError,
};
pub use registry::{
    BuiltPluginRegistration, CapabilityPlugin, LicensePolicy, PluginError, PluginExecutionError,
    PluginInvocationPermit, PluginOutput, PluginRegistry, PreparedPluginDispatch,
    PreparedPluginRegistration, RegistrationHandle, RemovedPlugin,
};
pub use settlement::{DiscardedSettlement, PendingSettlement};
