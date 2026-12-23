//! `lupum-plugin`: MIT/Apache-2.0 capability-gated plugin contract for `lupum` and `wolfgang`,
//! modeled on `marceline`'s static capability attenuation and RAII settlement boundary.
//!
//! Design invariants:
//! - `#![no_std]` with `alloc`, zero I/O, zero `async` runtime coupling, and `#![forbid(unsafe_code)]`.
//! - Every plugin declares a validated [`PluginManifest`] carrying its ABI version, license tier,
//!   requested [`wolves::CapabilitySet`], data-classification ceiling, declared operations, and
//!   payload size cap.
//! - At registration, [`PluginRegistry`] intersects the host [`beowulf::PolicyEnforcer`] with the
//!   plugin's manifest grant via monotonic attenuation: a plugin can never exceed either the host
//!   policy or its own manifest.
//! - Plugins can only be invoked with a single-use, non-`Clone` [`beowulf::EnforcementPermit`],
//!   and plugin JSON outputs are re-validated, scanned, masked, and size-checked before returning.
//! - [`PendingSettlement`] ensures staged host mutations are committed only when both plugin
//!   execution and host validation succeed, discarding automatically on failure or drop.
#![no_std]

extern crate alloc;
#[cfg(test)]
extern crate std;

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

/// Compiles the README examples as doctests.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
struct ReadmeDoctests;
