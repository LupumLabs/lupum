# lupum-plugin

`lupum-plugin` is LUPUM's capability-gated plugin boundary (`#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, `MIT OR Apache-2.0`), built on `wolves` and `beowulf`. It lets permissive hosts embed external domain tools, Python/TypeScript callbacks, or copyleft/proprietary extensions behind explicit license policies, monotonic capability attenuation, unforgeable invocation permits, and RAII mutation settlement.

## What It Provides

- **Validated plugin manifests (`PluginManifest`, `PLUGIN_ABI_VERSION`):** Enforces a strict `PluginId` (`1..=120` bytes starting with `[a-z0-9]`, charset `[a-z0-9._:-]`, no `..`), `PluginVersion`, `PluginLicense`, requested `wolves::CapabilitySet`, egress `DataClassification` ceiling, declared `OperationName` set, payload byte cap, and `BudgetCeiling`.
- **Explicit license boundaries (`LicensePolicy`):** Every registry requires a license policy. `LicensePolicy::permissive_only()` admits `MIT OR Apache-2.0` plugins and rejects copyleft or proprietary ones; hosts can opt into other licenses with `LicensePolicy::AllowAll` or a custom allowlist.
- **Lock-safe two-phase registry (`PluginRegistry`):** Provides direct `register` / `dispatch` methods alongside split `prepare_registration` / `commit_registration` and `prepare_dispatch` / `execute` phases, plus `unregister` / `clear` returning `RemovedPlugin`. Hosts holding a lock around the registry should use the split phases and drop the lock before calling `build`, calling `execute`, or dropping `RemovedPlugin` so reentrant callbacks cannot deadlock.
- **Unforgeable invocation permits (`RegistrationHandle`, `PluginInvocationPermit`):** `PluginInvocationPermit::consume_for(&handle)` verifies that the permit belongs to the exact registry instance and registered plugin before exposing sanitized arguments.
- **Bidirectional sanitization and RAII settlement (`PendingSettlement`):** Every input and output JSON payload is checked for RFC 8259 validity (rejecting duplicate keys) and payload size. Scanning and masking follow the host's `WolfgangConfig`: `WolfgangConfig::default()` leaves scanning and masking off, whereas `WolfgangConfig::strict_preset()` enables blocking prompt-injection/exploit scanning within `max_scan_bytes` (flagging truncation via `BoundedSecurityReport::scan_truncated`) and baseline credential masking (with `mask_emails` opt-in). `PluginRegistry` fails closed if `Confidential` external egress is attempted without both `mask_sensitive` and `mask_responses` enabled. `PendingSettlement` commits staged host mutations only when execution and output checks succeed, discarding them automatically on failure or drop.

## Install

```toml
[dependencies]
lupum-plugin = "0.1.3"
```

With serialization support:

```toml
[dependencies]
lupum-plugin = { version = "0.1.3", features = ["serde"] }
```

## Quick Example

```rust
use std::collections::BTreeSet;
use lupum_plugin::{
    CapabilityPlugin, LicensePolicy, OperationName, PLUGIN_ABI_VERSION, PluginExecutionError,
    PluginId, PluginInvocationPermit, PluginLicense, PluginManifest, PluginRegistry, PluginVersion,
    RegistrationHandle,
    beowulf::PolicyEnforcer,
    wolves::{
        BudgetCeiling, Capability, CapabilitySet, DEFAULT_MAX_TOOL_ARG_BYTES, DataClassification,
        PolicyGrant, PrincipalId, ToolAccessMode, ToolPolicy, WolfgangConfig,
    },
};

struct EchoPlugin(RegistrationHandle);

impl CapabilityPlugin for EchoPlugin {
    fn invoke(&self, permit: PluginInvocationPermit) -> Result<String, PluginExecutionError> {
        let call = permit.consume_for(&self.0)?;
        let (op, args, _) = call.into_parts();
        Ok(format!(r#"{{"op":"{op}","echo":{args}}}"#))
    }
}

let host_grant = PolicyGrant {
    principal: PrincipalId::new("lupum-host").unwrap(),
    capabilities: CapabilitySet::from_slice(&[Capability::DomainPlugin, Capability::ToolInvoke]),
    max_egress_classification: DataClassification::Confidential,
    tool_policy: ToolPolicy {
        mode: ToolAccessMode::DenyList(BTreeSet::new()),
        max_arg_bytes: DEFAULT_MAX_TOOL_ARG_BYTES,
    },
    budget: BudgetCeiling::default(),
};
let enforcer = PolicyEnforcer::new(host_grant, WolfgangConfig::strict_preset()).unwrap();
let mut registry = PluginRegistry::new(enforcer, LicensePolicy::permissive_only());

let manifest = PluginManifest {
    abi_version: PLUGIN_ABI_VERSION.to_owned(),
    plugin_id: PluginId::new("lupum.ops:slo-v1").unwrap(),
    version: PluginVersion::new("0.1.2").unwrap(),
    license: PluginLicense::MitOrApache2,
    requested_capabilities: CapabilitySet::from_slice(&[
        Capability::DomainPlugin,
        Capability::ToolInvoke,
    ]),
    max_data_classification: DataClassification::Internal,
    operations: BTreeSet::from([OperationName::new("echo").unwrap()]),
    max_payload_bytes: 4_096,
    budget: BudgetCeiling::default(),
};

registry
    .register(manifest, |handle| Box::new(EchoPlugin(handle)))
    .unwrap();

let out = registry
    .dispatch(
        &PluginId::new("lupum.ops:slo-v1").unwrap(),
        &OperationName::new("echo").unwrap(),
        r#"{"ok":true}"#,
        DataClassification::Internal,
        false,
        0,
    )
    .unwrap();
assert_eq!(out.payload_json, r#"{"op":"echo","echo":{"ok":true}}"#);
```

## JSON Manifest

With the `serde` feature enabled, `PluginManifest` deserializes and validates directly from JSON. Here is the manifest from the example above:

```json
{
  "abi_version": "lupum:capability/plugin@0.1.2",
  "plugin_id": "lupum.ops:slo-v1",
  "version": "0.1.2",
  "license": "mit_or_apache2",
  "requested_capabilities": ["domain_plugin", "tool_invoke"],
  "max_data_classification": "internal",
  "operations": ["echo"],
  "max_payload_bytes": 4096
}
```

Valid `license` values are `mit_or_apache2`, `agpl3`, `proprietary`, and `other`. `budget` is optional. `max_data_classification` bounds external egress only; local calls may still carry higher-classified data.

## Documentation & Ecosystem

- API reference: [docs.rs/lupum-plugin](https://docs.rs/lupum-plugin)
- Gateway, CLI, monitor, and Python / TypeScript / Ruby SDKs: [LupumLabs/lupum](https://github.com/LupumLabs/lupum) and [lupum.io](https://lupum.io)
- Requires Rust 1.98 or later.

## License

Dual-licensed under [MIT](https://opensource.org/licenses/MIT) or [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), at your option.
