# lupum-plugin

`lupum-plugin` is the LUPUM capability-gated plugin boundary (`#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, `MIT OR Apache-2.0`) built on `wolves` and `beowulf`. It lets permissive hosts embed external domain tools, Python/TypeScript callbacks, or copyleft/proprietary extensions behind explicit license policies, monotonic capability attenuation, checked invocation permits, and RAII mutation settlement.

## What It Provides

- **Validated manifest contract (`PluginManifest`, `PLUGIN_ABI_VERSION`):** Declares a strict `PluginId` (`1..=120` bytes starting with `[a-z0-9]`, charset `[a-z0-9._:-]`, no `..`), `PluginVersion`, `PluginLicense`, requested `wolves::CapabilitySet`, egress `DataClassification` ceiling, declared `OperationName` set, payload byte cap, and `BudgetCeiling`.
- **Explicit license separation (`LicensePolicy`):** Defaults to `LicensePolicy::permissive_only()` (`MIT OR Apache-2.0`) so copyleft or proprietary plugins fail closed unless the host explicitly opts in via `LicensePolicy::AllowAll` or a custom allowlist.
- **Two-phase registry (`PluginRegistry`):** Offers convenience `register`/`dispatch` methods (which invoke factories and callbacks synchronously) alongside split `prepare_registration`/`commit_registration` and `prepare_dispatch`/`execute` phases plus `unregister`/`clear` returning `RemovedPlugin`. Lock-owning hosts must use the split phases and drop their lock guard before calling `build`, `execute`, or dropping `RemovedPlugin` so reentrant callbacks cannot deadlock.
- **Unforgeable invocation tokens (`RegistrationHandle`, `PluginInvocationPermit`):** `PluginInvocationPermit::consume_for(&handle)` verifies that the permit belongs to the exact registry instance and registered plugin before releasing sanitized arguments.
- **Bidirectional enforcement & RAII settlement (`PendingSettlement`):** Every input and output JSON payload unconditionally undergoes RFC 8259 structural validation (rejecting duplicate keys) and payload-size checks. Scanning and sensitive-data masking follow the host's `WolfgangConfig` (`WolfgangConfig::default()` leaves scanning/masking off; `WolfgangConfig::strict_preset()` enables blocking prompt-injection/exploit scanners and baseline credential masking within its configured `max_scan_bytes` window, with `mask_emails` opt-in and truncation reported via `BoundedSecurityReport::scan_truncated`, and `PluginRegistry` fails closed if `Confidential` external egress is attempted without both `mask_sensitive` and `mask_responses` enabled). `PendingSettlement` commits staged host mutations only when execution and output checks succeed and discards them automatically on failure or drop.

## Install

```toml
[dependencies]
lupum-plugin = "0.1.2"
```

Enable serialization with the `serde` feature:

```toml
[dependencies]
lupum-plugin = { version = "0.1.2", features = ["serde"] }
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

## Other Languages & Hosted Tools

The LUPUM capability-gated plugin host is exposed natively in Rust, Python, TypeScript/Node.js, and Ruby, with full documentation and interactive console at [lupum.io](https://lupum.io):

- **Rust:** [`lupum`](https://github.com/LupumLabs/lupum/tree/main/engine/host) (`cargo add lupum` / `cargo install lupum`), [`lupi`](https://github.com/LupumLabs/lupum/tree/main/engine/lupi)
- **Python:** [`lupum`](https://github.com/LupumLabs/lupum/tree/main/engine/py) (`pip install lupum`)
- **TypeScript / Node.js:** [`lupum`](https://github.com/LupumLabs/lupum/tree/main/engine/ts) (`npm install lupum`)
- **Ruby:** [`lupum`](https://github.com/LupumLabs/lupum/tree/main/engine/rb) (`gem install lupum`)
- **Hosted Console & Docs:** [lupum.io/console](https://lupum.io/console/), [lupum.io/docs](https://lupum.io/docs/), [lupum.io/downloads](https://lupum.io/downloads/)

## LUPUM Ecosystem Repositories

| Repository | License | Scope |
| --- | --- | --- |
| [`LupumLabs/lupum`](https://github.com/LupumLabs/lupum) | `MIT OR Apache-2.0` | Core `#![no_std]` kernels (`loup`, `lupe`, `lupo`, `loopem`, `wolves`, `beowulf`, `lupum-plugin`), `lupum` gateway & CLI, `lupi` monitor, and Python/TypeScript/Ruby SDKs |
| [`LupumLabs/wolfgang`](https://github.com/LupumLabs/wolfgang) | `AGPL-3.0` | Agentic harness and related AGPL-3.0 execution kernels |
| [`LupumLabs/marcellus`](https://github.com/LupumLabs/marcellus) | Repository license | RL environments, physics/audio/domain verifiers, and related work |
| [`LupumLabs/merci`](https://github.com/LupumLabs/merci) | Repository license | CI/CD pipelines, proof/safety auditing, and verification gates |

## License

Dual-licensed under either the MIT License or the Apache License, Version 2.0, at your option.
