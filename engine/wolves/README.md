# wolves

`wolves` is the LUPUM deterministic policy kernel (`#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`) for capability grants, data-classification egress boundaries, tool authorization, spend ceilings, and redacted security verdicts. It isolates pure authorization logic from I/O, clocks, and runtimes so every host and plugin boundary evaluates identically across Rust services, embedded environments, and WebAssembly.

## What It Provides

- **Closed capability atoms (`Capability`, `CapabilitySet`):** Compact bitset representation of `ModelRoute`, `ToolInvoke`, `DataEgress`, `StorageRead`, `StorageWrite`, `PolicyMutate`, `AgentLoop`, and `DomainPlugin`.
- **Validated identities and egress ceilings (`PrincipalId`, `DataClassification`):** Enforces `Public < Internal < Confidential < Restricted`. `Restricted` data unconditionally forbids external egress; `Confidential` egress requires active sensitive-data masking.
- **Fallible monotonic attenuation (`PolicyGrant::attenuate`):** Intersecting any parent grant with a child grant can only narrow authority, tool allowlists, payload caps, egress ceilings, and budgets, never widen them.
- **Pure policy evaluation (`evaluate_policy`):** Collects every violated invariant in canonical order as redacted `PolicyViolation` diagnostics without echoing raw secrets.
- **Information-flow spoor lattice (`spoor` module):** Three-axis `Spoor` labels (`DataClassification`, `Integrity`, `SourceSet`), raise-only `Trail` and `Raiser` borrows, downward-closed `Clearance` sinks (`Local` vs `External` reach), `FlowDenial`/`FlowViolation` diagnostics, plus `SensitiveKind::exposure_classification` and `FindingCategory::impugns_integrity`.
- **Bounded security report types (`WolfgangConfig`, `BoundedSecurityReport`, `SecurityReport`):** Shared configuration and finding types used by `beowulf`, `lupum-plugin`, `wolfgang-mcp`, and `lupum`.

## Install

```toml
[dependencies]
wolves = "0.1.2"
```

Enable serialization with the `serde` feature:

```toml
[dependencies]
wolves = { version = "0.1.2", features = ["serde"] }
```

## Quick Example

```rust
use core::num::NonZeroU32;
use wolves::{
    BudgetCeiling, Capability, CapabilitySet, DEFAULT_MAX_TOOL_ARG_BYTES, DataClassification,
    PolicyDecision, PolicyGrant, PolicyRequest, PrincipalId, ToolPolicy, evaluate_policy,
};

let grant = PolicyGrant {
    principal: PrincipalId::new("ops-worker").unwrap(),
    capabilities: CapabilitySet::from_slice(&[Capability::ToolInvoke, Capability::DataEgress]),
    max_egress_classification: DataClassification::Confidential,
    tool_policy: ToolPolicy::allow_only(["evaluate_slo"], DEFAULT_MAX_TOOL_ARG_BYTES).unwrap(),
    budget: BudgetCeiling {
        max_cost_micro_usd: Some(50_000),
        max_tokens: Some(8_192),
        max_tool_calls: Some(4),
    },
};

let mut request = PolicyRequest::new(
    CapabilitySet::from_slice(&[Capability::ToolInvoke]),
    DataClassification::Internal,
    false,
);
request.sensitive_masking_active = true;
request.tool_name = Some("evaluate_slo");
request.tool_arg_bytes = Some(128);
request.estimated_cost_micro_usd = Some(1_000);
request.estimated_tokens = Some(512);
request.tool_call_count = NonZeroU32::new(1);

assert!(matches!(evaluate_policy(&grant, &request, None), PolicyDecision::Allow));
```

## Other Languages & Hosted Tools

The LUPUM gateway and policy stack are available across languages, with full documentation, interactive console, and prebuilt binaries at [lupum.io](https://lupum.io):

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
