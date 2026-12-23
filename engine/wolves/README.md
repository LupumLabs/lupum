# wolves

`wolves` is LUPUM's deterministic policy kernel (`#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`) for capability grants, data-classification egress boundaries, tool authorization, spend ceilings, and redacted security verdicts. Because it isolates authorization logic from I/O, clocks, and runtimes, hosts and plugins evaluate policy identically across Rust services, embedded environments, and WebAssembly.

## What It Provides

- **Closed capability atoms (`Capability`, `CapabilitySet`):** Compact bitset covering `ModelRoute`, `ToolInvoke`, `DataEgress`, `StorageRead`, `StorageWrite`, `PolicyMutate`, `AgentLoop`, and `DomainPlugin`.
- **Validated identities and egress ceilings (`PrincipalId`, `DataClassification`):** Enforces `Public < Internal < Confidential < Restricted`. `Restricted` data can never leave the local boundary; `Confidential` egress requires active sensitive-data masking.
- **Monotonic attenuation (`PolicyGrant::attenuate`):** Intersecting a parent grant with a child grant can only narrow authority, tool allowlists, payload limits, egress ceilings, and budgets, never widen them.
- **Pure policy evaluation (`evaluate_policy`):** Collects every violated invariant in canonical order as redacted `PolicyViolation` diagnostics without echoing raw secrets.
- **Information-flow spoor lattice (`spoor`):** Three-axis `Spoor` labels (`DataClassification`, `Integrity`, `SourceSet`), raise-only `Trail` and `Raiser` borrows, downward-closed `Clearance` sinks (`Local` vs `External` reach), `FlowDenial` / `FlowViolation` diagnostics, and mappings from detected secrets and findings to label rises.
- **Shared security report types (`WolfgangConfig`, `BoundedSecurityReport`, `SecurityReport`):** Common configuration and finding types used by `beowulf`, `lupum-plugin`, `wolfgang-mcp`, and `lupum`.

## Install

```toml
[dependencies]
wolves = "0.1.3"
```

With serialization support:

```toml
[dependencies]
wolves = { version = "0.1.3", features = ["serde"] }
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

## Documentation & Ecosystem

- API reference: [docs.rs/wolves](https://docs.rs/wolves)
- Gateway, CLI, monitor, and Python / TypeScript / Ruby SDKs: [LupumLabs/lupum](https://github.com/LupumLabs/lupum) and [lupum.io](https://lupum.io)
- Requires Rust 1.98 or later.

## License

Dual-licensed under [MIT](https://opensource.org/licenses/MIT) or [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), at your option.
