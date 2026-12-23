# beowulf

`beowulf` is the LUPUM deterministic policy enforcement and security inspection engine (`#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`), built directly on `wolves` and `loup`. It combines capability authorization with linear-time credential/PII masking, prompt-injection heuristics, exploit scanning, and strict RFC 8259 JSON sanitization behind single-use execution permits.

## What It Provides

- **Idempotent sensitive-data masking (`mask_sensitive_text`, `mask_baseline_secrets`):** Redacts PEM private keys, API tokens, JWTs, bearer tokens, Luhn-validated payment cards, US SSNs, and opt-in email addresses without ever echoing raw secrets in reports.
- **Bounded linear-time scanners (`WolfgangInspector`, `PolicyEnforcer`, `scan_prompt_injection`, `scan_exploits`):** Detects instruction overrides, role-boundary spoofing, Unicode smuggling, JNDI/Log4Shell, directory traversal, SQL/shell injection, cloud metadata SSRF, and XSS. `WolfgangInspector` and `PolicyEnforcer` enforce the explicit `max_scan_bytes` UTF-8 ceiling; callers invoking standalone `scan_prompt_injection` or `scan_exploits` directly should bound input length first (for example via `bounded_utf8_prefix`).
- **RFC 8259 structural JSON sanitization:** Rejects duplicate keys and malformed syntax fail-closed while masking sensitive string literals with exact raw-offset redaction counts and preserving exact numeric tokens.
- **Single-use enforcement permits (`PolicyEnforcer`, `EnforcementPermit`):** Jointly evaluates `wolves::PolicyGrant` rules and `WolfgangInspector` policies, issuing a non-`Clone`, `#[must_use]` permit carrying sanitized payloads (`AdmittedChatTurn`, `AdmittedToolCall`, `AdmittedDataEgress`) only when every invariant passes.

## Install

```toml
[dependencies]
beowulf = "0.1.2"
```

Enable serialization with the `serde` feature:

```toml
[dependencies]
beowulf = { version = "0.1.2", features = ["serde"] }
```

## Quick Example

```rust
use beowulf::{
    PolicyEnforcer,
    wolves::{
        BudgetCeiling, Capability, CapabilitySet, DEFAULT_MAX_TOOL_ARG_BYTES, DataClassification,
        PolicyGrant, PrincipalId, ToolPolicy, WolfgangConfig,
    },
};

let grant = PolicyGrant {
    principal: PrincipalId::new("gateway-tool-runner").unwrap(),
    capabilities: CapabilitySet::from_slice(&[Capability::ToolInvoke]),
    max_egress_classification: DataClassification::Confidential,
    tool_policy: ToolPolicy::allow_only(["echo"], DEFAULT_MAX_TOOL_ARG_BYTES).unwrap(),
    budget: BudgetCeiling::default(),
};

let enforcer = PolicyEnforcer::new(grant, WolfgangConfig::strict_preset()).unwrap();
let permit = enforcer
    .enforce_tool_call(
        "echo",
        r#"{"token":"ghp_1234567890abcdefghijklmnopqrstuvwxyz"}"#,
        DataClassification::Internal,
        false,
        0,
    )
    .unwrap();

assert!(!permit.security_report().redactions.is_empty());
let (admitted, _, _) = permit.into_parts();
assert!(!admitted.arguments_json().contains("ghp_1234567890"));
```

## Other Languages & Hosted Tools

The LUPUM gateway and enforcement stack are available across languages, with full documentation, interactive console, and prebuilt binaries at [lupum.io](https://lupum.io):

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
