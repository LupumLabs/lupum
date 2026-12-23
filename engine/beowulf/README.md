# beowulf

`beowulf` is LUPUM's deterministic policy enforcement and security inspection engine (`#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`), built on `wolves` and `loup`. It pairs capability authorization with linear-time secret and PII masking, prompt-injection heuristics, exploit scanning, and strict RFC 8259 JSON sanitization behind single-use execution permits.

## What It Provides

- **Idempotent secret and PII masking (`mask_sensitive_text`, `mask_baseline_secrets`):** Redacts PEM private keys, API keys and tokens (OpenAI, Anthropic, GitHub, Slack, Google, AWS, Stripe), JWTs, bearer tokens, Luhn-validated payment cards, US SSNs, and opt-in email addresses without ever echoing raw secrets in reports.
- **Bounded linear-time scanners (`WolfgangInspector`, `PolicyEnforcer`, `scan_prompt_injection`, `scan_exploits`):** Detects instruction overrides, role-boundary spoofing, Unicode smuggling, JNDI/Log4Shell, directory traversal, SQL/shell injection, cloud metadata SSRF, and XSS. `WolfgangInspector` and `PolicyEnforcer` enforce the configured `max_scan_bytes` UTF-8 limit: when masking is enabled it still covers the full text, while scanners stop at `max_scan_bytes` and set `security_report().scan_truncated`. Callers using `scan_prompt_injection` or `scan_exploits` directly should cap input length first (for example with `bounded_utf8_prefix`).
- **Strict RFC 8259 JSON sanitization:** Rejects duplicate keys and malformed JSON fail-closed, masks sensitive string literals with exact raw-offset redaction counts, and preserves numeric tokens verbatim.
- **Single-use execution permits (`PolicyEnforcer`, `EnforcementPermit`):** Evaluates `wolves::PolicyGrant` rules and `WolfgangInspector` checks together, issuing a non-`Clone`, `#[must_use]` permit carrying sanitized payloads (`AdmittedChatTurn`, `AdmittedToolCall`, `AdmittedDataEgress`) only when every check passes.

## Install

```toml
[dependencies]
beowulf = "0.1.3"
```

With serialization support:

```toml
[dependencies]
beowulf = { version = "0.1.3", features = ["serde"] }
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

## Documentation & Ecosystem

- API reference: [docs.rs/beowulf](https://docs.rs/beowulf)
- Gateway, CLI, monitor, and Python / TypeScript / Ruby SDKs: [LupumLabs/lupum](https://github.com/LupumLabs/lupum) and [lupum.io](https://lupum.io)
- Requires Rust 1.98 or later.

## License

Dual-licensed under [MIT](https://opensource.org/licenses/MIT) or [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), at your option.
