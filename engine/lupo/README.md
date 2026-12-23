# lupo

`lupo` is the LUPUM deterministic RLVR advantage estimation and safety-gated policy-promotion kernel (`#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`). It turns verified multi-route rollout episodes into order-independent group advantages, checked checkpoint cuts, and audited monotonic routing policy updates.

## What It Provides

- **Order-independent GRPO & RLOO advantages:** Uses `hce::ExactSum64` so group-relative advantage estimates are bit-identical under any rollout shard permutation, with certified 1-ULP outward bounds.
- **Integer Lagrangian route-arm scoring:** Computes routing weight updates with checked integer arithmetic (zero floating-point drift in policy state).
- **Checked rollout cut planning (`plan_rollout_cuts`, `find_multiaxis_rollout_cuts`):** Places multi-axis checkpoint cuts via `hce::cost_circuit`.
- **Safety-gated policy promotion (`PolicyOptimizer`, `PromotionGate`):** Enforces minimum sample counts, observed and projected verified pass-rate floors, utility non-regression, bounded per-step weight deltas, and monotonic policy versioning.

## Install

```toml
[dependencies]
lupo = "0.1.2"
```

## Other Languages & Hosted Tools

The LUPUM gateway and kernels are available across languages, with full documentation, interactive console, and prebuilt binaries at [lupum.io](https://lupum.io):

- **Rust:** [`lupum`](https://github.com/LupumLabs/lupum/tree/main/engine/host) (`cargo add lupum` / `cargo install lupum`), [`lupi`](https://github.com/LupumLabs/lupum/tree/main/engine/lupi)
- **Python:** [`lupum`](https://github.com/LupumLabs/lupum/tree/main/engine/py) (`pip install lupum`, includes `lupum.lupo`)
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
