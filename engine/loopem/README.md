# loopem

`loopem` is the LUPUM deterministic closed-loop autopilot state-machine kernel (`#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`). It governs `Route -> Model -> Verify -> Retry / Complete / Halt` execution loops with monotonic lease fencing, exact 128-bit spend accounting, circuit breaking, and oscillation detection.

## What It Provides

- **Monotonic-tick lease fencing (`LeaseToken::is_valid_at`, `AutopilotKernel::next_command`, `step_lease_verify`):** Checks epoch and logical-tick expiration via `LeaseToken::is_valid_at` and rejects revoked leases in `next_command`/`step_lease_verify` so stale or revoked workers cannot advance an autopilot session.
- **Hard execution & spend ceilings (`AutopilotConfig`):** Bounds turn count, cumulative tokens, cumulative micro-USD cost, and `hce::WorkBudget`, retaining unsettled sessions in `AwaitingBillingSettlement` until provider-measured spend is reconciled.
- **Consecutive-failure circuit breaking & oscillation detection:** Halts repeating failure loops deterministically using 64-bit FNV-1a state fingerprinting.
- **Per-session idempotency allocation (`SessionRequestAllocator`):** Issues collision-free, monotonically ordered request identifiers for every turn.

## Install

```toml
[dependencies]
loopem = "0.1.2"
```

## Other Languages & Hosted Tools

The LUPUM gateway and kernels are available across languages, with full documentation, interactive console, and prebuilt binaries at [lupum.io](https://lupum.io):

- **Rust:** [`lupum`](https://github.com/LupumLabs/lupum/tree/main/engine/host) (`cargo add lupum` / `cargo install lupum`), [`lupi`](https://github.com/LupumLabs/lupum/tree/main/engine/lupi)
- **Python:** [`lupum`](https://github.com/LupumLabs/lupum/tree/main/engine/py) (`pip install lupum`, includes `lupum.loopem`)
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
