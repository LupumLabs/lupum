# loup

`loup` is the LUPUM storage-agnostic routing, lease-fencing, and partitioned-log kernel (`#![no_std]`, zero external runtime dependencies, `#![forbid(unsafe_code)]`). It defines the core deterministic gateway state machines and RLVR episode records designed for formal verification (Charon/Aeneas extraction into Lean) and embedded reuse across Rust services and SDKs.

## What It Provides

- **Two-phase monotonic epoch fencing and tail reconciliation:** Enforces durable fencing (`(S3')`) and read-after-durable-write visibility (`(S5)`) over arbitrary storage backends.
- **Dual-lane credit flow control:** Separates control and data traffic so high-volume data traffic cannot starve control-plane operations, with strict hysteresis bands (`low_lag < high_lag`) for `LivePush <-> ColdReplay`.
- **Bounded idempotency deduplication:** Per-session and cross-session deduplication with monotonic eviction floors safe through `u64::MAX`.
- **Monotonic-tick lease fencing and workspace CAS:** Replaces wall-clock TTLs with monotonic logical ticks (`LeaseToken`) and append-bound compare-and-swap guards.
- **Two-phase compaction reservations & deterministic routing:** Exact-replay durable checkpoints, owned snapshot reads, policy routing over verified token bounds, and structured `EpisodeRecord` / `VerifierSignal` types.
- **Zero-`alloc` extraction entrypoints (`loup::extract`):** Builds cleanly with `--no-default-features` for Lean verification pipelines.

## Install

```toml
[dependencies]
loup = "0.1.2"
```

For zero-`alloc` `#![no_std]` targets:

```toml
[dependencies]
loup = { version = "0.1.2", default-features = false }
```

## Other Languages & Hosted Tools

The LUPUM gateway and kernels are available across languages, with full documentation, interactive console, and prebuilt binaries at [lupum.io](https://lupum.io):

- **Rust:** [`lupum`](https://github.com/LupumLabs/lupum/tree/main/engine/host) (`cargo add lupum` / `cargo install lupum`), [`lupi`](https://github.com/LupumLabs/lupum/tree/main/engine/lupi)
- **Python:** [`lupum`](https://github.com/LupumLabs/lupum/tree/main/engine/py) (`pip install lupum`, includes `lupum.loup`)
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
