# lupe

`lupe` is the LUPUM pre-commit metered step executor kernel (`#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`). It enforces cooperative cancellation, checked block signatures, and atomic pre-commit work billing before any model turn, tool call, or verifier step is allowed to execute.

## What It Provides

- **Pre-commit work metering (`LupeExecutor`, `WorkBudget`):** Charges `hce::WorkMeter` deterministically before side effects run, rejecting steps that would exceed configured logical work ceilings.
- **Cooperative cancellation (`hce::CancellationToken`):** Halts pending execution cleanly before dispatch without leaking partial state.
- **Checked work signatures (`ExecutionStep::block_signature`, `hce::BlockSignature`):** Composes checked work deltas and peak work reservations against `WorkBudget` before execution (leaving chat/tool payload and routing validation to the enclosing host).

## Install

```toml
[dependencies]
lupe = "0.1.2"
```

## Other Languages & Hosted Tools

The LUPUM gateway and kernels are available across languages, with full documentation, interactive console, and prebuilt binaries at [lupum.io](https://lupum.io):

- **Rust:** [`lupum`](https://github.com/LupumLabs/lupum/tree/main/engine/host) (`cargo add lupum` / `cargo install lupum`), [`lupi`](https://github.com/LupumLabs/lupum/tree/main/engine/lupi)
- **Python:** [`lupum`](https://github.com/LupumLabs/lupum/tree/main/engine/py) (`pip install lupum`, includes `lupum.lupe`)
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
