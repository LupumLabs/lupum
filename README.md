# Lupum

*Methods for Learning Provably.*

[Lupum](https://lupum.io) brings **formal methods**, **security operations and
provenance**, **performance engineering**, and **verifiable learning (RLVR)**
into a single permissive open-source workspace and hosted service platform.

Rather than treating mathematical verification, operational security, systems
performance, and machine learning as separate silos, Lupum builds shared
foundations across all four: from Lean 4 proofs and Rust extraction bridges, to
capability-checked, provenance-pinned runtimes, to deterministic model-routing,
metered execution, and replayable evaluation loops.

## Download & Install (Software, SDKs, CLI)

Download prebuilt packages and source archives directly at
[lupum.io/downloads](https://lupum.io/downloads/) or install from package
registries:

```sh
# Rust gateway, monitor, and MCP security firewalls (crates.io)
cargo install lupum lupi wolfgang-mcp wolfgang-mcp-http

# Python bindings: gateway, kernels, and monitor (PyPI)
pip install lupum

# Node.js / TypeScript native bindings (npm)
npm install lupum

# Ruby client and offline toolkit (RubyGems)
gem install lupum
```

Core `#![no_std]` Rust crates (`wolves`, `beowulf`, `lupum-plugin`, `loup`, `lupe`,
`lupo`, `loopem`, `hce`, `minerva`) and MCP firewalls (`wolfgang-mcp`,
`wolfgang-mcp-http`) are published on [crates.io](https://crates.io/users/LupumLabs).
See [engine/README.md](engine/README.md), [engine/CHANGELOG.md](engine/CHANGELOG.md),
and [engine/host/README.md](engine/host/README.md) for gateway CLI and SDK usage.

## Hosted Service & Online Workbench

Lupum also operates hosted online non-downloadable services at
[lupum.io](https://lupum.io):

- **Hosted Gateway Console & Docs ([lupum.io/console](https://lupum.io/console/), [lupum.io/docs](https://lupum.io/docs/)):**
  Prerendered Leptos 0.8 console and live 111-path / 116-operation OpenAPI 3.1
  directory with `wolves::spoor` trust-boundary controls, model routing, metered
  autopilot execution, RLVR verifier evaluation, and replayable episode logs.
- **Deterministic Replay Bench ([lupum.io/bench](https://lupum.io/bench/)):**
  Interactive browser verification workbench running the Lupum kernels
  (`loup`, `lupe`, `lupo`, `hce`) directly in WebAssembly.
- **MerCI Receipt Ledger ([lupum.io/merci](https://lupum.io/merci/)):**
  Static WebCrypto-verifiable RFC 9162 CI receipt ledger and cross-host quorum
  explorer.

For commercial hosting, support, or dual-licensing inquiries, contact
[hello@lupum.io](mailto:hello@lupum.io).

## Overview

Learning and engineering systems should be built, audited, and trained against
checkers and environments with mathematically grounded guarantees rather than
guesswork. This repository holds the foundational libraries, verification
infrastructure, and runtime building blocks:

- **Deterministic gateway, information-flow security & RLVR engine (`engine/`):**
  Zero-`unsafe` `#![no_std]` Rust kernels (`wolves` policy kernel + `spoor`
  information-flow lattice, `beowulf` masking and injection/exploit scanner,
  `lupum-plugin` capability-gated plugin boundary, `loup`, `lupe`, `lupo`,
  `loopem`), stdio and Streamable HTTP MCP firewalls (`wolfgang-mcp`,
  `wolfgang-mcp-http`), the `lupum` Axum HTTP/SSE routing and verification
  gateway (111 paths / 116 operations, `lupum proxy`, `lupum eval`), the `lupi`
  terminal monitor, and native Python, Node.js/TypeScript, and Ruby SDKs.
- **Marcellus circuit & physics RLVR integration (`lupum::marcellus`: `max`, `navier`, `mhd` -> `lupo`):**
  Executable, shaped-reward RLVR design environments (`MarcellusDesignVerifier`,
  `/v1/marcellus/challenges`, `/v1/marcellus/design/evaluate`, `/v1/marcellus/rlvr/run`)
  plus receipt verification (`MarcellusPhysicsVerifier`) aligned with
  [`LupumLabs/marcellus`](https://github.com/LupumLabs/marcellus):
  `max` (orthogonal finite-volume conducting networks with KCL nodal solve,
  motional EMF `u x B`, Ohmic heat, Tellegen power balance, repair hints, and
  compilable `max::Circuit` Rust codegen), `navier` (conservative ring transport
  CFL stability and mass conservation), and `mhd` (Hartmann magnetic braking and
  coupled energy ledger closure). Verified rewards feed directly into `lupo`'s
  `ExactSum64` GRPO/RLOO advantage estimator and safety-gated route promoter over
  replayable `loup` rollout logs. See
  [engine/examples/marcellus-physics-rlvr-gateway.json](engine/examples/marcellus-physics-rlvr-gateway.json).
- **Helena audio, voice & acoustic alerting RLVR (`lupum::helena` -> `lupo`):**
  Multimodal data-to-waveform synthesis, 4-band orthonormal Walsh-Haar wavelet
  packet analysis (`ExactSum64` Parseval conservation and perfect
  reconstruction), multi-resolution periodic-Hann STFT spectral verification
  (`mr_stft_distance`), RIFF/WAVE PCM-16 audio export (`/v1/helena/design/wav`),
  operational acoustic alerting (`/v1/helena/alert/synthesize`), and closed-loop
  `lupo` GRPO/RLOO route optimization (`/v1/helena/rlvr/run`) across voice
  formants, SLA alert beacons, and binary FSK audio signaling.
- **Agent network diagnostics & Polis coordination/governance (`lupum::diagnostics`, `lupum::polis`):**
  Embedded append-only Polis coordination ledger (`PolisLedger`), stateless
  `PolisAtlas` repository/dependency/claim/inquiry projections (`/v1/polis/*`),
  governed research inquiry dispatch (`POST /v1/polis/inquiries/dispatch`)
  binding routed RLVR episodes to immutable SHA-256 `Dispatch` + `Report` facts,
  live routing health diagnostics (`GET /v1/diagnostics/network`), and
  deterministic agent route probing (`POST /v1/diagnostics/route-probe`) with
  charter classification boundaries, non-authoritative claim enforcement, and
  explicit preservation of concurrent replica disagreement.
- **Formal methods & proof bridges (`proofs/`):** Reusable Lean 4 libraries and
  extraction workflows connecting mathematical specifications directly to
  executable Rust code.
- **Causal concurrency & logical frontends (`minerva/`, `issy/`, `or/`):**
  Logical clocks, causal delivery, CRDT primitives, and specification frontends.
- **Replicated text and collections ([`rhapsode/`](rhapsode)):** A CRDT frontend
  over `minerva` with Python, Node.js, and Ruby bindings, released on its own
  schedule as its own Cargo workspace.
- **Security operations, provenance & assurance (`will/`, `ledger/`):**
  Tooling for pinning source claims, enforcing capability boundaries, tracking
  evidence freshness, and auditing correspondence between specifications and
  code.

Companion repositories:
- [**`LupumLabs/marcellus`**](https://github.com/LupumLabs/marcellus):
  Verified physics, fundamental finance, simulation, and RLVR environments
  (`navier`, `max`, `mhd`, `chiaroscuro`; `AGPL-3.0-only` / commercial dual-license).
- [**`LupumLabs/merci`**](https://github.com/LupumLabs/merci): Standalone
  proof-oriented CI, RFC 9162 receipt ledgers, and evidence tooling (`MerCI`).

## Building & Testing

```sh
cargo test                  # default workspace target
cargo test --workspace      # full workspace
```

Workspace hygiene, static Lean import boundaries, and declarative verification
suites live in [proofs/verify.toml](proofs/verify.toml) and run via
[MerCI](https://github.com/LupumLabs/merci):

```sh
merci verify run hygiene    # workspace hygiene + static Lean boundaries
merci verify run rust       # hygiene + boundaries + fmt/clippy/doc/test
merci verify run default    # full Rust + Lean verification suite
```

See [proofs/README.md](proofs/README.md) for Lean 4 proof targets and pinned
toolchain details.

## License

All code in this repository is dual-licensed under either:

- [MIT License](LICENSE-MIT)
- [Apache License, Version 2.0](LICENSE-APACHE)

at your option.
