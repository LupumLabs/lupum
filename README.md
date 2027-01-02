# LUPUM

*Methods for Learning Provably.*

Build bounded, replayable software and verifiable-reward (RLVR) pipelines
without giving up memory safety or formal proof. [LUPUM](https://lupum.io) is
a permissive (`MIT OR Apache-2.0`) Rust workspace and hosted service platform
spanning `#![no_std]` environment SDKs, information-flow security firewalls,
deterministic routing gateways, crash-safe framing, and causal replication.

Core crates forbid `unsafe` Rust, run in `#![no_std]` + `alloc` where
practical, meter every step against explicit work budgets, and pair critical
decision and accounting kernels with Lean 4 proofs.

## Five-Crate Core (`0.1.5`)

The LUPUM runtime and environment SDK split cleanly into five focused
`MIT OR Apache-2.0` crates:

| Crate | Runtime | Role |
| :--- | :--- | :--- |
| [`lupum`](https://crates.io/crates/lupum) | `#![no_std]` + `alloc`, `forbid(unsafe_code)` | Deterministic environment SDK: `Environment`, `Proposal`, `EnvApp`, `EnvWorld`, `Manifest`, `Limits`, opt-in `rlvr` episodes and `ExactSum64` advantages, opt-in `viewport` scientific scenes and controls, and opt-in `host` settlement with `beowulf` masking. |
| [`maximum`](https://crates.io/crates/maximum) | `#![no_std]` + `alloc`, `forbid(unsafe_code)` | Feature-gated deterministic components (`attest`, `audio`, `audit`, `finance`, `media`, `search`, `tabular`) built on `lupum`, compiled only when selected and approved by the host. |
| [`lupum-plugin`](https://crates.io/crates/lupum-plugin) | `#![no_std]` + `alloc`, `forbid(unsafe_code)` | In-process tool adapter (`Adapter`, `Binding`, `Parameter`) exposing one approved `lupum::Operation` rollout behind closed JSON schemas and masking, with zero ambient registration or I/O. |
| [`maximus`](https://crates.io/crates/maximus) | `std` (`gateway` default), `forbid(unsafe_code)` | Axum HTTP/SSE routing and verification gateway, metered closed-loop autopilot, durable WAL storage, plugin host, and the `lupum` CLI (`lupum`, `lupum proxy`, `lupum eval`, `lupum sbom`, `lupum ci-audit`). |
| [`lupi`](https://crates.io/crates/lupi) | `std`, `forbid(unsafe_code)` | Async HTTP control client and live SSE terminal operations monitor with automatic secret redaction and autopilot billing reconciliation. |

### Embedding `lupum` in Any Rust Project

Any crate, whether permissive, proprietary, or copyleft (including solvers in
`LupumLabs/marcellus` or tools in `LupumLabs/wolfgang`), can add an optional
`--features lupum` integration to expose a `lupum::Environment`. Because
`lupum` is `MIT OR Apache-2.0`, dependency-minimal, and carries no ambient
runtime, one environment definition plugs directly into headless RLVR training,
on-demand scientific viewports, and hosted settlement without dragging in a
gateway or renderer.

## Download and Install

Prebuilt binaries and archives are published at
[lupum.io/downloads](https://lupum.io/downloads/). Registry packages:

```sh
# Gateway CLI (maximus), terminal monitor (lupi), and MCP security firewalls
cargo install --locked maximus lupi wolfgang-mcp wolfgang-mcp-http

# Core #![no_std] environment SDK, tool bindings, and opt-in domain components
cargo add lupum maximum lupum-plugin

# Framing/recovery kernel (anna 0.2.0) and Polis wire/client SDK (polisd 0.3.0)
cargo add anna polisd

# Python native bindings: embedded gateway, kernels, and monitor (PyPI)
pip install lupum

# Node.js / TypeScript native Node-API bindings (npm)
npm install lupum

# Ruby HTTP client and offline engineering toolkit (RubyGems)
gem install lupum
```

Permissive Rust crates published on
[crates.io](https://crates.io/users/LupumLabs) include `lupum`, `maximum`,
`lupum-plugin`, `maximus`, `lupi`, `anna`, `polisd`, `wolves`, `beowulf`,
`loup`, `lupe`, `lupo`, `loopem`, `hce`, `dogfood`, `titania`, `wolfgang-mcp`,
`wolfgang-mcp-http`, `minerva`, `cubical`, `rhapsody`, `rhapsode`, `fora`, and
`plethos`. See [engine/README.md](engine/README.md),
[engine/CHANGELOG.md](engine/CHANGELOG.md), and
[engine/host/README.md](engine/host/README.md) for gateway CLI, SDK, and
migration notes (callers staying on the pre-split 0.1.3 gateway crate can pin
`lupum = "=0.1.3"` and `lupum-plugin = "=0.1.3"`).

## Hosted Services at `lupum.io`

- **Gateway Console and API Docs ([lupum.io/console](https://lupum.io/console/), [lupum.io/docs](https://lupum.io/docs/)):**
  Interactive browser console and OpenAPI 3.1 reference covering
  `wolves::spoor` trust-boundary policy, model routing, metered autopilot runs,
  RLVR evaluation, and replayable episode logs.
- **Deterministic Replay Bench ([lupum.io/bench](https://lupum.io/bench/)):**
  Browser verification workbench running the rollout log (`loup`), metered step
  executor (`lupe`), exact advantage scorer (`lupo`), and work-budget kernel
  (`hce`) in WebAssembly.
- **MerCI Receipt Ledger ([lupum.io/merci](https://lupum.io/merci/)):**
  WebCrypto-verifiable RFC 9162 CI receipt ledger and cross-host quorum viewer.

For commercial hosting, support, or licensing questions, contact
[hello@lupum.io](mailto:hello@lupum.io).

## Architecture and Ecosystem Map

### Inside This Monorepo (`LupumLabs/lupum`, `MIT OR Apache-2.0`)

- **Five-crate SDK and gateway (`engine/`):** `lupum`, `maximum`,
  `lupum-plugin`, `maximus` (`lupum` CLI), and `lupi`, plus native Python,
  Node.js/TypeScript, and Ruby SDKs.
- **Zero-`unsafe` security, framing, RLVR, and protocol kernels (`engine/`, `anna/`, `hce/`, `minerva/`, `cubical/`, `titania/`):**
  `anna` (`0.2.0`, exact binary/JSON prefix recognition and crash-safe log
  recovery), `polisd` (`0.3.0`, `#![no_std]` coordination wire protocol and
  `UnixDoor` client SDK for the `polis` daemon), `wolves` (capability policy
  and `spoor` information-flow lattice), `beowulf` (secret masking and
  injection scanner), `wolfgang-mcp` / `wolfgang-mcp-http` (MCP security
  firewalls), `loup` (partitioned rollout log), `lupe` (metered step executor),
  `lupo` (exact-sum advantage scorer), `loopem` (closed-loop campaign
  controller), `hce` (work budgets and exact `f64` sums), `dogfood`
  (deterministic fault injection), `minerva` (causal concurrency), `cubical`
  (`0.2.0`, finite cubical complexes), `plethos` (append-only ledger), and
  `titania` (RFC 8785/9162 commitments).
- **Gateway RLVR verifiers (`maximus`):** Built-in design and receipt verifiers
  for Marcellus physics (`max`, `navier`, `mhd`; see
  [engine/examples/marcellus-physics-rlvr-gateway.json](engine/examples/marcellus-physics-rlvr-gateway.json)),
  Helena audio/wavelet spectral checks, and embedded Polis diagnostics and
  inquiry dispatch.
- **Replicated state and causal messaging ([`rhapsode/`](rhapsode)):**
  `rhapsody` and `rhapsode` (collaborative text, collections, and durable
  journals across Rust, Python, Node.js/TypeScript, Ruby, and bundled
  `rhapsode/wasm`) and `fora` (deterministic causal messaging: mailboxes,
  threads, labels, and retrieval) built on `minerva`.
- **Formal proofs and provenance (`proofs/`, `will/`, `ledger/`):** Lean 4 proof
  libraries, Charon/Aeneas extraction checks, and the capability-bounded
  session controller (`will`).

### The Four `LupumLabs` Public Monorepos

| Repository | License | Scope |
| :--- | :--- | :--- |
| [**`LupumLabs/lupum`**](https://github.com/LupumLabs/lupum) (this repo) | `MIT OR Apache-2.0` | Permissive core: five-crate SDK/gateway (`lupum`, `maximum`, `lupum-plugin`, `maximus`, `lupi`), framing and coordination SDKs (`anna`, `polisd`), CRDT/messaging (`rhapsody`, `rhapsode`, `fora`), and foundational kernels (`wolves`, `beowulf`, `minerva`, `cubical`, `dogfood`, `lupo`, `hce`, `plethos`, `titania`, `wolfgang-mcp*`). |
| [**`LupumLabs/marcellus`**](https://github.com/LupumLabs/marcellus) | `AGPL-3.0-only` | Scientific solvers, RLVR environments, ML, and simulation rendering (`max`, `navier`, `stokes`, `mhd`, `fusion`, `helena`, `chiaroscuro`). |
| [**`LupumLabs/wolfgang`**](https://github.com/LupumLabs/wolfgang) | `AGPL-3.0-only` | Local coordination daemon and IDE/editing/ethics stack (`polis`, `luff`, `wolfgang`, `ethos`, `kalos`, `kalos-display`, alongside permissive `ethica`). |
| [**`LupumLabs/merci`**](https://github.com/LupumLabs/merci) | `AGPL-3.0-only` | Proof-oriented CI, RFC 9162 receipt ledgers, and Lean graph tools (`merci`, `mercies`, `merciful`, `merciless`, `merci-ui`). |

## Building and Testing

```sh
cargo test                  # default workspace target (minerva)
cargo test --workspace      # full root workspace
```

Declarative workspace hygiene, static Lean import boundaries, and Rust + Lean
verification suites live in [proofs/verify.toml](proofs/verify.toml) and run
via [MerCI](https://github.com/LupumLabs/merci):

```sh
merci verify run hygiene    # workspace hygiene + static Lean boundaries
merci verify run rust       # hygiene + boundaries + fmt/clippy/doc/test
merci verify run default    # full Rust + Lean verification suite
```

See [proofs/README.md](proofs/README.md) for Lean 4 proof targets and pinned
toolchain versions. Downstream consumers building crates whose integer kernels
are verified in Lean 4 should enable checked integer arithmetic in release
builds (`[profile.release] overflow-checks = true`).

## License

All code in this repository is dual-licensed under either:

- [MIT License](LICENSE-MIT)
- [Apache License, Version 2.0](LICENSE-APACHE)

at your option.
