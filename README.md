# Lupum

*Methods for Learning Provably.*

[Lupum](https://lupum.io) is a permissive (`MIT OR Apache-2.0`) Rust workspace
and hosted service platform for bounded computation, information-flow security,
deterministic routing, and verifiable-reward learning (RLVR).

Its core libraries forbid `unsafe` Rust, run in `#![no_std]` + `alloc` where
practical, meter work against explicit limits, and pair critical specifications
with Lean 4 proofs.

## 4-Crate Permissive Core (`0.1.4`)

Starting in `0.1.4`, the former monolithic `lupum` crate is split into four
focused crates under `MIT OR Apache-2.0`:

| Crate | Runtime | Role |
| :--- | :--- | :--- |
| `lupum` | `#![no_std]` + `alloc`, `forbid(unsafe_code)` | Core component SDK: `Component`, `Manifest`, `Limits`, `Event`, `Step`, `Work`, declarative `view`, optional Bevy-mirrored `viewport`, opt-in `host` settlement with `beowulf` masking, and opt-in `rlvr` scoring with `lupo`. |
| `lupum-plugin` | `#![no_std]` + `alloc`, `forbid(unsafe_code)` | In-process tool adapter (`Adapter`, `Binding`, `Parameter`) exposing an approved `lupum::Component` rollout behind closed JSON schemas and masking, with no ambient registration or I/O. |
| `maximum` | `#![no_std]` + `alloc`, `forbid(unsafe_code)` | Opt-in deterministic `lupum::Component` implementations and views (`attest`, `audio`, `audit`, `finance`, `media`, `search`, `tabular`), compiled only when selected by feature flag and approved by the host. |
| `maximus` | `std`, `forbid(unsafe_code)` | Axum HTTP/SSE routing and verification gateway (111 paths / 116 operations), metered autopilot execution, durable WAL storage, legacy plugin registry, and the `lupum` CLI executable (`lupum`, `lupum proxy`, `lupum eval`, `lupum sbom`, `lupum ci-audit`). |

### Adopting `lupum::Component` from Sibling Crates

Crates across `LupumLabs/wolfgang`, `LupumLabs/marcellus`, and
`LupumLabs/merci` (or any external workspace, including `AGPL-3.0-only`
projects) can opt into `--features lupum` to expose a `lupum::Component`.
Because `lupum` is permissive (`MIT OR Apache-2.0`), dependency-minimal, and
carries no ambient runtime, downstream crates gain deterministic compute,
declarative views, and RLVR settlement without duplicating host plumbing and
without introducing AGPL contamination into the permissive Lupum core.

## Download & Install

Prebuilt binaries and archives are published at
[lupum.io/downloads](https://lupum.io/downloads/). Registry packages:

```sh
# Rust gateway CLI (maximus), terminal monitor (lupi), and MCP security firewalls
# Note: in 0.1.4, the `lupum` CLI binary moved from `lupum` to `maximus`.
# If installing `maximus` with default features disabled, pass `--features gateway`.
cargo install maximus lupi wolfgang-mcp wolfgang-mcp-http

# Rust #![no_std] component SDK, tool bindings, and opt-in components
cargo add lupum lupum-plugin maximum

# Python native bindings: embedded gateway, kernels, and monitor (PyPI)
pip install lupum

# Node.js / TypeScript native Node-API bindings (npm)
npm install lupum

# Ruby HTTP client and offline engineering toolkit (RubyGems)
gem install lupum
```

To remain on the pre-split `0.1.3` gateway crate and standalone plugin trait,
pin `lupum = "=0.1.3"` and `lupum-plugin = "=0.1.3"`.

Permissive Rust crates published on
[crates.io](https://crates.io/users/LupumLabs) include `lupum`, `lupum-plugin`,
`maximum`, `maximus`, `lupi`, `wolves`, `beowulf`, `loup`, `lupe`, `lupo`,
`loopem`, `hce`, `anna`, `dogfood`, `titania`, `wolfgang-mcp`,
`wolfgang-mcp-http`, `minerva`, `cubical`, `rhapsody`, `rhapsode`, and `fora`.
See [engine/README.md](engine/README.md),
[engine/CHANGELOG.md](engine/CHANGELOG.md), and
[engine/host/README.md](engine/host/README.md) for gateway CLI, SDK, and
migration details.

## Hosted Services at `lupum.io`

- **Gateway Console & API Docs ([lupum.io/console](https://lupum.io/console/), [lupum.io/docs](https://lupum.io/docs/)):**
  Browser console and OpenAPI 3.1 directory for the 111-path / 116-operation
  gateway, covering `wolves::spoor` trust-boundary policy, model routing,
  metered autopilot runs, RLVR evaluation, and replayable episode logs.
- **Deterministic Replay Bench ([lupum.io/bench](https://lupum.io/bench/)):**
  Browser verification workbench running the rollout log (`loup`), metered step
  executor (`lupe`), exact advantage scorer (`lupo`), and work-budget kernel
  (`hce`) in WebAssembly.
- **MerCI Receipt Ledger ([lupum.io/merci](https://lupum.io/merci/)):**
  WebCrypto-verifiable RFC 9162 CI receipt ledger and cross-host quorum viewer.

For commercial hosting, support, or licensing questions, contact
[hello@lupum.io](mailto:hello@lupum.io).

## Architecture & Ecosystem Map

### Inside This Monorepo (`LupumLabs/lupum`, `MIT OR Apache-2.0`)

- **4-crate SDK & gateway (`engine/`):** `lupum`, `lupum-plugin`, `maximum`,
  `maximus` (`lupum` CLI), and `lupi`, plus native Python, Node.js/TypeScript,
  and Ruby SDKs.
- **Zero-`unsafe` security, RLVR & infrastructure kernels (`engine/`, `minerva/`, `cubical/`, `hce/`, `anna/`, `titania/`):**
  `wolves` (capability policy and `spoor` flow lattice), `beowulf` (secret
  masking and injection scanner), `wolfgang-mcp` / `wolfgang-mcp-http` (MCP
  security firewalls), `loup` (partitioned rollout log), `lupe` (metered step
  executor), `lupo` (exact-sum advantage scorer), `loopem` (closed-loop
  campaign controller), `hce` (work budgets and exact `f64` sums), `anna`
  (bounded prefix discrimination), `dogfood` (deterministic fault injection),
  `minerva` (causal concurrency), `cubical` (`0.2.0`, finite cubical complexes),
  `plethos` (append-only ledger), and `titania` (RFC 8785/9162 commitments).
- **Gateway RLVR verifiers (`maximus`):** Built-in design and receipt verifiers
  for Marcellus physics (`max`, `navier`, `mhd`; see
  [engine/examples/marcellus-physics-rlvr-gateway.json](engine/examples/marcellus-physics-rlvr-gateway.json)),
  Helena audio/wavelet spectral checks, and embedded Polis diagnostics and
  inquiry dispatch.
- **Replicated state & causal messaging ([`rhapsode/`](rhapsode)):** `rhapsody`
  and `rhapsode` (collaborative text, collections, and durable journals across
  Rust, Python, Node.js/TypeScript, Ruby, and the bundled `rhapsode/wasm`
  subpath export) and `fora`
  (deterministic causal messaging: mailboxes, threads, labels, and retrieval)
  built over `minerva`.
- **Formal proofs & provenance (`proofs/`, `will/`, `ledger/`):** Lean 4 proof
  libraries, extraction checks, and capability-bounded communication core
  (`will`).

### The Four `LupumLabs` Public Monorepos

| Repository | License | Scope |
| :--- | :--- | :--- |
| [**`LupumLabs/lupum`**](https://github.com/LupumLabs/lupum) (this repo) | `MIT OR Apache-2.0` | Permissive core: 5-crate SDK/gateway (`lupum`, `lupum-plugin`, `maximum`, `maximus`, `lupi`), CRDT/messaging (`rhapsody`, `rhapsode`, `fora`), and foundational kernels (`wolves`, `beowulf`, `minerva`, `cubical`, `dogfood`, `lupo`, `hce`, `anna`, `plethos`, `titania`, `wolfgang-mcp*`). |
| [**`LupumLabs/marcellus`**](https://github.com/LupumLabs/marcellus) | `AGPL-3.0-only` | Scientific solvers, RLVR environments, ML, and simulation rendering (`max`, `navier`, `stokes`, `mhd`, `fusion`, `helena`, `chiaroscuro`). |
| [**`LupumLabs/wolfgang`**](https://github.com/LupumLabs/wolfgang) | `AGPL-3.0-only` | Aristotelian ethics/policy runtime and document/media conversion (`ethos`, `kalos`, `kalos-display`, alongside permissive `ethica`). |
| [**`LupumLabs/merci`**](https://github.com/LupumLabs/merci) | `AGPL-3.0-only` | Proof-oriented CI, RFC 9162 receipt ledgers, and Lean graph tools (`merci`, `mercies`, `merciful`, `merciless`, `merci-ui`). |

## Building & Testing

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
toolchain versions.

## License

All code in this repository is dual-licensed under either:

- [MIT License](LICENSE-MIT)
- [Apache License, Version 2.0](LICENSE-APACHE)

at your option.
