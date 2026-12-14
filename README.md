# Lupum

*Methods for Learning Provably.*

[Lupum](https://lupum.io) brings **formal methods**, **security operations and
provenance**, **performance engineering**, and **verifiable learning (RLVR)**
into a single permissive open-source workspace.

Rather than treating mathematical verification, operational security, systems
performance, and machine learning as separate silos, Lupum builds shared
foundations across all four—from Lean 4 proofs and Rust extraction bridges, to
capability-checked, provenance-pinned runtimes, to fast rollout and evaluation
loops.

## Overview

Learning and engineering systems should be built, audited, and trained against
checkers and environments with mathematically grounded guarantees rather than
guesswork. This repository holds the foundational libraries, verification
infrastructure, and runtime building blocks:

- **Formal methods & proof bridges (`proofs/`):** Reusable Lean 4 libraries and
  extraction workflows connecting mathematical specifications directly to
  executable Rust code.
- **Runtime, logic & state:** Zero-`unsafe` Rust crates (with Python and
  TypeScript bindings) for rollout and execution loops, causal concurrency,
  logical frontends, and bounded, metered execution.
- **Security operations, provenance & assurance (`wills/`, `ledger/`):**
  Tooling for pinning source claims, enforcing capability boundaries, tracking
  evidence freshness, and auditing correspondence between specifications and
  code.

Companion repositories:
- [**`LupumLabs/marcellus`**](https://github.com/LupumLabs/marcellus) —
  Verified physics, simulation, and CAD environments (`AGPL-3.0-only` /
  commercial dual-license).
- [**`LupumLabs/merci`**](https://github.com/LupumLabs/merci) — Standalone
  proof-oriented CI, workspace hygiene, and evidence tooling (`MerCI`).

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
