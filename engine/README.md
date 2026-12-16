# engine

`engine/` groups the deterministic `#![no_std]` kernels, the async I/O host (`lupum`),
the terminal monitor (`lupi`), and the Python and Node.js bindings under one directory
without pulling async/HTTP dependencies into the root `Cargo.lock`.

## Layout

- `#![no_std]` deterministic kernels (members of root `Cargo.toml` / root `Cargo.lock`):
  - `engine/loup` (`loup`): partitioned log, leases, flow control, and model routing
    (plus zero-`alloc` `loup::extract` entrypoints).
  - `engine/lupe` (`lupe`): pre-commit metered step executor (`hce::WorkMeter`, `hce::BlockSignature`).
  - `engine/lupo` (`lupo`): exact group advantage estimation (`hce::ExactSum64`), cut planning,
    and safety-gated routing updates.
  - `engine/loopem` (`loopem`): deterministic closed-loop controller with lease fencing,
    spend ceilings, circuit breaking, and oscillation detection.
- Standalone async host & monitor workspaces (isolated `Cargo.lock`s):
  - `engine/host` (`lupum`): deterministic model-routing gateway with metered execution,
    verification, crash-safe `FilePartitionStorage` WAL (`(S1)-(S5)`), and HTTP/SSE endpoints.
  - `engine/lupi` (`lupi`): terminal monitor and control client for `lupum`.
- Language bindings & examples:
  - `engine/py`: Python (`maturin`) package `lupum`: the gateway at top level plus the
    `lupum.loup`, `lupum.lupe`, `lupum.lupo`, `lupum.loopem`, and `lupum.lupi` submodules,
    all from one native extension with shared domain classes.
  - `engine/ts`: Node.js / TypeScript (`napi-rs`) bindings for `lupum`.
  - `engine/examples`: `local-gateway.json` and `wal-gateway.json`.

## Download & Install

Prebuilt release packages and checksums are available at
[lupum.io/downloads](https://lupum.io/downloads/), and packages are published to
public registries:

```sh
cargo install lupum   # crates.io
pip install lupum     # PyPI
npm install lupum     # npm
```

Try the hosted online gateway console at [lupum.io/console](https://lupum.io/console/)
and the browser deterministic replay bench at [lupum.io/bench](https://lupum.io/bench/).

## Quick start

```sh
cargo +1.98.0 test --manifest-path engine/host/Cargo.toml
cargo +1.98.0 test --manifest-path engine/lupi/Cargo.toml
LUPUM_CONFIG=engine/examples/local-gateway.json cargo +1.98.0 run --manifest-path engine/host/Cargo.toml
cargo +1.98.0 run --manifest-path engine/lupi/Cargo.toml -- --url http://127.0.0.1:8080
```
