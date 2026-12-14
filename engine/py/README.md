# lupum (Python)

Python bindings for `lupum`, a deterministic model-routing gateway with metered execution,
verification, and replayable logs, plus its kernels and live monitor.

The top-level `lupum` package provides both in-process `Gateway` execution (with memory or
crash-safe WAL storage) and a live HTTP/SSE `GatewayServer` with graceful shutdown.

Submodules expose the underlying kernels and monitor from the same native extension:

- `lupum.loup`: deterministic routing (`RoutingPolicy`, `RouteTarget`), flow control, leases,
  and RLVR `EpisodeRecord` / `VerifierSignal` records.
- `lupum.lupe`: pre-commit metered step executor (`LupeExecutor`, `WorkBudget`).
- `lupum.lupo`: exact group advantages, cut planning, and safety-gated `PolicyOptimizer`.
- `lupum.loopem`: closed-loop autopilot kernel (`SessionRequestAllocator`, `AutopilotKernel`).
- `lupum.lupi`: HTTP client for a live gateway (`LuposClient`) and terminal `Dashboard`.

Shared classes are single types: `lupum.EpisodeRecord is lupum.lupo.EpisodeRecord`,
`lupum.RouteInfo is lupum.loup.RouteTarget`, and `lupum.VerifierResult is
lupum.loup.VerifierSignal`, so gateway results pass directly into kernel APIs.

## Building locally

```sh
maturin develop --manifest-path engine/py/Cargo.toml
pytest engine/py/tests
```
