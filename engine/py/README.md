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

Top-level native analysis helpers (zero Python dependencies):

- `lupum.analyze_document(content, filename=...)`: Typst, AsciiDoc, Markdown, and LaTeX structure, math, claim grades, and LaTeX preview elaboration (`lupum::kalos`).
- `lupum.analyze_media_bytes(filename, data)`: bounded MP4 (ISO BMFF) video, PNG/JPEG/WebP image, PDF, and DOCX inspection (`lupum::kalos`).
- `lupum.inspect_security(text)`: credential masking, prompt-injection, and exploit scanning (`lupum::wolfgang`).
- `lupum.review_patch(diff)`: unified-diff patch safety gating (`lupum::review`).
- `lupum.audit_decision_text(text)`: behavioral misalignment auditing (`lupum::ethos`).

Shared classes are single types: `lupum.EpisodeRecord is lupum.lupo.EpisodeRecord`,
`lupum.RouteInfo is lupum.loup.RouteTarget`, and `lupum.VerifierResult is
lupum.loup.VerifierSignal`, so gateway results pass directly into kernel APIs.

## Install

```sh
pip install lupum
```

Release archives, Rust/Node.js packages, and hosted online tools are listed at
[lupum.io/downloads](https://lupum.io/downloads/) and
[lupum.io/console](https://lupum.io/console/).

## Building locally

```sh
maturin develop --manifest-path engine/py/Cargo.toml
pytest engine/py/tests
```
