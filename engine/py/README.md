# lupum (Python)

`lupum` for Python is LUPUM's native Python SDK (`abi3` PyO3 wheel, `MIT OR Apache-2.0`) providing embedded gateway routing, capability-gated Python plugins, RLVR verification, closed-loop autopilot orchestration, and a live HTTP/SSE server in one package. It bundles the Rust `lupum` engine and its `#![no_std]` kernels along with complete `.pyi` type stubs. Calls are synchronous and release the GIL while executing on the embedded Tokio runtime (wrap them in `asyncio.to_thread` when calling from an `asyncio` event loop).

## Install

```sh
pip install lupum
```

Prebuilt wheels are published for macOS on Apple silicon. On other platforms `pip` builds from the source distribution, which requires Rust 1.98 or later.

## Quickstart

### Routed Chat, RLVR Verification & Capability-Gated Plugins

```python
import lupum

with lupum.Gateway.local_defaults() as gw:
    # Routed, verified turn with an explicit USD cost cap
    outcome = gw.chat("Verify invariant", max_cost_usd=0.05)
    print(outcome.episode.route_id, outcome.episode.all_verifiers_passed)

    # Register a Python callable behind wolves/beowulf capability and license checks
    gw.register_plugin(
        {
            "plugin_id": "lupum.ops:slo-v1",
            "version": "0.1.2",
            "license": "mit_or_apache2",
            "operations": ["echo"],
            "max_payload_bytes": 4096,
        },
        lambda op, args, egress: f'{{"op":"{op}","echo":{args}}}',
    )

    out = gw.invoke_plugin("lupum.ops:slo-v1", "echo", '{"ok":true}')
    print(out["payload_json"], out["input_redactions"], out["output_redactions"])
```

### Live HTTP/SSE Server & Kernel Submodules

```python
import lupum

gw = lupum.Gateway.local_defaults()
with gw.start_server("127.0.0.1:0") as server:
    print("Serving LUPUM gateway at", server.url)
```

Submodules expose the underlying deterministic kernels and client directly from the same native extension:

- `lupum.loup`: deterministic routing (`RoutingPolicy`, `RouteTarget`), flow control, leases, and `EpisodeRecord` / `VerifierSignal`.
- `lupum.lupe`: pre-commit metered step executor (`LupeExecutor`, `WorkBudget`).
- `lupum.lupo`: exact `ExactSum64` group advantages, cut planning, and safety-gated `PolicyOptimizer`.
- `lupum.loopem`: closed-loop autopilot kernel (`SessionRequestAllocator`, `AutopilotKernel`).
- `lupum.lupi`: synchronous (GIL-releasing) HTTP client (`LuposClient`) backed by Tokio, plus terminal `Dashboard`.

Shared classes are identical types across modules (`lupum.EpisodeRecord is lupum.lupo.EpisodeRecord`, `lupum.RouteInfo is lupum.loup.RouteTarget`, `lupum.VerifierResult is lupum.loup.VerifierSignal`), so gateway outputs pass straight into kernel APIs. Use `with lupum.Gateway.local_defaults() as gw:` or call `gw.close()` / `gw.unregister_plugin(...)` to release registered Python plugin callbacks deterministically.

## Build & Test Locally

Requires Rust 1.98+ and Python 3.10+.

```sh
cd engine/py
maturin develop
pytest -q
```

## Documentation & Ecosystem

- Repository, Rust crates, TypeScript/Ruby SDKs, and hosted console: [LupumLabs/lupum](https://github.com/LupumLabs/lupum) and [lupum.io](https://lupum.io)
- Docs and prebuilt binaries: [lupum.io/docs](https://lupum.io/docs/), [lupum.io/downloads](https://lupum.io/downloads/)

## License

Dual-licensed under [MIT](https://opensource.org/licenses/MIT) or [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), at your option.
