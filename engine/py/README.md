# lupum (Python)

`lupum` for Python is the LUPUM native Python SDK (`abi3` PyO3 wheel, `MIT OR Apache-2.0`) providing embedded gateway routing, capability-gated Python plugins, RLVR verification, closed-loop autopilot orchestration, and live HTTP/SSE serving in one package. It bundles the Rust `lupum` engine and all underlying `#![no_std]` kernels with full `.pyi` typing stubs; Python methods are synchronous calls that release the GIL while running on the embedded Tokio runtime (use `asyncio.to_thread` when calling from an `asyncio` event loop).

## Install

```sh
pip install lupum
```

## Quickstart

### Routed Chat, RLVR Verification & Capability-Gated Plugins

```python
import lupum

with lupum.Gateway.local_defaults() as gw:
    # Routed, verified turn with an explicit USD cost cap
    outcome = gw.chat("Verify invariant", max_cost_usd=0.05)
    print(outcome.episode.route_id, outcome.episode.all_verifiers_passed)

    # Register a Python callable behind wolves/beowulf capability & license enforcement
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

Submodules expose the deterministic kernels and client directly from the same native extension:

- `lupum.loup`: deterministic routing (`RoutingPolicy`, `RouteTarget`), flow control, leases, and `EpisodeRecord` / `VerifierSignal`.
- `lupum.lupe`: pre-commit metered step executor (`LupeExecutor`, `WorkBudget`).
- `lupum.lupo`: exact `ExactSum64` group advantages, cut planning, and safety-gated `PolicyOptimizer`.
- `lupum.loopem`: closed-loop autopilot kernel (`SessionRequestAllocator`, `AutopilotKernel`).
- `lupum.lupi`: synchronous (GIL-releasing) HTTP client (`LuposClient`) backed by Tokio, plus terminal `Dashboard`.

Shared classes are identical types (`lupum.EpisodeRecord is lupum.lupo.EpisodeRecord`, `lupum.RouteInfo is lupum.loup.RouteTarget`, `lupum.VerifierResult is lupum.loup.VerifierSignal`), so gateway outputs pass straight into kernel APIs. Use `with lupum.Gateway.local_defaults() as gw:` or `gw.close()` / `gw.unregister_plugin(...)` to release registered Python plugin handlers deterministically.

## Build & Test Locally

Requires Rust 1.98+ and Python 3.10+.

```sh
cd engine/py
maturin develop
pytest -q
```

## Other Languages & Hosted Tools

The LUPUM gateway and SDKs are available across languages, with full documentation, interactive console, and prebuilt binaries at [lupum.io](https://lupum.io):

- **Rust:** [`lupum`](https://github.com/LupumLabs/lupum/tree/main/engine/host) (`cargo add lupum` / `cargo install lupum`), [`lupi`](https://github.com/LupumLabs/lupum/tree/main/engine/lupi)
- **Python:** [`lupum`](https://github.com/LupumLabs/lupum/tree/main/engine/py) (`pip install lupum`)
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
