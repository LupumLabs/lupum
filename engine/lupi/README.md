# lupi

`lupi` is the LUPUM async HTTP control client and live terminal operations monitor (`#![forbid(unsafe_code)]`). It connects to any local or hosted LUPUM gateway over HTTP/HTTPS and Server-Sent Events (`GET /v1/stream`), providing bounded telemetry rings, redacted error diagnostics, capability-gated plugin discovery and invocation, and lossless autopilot billing reconciliation.

## What It Provides

- **Typed gateway client (`LuposClient` / `LupumClient`):** Supports bearer authentication, strict URL and `PluginId` validation, bounded response reading, and automatic secret redaction on error payloads and headers.
- **Plugin discovery & raw-JSON invocation:** `list_plugins`, `invoke_plugin`, and `invoke_plugin_raw` (preserving exact RFC 8259 numeric tokens and duplicate-key checks across `/v1/plugins/{plugin_id}/invoke`).
- **Autopilot billing lifecycle:** `list_pending_autopilots`, `reconcile_autopilot` (with lossless `u128` `measured_tokens_str`), and `resume_autopilot`.
- **Live SSE streaming & terminal dashboard (`DashboardState`, `render_dashboard`):** Consumes multi-line SSE frames into bounded ring buffers; the `lupi` CLI accepts an initial `--tab` view, while the library's `DashboardState` exposes programmatic tab-cycling events across routes, episodes, policy versions, and live events.

## Install

Add as a Rust library dependency:

```toml
[dependencies]
lupi = "0.1.2"
```

Or install the `lupi` terminal monitor binary:

```sh
cargo install lupi
```

## Quick Example

### Terminal Monitor CLI

```sh
# Monitor a local lupum gateway
lupi --url http://127.0.0.1:8080

# Monitor a hosted gateway with bearer auth
LUPUM_API_TOKEN=... lupi --url https://lupum.io/api
```

### Rust Client Library

```rust
use std::time::Duration;
use lupi::LupumClient;

async fn inspect_gateway() -> Result<(), lupi::ClientError> {
    let client = LupumClient::new("http://127.0.0.1:8080", Duration::from_secs(10))?;
    let metrics = client.fetch_metrics().await?;
    println!("epoch={} policy_version={}", metrics.epoch, metrics.policy_version);

    let plugins = client.list_plugins().await?;
    println!("registered plugins: {}", plugins["count"]);

    // Once a host registers a plugin declaring the `echo` operation, `invoke_plugin_raw`
    // forwards verbatim JSON without float normalization or key collapsing:
    if let Some(echo_id) = plugins["plugins"].as_array().and_then(|list| {
        list.iter()
            .find(|p| {
                p["operations"]
                    .as_array()
                    .is_some_and(|ops| ops.iter().any(|op| op.as_str() == Some("echo")))
            })
            .and_then(|p| p["plugin_id"].as_str())
    }) {
        let raw_out = client
            .invoke_plugin_raw(
                echo_id,
                r#"{"operation":"echo","payload":{"precision":0.10000000000000000555},"classification":"internal"}"#,
            )
            .await?;
        println!("output: {raw_out}");
    }
    Ok(())
}
```

## Other Languages & Hosted Tools

The LUPUM gateway and client ecosystem are available across languages, with documentation, interactive console, and prebuilt binaries at [lupum.io](https://lupum.io):

- **Rust:** [`lupum`](https://github.com/LupumLabs/lupum/tree/main/engine/host) (`cargo add lupum` / `cargo install lupum`), [`lupi`](https://github.com/LupumLabs/lupum/tree/main/engine/lupi)
- **Python:** [`lupum`](https://github.com/LupumLabs/lupum/tree/main/engine/py) (`pip install lupum`, includes `lupum.lupi`)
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
