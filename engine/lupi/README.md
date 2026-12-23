# lupi

`lupi` is LUPUM's async HTTP control client and live terminal operations monitor (`#![forbid(unsafe_code)]`). It connects to any local or hosted LUPUM gateway over HTTP/HTTPS and Server-Sent Events (`GET /v1/stream`), providing bounded telemetry rings, redacted error diagnostics, capability-gated plugin discovery and invocation, and lossless autopilot billing reconciliation.

## What It Provides

- **Typed gateway client (`LuposClient` / `LupumClient`):** Supports bearer authentication, strict URL and `PluginId` validation, bounded response reads, and automatic secret redaction in error payloads and headers.
- **Plugin discovery and raw-JSON invocation:** Exposes `list_plugins`, `invoke_plugin`, and `invoke_plugin_raw` (preserving exact RFC 8259 numeric tokens and duplicate-key checks across `/v1/plugins/{plugin_id}/invoke`).
- **Autopilot billing lifecycle:** Exposes `list_pending_autopilots`, `reconcile_autopilot` (with lossless `u128` `measured_tokens_str`), and `resume_autopilot`.
- **Live SSE streaming and terminal dashboard (`DashboardState`, `render_dashboard`):** Buffers multi-line SSE frames into bounded rings; the `lupi` CLI accepts an initial `--tab` view, while `DashboardState` exposes programmatic tab switching across routes, episodes, policy versions, and live events.

## Install

Add as a Rust library dependency:

```toml
[dependencies]
lupi = "0.1.3"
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

    // When a host registers a plugin declaring `echo`, `invoke_plugin_raw`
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

## Documentation & Ecosystem

- API reference: [docs.rs/lupi](https://docs.rs/lupi)
- Gateway, CLI, kernels, and Python (`lupum.lupi`) / TypeScript / Ruby SDKs: [LupumLabs/lupum](https://github.com/LupumLabs/lupum) and [lupum.io](https://lupum.io)
- Requires Rust 1.98 or later.

## License

Dual-licensed under [MIT](https://opensource.org/licenses/MIT) or [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), at your option.
