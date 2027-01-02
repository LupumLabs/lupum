# lupi

Watch live routing telemetry, episode verdicts, `wolves::spoor` flow denials,
and pending autopilot billing right from your terminal or async Rust service.
`lupi` connects to any local or hosted [LUPUM](https://lupum.io) gateway
(`maximus`) over HTTP/HTTPS and Server-Sent Events (`GET /v1/stream`), pairing
a typed control client with a live TUI dashboard in `#![forbid(unsafe_code)]`
Rust.

HTTP error payloads, headers, query parameters, and transport diagnostics pass
through automatic secret redaction before reaching logs or terminal output.
`lupi` 0.1.5 requires Rust 1.98 or later and is dual-licensed under
`MIT OR Apache-2.0`.

## Install

Install the `lupi` terminal monitor binary:

```sh
cargo install --locked lupi
```

Or add the async client library to a Rust project:

```toml
[dependencies]
lupi = "0.1.5"
```

## Capabilities

- **Typed gateway client (`LupumClient` / `LuposClient`):** Validates URLs and
  `PluginId` values strictly, enforces bounded response reads, supports bearer
  authentication, and redacts credentials across HTTP error responses,
  transport diagnostics, headers, and query strings (`ClientError`).
- **Plugin discovery and verbatim JSON invocation:** Exposes `list_plugins`,
  `invoke_plugin` (a `serde_json::Value` convenience method), and
  `invoke_plugin_raw` (which sends the original JSON text verbatim so exact
  RFC 8259 numeric tokens and gateway duplicate-key rejection are preserved on
  `/v1/plugins/{plugin_id}/invoke`).
- **Autopilot billing reconciliation:** Exposes `list_pending_autopilots`,
  `reconcile_autopilot` (with lossless `u128` `measured_tokens_str`), and
  `resume_autopilot`.
- **Live SSE stream and terminal dashboard (`DashboardState`, `DashboardTab`, `render_dashboard`):**
  Buffers multi-line SSE frames into bounded rings (`summarize_sse_payload`).
  Pass `--tab` on the CLI for an initial view, or drive tab switches
  programmatically across routes, episodes, policy state, and live events.

## Quick Example

### Terminal Monitor CLI

```sh
# Watch a local maximus gateway
lupi --url http://127.0.0.1:8080

# Watch a hosted gateway with bearer authentication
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

## Documentation and Ecosystem

- API reference: [docs.rs/lupi](https://docs.rs/lupi)
- Source repository and companion crates (`maximus`, `lupum`, `maximum`,
  `lupum-plugin`, plus Python `lupum.lupi`, TypeScript, and Ruby SDKs):
  [LupumLabs/lupum](https://github.com/LupumLabs/lupum) and
  [lupum.io](https://lupum.io)

## License

Dual-licensed under [MIT](https://opensource.org/licenses/MIT) or
[Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0), at your option.
