//! `lupi`: Live terminal dashboard and interactive control TUI for `lupum`.

pub mod client;
pub mod render;
pub mod state;

pub use client::{
    ClientError, LuposClient, LupumClient, MAX_SPOOR_SOURCES, SpoorConfidentiality, SpoorFloor,
    SpoorIntegrity, SpoorTrail,
};
pub use render::render_dashboard;
pub use state::{
    DashboardEvent, DashboardState, DashboardTab, EpisodeRow, EpisodesEnvelope, MetricsView,
    RouteView, StreamLine, summarize_sse_payload,
};

#[cfg(test)]
mod tests {
    use std::time::Duration;

    use lupum::{GatewayConfig, ServicePipeline, build_router};
    use tokio::sync::mpsc;

    use super::*;

    #[tokio::test]
    async fn lupi_client_and_dashboard_monitor_live_lupum_gateway_over_tcp_and_sse() {
        let pipeline = ServicePipeline::with_local_defaults(GatewayConfig::default()).unwrap();
        // Register a colon-containing plugin ID to exercise live /v1/plugins + raw JSON precision.
        {
            use lupum::wolves::{BudgetCeiling, Capability, CapabilitySet};
            use lupum::{
                CapabilityPlugin, OperationName, PLUGIN_ABI_VERSION, PluginExecutionError,
                PluginId, PluginInvocationPermit, PluginLicense, PluginManifest, PluginVersion,
                PolicyDataClassification, RegistrationHandle,
            };
            use std::collections::BTreeSet;

            struct LupiEchoPlugin(RegistrationHandle);
            impl CapabilityPlugin for LupiEchoPlugin {
                fn invoke(
                    &self,
                    permit: PluginInvocationPermit,
                ) -> Result<String, PluginExecutionError> {
                    let call = permit.consume_for(&self.0)?;
                    let (op, args, _) = call.into_parts();
                    Ok(format!(r#"{{"op":"{op}","echo":{args}}}"#))
                }
            }
            let mut ops = BTreeSet::new();
            ops.insert(OperationName::new("echo").unwrap());
            let manifest = PluginManifest {
                abi_version: PLUGIN_ABI_VERSION.to_owned(),
                plugin_id: PluginId::new("lupum.ops:slo-v1").unwrap(),
                version: PluginVersion::new("0.1.2").unwrap(),
                license: PluginLicense::MitOrApache2,
                requested_capabilities: CapabilitySet::from_slice(&[
                    Capability::DomainPlugin,
                    Capability::ToolInvoke,
                ]),
                max_data_classification: PolicyDataClassification::Internal,
                operations: ops,
                max_payload_bytes: 4_096,
                budget: BudgetCeiling::default(),
            };
            pipeline
                .register_plugin(manifest, |reg| Box::new(LupiEchoPlugin(reg)))
                .unwrap();
        }
        let app = build_router(pipeline);
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let server = tokio::spawn(async move {
            let _ = axum::serve(listener, app).await;
        });

        let url = format!("http://{addr}");
        let client = LuposClient::new(&url, Duration::from_secs(5)).unwrap();

        // Start SSE consumer task.
        let (tx, mut rx) = mpsc::channel(32);
        let sse_client = client.clone();
        let sse_task = tokio::spawn(async move {
            let _ = sse_client.stream_events(tx).await;
        });
        // Give SSE stream a moment to attach.
        tokio::time::sleep(Duration::from_millis(50)).await;

        // Send a routed message through lupi -> lupum.
        let sent = client
            .send_message(
                1,
                0,
                "hello from lupi",
                Some("local-fast"),
                Some("tui-group"),
            )
            .await
            .unwrap();
        assert_eq!(sent["episode"]["verified_pass"], true);

        // Confirm live SSE event arrives on lupi's stream receiver.
        let sse_line = tokio::time::timeout(Duration::from_secs(3), rx.recv())
            .await
            .unwrap()
            .expect("SSE event received");
        assert_eq!(sse_line.event, "pipeline");
        assert!(sse_line.summary.contains("ep#1"));
        assert!(sse_line.summary.contains("PASS"));
        assert!(
            sse_line.summary.contains("spoor=pub/T"),
            "summary={}",
            sse_line.summary
        );

        // Hydrate DashboardState and render deterministic frame.
        let metrics = client.fetch_metrics().await.unwrap();
        assert_eq!(metrics.total_spoor_flow_denials, 0);
        let episodes = client.fetch_episodes(16).await.unwrap();
        assert_eq!(
            episodes.episodes[0]
                .spoor_trail
                .as_ref()
                .map(|t| t.confidentiality),
            Some(SpoorConfidentiality::Public)
        );
        let mut dash = DashboardState::new(&url, 32, 32);
        dash.apply(DashboardEvent::MetricsUpdated(metrics));
        dash.apply(DashboardEvent::EpisodesUpdated(episodes.episodes));
        dash.apply(DashboardEvent::StreamEvent(sse_line));

        let frame = render_dashboard(&dash, 100, false);
        assert!(frame.contains("LUPI // Lupum OS Live Monitor"));
        assert!(frame.contains("local-fast"));
        assert!(frame.contains("tui-group"));
        assert!(frame.contains("PASS"));
        assert!(frame.contains("SPOOR"));
        assert!(frame.contains("pub/T"));
        assert!(frame.contains("spoor_denials=0"));
        assert!(frame.contains("ep#1"));

        // Verify /v1/tools, /v1/plugins (including colon IDs, raw precision, and duplicate-key
        // rejection), /v1/autopilot/runs/pending, /v1/agents/run, and /v1/analytics.
        let tools = client.list_tools().await.unwrap();
        assert!(tools["count"].as_u64().unwrap() >= 8);
        let plugins = client.list_plugins().await.unwrap();
        assert_eq!(plugins["count"], 1);
        assert_eq!(plugins["license_policy"]["mode"], "allow_only");
        assert_eq!(plugins["plugins"][0]["plugin_id"], "lupum.ops:slo-v1");

        let raw_ok = client
            .invoke_plugin_raw(
                "lupum.ops:slo-v1",
                r#"{"operation":"echo","payload":{"dec":0.10000000000000000555}}"#,
            )
            .await
            .unwrap();
        assert!(raw_ok.contains("0.10000000000000000555"), "raw={raw_ok}");

        // Raw duplicate-key payload reaches Beowulf and fails closed with HTTP 403.
        assert!(matches!(
            client
                .invoke_plugin_raw(
                    "lupum.ops:slo-v1",
                    r#"{"operation":"echo","payload":{"x":1,"x":2}}"#,
                )
                .await,
            Err(ClientError::HttpStatus { status, .. }) if status == http::StatusCode::FORBIDDEN
        ));

        // 120-byte ID passes client validation (404 from server); 121-byte ID & traversal fail client-side.
        let max_id = "a".repeat(120);
        assert!(matches!(
            client
                .invoke_plugin(&max_id, &serde_json::json!({"operation": "echo"}))
                .await,
            Err(ClientError::HttpStatus { status, .. }) if status == http::StatusCode::NOT_FOUND
        ));
        let too_long_id = "a".repeat(121);
        assert!(matches!(
            client
                .invoke_plugin(&too_long_id, &serde_json::json!({"operation": "echo"}))
                .await,
            Err(ClientError::InvalidUrl(_))
        ));
        assert!(matches!(
            client
                .invoke_plugin("../admin", &serde_json::json!({"operation": "echo"}))
                .await,
            Err(ClientError::InvalidUrl(_))
        ));
        assert!(matches!(
            client
                .invoke_plugin("acme/evil", &serde_json::json!({"operation": "echo"}))
                .await,
            Err(ClientError::InvalidUrl(_))
        ));

        let pending = client.list_pending_autopilots().await.unwrap();
        assert_eq!(pending["count"], 0);
        // Reconciling a widened u128 token total (`u64::MAX + 1`) is accepted by the gateway's
        // JSON schema (`measured_tokens_str`) and reaches session lookup (404, not 422).
        let widened_tokens = u128::from(u64::MAX) + 1;
        assert!(matches!(
            client
                .reconcile_autopilot(999_999, 1, "att-none", widened_tokens, 42, false)
                .await,
            Err(ClientError::HttpStatus { status, .. }) if status == http::StatusCode::NOT_FOUND
        ));
        let agent = client
            .run_agent(
                &serde_json::json!({"goal": "check gateway health", "task_group": "lupi-agent"}),
            )
            .await
            .unwrap();
        assert_eq!(agent["status"], "completed");
        let analytics = client
            .fetch_analytics(Some("lupi-agent"), None)
            .await
            .unwrap();
        assert_eq!(analytics["total_episodes"], 1);
        let circuit = client.reset_route_circuit("local-fast").await.unwrap();
        assert_eq!(circuit["state"], "closed");
        let eval_rep = client
            .run_eval(&serde_json::json!({
                "suite_name": "lupi-bench",
                "routes": ["local-fast"],
                "cases": [{"id": "c1", "prompt": "check"}]
            }))
            .await
            .unwrap();
        assert_eq!(eval_rep["winner_route_id"], "local-fast");
        let mcp_tools = client.call_mcp("tools/list", None, 1).await.unwrap();
        assert!(mcp_tools["result"]["tools"].as_array().unwrap().len() >= 8);

        // Verify /v1/log inspection and /v1/storage/compact through LuposClient.
        let log = client.fetch_log_range(0, 16).await.unwrap();
        assert_eq!(log["count"], 3);
        assert_eq!(log["records"][0]["offset"], 0);
        let compact = client.compact_storage(1).await.unwrap();
        assert_eq!(compact["reclaimed_records"], 1);

        // Verify optimistic concurrency conflict parsing and request correlation ID.
        let conflict_err = client
            .evaluate_optimizer_checked(false, Some(999))
            .await
            .expect_err("stale expected_policy_version must return 409 Conflict");
        match conflict_err {
            ClientError::HttpStatus {
                status,
                error_code,
                request_id,
                ..
            } => {
                assert_eq!(status, http::StatusCode::CONFLICT);
                assert_eq!(error_code.as_deref(), Some("policy_version_conflict"));
                assert!(request_id.is_some());
            }
            other => panic!("expected HttpStatus 409, got {other:?}"),
        }

        sse_task.abort();
        server.abort();
    }

    #[tokio::test]
    async fn lupi_client_validates_urls_supports_https_bearer_auth_and_multiline_sse() {
        use axum::routing::get;

        assert!(LupumClient::new("http://127.0.0.1:8080", Duration::ZERO).is_err());
        assert!(LupumClient::new("ftp://127.0.0.1:8080", Duration::from_secs(1)).is_err());
        assert!(LupumClient::new("https://lupum.io/api", Duration::from_secs(5)).is_ok());

        // Bearer-authenticated gateway refuses unauthenticated client and accepts authenticated client.
        let authed_cfg = GatewayConfig {
            api_bearer_token: Some("lupi-live-token".to_owned()),
            ..GatewayConfig::default()
        };
        let pipeline = ServicePipeline::with_local_defaults(authed_cfg).unwrap();
        let authed_app = build_router(pipeline);
        let auth_listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let auth_addr = auth_listener.local_addr().unwrap();
        let auth_server = tokio::spawn(async move {
            let _ = axum::serve(auth_listener, authed_app).await;
        });

        let unauth_client =
            LupumClient::new(format!("http://{auth_addr}"), Duration::from_secs(5)).unwrap();
        assert!(matches!(
            unauth_client.fetch_metrics().await,
            Err(ClientError::HttpStatus {
                status: http::StatusCode::UNAUTHORIZED,
                ..
            })
        ));

        let authed_client = unauth_client.with_bearer_token("lupi-live-token").unwrap();
        assert!(format!("{authed_client:?}").contains("<redacted>"));
        assert!(!format!("{authed_client:?}").contains("lupi-live-token"));
        let m = authed_client.fetch_metrics().await.unwrap();
        assert_eq!(m.policy_version, 1);
        let hist = authed_client.fetch_policy_history().await.unwrap();
        assert_eq!(hist["active_version"], 1);
        auth_server.abort();

        // Multiline SSE parsing with path-prefixed base URL (`/api`).
        let app = axum::Router::new().route(
            "/api/v1/stream",
            get(|| async {
                (
                    [(axum::http::header::CONTENT_TYPE, "text/event-stream")],
                    "event: status\ndata: line-one\ndata: line-two\n\n",
                )
            }),
        );
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let server = tokio::spawn(async move {
            let _ = axum::serve(listener, app).await;
        });

        let client =
            LupumClient::new(format!("http://{addr}/api"), Duration::from_secs(5)).unwrap();
        let (tx, mut rx) = mpsc::channel(8);
        client.stream_events(tx).await.unwrap();
        let line = rx.recv().await.expect("multiline SSE event");
        assert_eq!(line.event, "status");
        assert_eq!(line.summary, "line-one\nline-two");
        server.abort();

        // Oversized and control-character-containing structured error responses are bounded and sanitized.
        let err_app = axum::Router::new().route(
            "/v1/metrics",
            get(|| async {
                let huge_code = format!("err\x1b[31m{}", "x".repeat(4096));
                let huge_req = format!("req\n{}", "r".repeat(4096));
                let huge_detail = format!("detail\r\n{}", "d".repeat(4096));
                let body = serde_json::json!({
                    "error": huge_code,
                    "request_id": huge_req,
                    "detail": huge_detail,
                })
                .to_string();
                (
                    axum::http::StatusCode::INTERNAL_SERVER_ERROR,
                    [(axum::http::header::CONTENT_TYPE, "application/json")],
                    body,
                )
            }),
        );
        let err_listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let err_addr = err_listener.local_addr().unwrap();
        let err_server = tokio::spawn(async move {
            let _ = axum::serve(err_listener, err_app).await;
        });
        let err_client =
            LupumClient::new(format!("http://{err_addr}"), Duration::from_secs(5)).unwrap();
        let err = err_client.fetch_metrics().await.unwrap_err();
        let rendered = err.to_string();
        assert!(
            rendered.len() < 512,
            "diagnostic must remain bounded: len={}",
            rendered.len()
        );
        assert!(
            !rendered.chars().any(char::is_control),
            "control chars must be stripped: {rendered:?}"
        );
        err_server.abort();
    }

    #[tokio::test]
    async fn client_error_redacts_secrets_in_structured_errors_headers_and_raw_bodies() {
        use axum::Router;
        use axum::http::StatusCode;
        use axum::routing::get;

        let opaque_token = "opaque-lupi-secret-token-987654";
        let foreign_bearer = "foreign-upstream-bearer-opaque-445566";
        let foreign_basic = "dXNlcjpzdXBlcnNlY3JldHBhc3M=";
        let json_pass = "opaque-json-password-778899";
        let spaced_pass = "opaque-spaced-password-112233";
        let multiword_secret = "multi word opaque secret phrase";
        let openai_key = "sk-proj-supersecretkey1234567890";
        let anthropic_key = "sk-ant-secretkey0987654321";
        let query_first_secret = "opaque-private-query-first-1010";
        let query_second_secret = "opaque-private-query-second-2020";
        let query_frag_secret = "opaque-private-frag-third-3030";
        let compound_tenant = "tenantA";
        let compound_secret = "opaqueCompoundSecret999==";
        let compound_bearer_tail = "opaqueBearerTail777=xyz";
        let colon_token_secret = "opaqueColonTokenValue444";
        let spaced_apikey_secret = "private spaced apikey value 555";
        let scheme_token_secret = "opaqueSchemeTokenValue666";

        let app = Router::new()
            .route(
                "/structured/v1/metrics",
                get(move || async move {
                    let detail = format!(
                        r#"auth failed for Authorization: Bearer {foreign_bearer}, Authorization: Basic {foreign_basic}, Bearer {opaque_token}, api_key={openai_key}, token={anthropic_key}, {{"password":"{json_pass}"}}, password = {spaced_pass}, secret = "{multiword_secret}""#
                    );
                    let body = serde_json::json!({
                        "error": "sk-proj-supersecretkey1234567890",
                        "request_id": opaque_token,
                        "detail": detail,
                    })
                    .to_string();
                    (
                        StatusCode::UNAUTHORIZED,
                        [
                            ("content-type", "application/json"),
                            ("x-lupum-request-id", "sk-proj-supersecretkey1234567890"),
                        ],
                        body,
                    )
                }),
            )
            .route(
                "/url-query/v1/metrics",
                get(move || async move {
                    let detail = format!(
                        "GET https://gateway.invalid/run?access_token={query_first_secret}&api_key={query_second_secret}&ok=visible#refresh_token={query_frag_secret}"
                    );
                    let body = serde_json::json!({
                        "error": "upstream_error",
                        "detail": detail,
                    })
                    .to_string();
                    (
                        StatusCode::BAD_GATEWAY,
                        [("content-type", "application/json")],
                        body,
                    )
                }),
            )
            .route(
                "/compound-query/v1/metrics",
                get(move || async move {
                    let detail = format!(
                        r#"GET https://gw.invalid/x?access_token={compound_tenant}:{compound_secret}&next=yes Authorization: Bearer {compound_tenant}:{compound_bearer_tail}, token: {colon_token_secret}, apikey = "{spaced_apikey_secret}", Token {scheme_token_secret}, ok"#
                    );
                    let body = serde_json::json!({
                        "error": "upstream_error",
                        "detail": detail,
                    })
                    .to_string();
                    (
                        StatusCode::BAD_GATEWAY,
                        [("content-type", "application/json")],
                        body,
                    )
                }),
            )
            .route(
                "/raw/v1/metrics",
                get(move || async move {
                    (
                        StatusCode::INTERNAL_SERVER_ERROR,
                        [
                            ("content-type", "text/plain"),
                            ("x-lupum-request-id", "opaque-lupi-secret-token-987654"),
                        ],
                        format!("proxy crash Authorization: Bearer {opaque_token} key={anthropic_key}"),
                    )
                }),
            )
            .route(
                "/clean/v1/metrics",
                get(|| async {
                    (
                        StatusCode::BAD_REQUEST,
                        [
                            ("content-type", "application/json"),
                            ("x-lupum-request-id", "req-safe_01.a"),
                        ],
                        r#"{"error":"invalid_input","detail":"prompt must not be empty"}"#,
                    )
                }),
            );

        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let srv = tokio::spawn(async move {
            axum::serve(listener, app).await.unwrap();
        });

        for prefix in ["/structured", "/url-query", "/compound-query", "/raw"] {
            let client = LupumClient::new(format!("http://{addr}{prefix}"), Duration::from_secs(5))
                .unwrap()
                .with_bearer_token(opaque_token)
                .unwrap();
            let err = client.fetch_metrics().await.unwrap_err();
            let display = err.to_string();
            let debug = format!("{err:?}");
            for secret in [
                opaque_token,
                foreign_bearer,
                foreign_basic,
                json_pass,
                spaced_pass,
                multiword_secret,
                openai_key,
                anthropic_key,
                query_first_secret,
                query_second_secret,
                query_frag_secret,
                compound_tenant,
                compound_secret,
                compound_bearer_tail,
                colon_token_secret,
                spaced_apikey_secret,
                scheme_token_secret,
            ] {
                assert!(
                    !display.contains(secret),
                    "{prefix}: Display must redact secret `{secret}`: {display}"
                );
                assert!(
                    !debug.contains(secret),
                    "{prefix}: Debug must redact secret `{secret}`: {debug}"
                );
            }
            if prefix == "/url-query" {
                assert!(
                    display.contains("access_token=[REDACTED]&api_key=[REDACTED]&ok=visible#refresh_token=[REDACTED]"),
                    "URL query redaction must mask first, subsequent, and fragment query secrets while keeping non-secret params: {display}"
                );
                assert!(
                    debug.contains("access_token=[REDACTED]&api_key=[REDACTED]&ok=visible#refresh_token=[REDACTED]"),
                    "Debug output must preserve redacted URL query structure: {debug}"
                );
            }
            if prefix == "/compound-query" {
                for expected in [
                    "access_token=[REDACTED]&next=yes",
                    "Authorization: Bearer [REDACTED],",
                    "token: [REDACTED],",
                    r#"apikey = "[REDACTED]","#,
                    "Token [REDACTED], ok",
                ] {
                    assert!(
                        display.contains(expected),
                        "Compound/dual-scheme credential redaction missing `{expected}` in Display: {display}"
                    );
                }
                for expected_dbg in [
                    "access_token=[REDACTED]&next=yes",
                    "Authorization: Bearer [REDACTED],",
                    "token: [REDACTED],",
                    r#"apikey = \"[REDACTED]\","#,
                    "Token [REDACTED], ok",
                ] {
                    assert!(
                        debug.contains(expected_dbg),
                        "Compound/dual-scheme credential redaction missing `{expected_dbg}` in Debug: {debug}"
                    );
                }
            }
        }

        // Non-secret structured codes and correlation IDs remain preserved for debugging.
        let clean_client = LupumClient::new(format!("http://{addr}/clean"), Duration::from_secs(5))
            .unwrap()
            .with_bearer_token(opaque_token)
            .unwrap();
        let clean_err = clean_client.fetch_metrics().await.unwrap_err();
        let clean_display = clean_err.to_string();
        assert!(clean_display.contains("invalid_input"), "{clean_display}");
        assert!(clean_display.contains("req-safe_01.a"), "{clean_display}");

        srv.abort();
    }

    #[tokio::test]
    async fn lupi_client_spoor_floor_headers_and_flow_denied_end_to_end() {
        use lupum::GatewayFileConfig;
        use serde_json::json;

        // Validate client-side source bounds before dispatch.
        assert!(matches!(
            SpoorFloor::new(
                SpoorConfidentiality::Confidential,
                SpoorIntegrity::Untrusted
            )
            .with_source(128),
            Err(ClientError::InvalidArgument(_))
        ));
        assert!(
            SpoorTrail::from_json(&json!({
                "confidentiality": "secret",
                "integrity": "trusted",
                "sources": [1]
            }))
            .is_none()
        );
        assert!(
            SpoorTrail::from_json(&json!({
                "confidentiality": "restricted",
                "integrity": "trusted",
                "sources": [128]
            }))
            .is_none()
        );
        // Missing `sources` or unknown fields must be rejected; explicit empty `sources` is valid.
        assert!(
            SpoorTrail::from_json(&json!({
                "confidentiality": "restricted",
                "integrity": "trusted"
            }))
            .is_none()
        );
        assert!(
            SpoorTrail::from_json(&json!({
                "confidentiality": "restricted",
                "integrity": "trusted",
                "sources": [],
                "extra": true
            }))
            .is_none()
        );
        assert_eq!(
            SpoorTrail::from_json(&json!({
                "confidentiality": "public",
                "integrity": "trusted",
                "sources": []
            })),
            Some(SpoorTrail {
                confidentiality: SpoorConfidentiality::Public,
                integrity: SpoorIntegrity::Trusted,
                sources: Vec::new(),
            })
        );

        let floor = SpoorFloor::new(
            SpoorConfidentiality::Confidential,
            SpoorIntegrity::Untrusted,
        )
        .with_sources([9, 2, 9])
        .unwrap();
        assert_eq!(floor.sources(), &[2, 9]);

        // Local gateway propagates spoor_floor across messages, chat_completions, and autopilot.
        let local_pipeline =
            ServicePipeline::with_local_defaults(GatewayConfig::default()).unwrap();
        let local_listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let local_addr = local_listener.local_addr().unwrap();
        let local_srv = tokio::spawn(async move {
            let _ = axum::serve(local_listener, build_router(local_pipeline)).await;
        });
        let local_client =
            LupumClient::new(format!("http://{local_addr}"), Duration::from_secs(5)).unwrap();

        let turn = local_client
            .send_turn_with_spoor("hello spoor turn", None, Some("lupi-spoor"), Some(&floor))
            .await
            .unwrap();
        assert_eq!(turn["spoor_trail"]["confidentiality"], "confidential");
        assert_eq!(turn["spoor_trail"]["integrity"], "untrusted");
        assert_eq!(turn["spoor_trail"]["sources"], json!([2, 9]));
        assert_eq!(turn["spoor_rises"], 0);

        // Prompt containing a credential raises a pristine floor monotonically.
        let low_floor = SpoorFloor::new(SpoorConfidentiality::Public, SpoorIntegrity::Trusted)
            .with_source(4)
            .unwrap();
        let raised = local_client
            .send_turn_with_spoor(
                "rotate key sk-proj-synthetic0123456789abcdef0123 now",
                None,
                Some("lupi-spoor"),
                Some(&low_floor),
            )
            .await
            .unwrap();
        assert_eq!(raised["spoor_trail"]["confidentiality"], "restricted");
        assert_eq!(raised["spoor_trail"]["sources"], json!([4]));
        assert!(raised["spoor_rises"].as_u64().unwrap() >= 1);

        let msg = local_client
            .send_message_with_spoor(
                901,
                0,
                "hello spoor msg",
                Some("local-fast"),
                Some("lupi-spoor"),
                Some(&floor),
            )
            .await
            .unwrap();
        assert_eq!(msg["spoor_trail"]["confidentiality"], "confidential");
        assert_eq!(msg["spoor_trail"]["sources"], json!([2, 9]));

        let oai = local_client
            .chat_completions(
                &json!({
                    "model": "auto",
                    "messages": [{"role": "user", "content": "oai spoor header"}]
                }),
                Some(&floor),
            )
            .await
            .unwrap();
        assert_eq!(
            oai["lupum"]["spoor_trail"]["confidentiality"],
            "confidential"
        );
        assert_eq!(oai["lupum"]["spoor_trail"]["integrity"], "untrusted");
        assert_eq!(oai["lupum"]["spoor_trail"]["sources"], json!([2, 9]));

        let auto = local_client
            .run_autopilot_with_spoor(902, 0, "verify lupi spoor", 2, Some(&floor))
            .await
            .unwrap();
        assert_eq!(auto["state"], "completed");
        assert_eq!(auto["spoor_trail"]["confidentiality"], "confidential");
        assert_eq!(auto["spoor_trail"]["sources"], json!([2, 9]));
        assert_eq!(auto["spoor_flow_denied"], false);

        local_srv.abort();

        // External-only gateway returns HTTP 403 spoor_flow_denied with structured spoor_trail.
        let ext_cfg_json = json!({
            "policy_version": 1,
            "storage": {"kind": "memory"},
            "providers": [
                {
                    "kind": "open_ai_http",
                    "name": "ext-oai",
                    "endpoint_uri": "http://127.0.0.1:9/v1/chat/completions"
                }
            ],
            "routes": [
                {
                    "route_id": "ext-arm",
                    "provider": "ext-oai",
                    "model": "ext-v1",
                    "max_context_tokens": 8192,
                    "weight": 10
                }
            ],
            "verifiers": [{"kind": "non_empty", "min_chars": 1}]
        });
        let ext_pipeline = GatewayFileConfig::from_json_slice(ext_cfg_json.to_string().as_bytes())
            .unwrap()
            .build_pipeline()
            .unwrap();
        let ext_listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let ext_addr = ext_listener.local_addr().unwrap();
        let ext_srv = tokio::spawn(async move {
            let _ = axum::serve(ext_listener, build_router(ext_pipeline)).await;
        });
        let ext_client =
            LupumClient::new(format!("http://{ext_addr}"), Duration::from_secs(5)).unwrap();

        let (ext_tx, mut ext_rx) = mpsc::channel(16);
        let ext_sse_client = ext_client.clone();
        let ext_sse_task = tokio::spawn(async move {
            let _ = ext_sse_client.stream_events(ext_tx).await;
        });
        let deadline = tokio::time::Instant::now() + Duration::from_secs(3);
        loop {
            let m = ext_client.fetch_metrics().await.unwrap();
            if m.subscribers >= 1 {
                break;
            }
            assert!(
                tokio::time::Instant::now() < deadline,
                "timed out waiting for SSE subscriber registration"
            );
            tokio::time::sleep(Duration::from_millis(10)).await;
        }

        let restricted = SpoorFloor::new(SpoorConfidentiality::Restricted, SpoorIntegrity::Trusted)
            .with_source(5)
            .unwrap();

        let err = ext_client
            .send_turn_with_spoor("restricted payload", None, None, Some(&restricted))
            .await
            .expect_err("external-only gateway must reject restricted spoor floor");
        assert!(
            err.is_spoor_flow_denied(),
            "expected spoor_flow_denied: {err:?}"
        );
        assert_eq!(
            err.spoor_trail(),
            Some(&SpoorTrail {
                confidentiality: SpoorConfidentiality::Restricted,
                integrity: SpoorIntegrity::Trusted,
                sources: vec![5],
            })
        );
        let denied_line_1 = tokio::time::timeout(Duration::from_secs(3), ext_rx.recv())
            .await
            .unwrap()
            .expect("SSE spoor_flow_denied event #1");
        assert!(
            denied_line_1
                .summary
                .contains("SPOOR_DENIED surface=messages"),
            "line={denied_line_1:?}"
        );
        assert!(denied_line_1.summary.contains("restricted/trusted src=[5]"));

        let oai_err = ext_client
            .chat_completions(
                &json!({
                    "model": "auto",
                    "messages": [{"role": "user", "content": "restricted oai"}]
                }),
                Some(&restricted),
            )
            .await
            .expect_err("external-only chat completions must reject restricted header floor");
        assert!(oai_err.is_spoor_flow_denied());
        assert_eq!(
            oai_err.spoor_trail().map(|t| t.confidentiality),
            Some(SpoorConfidentiality::Restricted)
        );
        let denied_line_2 = tokio::time::timeout(Duration::from_secs(3), ext_rx.recv())
            .await
            .unwrap()
            .expect("SSE spoor_flow_denied event #2");
        assert!(
            denied_line_2
                .summary
                .contains("SPOOR_DENIED surface=messages"),
            "line={denied_line_2:?}"
        );

        let ext_metrics = ext_client.fetch_metrics().await.unwrap();
        assert_eq!(ext_metrics.total_spoor_flow_denials, 2);
        let mut ext_dash = DashboardState::new(format!("http://{ext_addr}"), 16, 16);
        ext_dash.apply(DashboardEvent::MetricsUpdated(ext_metrics));
        ext_dash.apply(DashboardEvent::StreamEvent(denied_line_1));
        ext_dash.apply(DashboardEvent::StreamEvent(denied_line_2));
        let ext_frame = render_dashboard(&ext_dash, 120, true);
        assert!(ext_frame.contains("\x1b[31mspoor_denials=2\x1b[0m"));
        assert!(ext_frame.contains("\x1b[31m[pipeline] SPOOR_DENIED"));
        ext_sse_task.abort();

        // stream=true must be rejected before any network dispatch.
        use std::sync::{
            Arc,
            atomic::{AtomicUsize, Ordering},
        };
        let hits = Arc::new(AtomicUsize::new(0));
        let hits_clone = Arc::clone(&hits);
        let probe_app = axum::Router::new().route(
            "/v1/chat/completions",
            axum::routing::post(move || {
                let hits = Arc::clone(&hits_clone);
                async move {
                    hits.fetch_add(1, Ordering::SeqCst);
                    axum::Json(json!({"unexpected": true}))
                }
            }),
        );
        let probe_listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let probe_addr = probe_listener.local_addr().unwrap();
        let probe_srv = tokio::spawn(async move {
            let _ = axum::serve(probe_listener, probe_app).await;
        });
        let probe_client =
            LupumClient::new(format!("http://{probe_addr}"), Duration::from_secs(5)).unwrap();
        assert!(matches!(
            probe_client
                .chat_completions(
                    &json!({
                        "model": "auto",
                        "stream": true,
                        "messages": [{"role": "user", "content": "hi"}]
                    }),
                    None,
                )
                .await,
            Err(ClientError::InvalidArgument(_))
        ));
        assert!(matches!(
            probe_client
                .chat_completions(&json!(["not-an-object"]), None)
                .await,
            Err(ClientError::InvalidArgument(_))
        ));
        assert_eq!(hits.load(Ordering::SeqCst), 0);
        probe_srv.abort();

        ext_srv.abort();
    }

    #[tokio::test]
    async fn fetch_episodes_rejects_malformed_spoor_trails_without_echoing_secrets_or_huge_values()
    {
        use axum::routing::get;
        use serde_json::json;

        let secret = "sk-proj-synthetic0123456789abcdef0123";
        let huge = "A".repeat(4096);
        let cases = [
            json!({
                "count": 1,
                "episodes": [{
                    "episode_id": 1, "log_offset": 0, "session_id": 1,
                    "route_id": "r", "model": "m", "verified_pass": true,
                    "mean_score_bps": 10000, "prompt_tokens": 1, "completion_tokens": 1,
                    "cost_micro_usd": 1,
                    "spoor_trail": ["public", "trusted", []]
                }]
            }),
            json!({
                "count": 1,
                "episodes": [{
                    "episode_id": 1, "log_offset": 0, "session_id": 1,
                    "route_id": "r", "model": "m", "verified_pass": true,
                    "mean_score_bps": 10000, "prompt_tokens": 1, "completion_tokens": 1,
                    "cost_micro_usd": 1,
                    "spoor_trail": {
                        "confidentiality": "public",
                        "integrity": "trusted",
                        "sources": [],
                        secret: 1
                    }
                }]
            }),
            json!({
                "count": 1,
                "episodes": [{
                    "episode_id": 1, "log_offset": 0, "session_id": 1,
                    "route_id": "r", "model": "m", "verified_pass": true,
                    "mean_score_bps": 10000, "prompt_tokens": 1, "completion_tokens": 1,
                    "cost_micro_usd": 1,
                    "spoor_trail": {
                        "confidentiality": secret,
                        "integrity": "trusted",
                        "sources": []
                    }
                }]
            }),
            json!({
                "count": 1,
                "episodes": [{
                    "episode_id": 1, "log_offset": 0, "session_id": 1,
                    "route_id": "r", "model": "m", "verified_pass": true,
                    "mean_score_bps": 10000, "prompt_tokens": 1, "completion_tokens": 1,
                    "cost_micro_usd": 1,
                    "spoor_trail": {
                        "confidentiality": huge,
                        "integrity": "trusted",
                        "sources": []
                    }
                }]
            }),
            json!({
                "count": 1,
                "episodes": [{
                    "episode_id": 1, "log_offset": 0, "session_id": 1,
                    "route_id": "r", "model": "m", "verified_pass": true,
                    "mean_score_bps": 10000, "prompt_tokens": 1, "completion_tokens": 1,
                    "cost_micro_usd": 1,
                    "spoor_trail": secret
                }]
            }),
            json!({
                "count": 1,
                "episodes": [{
                    "episode_id": 1, "log_offset": 0, "session_id": 1,
                    "route_id": "r", "model": "m", "verified_pass": true,
                    "mean_score_bps": 10000, "prompt_tokens": 1, "completion_tokens": 1,
                    "cost_micro_usd": 1,
                    "spoor_trail": {
                        "confidentiality": "public",
                        "integrity": "trusted",
                        "sources": [secret]
                    }
                }]
            }),
        ];

        for body in cases {
            let payload = body.to_string();
            let app = axum::Router::new().route(
                "/v1/episodes",
                get(move || {
                    let payload = payload.clone();
                    async move { ([(http::header::CONTENT_TYPE, "application/json")], payload) }
                }),
            );
            let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
            let addr = listener.local_addr().unwrap();
            let srv = tokio::spawn(async move {
                let _ = axum::serve(listener, app).await;
            });
            let client =
                LupumClient::new(format!("http://{addr}"), Duration::from_secs(5)).unwrap();
            let err = client
                .fetch_episodes(8)
                .await
                .expect_err("malformed spoor_trail must fail decode");
            let disp = err.to_string();
            let dbg = format!("{err:?}");
            assert!(!disp.contains(secret), "Display leaked secret: {disp}");
            assert!(!dbg.contains(secret), "Debug leaked secret: {dbg}");
            assert!(
                disp.len() < 256,
                "Display oversized ({}): {disp}",
                disp.len()
            );
            assert!(dbg.len() < 256, "Debug oversized ({}): {dbg}", dbg.len());
            srv.abort();
        }
    }
}
