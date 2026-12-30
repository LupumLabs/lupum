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

    use super::*;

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
