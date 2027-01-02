#![cfg(feature = "gateway")]
//! SEC-1b gateway security hardening integration tests.

mod common;

use std::time::Duration;

use axum::Router;
use axum::body::{Body, to_bytes};
use axum::http::{Request, StatusCode};
use axum::response::Response;
use common::json_body;
use http_body_util::BodyExt;
use maximus::{GatewayConfig, ServicePipeline, build_router};
use serde_json::{Value, json};
use tower::ServiceExt;

async fn post_json(app: &Router, uri: &str, hdrs: &[(&str, &str)], body: Value) -> Response {
    let mut req = Request::post(uri).header("content-type", "application/json");
    for &(k, v) in hdrs {
        req = req.header(k, v);
    }
    let body = Body::from(body.to_string());
    app.clone().oneshot(req.body(body).unwrap()).await.unwrap()
}

async fn post_chat(app: &Router, hdrs: &[(&str, &str)], msg: &str) -> Response {
    let body = json!({"model": "auto", "messages": [{"role": "user", "content": msg}]});
    post_json(app, "/v1/chat/completions", hdrs, body).await
}

async fn get_req(app: &Router, uri: &str) -> Response {
    let req = Request::get(uri).body(Body::empty()).unwrap();
    app.clone().oneshot(req).await.unwrap()
}

async fn next_sse(resp: &mut Response) -> Option<String> {
    let f = tokio::time::timeout(Duration::from_secs(2), resp.body_mut().frame())
        .await
        .unwrap()?;
    Some(String::from_utf8(f.unwrap().into_data().unwrap().to_vec()).unwrap())
}

#[tokio::test]
async fn strict_pre_trim_key_and_session_header_validation() {
    let app = build_router(ServicePipeline::with_local_defaults(GatewayConfig::default()).unwrap());

    let msg = json!({"session": "sec1b-ws", "prompt": "dedup check"});
    let hdr = [("idempotency-key", "k1")];
    let r1 = post_json(&app, "/v1/messages", &hdr, msg.clone()).await;
    assert_eq!(r1.status(), StatusCode::OK);
    let b1 = json_body(r1).await;
    let b2 = json_body(post_json(&app, "/v1/messages", &hdr, msg).await).await;
    assert_eq!(b2["deduplicated"], true);
    assert_eq!(b2["episode"]["episode_id"], b1["episode"]["episode_id"]);

    let bad_hdr = [("idempotency-key", "a"), ("idempotency-key", "b")];
    let bad_cases: [(&[(&str, &str)], Value); 10] = [
        (&bad_hdr, json!({"prompt": "x"})),
        (&hdr, json!({"idempotency_key": "other", "prompt": "x"})),
        (
            &hdr,
            json!({"request_id": 7, "idempotency_key": "other", "prompt": "x"}),
        ),
        (
            &[],
            json!({"idempotency_key": "k".repeat(257), "prompt": "x"}),
        ),
        (
            &[],
            json!({"idempotency_key": format!("  {}  ", "k".repeat(255)), "prompt": "x"}),
        ),
        (&[], json!({"idempotency_key": "\tk1", "prompt": "x"})),
        (&[], json!({"idempotency_key": "bad\x00key", "prompt": "x"})),
        (
            &[],
            json!({"request_id": 7, "idempotency_key": "bad\nkey", "prompt": "x"}),
        ),
        (
            &[],
            json!({"session_id": 7, "session": "bad\rkey", "prompt": "x"}),
        ),
        (&[], json!({"session": " padded ", "prompt": "x"})),
    ];
    for (h, body) in bad_cases {
        let resp = post_json(&app, "/v1/messages", h, body.clone()).await;
        assert_eq!(resp.status(), StatusCode::BAD_REQUEST, "body={body}");
    }

    let dup_s = [("x-lupum-session", "1"), ("x-lupum-session", "2")];
    assert_eq!(
        post_chat(&app, &dup_s, "hi").await.status(),
        StatusCode::BAD_REQUEST
    );
    let conflict_s = json!({
        "model": "auto",
        "lupum": {"session_id": 8},
        "messages": [{"role": "user", "content": "hi"}]
    });
    assert_eq!(
        post_json(
            &app,
            "/v1/chat/completions",
            &[("x-lupum-session", "7")],
            conflict_s,
        )
        .await
        .status(),
        StatusCode::BAD_REQUEST
    );
    let match_s = json!({
        "model": "auto",
        "lupum": {"session_id": 7},
        "messages": [{"role": "user", "content": "hi"}]
    });
    assert_eq!(
        post_json(
            &app,
            "/v1/chat/completions",
            &[("x-lupum-session", "7")],
            match_s,
        )
        .await
        .status(),
        StatusCode::OK
    );
    let bad_user = json!({
        "model": "auto",
        "user": "alice\nbad",
        "lupum": {"session_id": 7},
        "messages": [{"role": "user", "content": "hi"}]
    });
    assert_eq!(
        post_json(&app, "/v1/chat/completions", &[], bad_user)
            .await
            .status(),
        StatusCode::BAD_REQUEST
    );

    // Non-ASCII valid UTF-8 header value reports the actual ASCII requirement.
    let non_ascii_req = Request::post("/v1/messages")
        .header("content-type", "application/json")
        .header(
            "idempotency-key",
            axum::http::HeaderValue::from_bytes("café".as_bytes()).unwrap(),
        )
        .body(Body::from(json!({"prompt": "x"}).to_string()))
        .unwrap();
    let non_ascii_resp = app.clone().oneshot(non_ascii_req).await.unwrap();
    assert_eq!(non_ascii_resp.status(), StatusCode::BAD_REQUEST);
    let non_ascii_body = json_body(non_ascii_resp).await;
    assert!(
        non_ascii_body.to_string().contains("ASCII"),
        "body={non_ascii_body}"
    );
}

#[tokio::test]
async fn s3_download_safety_headers_and_kalos_media_body_limit_clamp() {
    let app = build_router(ServicePipeline::with_local_defaults(GatewayConfig::default()).unwrap());
    let html = "<html><script>alert(1)</script></html>";
    let put_req = Request::put("/v1/s3/lupum-artifacts/xss/p.html")
        .header("content-type", "text/html")
        .body(Body::from(html))
        .unwrap();
    let put = app.clone().oneshot(put_req).await.unwrap();
    assert_eq!(put.status(), StatusCode::OK);
    assert!(put.headers().get("content-disposition").is_none());

    let get = get_req(&app, "/v1/s3/lupum-artifacts/xss/p.html").await;
    let h = get.headers();
    assert_eq!(get.status(), StatusCode::OK);
    assert_eq!(h.get_all("x-content-type-options").iter().count(), 1);
    assert_eq!(h["x-content-type-options"], "nosniff");
    assert_eq!(h.get_all("content-disposition").iter().count(), 1);
    assert_eq!(h["content-disposition"], "attachment");
    let raw = to_bytes(get.into_body(), 65_536).await.unwrap();
    assert_eq!(raw.as_ref(), html.as_bytes());

    let head_req = Request::head("/v1/s3/lupum-artifacts/xss/p.html")
        .body(Body::empty())
        .unwrap();
    let head = app.oneshot(head_req).await.unwrap();
    assert_eq!(head.status(), StatusCode::OK);
    assert_eq!(head.headers()["x-content-type-options"], "nosniff");
    assert_eq!(head.headers()["content-disposition"], "attachment");

    let strict = GatewayConfig {
        max_http_body_bytes: 2_048,
        ..GatewayConfig::default()
    };
    let strict_app = build_router(ServicePipeline::with_local_defaults(strict).unwrap());
    let big = json!({"filename": "c.mp4", "data_base64": "A".repeat(4_096)});
    let rej = post_json(&strict_app, "/v1/kalos/analyze/media", &[], big).await;
    assert_eq!(rej.status(), StatusCode::PAYLOAD_TOO_LARGE);
    assert_eq!(json_body(rej).await["error"], "payload_too_large");
    let ok = post_json(
        &strict_app,
        "/v1/kalos/analyze/media",
        &[],
        json!({"sample_id": "mp4-sample"}),
    )
    .await;
    assert_eq!(ok.status(), StatusCode::OK);

    let wide = GatewayConfig {
        max_http_body_bytes: 16 * 1024 * 1024,
        ..GatewayConfig::default()
    };
    let wide_app = build_router(ServicePipeline::with_local_defaults(wide).unwrap());
    let over = Request::post("/v1/kalos/analyze/media")
        .header("content-type", "application/json")
        .body(Body::from(vec![b' '; 12 * 1024 * 1024 + 64]))
        .unwrap();
    assert_eq!(
        wide_app.oneshot(over).await.unwrap().status(),
        StatusCode::PAYLOAD_TOO_LARGE
    );
}

#[tokio::test]
async fn sse_stream_caps_kinds_drains_across_router_discard_and_closes_lagged_readers() {
    let mut cfg = GatewayConfig::default();
    cfg.partition.max_subscribers = 1;
    cfg.telemetry_channel_capacity = 16;
    let pipeline = ServicePipeline::with_local_defaults(cfg).unwrap();
    let app = build_router(pipeline.clone());

    let ok16 = (1..=16)
        .map(|i| format!("k{i}"))
        .collect::<Vec<_>>()
        .join(",");
    let r16 = get_req(&app, &format!("/v1/stream?kinds={ok16}")).await;
    assert_eq!(r16.status(), StatusCode::OK);
    drop(r16);

    let bad17 = (1..=17)
        .map(|i| format!("k{i}"))
        .collect::<Vec<_>>()
        .join(",");
    let rep17 = vec!["episode_recorded"; 17].join(",");
    // 11 individually valid 46-byte entries separated by 10 commas = 516 bytes (> 512 aggregate cap)
    let over512_valid_entries = (1..=11)
        .map(|i| format!("k{i:02}_{}", "a".repeat(42)))
        .collect::<Vec<_>>()
        .join(",");
    let ok512_valid_entries = (1..=10)
        .map(|i| format!("k{i:02}_{}", "a".repeat(46)))
        .collect::<Vec<_>>()
        .join(",");
    assert!(ok512_valid_entries.len() <= 512 && over512_valid_entries.len() > 512);
    let r_ok512 = get_req(&app, &format!("/v1/stream?kinds={ok512_valid_entries}")).await;
    assert_eq!(r_ok512.status(), StatusCode::OK);
    drop(r_ok512);
    for bad in [
        bad17,
        rep17,
        over512_valid_entries,
        "a".repeat(65),
        "bad.kind".into(),
        "bad$kind".into(),
    ] {
        let resp = get_req(&app, &format!("/v1/stream?kinds={bad}")).await;
        assert_eq!(resp.status(), StatusCode::BAD_REQUEST);
    }

    // Dropping both response and its router outside any Tokio runtime still releases capacity
    // for a brand-new router built over the same ServicePipeline.
    let resp = get_req(&app, "/v1/stream").await;
    assert_eq!(resp.status(), StatusCode::OK);
    std::thread::spawn(move || drop((resp, app)))
        .join()
        .unwrap();

    let app2 = build_router(pipeline.clone());
    for _ in 0..25 {
        let r = get_req(&app2, "/v1/stream").await;
        assert_eq!(r.status(), StatusCode::OK);
        drop(r);
    }
    let held = get_req(&app2, "/v1/stream").await;
    assert_eq!(
        get_req(&app2, "/v1/stream").await.status(),
        StatusCode::SERVICE_UNAVAILABLE
    );
    drop(held);

    let mut slow = get_req(&app2, "/v1/stream").await;
    assert!(next_sse(&mut slow).await.unwrap().contains("connected"));
    let (mut lagged, mut saw_disc, mut seq) = (0u32, false, 0u64);
    for _ in 0..4 {
        for _ in 0..24 {
            seq += 1;
            let b = json!({"session_id": 9001, "request_id": seq, "prompt": format!("b{seq}")});
            assert_eq!(
                post_json(&app2, "/v1/messages", &[], b).await.status(),
                StatusCode::OK
            );
        }
        if let Some(text) = next_sse(&mut slow).await {
            assert!(text.contains("event: lagged") && text.contains("\"kind\":\"lagged\""));
            lagged += 1;
            if text.contains("\"disconnecting\":true") {
                saw_disc = true;
                break;
            }
        }
    }
    assert_eq!((lagged, saw_disc), (3, true));
    assert!(next_sse(&mut slow).await.is_none());
    let m = json_body(get_req(&app2, "/v1/metrics").await).await;
    assert_eq!(m["subscribers"], 0);
    let replacement = get_req(&app2, "/v1/stream").await;
    assert_eq!(replacement.status(), StatusCode::OK);
    drop((slow, replacement));
}
