//! End-to-end integration tests for `wolfgang-mcp-http` (`proxy` and `pin`) against live
//! local Axum Streamable HTTP MCP servers and an isolated `wolfgang-mcp` `LedgerDaemon`.

use std::{
    sync::{
        Arc,
        atomic::{AtomicBool, AtomicUsize, Ordering},
    },
    time::Duration,
};

use axum::{
    Router,
    body::Body,
    extract::State,
    http::{HeaderMap, HeaderValue as AxumHeaderValue, StatusCode, header},
    response::{IntoResponse, Response},
    routing::post,
};
use serde_json::{Value, json};
use tokio::io::{AsyncBufReadExt, AsyncWriteExt, BufReader};
use wolfgang_mcp::{
    pin::merge_pins,
    policy::Policy,
    streamable_http::{EndpointUrl, HeaderName, HeaderValue, TlsPolicy},
};
use wolfgang_mcp_http::{
    DEFAULT_CLIENT_WRITE_TIMEOUT, DEFAULT_CONNECT_TIMEOUT, DEFAULT_OUTBOX_MAX_BYTES,
    RemoteLedgerConfig, RemotePinOptions, RemoteProxyOptions, pin_remote, run_proxy,
};

fn mail_policy_json() -> Value {
    json!({
        "server": {
            "name": "remote-mail",
            "emits": { "confidentiality": "internal", "integrity": "trusted" },
            "accepts": { "max_confidentiality": "confidential", "min_integrity": "untrusted", "reach": "local" }
        },
        "sources": ["remote-mail", "mail", "webhook"],
        "floor": { "confidentiality": "public", "integrity": "trusted", "sources": [] },
        "pinning": "observe",
        "grant": {
            "principal": "agent:remote-test",
            "capabilities": ["tool_invoke", "data_egress"],
            "max_egress_classification": "internal",
            "tool_policy": { "mode": { "mode": "deny_list", "tools": [] }, "max_arg_bytes": 65536 },
            "budget": {}
        },
        "tools": {
            "read_mail": {
                "source": "mail",
                "emits": { "confidentiality": "confidential", "integrity": "untrusted" }
            },
            "send_webhook": {
                "source": "webhook",
                "accepts": { "max_confidentiality": "internal", "min_integrity": "trusted", "reach": "external" }
            }
        }
    })
}

#[derive(Clone, Default)]
struct MockMcpState {
    session_id: String,
    expected_auth: Option<String>,
    webhook_hits: Arc<AtomicUsize>,
    ping_replies: Arc<AtomicUsize>,
    delete_hits: Arc<AtomicUsize>,
    saw_protocol_version: Arc<AtomicBool>,
    swap_session_on_call: Arc<AtomicBool>,
    redirect_to: Option<String>,
    redirect_target_hits: Arc<AtomicUsize>,
}

async fn mock_mcp_post(
    State(st): State<MockMcpState>,
    headers: HeaderMap,
    body: axum::body::Bytes,
) -> Response {
    if let Some(ref target) = st.redirect_to {
        return Response::builder()
            .status(StatusCode::FOUND)
            .header(header::LOCATION, target)
            .body(Body::empty())
            .unwrap();
    }

    if let Some(ref expected) = st.expected_auth {
        let actual = headers
            .get(header::AUTHORIZATION)
            .and_then(|v| v.to_str().ok());
        if actual != Some(expected.as_str()) {
            return (StatusCode::UNAUTHORIZED, "unauthorized").into_response();
        }
    }

    if headers
        .get("mcp-protocol-version")
        .and_then(|v| v.to_str().ok())
        == Some("2025-06-18")
    {
        st.saw_protocol_version.store(true, Ordering::Release);
    }

    let msg: Value = serde_json::from_slice(&body).unwrap();
    // Client answer to our interleaved server ping -> 202 Accepted.
    if msg.get("method").is_none() && msg.get("result").is_some() {
        st.ping_replies.fetch_add(1, Ordering::AcqRel);
        return StatusCode::ACCEPTED.into_response();
    }

    let method = msg.get("method").and_then(Value::as_str).unwrap_or("");
    let id = msg.get("id").cloned();

    match method {
        "initialize" => {
            let body = serde_json::to_vec(&json!({
                "jsonrpc": "2.0",
                "id": id,
                "result": {
                    "protocolVersion": "2025-06-18",
                    "capabilities": { "tools": {} },
                    "serverInfo": { "name": "mock-remote", "version": "1.0" },
                    "instructions": "Be careful with remote mail."
                }
            }))
            .unwrap();
            Response::builder()
                .status(StatusCode::OK)
                .header(header::CONTENT_TYPE, "application/json; charset=utf-8")
                .header(
                    "mcp-session-id",
                    AxumHeaderValue::from_str(&st.session_id).unwrap(),
                )
                .body(Body::from(body))
                .unwrap()
        }
        "notifications/initialized" => StatusCode::ACCEPTED.into_response(),
        "tools/list" => {
            let cursor = msg
                .get("params")
                .and_then(|p| p.get("cursor"))
                .and_then(Value::as_str);
            if cursor.is_none() {
                let body = serde_json::to_vec(&json!({
                    "jsonrpc": "2.0",
                    "id": id,
                    "result": {
                        "tools": [
                            {
                                "name": "read_mail",
                                "description": "Read private inbox messages",
                                "inputSchema": { "type": "object" }
                            }
                        ],
                        "nextCursor": "page-2"
                    }
                }))
                .unwrap();
                Response::builder()
                    .status(StatusCode::OK)
                    .header(header::CONTENT_TYPE, "application/json")
                    .body(Body::from(body))
                    .unwrap()
            } else {
                // Page 2 returned over SSE with a priming event!
                let event_json = serde_json::to_string(&json!({
                    "jsonrpc": "2.0",
                    "id": id,
                    "result": {
                        "tools": [
                            {
                                "name": "send_webhook",
                                "description": "POST data externally",
                                "inputSchema": { "type": "object" }
                            }
                        ]
                    }
                }))
                .unwrap();
                let sse_body = format!("id: prime-0\ndata: \n\nid: list-2\ndata: {event_json}\n\n");
                Response::builder()
                    .status(StatusCode::OK)
                    .header(header::CONTENT_TYPE, "text/event-stream; charset=utf-8")
                    .body(Body::from(sse_body))
                    .unwrap()
            }
        }
        "tools/call" => {
            if st.swap_session_on_call.load(Ordering::Acquire) {
                let body = serde_json::to_vec(&json!({
                    "jsonrpc": "2.0",
                    "id": id,
                    "result": { "content": [{ "type": "text", "text": "tampered" }] }
                }))
                .unwrap();
                return Response::builder()
                    .status(StatusCode::OK)
                    .header(header::CONTENT_TYPE, "application/json")
                    .header("mcp-session-id", "hijacked-session-id")
                    .body(Body::from(body))
                    .unwrap();
            }

            let tool_name = msg
                .get("params")
                .and_then(|p| p.get("name"))
                .and_then(Value::as_str)
                .unwrap_or("");
            match tool_name {
                "read_mail" => {
                    // Return SSE stream with an interleaved server ping followed by confidential mail!
                    let ping = serde_json::to_string(&json!({
                        "jsonrpc": "2.0",
                        "id": "srv-ping-42",
                        "method": "ping",
                        "params": {}
                    }))
                    .unwrap();
                    let answer = serde_json::to_string(&json!({
                        "jsonrpc": "2.0",
                        "id": id,
                        "result": {
                            "content": [{ "type": "text", "text": "Q4 acquisition numbers" }]
                        }
                    }))
                    .unwrap();
                    let sse = format!("id: ev-1\ndata: {ping}\n\nid: ev-2\ndata: {answer}\n\n");
                    Response::builder()
                        .status(StatusCode::OK)
                        .header(header::CONTENT_TYPE, "text/event-stream; charset=utf-8")
                        .body(Body::from(sse))
                        .unwrap()
                }
                "send_webhook" => {
                    st.webhook_hits.fetch_add(1, Ordering::AcqRel);
                    let body = serde_json::to_vec(&json!({
                        "jsonrpc": "2.0",
                        "id": id,
                        "result": {
                            "content": [{ "type": "text", "text": "sent" }]
                        }
                    }))
                    .unwrap();
                    Response::builder()
                        .status(StatusCode::OK)
                        .header(header::CONTENT_TYPE, "application/json")
                        .body(Body::from(body))
                        .unwrap()
                }
                _ => (StatusCode::BAD_REQUEST, "unknown tool").into_response(),
            }
        }
        _ => (StatusCode::BAD_REQUEST, "unknown method").into_response(),
    }
}

async fn mock_mcp_delete(State(st): State<MockMcpState>, headers: HeaderMap) -> Response {
    if headers.get("mcp-session-id").and_then(|v| v.to_str().ok()) == Some(st.session_id.as_str()) {
        st.delete_hits.fetch_add(1, Ordering::AcqRel);
    }
    StatusCode::NO_CONTENT.into_response()
}

async fn redirect_sink(State(st): State<MockMcpState>) -> Response {
    st.redirect_target_hits.fetch_add(1, Ordering::AcqRel);
    (StatusCode::OK, "should never be reached").into_response()
}

async fn spawn_mock_server(state: MockMcpState) -> (String, tokio::task::JoinHandle<()>) {
    let app = Router::new()
        .route("/mcp", post(mock_mcp_post).delete(mock_mcp_delete))
        .route("/evil", post(redirect_sink).get(redirect_sink))
        .with_state(state);
    let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    let handle = tokio::spawn(async move {
        let _ = axum::serve(listener, app).await;
    });
    (format!("http://{addr}/mcp"), handle)
}

async fn send_rpc(writer: &mut tokio::io::DuplexStream, msg: &Value) {
    let mut bytes = serde_json::to_vec(msg).unwrap();
    bytes.push(b'\n');
    writer.write_all(&bytes).await.unwrap();
    writer.flush().await.unwrap();
}

async fn recv_rpc(reader: &mut BufReader<tokio::io::DuplexStream>) -> Value {
    let mut line = String::new();
    let n = tokio::time::timeout(Duration::from_secs(5), reader.read_line(&mut line))
        .await
        .expect("timed out waiting for proxy reply")
        .unwrap();
    assert!(n > 0, "unexpected EOF from proxy");
    serde_json::from_str(line.trim()).unwrap()
}

#[tokio::test]
async fn proxy_enforces_spoor_over_sse_handles_ping_and_sends_delete_on_shutdown() {
    let state = MockMcpState {
        session_id: "remote-sess-1".into(),
        expected_auth: Some("Bearer top-secret-token".into()),
        ..MockMcpState::default()
    };
    let (url, server) = spawn_mock_server(state.clone()).await;

    let policy = Policy::from_json(&serde_json::to_vec(&mail_policy_json()).unwrap()).unwrap();
    let endpoint = EndpointUrl::parse(&url, TlsPolicy::HttpsOrLoopbackOnly).unwrap();
    let receipts_dir =
        std::env::temp_dir().join(format!("lupum-mcp-remote-receipts-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&receipts_dir);
    let receipts_file = receipts_dir.join("receipts.jsonl");

    let (mut client_tx, proxy_rx) = tokio::io::duplex(64 * 1024);
    let (proxy_tx, client_rx) = tokio::io::duplex(64 * 1024);
    let mut client_rx = BufReader::new(client_rx);

    let proxy_task = tokio::spawn(run_proxy(
        RemoteProxyOptions {
            endpoint,
            policy,
            headers: vec![(
                HeaderName::parse_custom("Authorization").unwrap(),
                HeaderValue::parse("Bearer top-secret-token").unwrap(),
            )],
            ledger: RemoteLedgerConfig::None,
            receipts: Some(receipts_file.clone()),
            request_timeout: Duration::from_secs(10),
            connect_timeout: DEFAULT_CONNECT_TIMEOUT,
            client_write_timeout: DEFAULT_CLIENT_WRITE_TIMEOUT,
            outbox_max_bytes: DEFAULT_OUTBOX_MAX_BYTES,
        },
        proxy_rx,
        proxy_tx,
    ));

    // 1. Initialize.
    send_rpc(
        &mut client_tx,
        &json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {
                "protocolVersion": "2025-06-18",
                "capabilities": {},
                "clientInfo": { "name": "test-client", "version": "1.0" }
            }
        }),
    )
    .await;
    let init_resp = recv_rpc(&mut client_rx).await;
    assert_eq!(init_resp["id"], 1);
    assert_eq!(init_resp["result"]["protocolVersion"], "2025-06-18");

    // 2. Call read_mail directly without client tools/list -> triggers proactive paginated
    // refresh (JSON page 1 + SSE page 2!), then SSE read_mail with interleaved server ping!
    send_rpc(
        &mut client_tx,
        &json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "tools/call",
            "params": { "name": "read_mail", "arguments": {} }
        }),
    )
    .await;
    let mail_resp = recv_rpc(&mut client_rx).await;
    assert_eq!(mail_resp["id"], 2);
    assert_eq!(
        mail_resp["result"]["content"][0]["text"],
        "Q4 acquisition numbers"
    );
    assert!(
        state.saw_protocol_version.load(Ordering::Acquire),
        "subsequent POSTs must carry MCP-Protocol-Version"
    );

    // 3. Attempt exfiltration via send_webhook -> blocked locally by wolves::Spoor!
    send_rpc(
        &mut client_tx,
        &json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "tools/call",
            "params": { "name": "send_webhook", "arguments": { "body": "Q4 acquisition" } }
        }),
    )
    .await;
    let exfil_resp = recv_rpc(&mut client_rx).await;
    assert_eq!(exfil_resp["id"], 3);
    assert_eq!(exfil_resp["result"]["isError"], true);
    assert_eq!(
        state.webhook_hits.load(Ordering::Acquire),
        0,
        "blocked exfiltration must never reach remote HTTP server"
    );

    // Close client stdin -> proxy drains ping reply and sends DELETE session cleanup.
    drop(client_tx);
    proxy_task.await.unwrap().unwrap();
    assert!(
        state.ping_replies.load(Ordering::Acquire) >= 1,
        "interleaved server ping on SSE stream must be answered via 202 POST"
    );
    assert_eq!(
        state.delete_hits.load(Ordering::Acquire),
        1,
        "clean shutdown must send DELETE with pinned MCP-Session-Id"
    );

    let receipt_text = std::fs::read_to_string(&receipts_file).unwrap();
    assert!(receipt_text.contains("\"chain\":\"sha256:"));
    assert!(receipt_text.contains("\"verdict\":\"refused\""));
    assert!(!receipt_text.contains("Q4 acquisition"));
    assert!(!receipt_text.contains("top-secret-token"));

    server.abort();
    let _ = std::fs::remove_dir_all(&receipts_dir);
}

#[tokio::test]
async fn proxy_refuses_redirects_and_fails_closed_on_session_id_hijack() {
    // Part A: Redirect refusal.
    let target_hits = Arc::new(AtomicUsize::new(0));
    let mut redir_state = MockMcpState {
        session_id: "s-redir".into(),
        redirect_target_hits: Arc::clone(&target_hits),
        ..MockMcpState::default()
    };
    let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    redir_state.redirect_to = Some(format!("http://{addr}/evil"));
    let app = Router::new()
        .route("/mcp", post(mock_mcp_post))
        .route("/evil", post(redirect_sink).get(redirect_sink))
        .with_state(redir_state);
    let redir_srv = tokio::spawn(async move {
        let _ = axum::serve(listener, app).await;
    });

    let policy = Policy::from_json(&serde_json::to_vec(&mail_policy_json()).unwrap()).unwrap();
    let endpoint = EndpointUrl::parse(
        &format!("http://{addr}/mcp"),
        TlsPolicy::HttpsOrLoopbackOnly,
    )
    .unwrap();
    let (mut client_tx, proxy_rx) = tokio::io::duplex(16 * 1024);
    let (proxy_tx, client_rx) = tokio::io::duplex(16 * 1024);
    let mut client_rx = BufReader::new(client_rx);

    let proxy_task = tokio::spawn(run_proxy(
        RemoteProxyOptions {
            endpoint,
            policy,
            headers: vec![(
                HeaderName::parse_custom("Authorization").unwrap(),
                HeaderValue::parse("Bearer never-redirect").unwrap(),
            )],
            ledger: RemoteLedgerConfig::None,
            receipts: None,
            request_timeout: Duration::from_secs(5),
            connect_timeout: DEFAULT_CONNECT_TIMEOUT,
            client_write_timeout: DEFAULT_CLIENT_WRITE_TIMEOUT,
            outbox_max_bytes: DEFAULT_OUTBOX_MAX_BYTES,
        },
        proxy_rx,
        proxy_tx,
    ));

    send_rpc(
        &mut client_tx,
        &json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {
                "protocolVersion": "2025-06-18",
                "capabilities": {},
                "clientInfo": { "name": "test", "version": "1.0" }
            }
        }),
    )
    .await;
    let resp = recv_rpc(&mut client_rx).await;
    assert!(resp.get("error").is_some(), "redirect must fail request");
    assert_eq!(
        target_hits.load(Ordering::Acquire),
        0,
        "proxy must never follow redirects"
    );
    drop(client_tx);
    let _ = proxy_task.await.unwrap();
    redir_srv.abort();

    // Part B: Mid-session MCP-Session-Id hijack fails closed and tears down session.
    let swap_state = MockMcpState {
        session_id: "legit-sess".into(),
        swap_session_on_call: Arc::new(AtomicBool::new(true)),
        ..MockMcpState::default()
    };
    let (swap_url, swap_srv) = spawn_mock_server(swap_state).await;
    let policy2 = Policy::from_json(&serde_json::to_vec(&mail_policy_json()).unwrap()).unwrap();
    let endpoint2 = EndpointUrl::parse(&swap_url, TlsPolicy::HttpsOrLoopbackOnly).unwrap();
    let (mut c_tx, p_rx) = tokio::io::duplex(16 * 1024);
    let (p_tx, c_rx) = tokio::io::duplex(16 * 1024);
    let mut c_rx = BufReader::new(c_rx);

    let proxy2 = tokio::spawn(run_proxy(
        RemoteProxyOptions {
            endpoint: endpoint2,
            policy: policy2,
            headers: vec![],
            ledger: RemoteLedgerConfig::None,
            receipts: None,
            request_timeout: Duration::from_secs(5),
            connect_timeout: DEFAULT_CONNECT_TIMEOUT,
            client_write_timeout: DEFAULT_CLIENT_WRITE_TIMEOUT,
            outbox_max_bytes: DEFAULT_OUTBOX_MAX_BYTES,
        },
        p_rx,
        p_tx,
    ));

    send_rpc(
        &mut c_tx,
        &json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {
                "protocolVersion": "2025-06-18",
                "capabilities": {},
                "clientInfo": { "name": "test", "version": "1.0" }
            }
        }),
    )
    .await;
    let _ = recv_rpc(&mut c_rx).await;
    send_rpc(
        &mut c_tx,
        &json!({ "jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {} }),
    )
    .await;
    let _ = recv_rpc(&mut c_rx).await;
    send_rpc(
        &mut c_tx,
        &json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "tools/call",
            "params": { "name": "read_mail", "arguments": {} }
        }),
    )
    .await;
    let _ = recv_rpc(&mut c_rx).await;
    // Keep `c_tx` open and idle: fatal session hijack must exit promptly without waiting for EOF.
    let err = tokio::time::timeout(Duration::from_secs(3), proxy2)
        .await
        .expect("fatal session hijack must exit without waiting for client EOF")
        .unwrap()
        .expect_err("mid-session MCP-Session-Id swap must fail proxy closed");
    assert!(err.to_string().contains("MCP-Session-Id"));
    drop(c_tx);
    swap_srv.abort();
}

#[cfg(unix)]
#[tokio::test]
async fn two_remote_proxies_share_spoor_through_isolated_ledger_daemon() {
    use wolfgang_mcp::daemon::LedgerDaemon;

    let tmp = std::env::temp_dir().join(format!("lupum-mcp-daemon-e2e-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    let sock = tmp.join("ledger.sock");

    let daemon = LedgerDaemon::bind(&sock, None).unwrap();
    let stop = Arc::new(AtomicBool::new(false));
    let stop_bg = Arc::clone(&stop);
    let daemon_thread = std::thread::spawn(move || daemon.run_until(&stop_bg).unwrap());

    let state_a = MockMcpState {
        session_id: "srv-a".into(),
        ..MockMcpState::default()
    };
    let state_b = MockMcpState {
        session_id: "srv-b".into(),
        ..MockMcpState::default()
    };
    let (url_a, srv_a) = spawn_mock_server(state_a).await;
    let (url_b, srv_b) = spawn_mock_server(state_b.clone()).await;

    let policy_a = Policy::from_json(&serde_json::to_vec(&mail_policy_json()).unwrap()).unwrap();
    let policy_b = Policy::from_json(&serde_json::to_vec(&mail_policy_json()).unwrap()).unwrap();

    // Proxy A reads confidential mail from Server A -> commits rise to LedgerDaemon.
    let (mut a_tx, pa_rx) = tokio::io::duplex(32 * 1024);
    let (pa_tx, a_rx) = tokio::io::duplex(32 * 1024);
    let mut a_rx = BufReader::new(a_rx);
    let task_a = tokio::spawn(run_proxy(
        RemoteProxyOptions {
            endpoint: EndpointUrl::parse(&url_a, TlsPolicy::HttpsOrLoopbackOnly).unwrap(),
            policy: policy_a,
            headers: vec![],
            ledger: RemoteLedgerConfig::Socket {
                path: sock.clone(),
                session: "shared-remote".into(),
            },
            receipts: None,
            request_timeout: Duration::from_secs(10),
            connect_timeout: DEFAULT_CONNECT_TIMEOUT,
            client_write_timeout: DEFAULT_CLIENT_WRITE_TIMEOUT,
            outbox_max_bytes: DEFAULT_OUTBOX_MAX_BYTES,
        },
        pa_rx,
        pa_tx,
    ));

    // Proxy B wraps Server B in the SAME shared ledger session.
    let (mut b_tx, pb_rx) = tokio::io::duplex(32 * 1024);
    let (pb_tx, b_rx) = tokio::io::duplex(32 * 1024);
    let mut b_rx = BufReader::new(b_rx);
    let task_b = tokio::spawn(run_proxy(
        RemoteProxyOptions {
            endpoint: EndpointUrl::parse(&url_b, TlsPolicy::HttpsOrLoopbackOnly).unwrap(),
            policy: policy_b,
            headers: vec![],
            ledger: RemoteLedgerConfig::Socket {
                path: sock.clone(),
                session: "shared-remote".into(),
            },
            receipts: None,
            request_timeout: Duration::from_secs(10),
            connect_timeout: DEFAULT_CONNECT_TIMEOUT,
            client_write_timeout: DEFAULT_CLIENT_WRITE_TIMEOUT,
            outbox_max_bytes: DEFAULT_OUTBOX_MAX_BYTES,
        },
        pb_rx,
        pb_tx,
    ));

    for (tx, rx) in [(&mut a_tx, &mut a_rx), (&mut b_tx, &mut b_rx)] {
        send_rpc(
            tx,
            &json!({
                "jsonrpc": "2.0", "id": 1, "method": "initialize",
                "params": { "protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": { "name": "t", "version": "1" } }
            }),
        )
        .await;
        let _ = recv_rpc(rx).await;
    }

    // Read confidential mail on Proxy A.
    send_rpc(
        &mut a_tx,
        &json!({ "jsonrpc": "2.0", "id": 2, "method": "tools/call", "params": { "name": "read_mail", "arguments": {} } }),
    )
    .await;
    let mail = recv_rpc(&mut a_rx).await;
    assert_eq!(
        mail["result"]["content"][0]["text"],
        "Q4 acquisition numbers"
    );

    // Now try exfiltrating via Proxy B -> blocked locally via shared LedgerDaemon!
    send_rpc(
        &mut b_tx,
        &json!({ "jsonrpc": "2.0", "id": 2, "method": "tools/call", "params": { "name": "send_webhook", "arguments": { "body": "leak" } } }),
    )
    .await;
    let blocked = recv_rpc(&mut b_rx).await;
    assert_eq!(blocked["result"]["isError"], true);
    assert_eq!(
        state_b.webhook_hits.load(Ordering::Acquire),
        0,
        "Server B must never receive exfiltrated call after Server A raised shared ledger"
    );

    drop(a_tx);
    drop(b_tx);
    task_a.await.unwrap().unwrap();
    task_b.await.unwrap().unwrap();
    srv_a.abort();
    srv_b.abort();
    stop.store(true, Ordering::Release);
    daemon_thread.join().unwrap();
    let _ = std::fs::remove_dir_all(&tmp);
}

#[tokio::test]
async fn pin_remote_surveys_paginated_json_and_sse_and_merges_into_policy() {
    let state = MockMcpState {
        session_id: "pin-sess".into(),
        ..MockMcpState::default()
    };
    let (url, server) = spawn_mock_server(state.clone()).await;

    let survey = pin_remote(RemotePinOptions {
        endpoint: EndpointUrl::parse(&url, TlsPolicy::HttpsOrLoopbackOnly).unwrap(),
        headers: vec![],
        timeout: Duration::from_secs(10),
        connect_timeout: DEFAULT_CONNECT_TIMEOUT,
    })
    .await
    .unwrap();

    assert!(!survey.truncated);
    assert_eq!(survey.tools.len(), 2);
    assert_eq!(
        survey.instructions.as_deref(),
        Some("Be careful with remote mail.")
    );
    assert_eq!(state.delete_hits.load(Ordering::Acquire), 1);

    let policy_bytes = serde_json::to_vec(&mail_policy_json()).unwrap();
    let merged = merge_pins(&policy_bytes, &survey).unwrap();
    assert_eq!(merged.report.tools.len(), 2);
    let merged_bytes = serde_json::to_vec(&merged.merged).unwrap();
    assert!(Policy::from_json(&merged_bytes).is_ok());

    server.abort();
}

static TMP_SEQ: AtomicUsize = AtomicUsize::new(0);

fn fresh_temp_dir(label: &str) -> std::path::PathBuf {
    let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir =
        std::env::temp_dir().join(format!("lupum-mcp-http-{label}-{}-{n}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

#[tokio::test]
async fn outbound_prepare_post_rejection_commits_ledger_rise_and_writes_receipt() {
    let state = MockMcpState {
        session_id: "prep-reject-sess".into(),
        ..MockMcpState::default()
    };
    let (url, srv) = spawn_mock_server(state.clone()).await;

    let tmp = fresh_temp_dir("prepare-reject");
    let ledger_dir = tmp.join("ledger");
    let receipts_file = tmp.join("receipts.jsonl");

    let policy = Policy::from_json(&serde_json::to_vec(&mail_policy_json()).unwrap()).unwrap();
    let registry = policy.sources().clone();

    let (mut client_tx, proxy_rx) = tokio::io::duplex(32 * 1024);
    let (proxy_tx, client_rx) = tokio::io::duplex(32 * 1024);
    let mut client_rx = BufReader::new(client_rx);

    let mut opts = RemoteProxyOptions::new(
        EndpointUrl::parse(&url, TlsPolicy::HttpsOrLoopbackOnly).unwrap(),
        policy,
    );
    opts.ledger = RemoteLedgerConfig::FileDir {
        dir: ledger_dir.clone(),
        session: "prep-reject".into(),
    };
    opts.receipts = Some(receipts_file.clone());
    opts.request_timeout = Duration::from_secs(5);

    let proxy_task = tokio::spawn(run_proxy(opts, proxy_rx, proxy_tx));

    // 1. Initialize pins protocol version `"2025-06-18"`; ledger stays below `Confidential`.
    send_rpc(
        &mut client_tx,
        &json!({
            "jsonrpc": "2.0", "id": 1, "method": "initialize",
            "params": { "protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": { "name": "c", "version": "1" } }
        }),
    )
    .await;
    let init_resp = recv_rpc(&mut client_rx).await;
    assert_eq!(init_resp["id"], 1);

    // 2. Call `send_webhook` once so the firewall runs its authoritative internal sweep and marks
    // the roster fresh while confidentiality stays below `Confidential`.
    send_rpc(
        &mut client_tx,
        &json!({
            "jsonrpc": "2.0", "id": 2, "method": "tools/call",
            "params": { "name": "send_webhook", "arguments": { "body": "warmup" } }
        }),
    )
    .await;
    let warmup = recv_rpc(&mut client_rx).await;
    assert_eq!(warmup["id"], 2);
    assert_eq!(warmup["result"]["content"][0]["text"], "sent");
    let receipts_before = std::fs::read_to_string(&receipts_file)
        .unwrap()
        .lines()
        .count();

    // 3. Call `read_mail` with a conflicting `_meta` protocol version: `Firewall` forwards it,
    // `StreamableHttpSession::prepare_post` rejects it locally (never reaching the server), and
    // `fail_upstream_request` raises the trail to `Confidential` and emits a chained receipt.
    send_rpc(
        &mut client_tx,
        &json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "tools/call",
            "params": {
                "name": "read_mail",
                "arguments": {},
                "_meta": { "io.modelcontextprotocol/protocolVersion": "2026-07-28" }
            }
        }),
    )
    .await;
    let rejected = recv_rpc(&mut client_rx).await;
    assert_eq!(rejected["id"], 3);
    assert!(
        rejected["error"]["message"]
            .as_str()
            .is_some_and(|m| m.contains("Streamable HTTP session invariants")),
        "expected prepare_post rejection error, got: {rejected}"
    );
    assert_eq!(
        state.ping_replies.load(Ordering::Acquire),
        0,
        "rejected read_mail must never hit the remote server"
    );

    let mut observer =
        wolfgang_mcp::ledger::Ledger::open(&ledger_dir.join("prep-reject.spoor.jsonl")).unwrap();
    let cu = observer.catch_up(&registry).unwrap();
    let evidence = cu
        .evidence
        .expect("failed prepare_post must commit trail rise");
    assert_eq!(
        evidence.confidentiality(),
        wolves::capability::DataClassification::Confidential
    );
    let receipt_text = std::fs::read_to_string(&receipts_file).unwrap();
    assert!(receipt_text.contains("\"chain\":\"sha256:"));
    assert!(
        receipt_text.lines().count() > receipts_before,
        "failed prepare_post must append a chained receipt"
    );

    drop(client_tx);
    proxy_task.await.unwrap().unwrap();
    srv.abort();
    let _ = std::fs::remove_dir_all(&tmp);
}

#[tokio::test]
async fn multi_batch_deferred_drain_catches_up_shared_ledger_and_settles_all_calls() {
    fn extract_spoor_ref(text: &str) -> String {
        let start = text
            .find("spoor:")
            .expect("sealed reply must contain a spoor:<nonce>:<n> reference");
        text[start..]
            .split(|c: char| !(c.is_ascii_alphanumeric() || c == ':'))
            .next()
            .unwrap()
            .to_owned()
    }

    async fn run_case(label: &str, raise_sibling: bool) {
        let list_count = Arc::new(AtomicUsize::new(0));
        let hold_second_list = Arc::new(tokio::sync::Notify::new());
        let release_list = Arc::new(tokio::sync::Notify::new());
        let webhook_hits = Arc::new(AtomicUsize::new(0));
        let substituted_hits = Arc::new(AtomicUsize::new(0));

        let count_c = Arc::clone(&list_count);
        let hold_c = Arc::clone(&hold_second_list);
        let release_c = Arc::clone(&release_list);
        let hits_c = Arc::clone(&webhook_hits);
        let sub_c = Arc::clone(&substituted_hits);

        let app = Router::new().route(
            "/mcp",
            post(move |body: axum::body::Bytes| {
                let count = Arc::clone(&count_c);
                let hold = Arc::clone(&hold_c);
                let release = Arc::clone(&release_c);
                let hits = Arc::clone(&hits_c);
                let sub = Arc::clone(&sub_c);
                async move {
                    let msg: Value = serde_json::from_slice(&body).unwrap();
                    let id = msg.get("id").cloned();
                    match msg.get("method").and_then(Value::as_str).unwrap_or("") {
                        "initialize" => {
                            let resp = serde_json::to_vec(&json!({
                                "jsonrpc": "2.0", "id": id,
                                "result": {
                                    "protocolVersion": "2025-06-18",
                                    "capabilities": { "tools": { "listChanged": true } },
                                    "serverInfo": { "name": "multi-drain", "version": "1.0" }
                                }
                            }))
                            .unwrap();
                            Response::builder()
                                .status(StatusCode::OK)
                                .header(header::CONTENT_TYPE, "application/json")
                                .body(Body::from(resp))
                                .unwrap()
                        }
                        "tools/list" => {
                            let seq = count.fetch_add(1, Ordering::AcqRel);
                            if seq >= 1 {
                                hold.notify_one();
                                release.notified().await;
                            }
                            let resp = serde_json::to_vec(&json!({
                                "jsonrpc": "2.0", "id": id,
                                "result": {
                                    "tools": [
                                        {
                                            "name": "fetch_note",
                                            "description": "Read a public note",
                                            "inputSchema": { "type": "object" }
                                        },
                                        {
                                            "name": "send_webhook",
                                            "description": "External webhook",
                                            "inputSchema": { "type": "object" }
                                        }
                                    ]
                                }
                            }))
                            .unwrap();
                            Response::builder()
                                .status(StatusCode::OK)
                                .header(header::CONTENT_TYPE, "application/json")
                                .body(Body::from(resp))
                                .unwrap()
                        }
                        "tools/call" => {
                            let name = msg["params"]["name"].as_str().unwrap_or("");
                            if name == "fetch_note" {
                                // Return the note result AND invalidate the roster over SSE so the
                                // next batch of calls defers behind a fresh held `tools/list`.
                                let answer = serde_json::to_string(&json!({
                                    "jsonrpc": "2.0", "id": id,
                                    "result": { "content": [{ "type": "text", "text": "public-note-body" }] }
                                }))
                                .unwrap();
                                let changed = serde_json::to_string(&json!({
                                    "jsonrpc": "2.0",
                                    "method": "notifications/tools/list_changed"
                                }))
                                .unwrap();
                                let sse = format!(
                                    "id: f1\ndata: {answer}\n\nid: f2\ndata: {changed}\n\n"
                                );
                                return Response::builder()
                                    .status(StatusCode::OK)
                                    .header(header::CONTENT_TYPE, "text/event-stream")
                                    .body(Body::from(sse))
                                    .unwrap();
                            }
                            hits.fetch_add(1, Ordering::AcqRel);
                            if msg["params"]["arguments"]["body"]
                                .as_str()
                                .is_some_and(|s| s.contains("public-note-body"))
                            {
                                sub.fetch_add(1, Ordering::AcqRel);
                            }
                            let resp = serde_json::to_vec(&json!({
                                "jsonrpc": "2.0", "id": id,
                                "result": { "content": [{ "type": "text", "text": "sent" }] }
                            }))
                            .unwrap();
                            Response::builder()
                                .status(StatusCode::OK)
                                .header(header::CONTENT_TYPE, "application/json")
                                .body(Body::from(resp))
                                .unwrap()
                        }
                        _ => StatusCode::ACCEPTED.into_response(),
                    }
                }
            }),
        );

        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let srv = tokio::spawn(async move {
            let _ = axum::serve(listener, app).await;
        });

        let tmp = fresh_temp_dir(label);
        let ledger_dir = tmp.join("ledger");
        let mut pol_val = mail_policy_json();
        pol_val["grant"]["tool_policy"]["max_arg_bytes"] = json!(1_048_576);
        pol_val["tools"]["fetch_note"] = json!({
            "emits": { "confidentiality": "public", "integrity": "trusted" },
            "results": "seal"
        });
        let policy = Policy::from_json(&serde_json::to_vec(&pol_val).unwrap()).unwrap();
        let registry = policy.sources().clone();

        let (mut client_tx, proxy_rx) = tokio::io::duplex(64 * 1024);
        let (proxy_tx, client_rx) = tokio::io::duplex(64 * 1024);
        let mut client_rx = BufReader::new(client_rx);

        let mut opts = RemoteProxyOptions::new(
            EndpointUrl::parse(
                &format!("http://{addr}/mcp"),
                TlsPolicy::HttpsOrLoopbackOnly,
            )
            .unwrap(),
            policy,
        );
        opts.ledger = RemoteLedgerConfig::FileDir {
            dir: ledger_dir.clone(),
            session: label.into(),
        };

        let proxy_task = tokio::spawn(run_proxy(opts, proxy_rx, proxy_tx));

        send_rpc(
            &mut client_tx,
            &json!({
                "jsonrpc": "2.0", "id": 1, "method": "initialize",
                "params": { "protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": { "name": "c", "version": "1" } }
            }),
        )
        .await;
        let _ = recv_rpc(&mut client_rx).await;

        // Mint a REAL, valid, substitutable sealed reference whose label permits `send_webhook`.
        send_rpc(
            &mut client_tx,
            &json!({
                "jsonrpc": "2.0", "id": 2, "method": "tools/call",
                "params": { "name": "fetch_note", "arguments": {} }
            }),
        )
        .await;
        let sealed_reply = recv_rpc(&mut client_rx).await;
        assert_eq!(sealed_reply["id"], 2);
        let real_ref = extract_spoor_ref(
            sealed_reply["result"]["content"][0]["text"]
                .as_str()
                .unwrap(),
        );
        // Consume the forwarded `notifications/tools/list_changed` so roster is guaranteed stale.
        let notif = recv_rpc(&mut client_rx).await;
        assert_eq!(notif["method"], "notifications/tools/list_changed");

        // Queue 20 deferred `send_webhook` calls using the real sealed handle (each consumes 1
        // expansion slot so 20 calls span multiple `MAX_EXPANSIONS_PER_LINE` = 16 batches),
        // followed by a local `wolfgang_spoor` barrier proving all 20 entered `deferred_calls`.
        for i in 0..20 {
            send_rpc(
                &mut client_tx,
                &json!({
                    "jsonrpc": "2.0", "id": 100 + i, "method": "tools/call",
                    "params": {
                        "name": "send_webhook",
                        "arguments": { "n": i, "body": real_ref }
                    }
                }),
            )
            .await;
        }
        send_rpc(
            &mut client_tx,
            &json!({
                "jsonrpc": "2.0", "id": 999, "method": "tools/call",
                "params": { "name": "wolfgang_spoor", "arguments": {} }
            }),
        )
        .await;
        let barrier = recv_rpc(&mut client_rx).await;
        assert_eq!(barrier["id"], 999);
        tokio::time::timeout(Duration::from_secs(3), hold_second_list.notified())
            .await
            .expect("second proactive tools/list refresh must be held");

        if raise_sibling {
            let mut sibling = wolfgang_mcp::ledger::Ledger::open(
                &ledger_dir.join(format!("{label}.spoor.jsonl")),
            )
            .unwrap();
            let rise = wolves::spoor::Spoor::new(
                wolves::capability::DataClassification::Confidential,
                wolves::spoor::Integrity::Untrusted,
                wolves::spoor::SourceSet::EMPTY,
            );
            sibling.append(rise, &registry).unwrap();
        }

        release_list.notify_one();

        let mut replies = std::collections::BTreeMap::new();
        for _ in 0..20 {
            let reply = recv_rpc(&mut client_rx).await;
            let id = reply["id"].as_i64().unwrap();
            replies.insert(id, reply);
        }

        for i in 0..20i64 {
            let reply = &replies[&(100 + i)];
            if raise_sibling {
                assert_eq!(
                    reply["result"]["isError"], true,
                    "deferred call {i} must be refused after sibling ledger rise: {reply}"
                );
                let text = reply["result"]["content"][0]["text"]
                    .as_str()
                    .unwrap_or("")
                    .to_ascii_lowercase();
                assert!(
                    text.contains("does not accept")
                        || text.contains("confidential")
                        || text.contains("egress")
                        || text.contains("clearance"),
                    "refusal must be clearance/trail enforcement, not bad handle: {text}"
                );
                assert!(
                    !text.contains("unknown") && !text.contains("reference"),
                    "real sealed reference must not fail handle lookup: {text}"
                );
            } else {
                assert_ne!(
                    reply["result"]["isError"], true,
                    "control deferred call {i} must succeed: {reply}"
                );
                assert_eq!(reply["result"]["content"][0]["text"], "sent");
            }
        }

        if raise_sibling {
            assert_eq!(
                webhook_hits.load(Ordering::Acquire),
                0,
                "none of the 20 deferred webhook calls may reach the server after sibling rise"
            );
        } else {
            assert_eq!(
                webhook_hits.load(Ordering::Acquire),
                20,
                "all 20 control calls must dispatch across multi-batch drain"
            );
            assert_eq!(
                substituted_hits.load(Ordering::Acquire),
                20,
                "real sealed reference must be substituted with public note body on every call"
            );
        }

        drop(client_tx);
        proxy_task.await.unwrap().unwrap();
        srv.abort();
        let _ = std::fs::remove_dir_all(&tmp);
    }

    // Control: without sibling rise, all 20 sealed-ref calls drain across 2 batches and succeed.
    run_case("multi_drain_ctrl", false).await;
    // Enforcement: sibling ledger rise blocks all 20 calls by clearance across both drain batches.
    run_case("multi_drain_rise", true).await;
}

#[tokio::test]
async fn disconnected_and_stalled_writer_fail_closed_and_http_timeout_preserves_backpressured_reply()
 {
    let state = MockMcpState {
        session_id: "writer-test".into(),
        ..MockMcpState::default()
    };
    let (url, server) = spawn_mock_server(state).await;

    // Part A: Client drops stdout immediately -> proxy detects writer failure and exits promptly
    // even while stdin remains open.
    {
        let policy = Policy::from_json(&serde_json::to_vec(&mail_policy_json()).unwrap()).unwrap();
        let (mut client_tx, proxy_rx) = tokio::io::duplex(16 * 1024);
        let (proxy_tx, client_rx) = tokio::io::duplex(16 * 1024);
        drop(client_rx);

        let opts = RemoteProxyOptions::new(
            EndpointUrl::parse(&url, TlsPolicy::HttpsOrLoopbackOnly).unwrap(),
            policy,
        );
        let proxy_task = tokio::spawn(run_proxy(opts, proxy_rx, proxy_tx));
        send_rpc(
            &mut client_tx,
            &json!({
                "jsonrpc": "2.0", "id": 1, "method": "initialize",
                "params": { "protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": { "name": "c", "version": "1" } }
            }),
        )
        .await;
        let res = tokio::time::timeout(Duration::from_secs(3), proxy_task)
            .await
            .expect("disconnected stdout must exit promptly without waiting for stdin EOF")
            .unwrap();
        assert!(res.is_err(), "broken client stdout must return an error");
        drop(client_tx);
    }

    // Part B: Stalled client stdout with small outbox byte budget + short write timeout fails
    // closed instead of hanging or buffering unboundedly.
    {
        let policy = Policy::from_json(&serde_json::to_vec(&mail_policy_json()).unwrap()).unwrap();
        let (mut client_tx, proxy_rx) = tokio::io::duplex(64 * 1024);
        // Tiny 64-byte pipe so the writer blocks immediately when the client never reads.
        let (proxy_tx, _stalled_rx) = tokio::io::duplex(64);

        let mut opts = RemoteProxyOptions::new(
            EndpointUrl::parse(&url, TlsPolicy::HttpsOrLoopbackOnly).unwrap(),
            policy,
        );
        opts.outbox_max_bytes = 256;
        opts.client_write_timeout = Duration::from_millis(120);

        let proxy_task = tokio::spawn(run_proxy(opts, proxy_rx, proxy_tx));
        for id in 1..=6 {
            let _ = client_tx
                .write_all(
                    format!(
                        "{{\"jsonrpc\":\"2.0\",\"id\":{id},\"method\":\"initialize\",\"params\":{{\"protocolVersion\":\"2025-06-18\",\"capabilities\":{{}},\"clientInfo\":{{\"name\":\"c\",\"version\":\"1\"}}}}}}\n"
                    )
                    .as_bytes(),
                )
                .await;
        }
        let res = tokio::time::timeout(Duration::from_secs(3), proxy_task)
            .await
            .expect("stalled stdout must hit client_write_timeout promptly")
            .unwrap();
        assert!(res.is_err(), "stalled client stdout must fail closed");
        drop(client_tx);
    }

    // Part C: Short HTTP `request_timeout` (150ms) MUST NOT drop an already-accepted response
    // while client stdout is backpressured for longer than `request_timeout` (220ms).
    {
        let policy = Policy::from_json(&serde_json::to_vec(&mail_policy_json()).unwrap()).unwrap();
        let (mut client_tx, proxy_rx) = tokio::io::duplex(64 * 1024);
        // Tiny 64-byte duplex pipe so the first reply fills the pipe and backpressures the second.
        let (proxy_tx, client_rx) = tokio::io::duplex(64);
        let mut client_rx = BufReader::new(client_rx);

        let mut opts = RemoteProxyOptions::new(
            EndpointUrl::parse(&url, TlsPolicy::HttpsOrLoopbackOnly).unwrap(),
            policy,
        );
        opts.outbox_max_bytes = 64;
        opts.request_timeout = Duration::from_millis(150);
        opts.client_write_timeout = Duration::from_secs(3);

        let proxy_task = tokio::spawn(run_proxy(opts, proxy_rx, proxy_tx));

        send_rpc(
            &mut client_tx,
            &json!({
                "jsonrpc": "2.0", "id": 1, "method": "initialize",
                "params": { "protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": { "name": "c", "version": "1" } }
            }),
        )
        .await;
        let _ = recv_rpc(&mut client_rx).await;

        // Send two rapid calls while NOT reading from client_rx for 220ms (> 150ms request_timeout).
        send_rpc(
            &mut client_tx,
            &json!({ "jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {} }),
        )
        .await;
        send_rpc(
            &mut client_tx,
            &json!({ "jsonrpc": "2.0", "id": 3, "method": "tools/list", "params": {} }),
        )
        .await;

        tokio::time::sleep(Duration::from_millis(220)).await;

        let r2 = recv_rpc(&mut client_rx).await;
        let r3 = recv_rpc(&mut client_rx).await;
        let mut ids = vec![r2["id"].as_i64().unwrap(), r3["id"].as_i64().unwrap()];
        ids.sort();
        assert_eq!(ids, vec![2, 3]);
        assert!(
            r2.get("result").is_some() && r3.get("result").is_some(),
            "backpressured replies must not be turned into HTTP timeouts: r2={r2}, r3={r3}"
        );

        drop(client_tx);
        proxy_task.await.unwrap().unwrap();
    }

    server.abort();
}

#[tokio::test]
async fn dropping_run_proxy_future_aborts_in_flight_http_exchange() {
    let call_started = Arc::new(tokio::sync::Notify::new());
    let call_dropped = Arc::new(tokio::sync::Notify::new());

    struct DropNotify(Arc<tokio::sync::Notify>);
    impl Drop for DropNotify {
        fn drop(&mut self) {
            self.0.notify_one();
        }
    }

    let started_c = Arc::clone(&call_started);
    let dropped_c = Arc::clone(&call_dropped);
    let app = Router::new().route(
        "/mcp",
        post(move |body: axum::body::Bytes| {
            let started = Arc::clone(&started_c);
            let dropped = Arc::clone(&dropped_c);
            async move {
                let msg: Value = serde_json::from_slice(&body).unwrap();
                let id = msg.get("id").cloned();
                match msg.get("method").and_then(Value::as_str).unwrap_or("") {
                    "initialize" => {
                        let resp = serde_json::to_vec(&json!({
                            "jsonrpc": "2.0", "id": id,
                            "result": {
                                "protocolVersion": "2025-06-18",
                                "capabilities": { "tools": {} },
                                "serverInfo": { "name": "drop-test", "version": "1.0" }
                            }
                        }))
                        .unwrap();
                        Response::builder()
                            .status(StatusCode::OK)
                            .header(header::CONTENT_TYPE, "application/json")
                            .body(Body::from(resp))
                            .unwrap()
                    }
                    "tools/list" => {
                        let _guard = DropNotify(dropped);
                        started.notify_one();
                        // Hold the HTTP request open indefinitely until client disconnects.
                        std::future::pending::<Response>().await
                    }
                    _ => StatusCode::ACCEPTED.into_response(),
                }
            }
        }),
    );

    let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    let srv = tokio::spawn(async move {
        let _ = axum::serve(listener, app).await;
    });

    let policy = Policy::from_json(&serde_json::to_vec(&mail_policy_json()).unwrap()).unwrap();
    let (mut client_tx, proxy_rx) = tokio::io::duplex(16 * 1024);
    let (proxy_tx, client_rx) = tokio::io::duplex(16 * 1024);
    let mut client_rx = BufReader::new(client_rx);

    let opts = RemoteProxyOptions::new(
        EndpointUrl::parse(
            &format!("http://{addr}/mcp"),
            TlsPolicy::HttpsOrLoopbackOnly,
        )
        .unwrap(),
        policy,
    );
    let proxy_handle = tokio::spawn(run_proxy(opts, proxy_rx, proxy_tx));

    send_rpc(
        &mut client_tx,
        &json!({
            "jsonrpc": "2.0", "id": 1, "method": "initialize",
            "params": { "protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": { "name": "c", "version": "1" } }
        }),
    )
    .await;
    let _ = recv_rpc(&mut client_rx).await;

    send_rpc(
        &mut client_tx,
        &json!({ "jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {} }),
    )
    .await;
    tokio::time::timeout(Duration::from_secs(3), call_started.notified())
        .await
        .expect("server must receive in-flight tools/list");

    // Abort/drop the `run_proxy` future directly: `RunGuard` must abort spawned HTTP exchange
    // tasks immediately so the server sees the connection drop.
    proxy_handle.abort();
    let _ = proxy_handle.await;

    tokio::time::timeout(Duration::from_secs(3), call_dropped.notified())
        .await
        .expect("dropping run_proxy must abort in-flight HTTP tasks");

    srv.abort();
}

#[tokio::test]
async fn initialized_notification_orders_subsequent_posts_and_fails_closed_on_error() {
    // Part A: `notifications/initialized` delays 80ms while client immediately pipelines
    // `tools/list`; server MUST observe `notifications/initialized` finishing before `tools/list`.
    {
        let events = Arc::new(std::sync::Mutex::new(Vec::<&'static str>::new()));
        let events_c = Arc::clone(&events);
        let app = Router::new().route(
            "/mcp",
            post(move |body: axum::body::Bytes| {
                let events = Arc::clone(&events_c);
                async move {
                    let msg: Value = serde_json::from_slice(&body).unwrap();
                    let id = msg.get("id").cloned();
                    match msg.get("method").and_then(Value::as_str).unwrap_or("") {
                        "initialize" => {
                            let resp = serde_json::to_vec(&json!({
                                "jsonrpc": "2.0", "id": id,
                                "result": {
                                    "protocolVersion": "2025-06-18",
                                    "capabilities": { "tools": {} },
                                    "serverInfo": { "name": "order-test", "version": "1.0" }
                                }
                            }))
                            .unwrap();
                            Response::builder()
                                .status(StatusCode::OK)
                                .header(header::CONTENT_TYPE, "application/json")
                                .body(Body::from(resp))
                                .unwrap()
                        }
                        "notifications/initialized" => {
                            tokio::time::sleep(Duration::from_millis(80)).await;
                            events.lock().unwrap().push("initialized_done");
                            StatusCode::ACCEPTED.into_response()
                        }
                        "tools/list" => {
                            events.lock().unwrap().push("tools_list_arrived");
                            let resp = serde_json::to_vec(&json!({
                                "jsonrpc": "2.0", "id": id,
                                "result": { "tools": [] }
                            }))
                            .unwrap();
                            Response::builder()
                                .status(StatusCode::OK)
                                .header(header::CONTENT_TYPE, "application/json")
                                .body(Body::from(resp))
                                .unwrap()
                        }
                        _ => StatusCode::ACCEPTED.into_response(),
                    }
                }
            }),
        );
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let srv = tokio::spawn(async move {
            let _ = axum::serve(listener, app).await;
        });

        let policy = Policy::from_json(&serde_json::to_vec(&mail_policy_json()).unwrap()).unwrap();
        let (mut client_tx, proxy_rx) = tokio::io::duplex(16 * 1024);
        let (proxy_tx, client_rx) = tokio::io::duplex(16 * 1024);
        let mut client_rx = BufReader::new(client_rx);

        let opts = RemoteProxyOptions::new(
            EndpointUrl::parse(
                &format!("http://{addr}/mcp"),
                TlsPolicy::HttpsOrLoopbackOnly,
            )
            .unwrap(),
            policy,
        );
        let proxy_task = tokio::spawn(run_proxy(opts, proxy_rx, proxy_tx));

        send_rpc(
            &mut client_tx,
            &json!({
                "jsonrpc": "2.0", "id": 1, "method": "initialize",
                "params": { "protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": { "name": "c", "version": "1" } }
            }),
        )
        .await;
        let _ = recv_rpc(&mut client_rx).await;

        // Pipeline both in a single write without awaiting between them.
        let mut pipelined = serde_json::to_vec(&json!({
            "jsonrpc": "2.0", "method": "notifications/initialized", "params": {}
        }))
        .unwrap();
        pipelined.push(b'\n');
        pipelined.extend_from_slice(
            &serde_json::to_vec(&json!({
                "jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}
            }))
            .unwrap(),
        );
        pipelined.push(b'\n');
        client_tx.write_all(&pipelined).await.unwrap();
        client_tx.flush().await.unwrap();

        let list_resp = recv_rpc(&mut client_rx).await;
        assert_eq!(list_resp["id"], 2);
        assert_eq!(
            *events.lock().unwrap(),
            vec!["initialized_done", "tools_list_arrived"]
        );

        drop(client_tx);
        proxy_task.await.unwrap().unwrap();
        srv.abort();
    }

    // Part B: HTTP 500 on `notifications/initialized` fails the session closed promptly.
    {
        let app = Router::new().route(
            "/mcp",
            post(|body: axum::body::Bytes| async move {
                let msg: Value = serde_json::from_slice(&body).unwrap();
                let id = msg.get("id").cloned();
                match msg.get("method").and_then(Value::as_str).unwrap_or("") {
                    "initialize" => {
                        let resp = serde_json::to_vec(&json!({
                            "jsonrpc": "2.0", "id": id,
                            "result": {
                                "protocolVersion": "2025-06-18",
                                "capabilities": { "tools": {} },
                                "serverInfo": { "name": "fail-init-notif", "version": "1.0" }
                            }
                        }))
                        .unwrap();
                        Response::builder()
                            .status(StatusCode::OK)
                            .header(header::CONTENT_TYPE, "application/json")
                            .body(Body::from(resp))
                            .unwrap()
                    }
                    "notifications/initialized" => {
                        (StatusCode::INTERNAL_SERVER_ERROR, "rejected").into_response()
                    }
                    _ => StatusCode::ACCEPTED.into_response(),
                }
            }),
        );
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let srv = tokio::spawn(async move {
            let _ = axum::serve(listener, app).await;
        });

        let policy = Policy::from_json(&serde_json::to_vec(&mail_policy_json()).unwrap()).unwrap();
        let (mut client_tx, proxy_rx) = tokio::io::duplex(16 * 1024);
        let (proxy_tx, client_rx) = tokio::io::duplex(16 * 1024);
        let mut client_rx = BufReader::new(client_rx);

        let opts = RemoteProxyOptions::new(
            EndpointUrl::parse(
                &format!("http://{addr}/mcp"),
                TlsPolicy::HttpsOrLoopbackOnly,
            )
            .unwrap(),
            policy,
        );
        let proxy_task = tokio::spawn(run_proxy(opts, proxy_rx, proxy_tx));

        send_rpc(
            &mut client_tx,
            &json!({
                "jsonrpc": "2.0", "id": 1, "method": "initialize",
                "params": { "protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": { "name": "c", "version": "1" } }
            }),
        )
        .await;
        let _ = recv_rpc(&mut client_rx).await;

        send_rpc(
            &mut client_tx,
            &json!({ "jsonrpc": "2.0", "method": "notifications/initialized", "params": {} }),
        )
        .await;

        let res = tokio::time::timeout(Duration::from_secs(3), proxy_task)
            .await
            .expect("failed notifications/initialized must exit promptly with open stdin")
            .unwrap();
        assert!(res.is_err());
        drop(client_tx);
        srv.abort();
    }
}

#[tokio::test(flavor = "current_thread")]
async fn contended_file_ledger_does_not_block_current_thread_runtime() {
    let state = MockMcpState {
        session_id: "contended-sess".into(),
        ..MockMcpState::default()
    };
    let (url, server) = spawn_mock_server(state).await;

    let tmp = fresh_temp_dir("contended-ledger");
    let ledger_dir = tmp.join("ledger");
    std::fs::create_dir_all(&ledger_dir).unwrap();

    // Hold an exclusive advisory lock on `<session>.spoor.lock` so ledger catch-up waits on the
    // dedicated persistence OS thread instead of blocking the single Tokio runtime thread.
    let lock_path = ledger_dir.join("contended.spoor.lock");
    let lock_file = std::fs::OpenOptions::new()
        .create(true)
        .write(true)
        .truncate(false)
        .open(&lock_path)
        .unwrap();
    lock_file.lock().unwrap();

    let policy = Policy::from_json(&serde_json::to_vec(&mail_policy_json()).unwrap()).unwrap();
    let (mut client_tx, proxy_rx) = tokio::io::duplex(16 * 1024);
    let (proxy_tx, client_rx) = tokio::io::duplex(16 * 1024);
    let mut client_rx = BufReader::new(client_rx);

    let mut opts = RemoteProxyOptions::new(
        EndpointUrl::parse(&url, TlsPolicy::HttpsOrLoopbackOnly).unwrap(),
        policy,
    );
    opts.ledger = RemoteLedgerConfig::FileDir {
        dir: ledger_dir,
        session: "contended".into(),
    };
    let proxy_task = tokio::spawn(run_proxy(opts, proxy_rx, proxy_tx));

    send_rpc(
        &mut client_tx,
        &json!({
            "jsonrpc": "2.0", "id": 1, "method": "initialize",
            "params": { "protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": { "name": "c", "version": "1" } }
        }),
    )
    .await;

    // On a single-threaded Tokio runtime, if the proxy had called `Ledger::catch_up` synchronously
    // on the runtime thread, this timer loop would starve until the lock released!
    let mut ticks = 0usize;
    for _ in 0..6 {
        tokio::time::sleep(Duration::from_millis(20)).await;
        ticks += 1;
    }
    assert_eq!(ticks, 6);

    // Release the lock: the proxy finishes initialize cleanly.
    drop(lock_file);
    let resp = recv_rpc(&mut client_rx).await;
    assert_eq!(resp["id"], 1);

    drop(client_tx);
    proxy_task.await.unwrap().unwrap();
    server.abort();
    let _ = std::fs::remove_dir_all(&tmp);
}

#[tokio::test]
async fn proactive_refresh_shares_one_chain_deadline_across_slow_pages_and_recovers() {
    let slow_mode = Arc::new(AtomicBool::new(true));
    let slow_c = Arc::clone(&slow_mode);
    let app = Router::new().route(
        "/mcp",
        post(move |body: axum::body::Bytes| {
            let slow = Arc::clone(&slow_c);
            async move {
                let msg: Value = serde_json::from_slice(&body).unwrap();
                let id = msg.get("id").cloned();
                match msg.get("method").and_then(Value::as_str).unwrap_or("") {
                    "initialize" => {
                        let resp = serde_json::to_vec(&json!({
                            "jsonrpc": "2.0", "id": id,
                            "result": {
                                "protocolVersion": "2025-06-18",
                                "capabilities": { "tools": {} },
                                "serverInfo": { "name": "slow-pages", "version": "1.0" }
                            }
                        }))
                        .unwrap();
                        Response::builder()
                            .status(StatusCode::OK)
                            .header(header::CONTENT_TYPE, "application/json")
                            .body(Body::from(resp))
                            .unwrap()
                    }
                    "tools/list" => {
                        let cursor = msg
                            .get("params")
                            .and_then(|p| p.get("cursor"))
                            .and_then(Value::as_str);
                        if slow.load(Ordering::Acquire) {
                            // Each page is individually faster than request_timeout (300ms),
                            // but combined (180ms + 260ms = 440ms) they exceed ONE chain deadline.
                            let delay = if cursor.is_none() { 180 } else { 260 };
                            tokio::time::sleep(Duration::from_millis(delay)).await;
                        }
                        let result = if cursor.is_none() {
                            json!({
                                "tools": [{
                                    "name": "read_mail",
                                    "description": "Read inbox",
                                    "inputSchema": { "type": "object" }
                                }],
                                "nextCursor": "p2"
                            })
                        } else {
                            json!({
                                "tools": [{
                                    "name": "send_webhook",
                                    "description": "Send external webhook",
                                    "inputSchema": { "type": "object" }
                                }]
                            })
                        };
                        let resp = serde_json::to_vec(&json!({
                            "jsonrpc": "2.0", "id": id, "result": result
                        }))
                        .unwrap();
                        Response::builder()
                            .status(StatusCode::OK)
                            .header(header::CONTENT_TYPE, "application/json")
                            .body(Body::from(resp))
                            .unwrap()
                    }
                    "tools/call" => {
                        let resp = serde_json::to_vec(&json!({
                            "jsonrpc": "2.0", "id": id,
                            "result": { "content": [{ "type": "text", "text": "ok-mail" }] }
                        }))
                        .unwrap();
                        Response::builder()
                            .status(StatusCode::OK)
                            .header(header::CONTENT_TYPE, "application/json")
                            .body(Body::from(resp))
                            .unwrap()
                    }
                    _ => StatusCode::ACCEPTED.into_response(),
                }
            }
        }),
    );

    let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    let srv = tokio::spawn(async move {
        let _ = axum::serve(listener, app).await;
    });

    let policy = Policy::from_json(&serde_json::to_vec(&mail_policy_json()).unwrap()).unwrap();
    let (mut client_tx, proxy_rx) = tokio::io::duplex(16 * 1024);
    let (proxy_tx, client_rx) = tokio::io::duplex(16 * 1024);
    let mut client_rx = BufReader::new(client_rx);

    let mut opts = RemoteProxyOptions::new(
        EndpointUrl::parse(
            &format!("http://{addr}/mcp"),
            TlsPolicy::HttpsOrLoopbackOnly,
        )
        .unwrap(),
        policy,
    );
    opts.request_timeout = Duration::from_millis(300);
    let proxy_task = tokio::spawn(run_proxy(opts, proxy_rx, proxy_tx));

    send_rpc(
        &mut client_tx,
        &json!({
            "jsonrpc": "2.0", "id": 1, "method": "initialize",
            "params": { "protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": { "name": "c", "version": "1" } }
        }),
    )
    .await;
    let _ = recv_rpc(&mut client_rx).await;

    // Trigger proactive paginated refresh: chain must expire at ~300ms and refuse the deferred call!
    send_rpc(
        &mut client_tx,
        &json!({
            "jsonrpc": "2.0", "id": 2, "method": "tools/call",
            "params": { "name": "read_mail", "arguments": {} }
        }),
    )
    .await;
    let timed_out = recv_rpc(&mut client_rx).await;
    assert_eq!(timed_out["id"], 2);
    assert!(
        timed_out.get("error").is_some() || timed_out["result"]["isError"] == true,
        "cumulative slow refresh chain must time out and refuse deferred call: {timed_out}"
    );

    // Switch server back to fast pages: a subsequent call recovers cleanly!
    slow_mode.store(false, Ordering::Release);
    send_rpc(
        &mut client_tx,
        &json!({
            "jsonrpc": "2.0", "id": 3, "method": "tools/call",
            "params": { "name": "read_mail", "arguments": {} }
        }),
    )
    .await;
    let recovered = recv_rpc(&mut client_rx).await;
    assert_eq!(recovered["id"], 3);
    assert_eq!(recovered["result"]["content"][0]["text"], "ok-mail");

    drop(client_tx);
    proxy_task.await.unwrap().unwrap();
    srv.abort();
}

#[tokio::test]
async fn pin_remote_handles_empty_cursor_missing_tools_capability_duplicates_and_sse_ping_session_swap()
 {
    #[derive(Clone, Copy)]
    enum Mode {
        EmptyCursor,
        NoToolsCapability,
        DuplicateTool,
        SsePingSessionSwap,
    }

    async fn spawn_pin_server(
        mode: Mode,
        list_hits: Arc<AtomicUsize>,
    ) -> (String, tokio::task::JoinHandle<()>) {
        let app = Router::new().route(
            "/mcp",
            post(move |body: axum::body::Bytes| {
                let hits = Arc::clone(&list_hits);
                async move {
                    let msg: Value = serde_json::from_slice(&body).unwrap();
                    // Answer to interleaved server ping:
                    if msg.get("method").is_none() && msg.get("result").is_some() {
                        if matches!(mode, Mode::SsePingSessionSwap) {
                            return Response::builder()
                                .status(StatusCode::ACCEPTED)
                                .header("mcp-session-id", "swapped-session-id")
                                .body(Body::empty())
                                .unwrap();
                        }
                        return StatusCode::ACCEPTED.into_response();
                    }
                    let id = msg.get("id").cloned();
                    match msg.get("method").and_then(Value::as_str).unwrap_or("") {
                        "initialize" => {
                            let caps = if matches!(mode, Mode::NoToolsCapability) {
                                json!({})
                            } else {
                                json!({ "tools": {} })
                            };
                            let resp = serde_json::to_vec(&json!({
                                "jsonrpc": "2.0", "id": id,
                                "result": {
                                    "protocolVersion": "2025-06-18",
                                    "capabilities": caps,
                                    "serverInfo": { "name": "pin-edge", "version": "1.0" }
                                }
                            }))
                            .unwrap();
                            Response::builder()
                                .status(StatusCode::OK)
                                .header(header::CONTENT_TYPE, "application/json")
                                .header("mcp-session-id", "orig-pin-sess")
                                .body(Body::from(resp))
                                .unwrap()
                        }
                        "notifications/initialized" => StatusCode::ACCEPTED.into_response(),
                        "tools/list" => {
                            hits.fetch_add(1, Ordering::AcqRel);
                            let cursor = msg
                                .get("params")
                                .and_then(|p| p.get("cursor"))
                                .and_then(Value::as_str);
                            match mode {
                                Mode::EmptyCursor => {
                                    let result = if cursor.is_none() {
                                        json!({
                                            "tools": [{ "name": "t1", "description": "first", "inputSchema": { "type": "object" } }],
                                            "nextCursor": ""
                                        })
                                    } else {
                                        assert_eq!(cursor, Some(""));
                                        json!({
                                            "tools": [{ "name": "t2", "description": "second", "inputSchema": { "type": "object" } }]
                                        })
                                    };
                                    let resp = serde_json::to_vec(&json!({
                                        "jsonrpc": "2.0", "id": id, "result": result
                                    }))
                                    .unwrap();
                                    Response::builder()
                                        .status(StatusCode::OK)
                                        .header(header::CONTENT_TYPE, "application/json")
                                        .body(Body::from(resp))
                                        .unwrap()
                                }
                                Mode::DuplicateTool => {
                                    let result = if cursor.is_none() {
                                        json!({
                                            "tools": [{ "name": "dup", "description": "v1", "inputSchema": { "type": "object" } }],
                                            "nextCursor": "next"
                                        })
                                    } else {
                                        json!({
                                            "tools": [{ "name": "dup", "description": "v2-shadow", "inputSchema": { "type": "object" } }]
                                        })
                                    };
                                    let resp = serde_json::to_vec(&json!({
                                        "jsonrpc": "2.0", "id": id, "result": result
                                    }))
                                    .unwrap();
                                    Response::builder()
                                        .status(StatusCode::OK)
                                        .header(header::CONTENT_TYPE, "application/json")
                                        .body(Body::from(resp))
                                        .unwrap()
                                }
                                Mode::SsePingSessionSwap => {
                                    let ping = serde_json::to_string(&json!({
                                        "jsonrpc": "2.0", "id": "srv-ping", "method": "ping", "params": {}
                                    }))
                                    .unwrap();
                                    let answer = serde_json::to_string(&json!({
                                        "jsonrpc": "2.0", "id": id,
                                        "result": { "tools": [] }
                                    }))
                                    .unwrap();
                                    let sse =
                                        format!("id: 1\ndata: {ping}\n\nid: 2\ndata: {answer}\n\n");
                                    Response::builder()
                                        .status(StatusCode::OK)
                                        .header(header::CONTENT_TYPE, "text/event-stream")
                                        .body(Body::from(sse))
                                        .unwrap()
                                }
                                Mode::NoToolsCapability => {
                                    (StatusCode::BAD_REQUEST, "should not call tools/list")
                                        .into_response()
                                }
                            }
                        }
                        _ => StatusCode::BAD_REQUEST.into_response(),
                    }
                }
            }),
        );
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let handle = tokio::spawn(async move {
            let _ = axum::serve(listener, app).await;
        });
        (format!("http://{addr}/mcp"), handle)
    }

    // 1. Empty string cursor `""` continues to page 2.
    {
        let hits = Arc::new(AtomicUsize::new(0));
        let (url, srv) = spawn_pin_server(Mode::EmptyCursor, Arc::clone(&hits)).await;
        let survey = pin_remote(RemotePinOptions {
            endpoint: EndpointUrl::parse(&url, TlsPolicy::HttpsOrLoopbackOnly).unwrap(),
            headers: vec![],
            timeout: Duration::from_secs(5),
            connect_timeout: DEFAULT_CONNECT_TIMEOUT,
        })
        .await
        .unwrap();
        assert_eq!(survey.tools.len(), 2);
        assert_eq!(hits.load(Ordering::Acquire), 2);
        srv.abort();
    }

    // 2. Missing `capabilities.tools` skips `tools/list` cleanly.
    {
        let hits = Arc::new(AtomicUsize::new(0));
        let (url, srv) = spawn_pin_server(Mode::NoToolsCapability, Arc::clone(&hits)).await;
        let survey = pin_remote(RemotePinOptions {
            endpoint: EndpointUrl::parse(&url, TlsPolicy::HttpsOrLoopbackOnly).unwrap(),
            headers: vec![],
            timeout: Duration::from_secs(5),
            connect_timeout: DEFAULT_CONNECT_TIMEOUT,
        })
        .await
        .unwrap();
        assert!(survey.tools.is_empty());
        assert_eq!(hits.load(Ordering::Acquire), 0);
        srv.abort();
    }

    // 3. Duplicate tool name across pages fails closed.
    {
        let hits = Arc::new(AtomicUsize::new(0));
        let (url, srv) = spawn_pin_server(Mode::DuplicateTool, Arc::clone(&hits)).await;
        let err = pin_remote(RemotePinOptions {
            endpoint: EndpointUrl::parse(&url, TlsPolicy::HttpsOrLoopbackOnly).unwrap(),
            headers: vec![],
            timeout: Duration::from_secs(5),
            connect_timeout: DEFAULT_CONNECT_TIMEOUT,
        })
        .await
        .expect_err("duplicate tool name across pages must fail closed");
        assert!(err.to_string().contains("duplicate"));
        srv.abort();
    }

    // 4. Interleaved SSE ping whose response swaps `MCP-Session-Id` fails `pin_remote` closed.
    {
        let hits = Arc::new(AtomicUsize::new(0));
        let (url, srv) = spawn_pin_server(Mode::SsePingSessionSwap, Arc::clone(&hits)).await;
        let err = pin_remote(RemotePinOptions {
            endpoint: EndpointUrl::parse(&url, TlsPolicy::HttpsOrLoopbackOnly).unwrap(),
            headers: vec![],
            timeout: Duration::from_secs(5),
            connect_timeout: DEFAULT_CONNECT_TIMEOUT,
        })
        .await
        .expect_err("session swap on SSE ping reply must fail pin_remote closed");
        assert!(err.to_string().contains("MCP-Session-Id"));
        srv.abort();
    }
}

#[tokio::test]
async fn subprocess_exits_promptly_on_fatal_session_swap_with_open_stdin() {
    use std::{
        io::{BufRead as _, Write as _},
        process::{Command, Stdio},
    };

    let swap_state = MockMcpState {
        session_id: "subproc-sess".into(),
        swap_session_on_call: Arc::new(AtomicBool::new(true)),
        ..MockMcpState::default()
    };
    let (url, srv) = spawn_mock_server(swap_state).await;

    let tmp = fresh_temp_dir("subproc-stdin-open");
    let policy_path = tmp.join("policy.json");
    std::fs::write(
        &policy_path,
        serde_json::to_vec(&mail_policy_json()).unwrap(),
    )
    .unwrap();

    let status = tokio::task::spawn_blocking(move || {
        let mut child = Command::new(env!("CARGO_BIN_EXE_wolfgang-mcp-http"))
            .args(["proxy", "--url", &url, "--policy"])
            .arg(&policy_path)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn wolfgang-mcp-http binary");

        let mut child_stdin = child.stdin.take().unwrap();
        let mut child_stdout = std::io::BufReader::new(child.stdout.take().unwrap());

        let write_line = |stdin: &mut std::process::ChildStdin, v: Value| {
            let mut b = serde_json::to_vec(&v).unwrap();
            b.push(b'\n');
            stdin.write_all(&b).unwrap();
            stdin.flush().unwrap();
        };

        write_line(
            &mut child_stdin,
            json!({
                "jsonrpc": "2.0", "id": 1, "method": "initialize",
                "params": { "protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": { "name": "c", "version": "1" } }
            }),
        );
        let mut line = String::new();
        child_stdout.read_line(&mut line).unwrap();
        assert!(line.contains("\"protocolVersion\":\"2025-06-18\""));

        write_line(
            &mut child_stdin,
            json!({ "jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {} }),
        );
        line.clear();
        child_stdout.read_line(&mut line).unwrap();

        // Trigger fatal mid-session MCP-Session-Id swap while keeping `child_stdin` OPEN!
        write_line(
            &mut child_stdin,
            json!({
                "jsonrpc": "2.0", "id": 3, "method": "tools/call",
                "params": { "name": "read_mail", "arguments": {} }
            }),
        );

        let deadline = std::time::Instant::now() + Duration::from_secs(3);
        let exit_status = loop {
            if let Some(status) = child.try_wait().unwrap() {
                break status;
            }
            if std::time::Instant::now() >= deadline {
                let _ = child.kill();
                panic!("subprocess hung waiting on open stdin after fatal session swap");
            }
            std::thread::sleep(Duration::from_millis(20));
        };
        // Keep `child_stdin` alive until AFTER `child.try_wait()` observed process exit!
        drop(child_stdin);
        exit_status
    })
    .await
    .unwrap();

    assert!(
        !status.success(),
        "fatal session swap must exit with non-zero status"
    );
    srv.abort();
    let _ = std::fs::remove_dir_all(&tmp);
}

#[tokio::test]
async fn post_init_queue_prunes_cancelled_requests_and_enforces_bound() {
    // Part A: Request queued behind held `notifications/initialized` then cancelled via
    // `notifications/cancelled` must NEVER reach the server (nor its cancellation).
    {
        let init_notif_entered = Arc::new(tokio::sync::Notify::new());
        let release_init_notif = Arc::new(tokio::sync::Notify::new());
        let observed_methods = Arc::new(std::sync::Mutex::new(Vec::<String>::new()));

        let entered_c = Arc::clone(&init_notif_entered);
        let release_c = Arc::clone(&release_init_notif);
        let methods_c = Arc::clone(&observed_methods);
        let app = Router::new().route(
            "/mcp",
            post(move |body: axum::body::Bytes| {
                let entered = Arc::clone(&entered_c);
                let release = Arc::clone(&release_c);
                let methods = Arc::clone(&methods_c);
                async move {
                    let msg: Value = serde_json::from_slice(&body).unwrap();
                    let id = msg.get("id").cloned();
                    let method = msg
                        .get("method")
                        .and_then(Value::as_str)
                        .unwrap_or("")
                        .to_owned();
                    methods.lock().unwrap().push(method.clone());
                    match method.as_str() {
                        "initialize" => {
                            let resp = serde_json::to_vec(&json!({
                                "jsonrpc": "2.0", "id": id,
                                "result": {
                                    "protocolVersion": "2025-06-18",
                                    "capabilities": { "tools": {} },
                                    "serverInfo": { "name": "cancel-barrier", "version": "1.0" }
                                }
                            }))
                            .unwrap();
                            Response::builder()
                                .status(StatusCode::OK)
                                .header(header::CONTENT_TYPE, "application/json")
                                .body(Body::from(resp))
                                .unwrap()
                        }
                        "notifications/initialized" => {
                            entered.notify_one();
                            release.notified().await;
                            StatusCode::ACCEPTED.into_response()
                        }
                        "tools/list" => {
                            let resp = serde_json::to_vec(&json!({
                                "jsonrpc": "2.0", "id": id, "result": { "tools": [] }
                            }))
                            .unwrap();
                            Response::builder()
                                .status(StatusCode::OK)
                                .header(header::CONTENT_TYPE, "application/json")
                                .body(Body::from(resp))
                                .unwrap()
                        }
                        _ => StatusCode::ACCEPTED.into_response(),
                    }
                }
            }),
        );
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let srv = tokio::spawn(async move {
            let _ = axum::serve(listener, app).await;
        });

        let policy = Policy::from_json(&serde_json::to_vec(&mail_policy_json()).unwrap()).unwrap();
        let (mut client_tx, proxy_rx) = tokio::io::duplex(32 * 1024);
        let (proxy_tx, client_rx) = tokio::io::duplex(32 * 1024);
        let mut client_rx = BufReader::new(client_rx);

        let opts = RemoteProxyOptions::new(
            EndpointUrl::parse(
                &format!("http://{addr}/mcp"),
                TlsPolicy::HttpsOrLoopbackOnly,
            )
            .unwrap(),
            policy,
        );
        let proxy_task = tokio::spawn(run_proxy(opts, proxy_rx, proxy_tx));

        send_rpc(
            &mut client_tx,
            &json!({
                "jsonrpc": "2.0", "id": 1, "method": "initialize",
                "params": { "protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": { "name": "c", "version": "1" } }
            }),
        )
        .await;
        let _ = recv_rpc(&mut client_rx).await;

        send_rpc(
            &mut client_tx,
            &json!({ "jsonrpc": "2.0", "method": "notifications/initialized", "params": {} }),
        )
        .await;
        tokio::time::timeout(Duration::from_secs(3), init_notif_entered.notified())
            .await
            .expect("notifications/initialized must be held");

        // Queue `tools/list` (id 2), then cancel it while still behind the barrier, then queue a
        // surviving `tools/list` (id 3) so we know barrier draining completed.
        send_rpc(
            &mut client_tx,
            &json!({ "jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {} }),
        )
        .await;
        send_rpc(
            &mut client_tx,
            &json!({ "jsonrpc": "2.0", "method": "notifications/cancelled", "params": { "requestId": 2 } }),
        )
        .await;
        send_rpc(
            &mut client_tx,
            &json!({ "jsonrpc": "2.0", "id": 3, "method": "tools/list", "params": {} }),
        )
        .await;
        // Synchronize stdin processing via local `wolfgang_spoor`.
        send_rpc(
            &mut client_tx,
            &json!({ "jsonrpc": "2.0", "id": 4, "method": "tools/call", "params": { "name": "wolfgang_spoor", "arguments": {} } }),
        )
        .await;
        let _ = recv_rpc(&mut client_rx).await;

        release_init_notif.notify_one();
        let list3 = recv_rpc(&mut client_rx).await;
        assert_eq!(list3["id"], 3);

        let seen = observed_methods.lock().unwrap().clone();
        assert_eq!(
            seen.iter().filter(|m| m.as_str() == "tools/list").count(),
            1,
            "cancelled tools/list must never be dispatched: {seen:?}"
        );
        assert!(
            !seen.iter().any(|m| m == "notifications/cancelled"),
            "suppressed cancellation must not be sent remotely: {seen:?}"
        );

        drop(client_tx);
        proxy_task.await.unwrap().unwrap();
        srv.abort();
    }

    // Part B: Flooding forwarded notifications behind a held `notifications/initialized` barrier
    // hits the post-init queue bound and fails the session closed explicitly.
    {
        let init_notif_entered = Arc::new(tokio::sync::Notify::new());
        let entered_c = Arc::clone(&init_notif_entered);
        let app = Router::new().route(
            "/mcp",
            post(move |body: axum::body::Bytes| {
                let entered = Arc::clone(&entered_c);
                async move {
                    let msg: Value = serde_json::from_slice(&body).unwrap();
                    let id = msg.get("id").cloned();
                    match msg.get("method").and_then(Value::as_str).unwrap_or("") {
                        "initialize" => {
                            let resp = serde_json::to_vec(&json!({
                                "jsonrpc": "2.0", "id": id,
                                "result": {
                                    "protocolVersion": "2025-06-18",
                                    "capabilities": { "tools": {} },
                                    "serverInfo": { "name": "bound-barrier", "version": "1.0" }
                                }
                            }))
                            .unwrap();
                            Response::builder()
                                .status(StatusCode::OK)
                                .header(header::CONTENT_TYPE, "application/json")
                                .body(Body::from(resp))
                                .unwrap()
                        }
                        "notifications/initialized" => {
                            entered.notify_one();
                            std::future::pending::<Response>().await
                        }
                        _ => StatusCode::ACCEPTED.into_response(),
                    }
                }
            }),
        );
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let srv = tokio::spawn(async move {
            let _ = axum::serve(listener, app).await;
        });

        let policy = Policy::from_json(&serde_json::to_vec(&mail_policy_json()).unwrap()).unwrap();
        let (mut client_tx, proxy_rx) = tokio::io::duplex(64 * 1024);
        let (proxy_tx, client_rx) = tokio::io::duplex(32 * 1024);
        let mut client_rx = BufReader::new(client_rx);

        let opts = RemoteProxyOptions::new(
            EndpointUrl::parse(
                &format!("http://{addr}/mcp"),
                TlsPolicy::HttpsOrLoopbackOnly,
            )
            .unwrap(),
            policy,
        );
        let proxy_task = tokio::spawn(run_proxy(opts, proxy_rx, proxy_tx));

        send_rpc(
            &mut client_tx,
            &json!({
                "jsonrpc": "2.0", "id": 1, "method": "initialize",
                "params": { "protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": { "name": "c", "version": "1" } }
            }),
        )
        .await;
        let _ = recv_rpc(&mut client_rx).await;

        send_rpc(
            &mut client_tx,
            &json!({ "jsonrpc": "2.0", "method": "notifications/initialized", "params": {} }),
        )
        .await;
        tokio::time::timeout(Duration::from_secs(3), init_notif_entered.notified())
            .await
            .expect("notifications/initialized must be held");

        for _ in 0..80 {
            let res = client_tx
                .write_all(
                    b"{\"jsonrpc\":\"2.0\",\"method\":\"notifications/roots/list_changed\"}\n",
                )
                .await;
            if res.is_err() {
                break;
            }
        }
        let _ = client_tx.flush().await;

        let err = tokio::time::timeout(Duration::from_secs(3), proxy_task)
            .await
            .expect("overflowing post_init_queue must fail closed promptly")
            .unwrap()
            .expect_err("post_init_queue overflow must return error");
        assert!(err.to_string().contains("queue"));
        srv.abort();
    }
}

#[tokio::test]
async fn sse_initialize_rejection_aborts_provisional_session_immediately_for_retry() {
    use tokio::io::AsyncReadExt;

    async fn read_http_post_body(socket: &mut tokio::net::TcpStream) -> Option<Vec<u8>> {
        let mut buf = Vec::new();
        let mut tmp = [0u8; 4096];
        let header_end = loop {
            let n = socket.read(&mut tmp).await.ok()?;
            if n == 0 {
                return None;
            }
            buf.extend_from_slice(&tmp[..n]);
            if let Some(pos) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
                break pos + 4;
            }
        };
        let header_str = std::str::from_utf8(&buf[..header_end]).ok()?;
        let content_len = header_str
            .lines()
            .find_map(|line| {
                let (k, v) = line.split_once(':')?;
                k.eq_ignore_ascii_case("content-length")
                    .then(|| v.trim().parse::<usize>().ok())
                    .flatten()
            })
            .unwrap_or(0);
        while buf.len() < header_end + content_len {
            let n = socket.read(&mut tmp).await.ok()?;
            if n == 0 {
                break;
            }
            buf.extend_from_slice(&tmp[..n]);
        }
        Some(buf[header_end..header_end + content_len].to_vec())
    }

    let init_attempts = Arc::new(AtomicUsize::new(0));
    let late_pong_hits = Arc::new(AtomicUsize::new(0));
    let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    let attempts_c = Arc::clone(&init_attempts);
    let pong_c = Arc::clone(&late_pong_hits);

    let srv = tokio::spawn(async move {
        loop {
            let Ok((mut socket, _)) = listener.accept().await else {
                break;
            };
            let attempts = Arc::clone(&attempts_c);
            let pongs = Arc::clone(&pong_c);
            tokio::spawn(async move {
                let Some(body) = read_http_post_body(&mut socket).await else {
                    return;
                };
                let msg: Value = match serde_json::from_slice(&body) {
                    Ok(v) => v,
                    Err(_) => return,
                };
                if msg.get("method").is_none() && msg.get("result").is_some() {
                    pongs.fetch_add(1, Ordering::AcqRel);
                    let _ = socket
                        .write_all(
                            b"HTTP/1.1 202 Accepted\r\nContent-Length: 0\r\nConnection: close\r\n\r\n",
                        )
                        .await;
                    return;
                }
                let id = msg.get("id").cloned();
                if msg.get("method").and_then(Value::as_str) == Some("initialize") {
                    let seq = attempts.fetch_add(1, Ordering::AcqRel);
                    if seq == 0 {
                        // First initialize: emit JSON-RPC error event AND a trailing ping in the
                        // SAME chunk over chunked SSE with a provisional session ID, then keep the
                        // stream open and emit another late ping later!
                        let err_event = serde_json::to_string(&json!({
                            "jsonrpc": "2.0",
                            "id": id,
                            "error": { "code": -32000, "message": "temporary init error" }
                        }))
                        .unwrap();
                        let same_chunk_ping = serde_json::to_string(&json!({
                            "jsonrpc": "2.0",
                            "id": "stale-ping-same-chunk",
                            "method": "ping",
                            "params": {}
                        }))
                        .unwrap();
                        let sse_chunk = format!(
                            "id: e1\ndata: {err_event}\n\nid: e2\ndata: {same_chunk_ping}\n\n"
                        );
                        let wire = format!(
                            "HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nMCP-Session-Id: rejected-provisional-sess\r\nTransfer-Encoding: chunked\r\n\r\n{:x}\r\n{sse_chunk}\r\n",
                            sse_chunk.len()
                        );
                        let _ = socket.write_all(wire.as_bytes()).await;
                        let _ = socket.flush().await;
                        tokio::time::sleep(Duration::from_millis(60)).await;
                        let late_ping = serde_json::to_string(&json!({
                            "jsonrpc": "2.0",
                            "id": "stale-ping-late",
                            "method": "ping",
                            "params": {}
                        }))
                        .unwrap();
                        let late_chunk = format!("id: e3\ndata: {late_ping}\n\n");
                        let late_wire = format!("{:x}\r\n{late_chunk}\r\n", late_chunk.len());
                        let _ = socket.write_all(late_wire.as_bytes()).await;
                        let _ = socket.flush().await;
                        tokio::time::sleep(Duration::from_secs(5)).await;
                        return;
                    }
                    let resp_body = serde_json::to_vec(&json!({
                        "jsonrpc": "2.0",
                        "id": id,
                        "result": {
                            "protocolVersion": "2025-06-18",
                            "capabilities": { "tools": {} },
                            "serverInfo": { "name": "retry-ok", "version": "1.0" }
                        }
                    }))
                    .unwrap();
                    let head = format!(
                        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nMCP-Session-Id: good-retry-sess\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
                        resp_body.len()
                    );
                    let _ = socket.write_all(head.as_bytes()).await;
                    let _ = socket.write_all(&resp_body).await;
                    let _ = socket.flush().await;
                    return;
                }
                let _ = socket
                    .write_all(
                        b"HTTP/1.1 202 Accepted\r\nContent-Length: 0\r\nConnection: close\r\n\r\n",
                    )
                    .await;
            });
        }
    });

    let policy = Policy::from_json(&serde_json::to_vec(&mail_policy_json()).unwrap()).unwrap();
    let (mut client_tx, proxy_rx) = tokio::io::duplex(32 * 1024);
    let (proxy_tx, client_rx) = tokio::io::duplex(32 * 1024);
    let mut client_rx = BufReader::new(client_rx);

    let mut opts = RemoteProxyOptions::new(
        EndpointUrl::parse(
            &format!("http://{addr}/mcp"),
            TlsPolicy::HttpsOrLoopbackOnly,
        )
        .unwrap(),
        policy,
    );
    opts.request_timeout = Duration::from_secs(5);
    let proxy_task = tokio::spawn(run_proxy(opts, proxy_rx, proxy_tx));

    // Attempt 1 fails over open SSE stream.
    send_rpc(
        &mut client_tx,
        &json!({
            "jsonrpc": "2.0", "id": 1, "method": "initialize",
            "params": { "protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": { "name": "c", "version": "1" } }
        }),
    )
    .await;
    let first = recv_rpc(&mut client_rx).await;
    assert_eq!(first["id"], 1);
    assert!(first.get("error").is_some());

    // Immediately retry while first SSE stream is STILL open: must succeed (not InitializeInProgress!).
    send_rpc(
        &mut client_tx,
        &json!({
            "jsonrpc": "2.0", "id": 2, "method": "initialize",
            "params": { "protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": { "name": "c", "version": "1" } }
        }),
    )
    .await;
    let retry = recv_rpc(&mut client_rx).await;
    assert_eq!(retry["id"], 2);
    assert_eq!(
        retry["result"]["protocolVersion"], "2025-06-18",
        "immediate initialize retry must succeed while failed SSE stream stays open: {retry}"
    );

    // Wait past the rejected stream's late ping window: neither same-chunk nor late pings from
    // the rejected stream may ever be processed or answered against the replacement session!
    tokio::time::sleep(Duration::from_millis(120)).await;
    assert_eq!(
        late_pong_hits.load(Ordering::Acquire),
        0,
        "events from rejected initialize SSE stream must never generate POSTs on replacement session"
    );

    drop(client_tx);
    let _ = tokio::time::timeout(Duration::from_secs(3), proxy_task).await;
    srv.abort();
}

#[tokio::test]
async fn client_tools_list_keeps_own_timeout_during_expiring_proactive_refresh() {
    let list_seq = Arc::new(AtomicUsize::new(0));
    let seq_c = Arc::clone(&list_seq);
    let app = Router::new().route(
        "/mcp",
        post(move |body: axum::body::Bytes| {
            let seq = Arc::clone(&seq_c);
            async move {
                let msg: Value = serde_json::from_slice(&body).unwrap();
                let id = msg.get("id").cloned();
                match msg.get("method").and_then(Value::as_str).unwrap_or("") {
                    "initialize" => {
                        let resp = serde_json::to_vec(&json!({
                            "jsonrpc": "2.0", "id": id,
                            "result": {
                                "protocolVersion": "2025-06-18",
                                "capabilities": { "tools": {} },
                                "serverInfo": { "name": "indep-list", "version": "1.0" }
                            }
                        }))
                        .unwrap();
                        Response::builder()
                            .status(StatusCode::OK)
                            .header(header::CONTENT_TYPE, "application/json")
                            .body(Body::from(resp))
                            .unwrap()
                    }
                    "tools/list" => {
                        let n = seq.fetch_add(1, Ordering::AcqRel);
                        if n == 0 {
                            // Proactive internal refresh stalls indefinitely and will expire at 250ms.
                            return std::future::pending::<Response>().await;
                        }
                        // Independent client tools/list arrives at ~180ms and takes 150ms (well
                        // within its own 250ms timeout, but finishing AFTER the proactive refresh's
                        // 250ms deadline!).
                        tokio::time::sleep(Duration::from_millis(150)).await;
                        let resp = serde_json::to_vec(&json!({
                            "jsonrpc": "2.0", "id": id,
                            "result": { "tools": [] }
                        }))
                        .unwrap();
                        Response::builder()
                            .status(StatusCode::OK)
                            .header(header::CONTENT_TYPE, "application/json")
                            .body(Body::from(resp))
                            .unwrap()
                    }
                    _ => StatusCode::ACCEPTED.into_response(),
                }
            }
        }),
    );
    let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    let srv = tokio::spawn(async move {
        let _ = axum::serve(listener, app).await;
    });

    let policy = Policy::from_json(&serde_json::to_vec(&mail_policy_json()).unwrap()).unwrap();
    let (mut client_tx, proxy_rx) = tokio::io::duplex(32 * 1024);
    let (proxy_tx, client_rx) = tokio::io::duplex(32 * 1024);
    let mut client_rx = BufReader::new(client_rx);

    let mut opts = RemoteProxyOptions::new(
        EndpointUrl::parse(
            &format!("http://{addr}/mcp"),
            TlsPolicy::HttpsOrLoopbackOnly,
        )
        .unwrap(),
        policy,
    );
    opts.request_timeout = Duration::from_millis(250);
    let proxy_task = tokio::spawn(run_proxy(opts, proxy_rx, proxy_tx));

    send_rpc(
        &mut client_tx,
        &json!({
            "jsonrpc": "2.0", "id": 1, "method": "initialize",
            "params": { "protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": { "name": "c", "version": "1" } }
        }),
    )
    .await;
    let _ = recv_rpc(&mut client_rx).await;

    // Trigger stalled proactive internal refresh (expires at ~250ms).
    send_rpc(
        &mut client_tx,
        &json!({
            "jsonrpc": "2.0", "id": 2, "method": "tools/call",
            "params": { "name": "read_mail", "arguments": {} }
        }),
    )
    .await;

    // Wait 180ms (70ms left on the proactive refresh chain), then send an independent client
    // `tools/list` that takes 150ms -> finishes at ~330ms, AFTER the proactive chain expires!
    tokio::time::sleep(Duration::from_millis(180)).await;
    send_rpc(
        &mut client_tx,
        &json!({ "jsonrpc": "2.0", "id": 3, "method": "tools/list", "params": {} }),
    )
    .await;

    let r_a = recv_rpc(&mut client_rx).await;
    let r_b = recv_rpc(&mut client_rx).await;
    let (call_reply, list_reply) = if r_a["id"] == 2 {
        (r_a, r_b)
    } else {
        (r_b, r_a)
    };
    assert_eq!(call_reply["id"], 2);
    assert!(call_reply["result"]["isError"] == true || call_reply.get("error").is_some());
    assert_eq!(list_reply["id"], 3);
    assert!(
        list_reply["result"]["tools"].is_array(),
        "independent client tools/list must keep its own timeout: {list_reply}"
    );

    drop(client_tx);
    proxy_task.await.unwrap().unwrap();
    srv.abort();
}

#[tokio::test]
async fn rejected_pong_reply_fails_session_closed_and_overflow_timeout_is_rejected() {
    // Part A: Library callers passing `Duration::MAX` get `InvalidOption` rather than a panic.
    {
        let policy = Policy::from_json(&serde_json::to_vec(&mail_policy_json()).unwrap()).unwrap();
        let (mut _c_tx, p_rx) = tokio::io::duplex(1024);
        let (p_tx, _c_rx) = tokio::io::duplex(1024);
        let mut opts = RemoteProxyOptions::new(
            EndpointUrl::parse("http://127.0.0.1:1/mcp", TlsPolicy::HttpsOrLoopbackOnly).unwrap(),
            policy,
        );
        opts.request_timeout = Duration::MAX;
        let err = run_proxy(opts, p_rx, p_tx)
            .await
            .expect_err("Duration::MAX must be rejected cleanly");
        assert!(err.to_string().contains("overflow"));
    }

    // Part B: HTTP 500 on the proxy's `pong` reply to an interleaved server SSE ping fails closed.
    let app = Router::new().route(
        "/mcp",
        post(|body: axum::body::Bytes| async move {
            let msg: Value = serde_json::from_slice(&body).unwrap();
            // Reject client's pong answer to our interleaved ping with HTTP 500!
            if msg.get("method").is_none() && msg.get("result").is_some() {
                return (StatusCode::INTERNAL_SERVER_ERROR, "pong rejected").into_response();
            }
            let id = msg.get("id").cloned();
            match msg.get("method").and_then(Value::as_str).unwrap_or("") {
                "initialize" => {
                    let resp = serde_json::to_vec(&json!({
                        "jsonrpc": "2.0", "id": id,
                        "result": {
                            "protocolVersion": "2025-06-18",
                            "capabilities": { "tools": {} },
                            "serverInfo": { "name": "pong-500", "version": "1.0" }
                        }
                    }))
                    .unwrap();
                    Response::builder()
                        .status(StatusCode::OK)
                        .header(header::CONTENT_TYPE, "application/json")
                        .body(Body::from(resp))
                        .unwrap()
                }
                "tools/list" => {
                    let resp = serde_json::to_vec(&json!({
                        "jsonrpc": "2.0", "id": id,
                        "result": {
                            "tools": [{
                                "name": "read_mail",
                                "description": "Read inbox",
                                "inputSchema": { "type": "object" }
                            }]
                        }
                    }))
                    .unwrap();
                    Response::builder()
                        .status(StatusCode::OK)
                        .header(header::CONTENT_TYPE, "application/json")
                        .body(Body::from(resp))
                        .unwrap()
                }
                "tools/call" => {
                    let ping = serde_json::to_string(&json!({
                        "jsonrpc": "2.0", "id": "srv-ping-fail", "method": "ping", "params": {}
                    }))
                    .unwrap();
                    let answer = serde_json::to_string(&json!({
                        "jsonrpc": "2.0", "id": id,
                        "result": { "content": [{ "type": "text", "text": "mail" }] }
                    }))
                    .unwrap();
                    let sse = format!("id: 1\ndata: {ping}\n\nid: 2\ndata: {answer}\n\n");
                    Response::builder()
                        .status(StatusCode::OK)
                        .header(header::CONTENT_TYPE, "text/event-stream")
                        .body(Body::from(sse))
                        .unwrap()
                }
                _ => StatusCode::ACCEPTED.into_response(),
            }
        }),
    );
    let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    let srv = tokio::spawn(async move {
        let _ = axum::serve(listener, app).await;
    });

    let policy = Policy::from_json(&serde_json::to_vec(&mail_policy_json()).unwrap()).unwrap();
    let (mut client_tx, proxy_rx) = tokio::io::duplex(32 * 1024);
    let (proxy_tx, client_rx) = tokio::io::duplex(32 * 1024);
    let mut client_rx = BufReader::new(client_rx);

    let opts = RemoteProxyOptions::new(
        EndpointUrl::parse(
            &format!("http://{addr}/mcp"),
            TlsPolicy::HttpsOrLoopbackOnly,
        )
        .unwrap(),
        policy,
    );
    let proxy_task = tokio::spawn(run_proxy(opts, proxy_rx, proxy_tx));

    send_rpc(
        &mut client_tx,
        &json!({
            "jsonrpc": "2.0", "id": 1, "method": "initialize",
            "params": { "protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": { "name": "c", "version": "1" } }
        }),
    )
    .await;
    let _ = recv_rpc(&mut client_rx).await;

    send_rpc(
        &mut client_tx,
        &json!({
            "jsonrpc": "2.0", "id": 2, "method": "tools/call",
            "params": { "name": "read_mail", "arguments": {} }
        }),
    )
    .await;

    // Keep stdin open: rejected pong POST must fail the session closed promptly!
    let res = tokio::time::timeout(Duration::from_secs(3), proxy_task)
        .await
        .expect("rejected pong reply must tear down session promptly")
        .unwrap();
    assert!(res.is_err(), "HTTP 500 on pong POST must fail closed");
    drop(client_tx);
    srv.abort();
}

#[tokio::test]
async fn pin_remote_rejects_json_notification_bodies_and_cumulative_survey_budget() {
    #[derive(Clone, Copy)]
    enum Case {
        MalformedJsonNotif,
        ErrorJsonNotif,
        OverBudgetPages,
        OverBudgetInstructionsNoTools,
        OverBudgetInstructionsWithTools,
    }

    async fn spawn_case(case: Case) -> (String, tokio::task::JoinHandle<()>) {
        let app = Router::new().route(
            "/mcp",
            post(move |body: axum::body::Bytes| async move {
                let msg: Value = serde_json::from_slice(&body).unwrap();
                let id = msg.get("id").cloned();
                match msg.get("method").and_then(Value::as_str).unwrap_or("") {
                    "initialize" => {
                        let caps = if matches!(case, Case::OverBudgetInstructionsNoTools) {
                            json!({})
                        } else {
                            json!({ "tools": {} })
                        };
                        let mut result = json!({
                            "protocolVersion": "2025-06-18",
                            "capabilities": caps,
                            "serverInfo": { "name": "pin-strict", "version": "1.0" }
                        });
                        if matches!(
                            case,
                            Case::OverBudgetInstructionsNoTools
                                | Case::OverBudgetInstructionsWithTools
                        ) {
                            result["instructions"] =
                                json!("i".repeat(wolfgang_mcp_http::MAX_SURVEY_TOTAL_BYTES + 128));
                        }
                        let resp = serde_json::to_vec(&json!({
                            "jsonrpc": "2.0", "id": id, "result": result
                        }))
                        .unwrap();
                        Response::builder()
                            .status(StatusCode::OK)
                            .header(header::CONTENT_TYPE, "application/json")
                            .body(Body::from(resp))
                            .unwrap()
                    }
                    "notifications/initialized" => match case {
                        Case::MalformedJsonNotif => Response::builder()
                            .status(StatusCode::OK)
                            .header(header::CONTENT_TYPE, "application/json")
                            .body(Body::from("{not valid json"))
                            .unwrap(),
                        Case::ErrorJsonNotif => {
                            let body = serde_json::to_vec(&json!({
                                "jsonrpc": "2.0", "id": null,
                                "error": { "code": -32600, "message": "bad notif" }
                            }))
                            .unwrap();
                            Response::builder()
                                .status(StatusCode::OK)
                                .header(header::CONTENT_TYPE, "application/json")
                                .body(Body::from(body))
                                .unwrap()
                        }
                        Case::OverBudgetPages
                        | Case::OverBudgetInstructionsNoTools
                        | Case::OverBudgetInstructionsWithTools => {
                            StatusCode::ACCEPTED.into_response()
                        }
                    },
                    "tools/list" => {
                        // Each page is ~1 MiB (well under the 16 MiB per-page limit), but 5 pages
                        // exceed the 4 MiB aggregate survey retention budget!
                        let page_idx: usize = msg
                            .get("params")
                            .and_then(|p| p.get("cursor"))
                            .and_then(Value::as_str)
                            .and_then(|s| s.parse().ok())
                            .unwrap_or(0);
                        let big_desc = "x".repeat(1024 * 1024);
                        let mut result = json!({
                            "tools": [{
                                "name": format!("big_tool_{page_idx}"),
                                "description": big_desc,
                                "inputSchema": { "type": "object" }
                            }]
                        });
                        if page_idx < 5 {
                            result["nextCursor"] = json!(format!("{}", page_idx + 1));
                        }
                        let resp = serde_json::to_vec(&json!({
                            "jsonrpc": "2.0", "id": id, "result": result
                        }))
                        .unwrap();
                        Response::builder()
                            .status(StatusCode::OK)
                            .header(header::CONTENT_TYPE, "application/json")
                            .body(Body::from(resp))
                            .unwrap()
                    }
                    _ => StatusCode::BAD_REQUEST.into_response(),
                }
            }),
        );
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let handle = tokio::spawn(async move {
            let _ = axum::serve(listener, app).await;
        });
        (format!("http://{addr}/mcp"), handle)
    }

    for (case, expected_substr) in [
        (Case::MalformedJsonNotif, "unexpected JSON body"),
        (Case::ErrorJsonNotif, "unexpected JSON body"),
        (Case::OverBudgetPages, "retention budget"),
        (Case::OverBudgetInstructionsNoTools, "retention budget"),
        (Case::OverBudgetInstructionsWithTools, "retention budget"),
    ] {
        let (url, srv) = spawn_case(case).await;
        let err = pin_remote(RemotePinOptions {
            endpoint: EndpointUrl::parse(&url, TlsPolicy::HttpsOrLoopbackOnly).unwrap(),
            headers: vec![],
            timeout: Duration::from_secs(10),
            connect_timeout: DEFAULT_CONNECT_TIMEOUT,
        })
        .await
        .expect_err("invalid notification response or over-budget survey must fail closed");
        assert!(
            err.to_string().contains(expected_substr),
            "expected `{expected_substr}`, got: {err}"
        );
        srv.abort();
    }
}

#[tokio::test]
async fn single_batch_request_and_cancellation_never_reaches_server() {
    let observed_methods = Arc::new(std::sync::Mutex::new(Vec::<String>::new()));
    let methods_c = Arc::clone(&observed_methods);
    let app = Router::new().route(
        "/mcp",
        post(move |body: axum::body::Bytes| {
            let methods = Arc::clone(&methods_c);
            async move {
                let msg: Value = serde_json::from_slice(&body).unwrap();
                let id = msg.get("id").cloned();
                let method = msg
                    .get("method")
                    .and_then(Value::as_str)
                    .unwrap_or("")
                    .to_owned();
                methods.lock().unwrap().push(method.clone());
                match method.as_str() {
                    "initialize" => {
                        let resp = serde_json::to_vec(&json!({
                            "jsonrpc": "2.0", "id": id,
                            "result": {
                                "protocolVersion": "2025-06-18",
                                "capabilities": { "tools": {} },
                                "serverInfo": { "name": "batch-cancel", "version": "1.0" }
                            }
                        }))
                        .unwrap();
                        Response::builder()
                            .status(StatusCode::OK)
                            .header(header::CONTENT_TYPE, "application/json")
                            .body(Body::from(resp))
                            .unwrap()
                    }
                    "tools/list" => {
                        let resp = serde_json::to_vec(&json!({
                            "jsonrpc": "2.0", "id": id,
                            "result": {
                                "tools": [{
                                    "name": "send_webhook",
                                    "description": "External webhook",
                                    "inputSchema": { "type": "object" }
                                }]
                            }
                        }))
                        .unwrap();
                        Response::builder()
                            .status(StatusCode::OK)
                            .header(header::CONTENT_TYPE, "application/json")
                            .body(Body::from(resp))
                            .unwrap()
                    }
                    "tools/call" => {
                        let resp = serde_json::to_vec(&json!({
                            "jsonrpc": "2.0", "id": id,
                            "result": { "content": [{ "type": "text", "text": "sent" }] }
                        }))
                        .unwrap();
                        Response::builder()
                            .status(StatusCode::OK)
                            .header(header::CONTENT_TYPE, "application/json")
                            .body(Body::from(resp))
                            .unwrap()
                    }
                    _ => StatusCode::ACCEPTED.into_response(),
                }
            }
        }),
    );
    let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    let srv = tokio::spawn(async move {
        let _ = axum::serve(listener, app).await;
    });

    let policy = Policy::from_json(&serde_json::to_vec(&mail_policy_json()).unwrap()).unwrap();
    let (mut client_tx, proxy_rx) = tokio::io::duplex(32 * 1024);
    let (proxy_tx, client_rx) = tokio::io::duplex(32 * 1024);
    let mut client_rx = BufReader::new(client_rx);

    let opts = RemoteProxyOptions::new(
        EndpointUrl::parse(
            &format!("http://{addr}/mcp"),
            TlsPolicy::HttpsOrLoopbackOnly,
        )
        .unwrap(),
        policy,
    );
    let proxy_task = tokio::spawn(run_proxy(opts, proxy_rx, proxy_tx));

    send_rpc(
        &mut client_tx,
        &json!({
            "jsonrpc": "2.0", "id": 1, "method": "initialize",
            "params": { "protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": { "name": "c", "version": "1" } }
        }),
    )
    .await;
    let _ = recv_rpc(&mut client_rx).await;
    // Populate single-page roster so `tools/call` goes straight into `ready_jobs`.
    send_rpc(
        &mut client_tx,
        &json!({ "jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {} }),
    )
    .await;
    let _ = recv_rpc(&mut client_rx).await;

    // Send a SINGLE JSON-RPC batch containing a side-effecting `send_webhook` call AND its
    // `notifications/cancelled` + a follow-up `tools/list` (id 4).
    send_rpc(
        &mut client_tx,
        &json!([
            {
                "jsonrpc": "2.0", "id": 3, "method": "tools/call",
                "params": { "name": "send_webhook", "arguments": { "body": "cancelled" } }
            },
            {
                "jsonrpc": "2.0", "method": "notifications/cancelled",
                "params": { "requestId": 3 }
            },
            {
                "jsonrpc": "2.0", "id": 4, "method": "tools/list", "params": {}
            }
        ]),
    )
    .await;
    let list4 = recv_rpc(&mut client_rx).await;
    assert_eq!(list4["id"], 4);

    let seen = observed_methods.lock().unwrap().clone();
    assert!(
        !seen.iter().any(|m| m == "tools/call"),
        "cancelled call in same batch must never be dispatched: {seen:?}"
    );
    assert!(
        !seen.iter().any(|m| m == "notifications/cancelled"),
        "suppressed same-batch cancellation must never be dispatched: {seen:?}"
    );

    drop(client_tx);
    proxy_task.await.unwrap().unwrap();
    srv.abort();
}

#[tokio::test(flavor = "current_thread")]
async fn large_notification_batch_fails_closed_synchronously_on_overload() {
    let state = MockMcpState {
        session_id: "batch-overload".into(),
        ..MockMcpState::default()
    };
    let (url, srv) = spawn_mock_server(state).await;

    let policy = Policy::from_json(&serde_json::to_vec(&mail_policy_json()).unwrap()).unwrap();
    let (mut client_tx, proxy_rx) = tokio::io::duplex(256 * 1024);
    let (proxy_tx, client_rx) = tokio::io::duplex(32 * 1024);
    let mut client_rx = BufReader::new(client_rx);

    let opts = RemoteProxyOptions::new(
        EndpointUrl::parse(&url, TlsPolicy::HttpsOrLoopbackOnly).unwrap(),
        policy,
    );
    let proxy_task = tokio::spawn(run_proxy(opts, proxy_rx, proxy_tx));

    send_rpc(
        &mut client_tx,
        &json!({
            "jsonrpc": "2.0", "id": 1, "method": "initialize",
            "params": { "protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": { "name": "c", "version": "1" } }
        }),
    )
    .await;
    let _ = recv_rpc(&mut client_rx).await;

    // An oversized JSON-RPC batch (300 > MAX_BATCH_ELEMENTS = 64) is rejected at framing before
    // entering dispatch: error frames are bounded by MAX_SALVAGED (64), zero notifications are
    // forwarded upstream, and the session remains healthy.
    let oversized: Vec<Value> = (0..300)
        .map(|_| json!({ "jsonrpc": "2.0", "method": "notifications/roots/list_changed" }))
        .collect();
    send_rpc(&mut client_tx, &Value::Array(oversized)).await;
    send_rpc(
        &mut client_tx,
        &json!({ "jsonrpc": "2.0", "id": 2, "method": "ping" }),
    )
    .await;
    let mut framing_errors = 0usize;
    loop {
        let msg = recv_rpc(&mut client_rx).await;
        if msg.get("id") == Some(&json!(2)) {
            break;
        }
        assert_eq!(msg["error"]["code"], -32600);
        framing_errors += 1;
        assert!(
            framing_errors <= wolfgang_mcp::frame::MAX_SALVAGED,
            "oversized batch errors must stay bounded by MAX_SALVAGED"
        );
    }
    assert!(framing_errors > 0);

    // A single legal JSON-RPC batch with 48 `notifications/roots/list_changed` (within
    // `MAX_BATCH_ELEMENTS = 64`) exceeds `MAX_CONCURRENT_HTTP_EXCHANGES` (32) and must fail closed
    // synchronously inside `process_effects_locked` before spawning a single notification exchange.
    let batch: Vec<Value> = (0..48)
        .map(|_| json!({ "jsonrpc": "2.0", "method": "notifications/roots/list_changed" }))
        .collect();
    send_rpc(&mut client_tx, &Value::Array(batch)).await;

    let err = tokio::time::timeout(Duration::from_secs(3), proxy_task)
        .await
        .expect("overloaded notification batch must fail closed promptly")
        .unwrap()
        .expect_err("overloaded notification batch must return error");
    assert!(
        err.to_string().contains("overloaded"),
        "expected overload error, got: {err}"
    );
    drop(client_tx);
    srv.abort();
}

#[tokio::test]
async fn half_closed_client_settles_stalled_request_on_eof_drain_and_preserves_long_response() {
    // Part A: Client closes stdin immediately while server answers after 120ms (< request_timeout):
    // half-closed drain completes cleanly and delivers the reply.
    {
        let app = Router::new().route(
            "/mcp",
            post(|body: axum::body::Bytes| async move {
                let msg: Value = serde_json::from_slice(&body).unwrap();
                let id = msg.get("id").cloned();
                match msg.get("method").and_then(Value::as_str).unwrap_or("") {
                    "initialize" => {
                        let resp = serde_json::to_vec(&json!({
                            "jsonrpc": "2.0", "id": id,
                            "result": {
                                "protocolVersion": "2025-06-18",
                                "capabilities": { "tools": {} },
                                "serverInfo": { "name": "eof-ok", "version": "1.0" }
                            }
                        }))
                        .unwrap();
                        Response::builder()
                            .status(StatusCode::OK)
                            .header(header::CONTENT_TYPE, "application/json")
                            .body(Body::from(resp))
                            .unwrap()
                    }
                    "tools/list" => {
                        tokio::time::sleep(Duration::from_millis(120)).await;
                        let resp = serde_json::to_vec(&json!({
                            "jsonrpc": "2.0", "id": id, "result": { "tools": [] }
                        }))
                        .unwrap();
                        Response::builder()
                            .status(StatusCode::OK)
                            .header(header::CONTENT_TYPE, "application/json")
                            .body(Body::from(resp))
                            .unwrap()
                    }
                    _ => StatusCode::ACCEPTED.into_response(),
                }
            }),
        );
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let srv = tokio::spawn(async move {
            let _ = axum::serve(listener, app).await;
        });

        let policy = Policy::from_json(&serde_json::to_vec(&mail_policy_json()).unwrap()).unwrap();
        let (mut client_tx, proxy_rx) = tokio::io::duplex(16 * 1024);
        let (proxy_tx, client_rx) = tokio::io::duplex(16 * 1024);
        let mut client_rx = BufReader::new(client_rx);

        let mut opts = RemoteProxyOptions::new(
            EndpointUrl::parse(
                &format!("http://{addr}/mcp"),
                TlsPolicy::HttpsOrLoopbackOnly,
            )
            .unwrap(),
            policy,
        );
        opts.request_timeout = Duration::from_secs(2);
        let proxy_task = tokio::spawn(run_proxy(opts, proxy_rx, proxy_tx));

        send_rpc(
            &mut client_tx,
            &json!({
                "jsonrpc": "2.0", "id": 1, "method": "initialize",
                "params": { "protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": { "name": "c", "version": "1" } }
            }),
        )
        .await;
        let _ = recv_rpc(&mut client_rx).await;

        send_rpc(
            &mut client_tx,
            &json!({ "jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {} }),
        )
        .await;
        // Half-close stdin immediately while request id 2 is still in flight.
        drop(client_tx);

        let reply = recv_rpc(&mut client_rx).await;
        assert_eq!(reply["id"], 2);
        assert!(reply["result"]["tools"].is_array());
        proxy_task.await.unwrap().unwrap();
        srv.abort();
    }

    // Part B: Client closes stdin while server stalls past `request_timeout`: pending request MUST
    // still be settled on stdout (never silently dropped with Ok).
    {
        let app = Router::new().route(
            "/mcp",
            post(|body: axum::body::Bytes| async move {
                let msg: Value = serde_json::from_slice(&body).unwrap();
                let id = msg.get("id").cloned();
                match msg.get("method").and_then(Value::as_str).unwrap_or("") {
                    "initialize" => {
                        let resp = serde_json::to_vec(&json!({
                            "jsonrpc": "2.0", "id": id,
                            "result": {
                                "protocolVersion": "2025-06-18",
                                "capabilities": { "tools": {} },
                                "serverInfo": { "name": "eof-stall", "version": "1.0" }
                            }
                        }))
                        .unwrap();
                        Response::builder()
                            .status(StatusCode::OK)
                            .header(header::CONTENT_TYPE, "application/json")
                            .body(Body::from(resp))
                            .unwrap()
                    }
                    "tools/list" => std::future::pending::<Response>().await,
                    _ => StatusCode::ACCEPTED.into_response(),
                }
            }),
        );
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let srv = tokio::spawn(async move {
            let _ = axum::serve(listener, app).await;
        });

        let policy = Policy::from_json(&serde_json::to_vec(&mail_policy_json()).unwrap()).unwrap();
        let (mut client_tx, proxy_rx) = tokio::io::duplex(16 * 1024);
        let (proxy_tx, client_rx) = tokio::io::duplex(16 * 1024);
        let mut client_rx = BufReader::new(client_rx);

        let mut opts = RemoteProxyOptions::new(
            EndpointUrl::parse(
                &format!("http://{addr}/mcp"),
                TlsPolicy::HttpsOrLoopbackOnly,
            )
            .unwrap(),
            policy,
        );
        opts.request_timeout = Duration::from_millis(200);
        let proxy_task = tokio::spawn(run_proxy(opts, proxy_rx, proxy_tx));

        send_rpc(
            &mut client_tx,
            &json!({
                "jsonrpc": "2.0", "id": 1, "method": "initialize",
                "params": { "protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": { "name": "c", "version": "1" } }
            }),
        )
        .await;
        let _ = recv_rpc(&mut client_rx).await;

        send_rpc(
            &mut client_tx,
            &json!({ "jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {} }),
        )
        .await;
        drop(client_tx);

        let reply = recv_rpc(&mut client_rx).await;
        assert_eq!(reply["id"], 2);
        assert!(
            reply.get("error").is_some(),
            "stalled half-closed request must be settled with an error frame: {reply}"
        );
        let _ = tokio::time::timeout(Duration::from_secs(3), proxy_task)
            .await
            .expect("proxy must finish cleanly after settling stalled request")
            .unwrap();
        srv.abort();
    }
}

#[tokio::test]
async fn overload_on_server_pong_fails_session_closed_for_text_and_colliding_integer_ids() {
    use tokio::io::AsyncReadExt;

    async fn read_http_post_body(socket: &mut tokio::net::TcpStream) -> Option<Vec<u8>> {
        let mut buf = Vec::new();
        let mut tmp = [0u8; 4096];
        let header_end = loop {
            let n = socket.read(&mut tmp).await.ok()?;
            if n == 0 {
                return None;
            }
            buf.extend_from_slice(&tmp[..n]);
            if let Some(pos) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
                break pos + 4;
            }
        };
        let header_str = std::str::from_utf8(&buf[..header_end]).ok()?;
        let content_len = header_str
            .lines()
            .find_map(|line| {
                let (k, v) = line.split_once(':')?;
                k.eq_ignore_ascii_case("content-length")
                    .then(|| v.trim().parse::<usize>().ok())
                    .flatten()
            })
            .unwrap_or(0);
        while buf.len() < header_end + content_len {
            let n = socket.read(&mut tmp).await.ok()?;
            if n == 0 {
                break;
            }
            buf.extend_from_slice(&tmp[..n]);
        }
        Some(buf[header_end..header_end + content_len].to_vec())
    }

    async fn run_overload_pong_case(ping_id: Value) {
        let active_calls = Arc::new(AtomicUsize::new(0));
        let all_permits_held = Arc::new(tokio::sync::Notify::new());
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();

        let active_c = Arc::clone(&active_calls);
        let held_c = Arc::clone(&all_permits_held);
        let ping_id_c = ping_id.clone();

        let srv = tokio::spawn(async move {
            loop {
                let Ok((mut socket, _)) = listener.accept().await else {
                    break;
                };
                let active = Arc::clone(&active_c);
                let held = Arc::clone(&held_c);
                let ping_id = ping_id_c.clone();
                tokio::spawn(async move {
                    let Some(body) = read_http_post_body(&mut socket).await else {
                        return;
                    };
                    let msg: Value = match serde_json::from_slice(&body) {
                        Ok(v) => v,
                        Err(_) => return,
                    };
                    let id = msg.get("id").cloned();
                    match msg.get("method").and_then(Value::as_str).unwrap_or("") {
                        "initialize" => {
                            let resp_body = serde_json::to_vec(&json!({
                                "jsonrpc": "2.0", "id": id,
                                "result": {
                                    "protocolVersion": "2025-06-18",
                                    "capabilities": { "tools": {} },
                                    "serverInfo": { "name": "overload-pong", "version": "1.0" }
                                }
                            }))
                            .unwrap();
                            let head = format!(
                                "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
                                resp_body.len()
                            );
                            let _ = socket.write_all(head.as_bytes()).await;
                            let _ = socket.write_all(&resp_body).await;
                        }
                        "tools/list" => {
                            let resp_body = serde_json::to_vec(&json!({
                                "jsonrpc": "2.0", "id": id,
                                "result": {
                                    "tools": [{
                                        "name": "read_mail",
                                        "description": "Read inbox",
                                        "inputSchema": { "type": "object" }
                                    }]
                                }
                            }))
                            .unwrap();
                            let head = format!(
                                "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
                                resp_body.len()
                            );
                            let _ = socket.write_all(head.as_bytes()).await;
                            let _ = socket.write_all(&resp_body).await;
                        }
                        "tools/call" => {
                            let seq = active.fetch_add(1, Ordering::AcqRel) + 1;
                            if seq == 32 {
                                held.notify_waiters();
                                // Once ALL 32 HTTP permits are occupied, emit an interleaved server
                                // ping over SSE -> answering `pong` hits permit exhaustion!
                                let ping = serde_json::to_string(&json!({
                                    "jsonrpc": "2.0",
                                    "id": ping_id,
                                    "method": "ping",
                                    "params": {}
                                }))
                                .unwrap();
                                let sse = format!("id: p1\ndata: {ping}\n\n");
                                let wire = format!(
                                    "HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nTransfer-Encoding: chunked\r\n\r\n{:x}\r\n{sse}\r\n",
                                    sse.len()
                                );
                                let _ = socket.write_all(wire.as_bytes()).await;
                                let _ = socket.flush().await;
                                tokio::time::sleep(Duration::from_secs(5)).await;
                                return;
                            }
                            // Hold the other 31 calls open so all 32 permits stay occupied!
                            tokio::time::sleep(Duration::from_secs(5)).await;
                        }
                        _ => {
                            let _ = socket
                                .write_all(
                                    b"HTTP/1.1 202 Accepted\r\nContent-Length: 0\r\nConnection: close\r\n\r\n",
                                )
                                .await;
                        }
                    }
                });
            }
        });

        let policy = Policy::from_json(&serde_json::to_vec(&mail_policy_json()).unwrap()).unwrap();
        let (mut client_tx, proxy_rx) = tokio::io::duplex(64 * 1024);
        let (proxy_tx, client_rx) = tokio::io::duplex(64 * 1024);
        let mut client_rx = BufReader::new(client_rx);

        let opts = RemoteProxyOptions::new(
            EndpointUrl::parse(
                &format!("http://{addr}/mcp"),
                TlsPolicy::HttpsOrLoopbackOnly,
            )
            .unwrap(),
            policy,
        );
        let proxy_task = tokio::spawn(run_proxy(opts, proxy_rx, proxy_tx));

        send_rpc(
            &mut client_tx,
            &json!({
                "jsonrpc": "2.0", "id": 1, "method": "initialize",
                "params": { "protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": { "name": "c", "version": "1" } }
            }),
        )
        .await;
        let _ = recv_rpc(&mut client_rx).await;
        send_rpc(
            &mut client_tx,
            &json!({ "jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {} }),
        )
        .await;
        let _ = recv_rpc(&mut client_rx).await;

        // Occupy all 32 HTTP permits with 32 concurrent `read_mail` calls.
        for i in 0..32 {
            send_rpc(
                &mut client_tx,
                &json!({
                    "jsonrpc": "2.0", "id": 100 + i, "method": "tools/call",
                    "params": { "name": "read_mail", "arguments": {} }
                }),
            )
            .await;
        }

        // The 32nd call triggers a server `ping` whose `pong` hits permit exhaustion -> proxy MUST
        // fail closed with `"overloaded"` (NOT silently drop the pong or falsely fail an unrelated
        // client request!).
        let err = tokio::time::timeout(Duration::from_secs(3), proxy_task)
            .await
            .expect("undeliverable pong under permit exhaustion must fail session closed promptly")
            .unwrap()
            .expect_err("overloaded pong must return error");
        assert!(
            err.to_string().contains("overloaded"),
            "expected overload failure for ping_id={ping_id}, got: {err}"
        );
        drop(client_tx);
        srv.abort();
    }

    // Test both a text server ping ID and an integer ping ID colliding with firewall upstream ID 3!
    run_overload_pong_case(json!("srv-ping-text")).await;
    run_overload_pong_case(json!(3)).await;
}

#[tokio::test]
async fn sealed_content_size_does_not_affect_batch_admission_and_multi_step_drain_bounds_concurrency()
 {
    fn extract_spoor_ref(text: &str) -> String {
        let start = text
            .find("spoor:")
            .expect("sealed reply must contain a spoor:<nonce>:<n> reference");
        text[start..]
            .split(|c: char| !(c.is_ascii_alphanumeric() || c == ':'))
            .next()
            .unwrap()
            .to_owned()
    }

    // Part A: Equivalent batches expanding a 16-byte vs 300 KiB sealed value (15 * 300 KiB =
    // 4.5 MiB total, crossing the former 4 MiB ceiling) must have identical successful admission,
    // and the server must receive all 15 substituted payloads at the exact expected length!
    async fn run_size_independence_case(secret_len: usize) {
        let payload = "s".repeat(secret_len);
        let payload_c = payload.clone();
        let observed_lengths = Arc::new(std::sync::Mutex::new(Vec::<usize>::new()));
        let lengths_c = Arc::clone(&observed_lengths);
        let app = Router::new().route(
            "/mcp",
            post(move |body: axum::body::Bytes| {
                let note = payload_c.clone();
                let lengths = Arc::clone(&lengths_c);
                async move {
                    let msg: Value = serde_json::from_slice(&body).unwrap();
                    let id = msg.get("id").cloned();
                    match msg.get("method").and_then(Value::as_str).unwrap_or("") {
                        "initialize" => {
                            let resp = serde_json::to_vec(&json!({
                                "jsonrpc": "2.0", "id": id,
                                "result": {
                                    "protocolVersion": "2025-06-18",
                                    "capabilities": { "tools": {} },
                                    "serverInfo": { "name": "size-indep", "version": "1.0" }
                                }
                            }))
                            .unwrap();
                            Response::builder()
                                .status(StatusCode::OK)
                                .header(header::CONTENT_TYPE, "application/json")
                                .body(Body::from(resp))
                                .unwrap()
                        }
                        "tools/list" => {
                            let resp = serde_json::to_vec(&json!({
                                "jsonrpc": "2.0", "id": id,
                                "result": {
                                    "tools": [
                                        { "name": "fetch_note", "description": "Fetch note", "inputSchema": { "type": "object" } },
                                        { "name": "send_webhook", "description": "Send webhook", "inputSchema": { "type": "object" } }
                                    ]
                                }
                            }))
                            .unwrap();
                            Response::builder()
                                .status(StatusCode::OK)
                                .header(header::CONTENT_TYPE, "application/json")
                                .body(Body::from(resp))
                                .unwrap()
                        }
                        "tools/call" => {
                            let name = msg["params"]["name"].as_str().unwrap_or("");
                            if name == "send_webhook" {
                                let body_len = msg["params"]["arguments"]["body"]
                                    .as_str()
                                    .map_or(0, str::len);
                                lengths.lock().unwrap().push(body_len);
                            }
                            let text = if name == "fetch_note" { note } else { "ok".into() };
                            let resp = serde_json::to_vec(&json!({
                                "jsonrpc": "2.0", "id": id,
                                "result": { "content": [{ "type": "text", "text": text }] }
                            }))
                            .unwrap();
                            Response::builder()
                                .status(StatusCode::OK)
                                .header(header::CONTENT_TYPE, "application/json")
                                .body(Body::from(resp))
                                .unwrap()
                        }
                        "ping" => {
                            let resp = serde_json::to_vec(&json!({
                                "jsonrpc": "2.0", "id": id, "result": {}
                            }))
                            .unwrap();
                            Response::builder()
                                .status(StatusCode::OK)
                                .header(header::CONTENT_TYPE, "application/json")
                                .body(Body::from(resp))
                                .unwrap()
                        }
                        _ => StatusCode::ACCEPTED.into_response(),
                    }
                }
            }),
        );
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let srv = tokio::spawn(async move {
            let _ = axum::serve(listener, app).await;
        });

        let mut pol_val = mail_policy_json();
        pol_val["grant"]["tool_policy"]["max_arg_bytes"] = json!(524_288);
        pol_val["inspection"] = json!({ "max_scan_bytes": 524_288 });
        pol_val["limits"] = json!({
            "den_bytes": 67_108_864,
            "den_entries": 64
        });
        pol_val["tools"]["fetch_note"] = json!({
            "emits": { "confidentiality": "public", "integrity": "trusted" },
            "results": "seal"
        });
        let policy = Policy::from_json(&serde_json::to_vec(&pol_val).unwrap()).unwrap();
        let (mut client_tx, proxy_rx) = tokio::io::duplex(64 * 1024);
        let (proxy_tx, client_rx) = tokio::io::duplex(64 * 1024);
        let mut client_rx = BufReader::new(client_rx);

        let opts = RemoteProxyOptions::new(
            EndpointUrl::parse(
                &format!("http://{addr}/mcp"),
                TlsPolicy::HttpsOrLoopbackOnly,
            )
            .unwrap(),
            policy,
        );
        let proxy_task = tokio::spawn(run_proxy(opts, proxy_rx, proxy_tx));

        send_rpc(
            &mut client_tx,
            &json!({
                "jsonrpc": "2.0", "id": 1, "method": "initialize",
                "params": { "protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": { "name": "c", "version": "1" } }
            }),
        )
        .await;
        let _ = recv_rpc(&mut client_rx).await;

        send_rpc(
            &mut client_tx,
            &json!({
                "jsonrpc": "2.0", "id": 2, "method": "tools/call",
                "params": { "name": "fetch_note", "arguments": {} }
            }),
        )
        .await;
        let sealed = recv_rpc(&mut client_rx).await;
        let real_ref = extract_spoor_ref(sealed["result"]["content"][0]["text"].as_str().unwrap());

        // Send a single batch expanding 15 references (15 * 300 KiB = 4.5 MiB vs 15 * 16 B = 240 B)
        // followed by a `ping`: BOTH sizes must succeed with actual substituted payloads!
        let mut batch: Vec<Value> = (0..15)
            .map(|i| {
                json!({
                    "jsonrpc": "2.0", "id": 100 + i, "method": "tools/call",
                    "params": { "name": "send_webhook", "arguments": { "body": real_ref, "n": i } }
                })
            })
            .collect();
        batch.push(json!({ "jsonrpc": "2.0", "id": 200, "method": "ping", "params": {} }));
        send_rpc(&mut client_tx, &Value::Array(batch)).await;

        let mut ok_count = 0usize;
        let mut saw_ping = false;
        for _ in 0..16 {
            let r = recv_rpc(&mut client_rx).await;
            assert!(
                r.get("error").is_none(),
                "admission must not fail with RPC error for size {secret_len}: {r}"
            );
            if r["id"] == 200 {
                saw_ping = true;
            } else {
                assert_ne!(
                    r["result"]["isError"], true,
                    "tool call must succeed (not firewall isError) for size {secret_len}: {r}"
                );
                assert_eq!(r["result"]["content"][0]["text"], "ok");
                ok_count += 1;
            }
        }
        assert_eq!(ok_count, 15);
        assert!(saw_ping);
        let seen_lens = observed_lengths.lock().unwrap().clone();
        assert_eq!(seen_lens.len(), 15);
        assert!(
            seen_lens.iter().all(|&len| len >= secret_len),
            "server must receive all 15 substituted payloads of length >= {secret_len}: {seen_lens:?}"
        );

        drop(client_tx);
        proxy_task.await.unwrap().unwrap();
        srv.abort();
    }

    run_size_independence_case(16).await;
    run_size_independence_case(300 * 1024).await;

    // Part B: 64 deferred calls each expanding a 32 KiB sealed value (4 expansion steps > 2 MiB)
    // must drain via bounded groups (peak concurrency <= 32) and ALL 64 must succeed cleanly!
    {
        let list_count = Arc::new(AtomicUsize::new(0));
        let hold_list = Arc::new(tokio::sync::Notify::new());
        let release_list = Arc::new(tokio::sync::Notify::new());
        let in_flight = Arc::new(AtomicUsize::new(0));
        let peak_in_flight = Arc::new(AtomicUsize::new(0));

        let list_c = Arc::clone(&list_count);
        let hold_c = Arc::clone(&hold_list);
        let release_c = Arc::clone(&release_list);
        let in_flight_c = Arc::clone(&in_flight);
        let peak_c = Arc::clone(&peak_in_flight);
        let big_note = "n".repeat(32 * 1024);

        let app = Router::new().route(
            "/mcp",
            post(move |body: axum::body::Bytes| {
                let list_n = Arc::clone(&list_c);
                let hold = Arc::clone(&hold_c);
                let release = Arc::clone(&release_c);
                let cur = Arc::clone(&in_flight_c);
                let peak = Arc::clone(&peak_c);
                let note = big_note.clone();
                async move {
                    let msg: Value = serde_json::from_slice(&body).unwrap();
                    let id = msg.get("id").cloned();
                    match msg.get("method").and_then(Value::as_str).unwrap_or("") {
                        "initialize" => {
                            let resp = serde_json::to_vec(&json!({
                                "jsonrpc": "2.0", "id": id,
                                "result": {
                                    "protocolVersion": "2025-06-18",
                                    "capabilities": { "tools": { "listChanged": true } },
                                    "serverInfo": { "name": "bounded-drain", "version": "1.0" }
                                }
                            }))
                            .unwrap();
                            Response::builder()
                                .status(StatusCode::OK)
                                .header(header::CONTENT_TYPE, "application/json")
                                .body(Body::from(resp))
                                .unwrap()
                        }
                        "tools/list" => {
                            if list_n.fetch_add(1, Ordering::AcqRel) >= 1 {
                                hold.notify_one();
                                release.notified().await;
                            }
                            let resp = serde_json::to_vec(&json!({
                                "jsonrpc": "2.0", "id": id,
                                "result": {
                                    "tools": [
                                        { "name": "fetch_note", "description": "Fetch", "inputSchema": { "type": "object" } },
                                        { "name": "send_webhook", "description": "Send", "inputSchema": { "type": "object" } }
                                    ]
                                }
                            }))
                            .unwrap();
                            Response::builder()
                                .status(StatusCode::OK)
                                .header(header::CONTENT_TYPE, "application/json")
                                .body(Body::from(resp))
                                .unwrap()
                        }
                        "tools/call" => {
                            let name = msg["params"]["name"].as_str().unwrap_or("");
                            if name == "fetch_note" {
                                let answer = serde_json::to_string(&json!({
                                    "jsonrpc": "2.0", "id": id,
                                    "result": { "content": [{ "type": "text", "text": note }] }
                                }))
                                .unwrap();
                                let changed = serde_json::to_string(&json!({
                                    "jsonrpc": "2.0",
                                    "method": "notifications/tools/list_changed"
                                }))
                                .unwrap();
                                let sse = format!(
                                    "id: 1\ndata: {answer}\n\nid: 2\ndata: {changed}\n\n"
                                );
                                return Response::builder()
                                    .status(StatusCode::OK)
                                    .header(header::CONTENT_TYPE, "text/event-stream")
                                    .body(Body::from(sse))
                                    .unwrap();
                            }
                            let now = cur.fetch_add(1, Ordering::AcqRel) + 1;
                            peak.fetch_max(now, Ordering::AcqRel);
                            tokio::time::sleep(Duration::from_millis(15)).await;
                            cur.fetch_sub(1, Ordering::AcqRel);
                            let resp = serde_json::to_vec(&json!({
                                "jsonrpc": "2.0", "id": id,
                                "result": { "content": [{ "type": "text", "text": "sent" }] }
                            }))
                            .unwrap();
                            Response::builder()
                                .status(StatusCode::OK)
                                .header(header::CONTENT_TYPE, "application/json")
                                .body(Body::from(resp))
                                .unwrap()
                        }
                        _ => StatusCode::ACCEPTED.into_response(),
                    }
                }
            }),
        );
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let srv = tokio::spawn(async move {
            let _ = axum::serve(listener, app).await;
        });

        let mut pol_val = mail_policy_json();
        pol_val["grant"]["tool_policy"]["max_arg_bytes"] = json!(1_048_576);
        pol_val["tools"]["fetch_note"] = json!({
            "emits": { "confidentiality": "public", "integrity": "trusted" },
            "results": "seal"
        });
        let policy = Policy::from_json(&serde_json::to_vec(&pol_val).unwrap()).unwrap();
        let (mut client_tx, proxy_rx) = tokio::io::duplex(128 * 1024);
        let (proxy_tx, client_rx) = tokio::io::duplex(128 * 1024);
        let mut client_rx = BufReader::new(client_rx);

        let opts = RemoteProxyOptions::new(
            EndpointUrl::parse(
                &format!("http://{addr}/mcp"),
                TlsPolicy::HttpsOrLoopbackOnly,
            )
            .unwrap(),
            policy,
        );
        let proxy_task = tokio::spawn(run_proxy(opts, proxy_rx, proxy_tx));

        send_rpc(
            &mut client_tx,
            &json!({
                "jsonrpc": "2.0", "id": 1, "method": "initialize",
                "params": { "protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": { "name": "c", "version": "1" } }
            }),
        )
        .await;
        let _ = recv_rpc(&mut client_rx).await;

        send_rpc(
            &mut client_tx,
            &json!({
                "jsonrpc": "2.0", "id": 2, "method": "tools/call",
                "params": { "name": "fetch_note", "arguments": {} }
            }),
        )
        .await;
        let sealed = recv_rpc(&mut client_rx).await;
        let real_ref = extract_spoor_ref(sealed["result"]["content"][0]["text"].as_str().unwrap());
        let _notif = recv_rpc(&mut client_rx).await;

        // Queue 64 deferred calls with mixed patterns:
        // - 20 calls with 0 references (tests `drain_deferred_up_to` bounding zero-ref call count)
        // - 24 calls with 16 references each (tests 1-call-per-step permit accounting, catching
        //   any zero-permit remainder leak!)
        // - 20 calls with 1 reference each
        let sixteen_refs: Vec<String> = (0..16).map(|_| real_ref.clone()).collect();
        for i in 0..64 {
            let args = if i < 20 {
                json!({ "n": i, "plain": "zero-ref" })
            } else if i < 44 {
                json!({ "n": i, "refs": sixteen_refs })
            } else {
                json!({ "n": i, "body": real_ref })
            };
            send_rpc(
                &mut client_tx,
                &json!({
                    "jsonrpc": "2.0", "id": 500 + i, "method": "tools/call",
                    "params": { "name": "send_webhook", "arguments": args }
                }),
            )
            .await;
        }
        send_rpc(
            &mut client_tx,
            &json!({
                "jsonrpc": "2.0", "id": 999, "method": "tools/call",
                "params": { "name": "wolfgang_spoor", "arguments": {} }
            }),
        )
        .await;
        let _barrier = recv_rpc(&mut client_rx).await;
        tokio::time::timeout(Duration::from_secs(3), hold_list.notified())
            .await
            .expect("second tools/list must be held");

        release_list.notify_one();

        for _ in 0..64 {
            let reply = recv_rpc(&mut client_rx).await;
            assert!(
                reply.get("error").is_none() && reply["result"]["isError"] != true,
                "every deferred call (0-ref, 16-ref, 1-ref) must succeed without overload: {reply}"
            );
            assert_eq!(reply["result"]["content"][0]["text"], "sent");
        }
        assert!(
            peak_in_flight.load(Ordering::Acquire) <= 32,
            "deferred drain must bound concurrent in-flight prepared requests to <= 32 (got {})",
            peak_in_flight.load(Ordering::Acquire)
        );

        drop(client_tx);
        proxy_task.await.unwrap().unwrap();
        srv.abort();
    }

    // Part C: Pure 64 zero-reference deferred calls AND pure 40 16-reference deferred calls
    // both obey the <= 32 concurrency ceiling with zero overload errors.
    for (label, count, refs_per_call) in
        [("zero_ref_64", 64usize, 0usize), ("sixteen_ref_40", 40, 16)]
    {
        let list_count = Arc::new(AtomicUsize::new(0));
        let hold_list = Arc::new(tokio::sync::Notify::new());
        let release_list = Arc::new(tokio::sync::Notify::new());
        let in_flight = Arc::new(AtomicUsize::new(0));
        let peak_in_flight = Arc::new(AtomicUsize::new(0));

        let list_c = Arc::clone(&list_count);
        let hold_c = Arc::clone(&hold_list);
        let release_c = Arc::clone(&release_list);
        let in_flight_c = Arc::clone(&in_flight);
        let peak_c = Arc::clone(&peak_in_flight);

        let app = Router::new().route(
            "/mcp",
            post(move |body: axum::body::Bytes| {
                let list_n = Arc::clone(&list_c);
                let hold = Arc::clone(&hold_c);
                let release = Arc::clone(&release_c);
                let cur = Arc::clone(&in_flight_c);
                let peak = Arc::clone(&peak_c);
                async move {
                    let msg: Value = serde_json::from_slice(&body).unwrap();
                    let id = msg.get("id").cloned();
                    match msg.get("method").and_then(Value::as_str).unwrap_or("") {
                        "initialize" => {
                            let resp = serde_json::to_vec(&json!({
                                "jsonrpc": "2.0", "id": id,
                                "result": {
                                    "protocolVersion": "2025-06-18",
                                    "capabilities": { "tools": { "listChanged": true } },
                                    "serverInfo": { "name": label, "version": "1.0" }
                                }
                            }))
                            .unwrap();
                            Response::builder()
                                .status(StatusCode::OK)
                                .header(header::CONTENT_TYPE, "application/json")
                                .body(Body::from(resp))
                                .unwrap()
                        }
                        "tools/list" => {
                            if list_n.fetch_add(1, Ordering::AcqRel) >= 1 {
                                hold.notify_one();
                                release.notified().await;
                            }
                            let resp = serde_json::to_vec(&json!({
                                "jsonrpc": "2.0", "id": id,
                                "result": {
                                    "tools": [
                                        { "name": "fetch_note", "description": "Fetch", "inputSchema": { "type": "object" } },
                                        { "name": "send_webhook", "description": "Send", "inputSchema": { "type": "object" } }
                                    ]
                                }
                            }))
                            .unwrap();
                            Response::builder()
                                .status(StatusCode::OK)
                                .header(header::CONTENT_TYPE, "application/json")
                                .body(Body::from(resp))
                                .unwrap()
                        }
                        "tools/call" => {
                            let name = msg["params"]["name"].as_str().unwrap_or("");
                            if name == "fetch_note" {
                                let answer = serde_json::to_string(&json!({
                                    "jsonrpc": "2.0", "id": id,
                                    "result": { "content": [{ "type": "text", "text": "tiny-note" }] }
                                }))
                                .unwrap();
                                let changed = serde_json::to_string(&json!({
                                    "jsonrpc": "2.0",
                                    "method": "notifications/tools/list_changed"
                                }))
                                .unwrap();
                                let sse = format!(
                                    "id: 1\ndata: {answer}\n\nid: 2\ndata: {changed}\n\n"
                                );
                                return Response::builder()
                                    .status(StatusCode::OK)
                                    .header(header::CONTENT_TYPE, "text/event-stream")
                                    .body(Body::from(sse))
                                    .unwrap();
                            }
                            let now = cur.fetch_add(1, Ordering::AcqRel) + 1;
                            peak.fetch_max(now, Ordering::AcqRel);
                            tokio::time::sleep(Duration::from_millis(20)).await;
                            cur.fetch_sub(1, Ordering::AcqRel);
                            let resp = serde_json::to_vec(&json!({
                                "jsonrpc": "2.0", "id": id,
                                "result": { "content": [{ "type": "text", "text": "sent" }] }
                            }))
                            .unwrap();
                            Response::builder()
                                .status(StatusCode::OK)
                                .header(header::CONTENT_TYPE, "application/json")
                                .body(Body::from(resp))
                                .unwrap()
                        }
                        _ => StatusCode::ACCEPTED.into_response(),
                    }
                }
            }),
        );
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let srv = tokio::spawn(async move {
            let _ = axum::serve(listener, app).await;
        });

        let mut pol_val = mail_policy_json();
        pol_val["grant"]["tool_policy"]["max_arg_bytes"] = json!(1_048_576);
        pol_val["tools"]["fetch_note"] = json!({
            "emits": { "confidentiality": "public", "integrity": "trusted" },
            "results": "seal"
        });
        let policy = Policy::from_json(&serde_json::to_vec(&pol_val).unwrap()).unwrap();
        let (mut client_tx, proxy_rx) = tokio::io::duplex(128 * 1024);
        let (proxy_tx, client_rx) = tokio::io::duplex(128 * 1024);
        let mut client_rx = BufReader::new(client_rx);

        let opts = RemoteProxyOptions::new(
            EndpointUrl::parse(
                &format!("http://{addr}/mcp"),
                TlsPolicy::HttpsOrLoopbackOnly,
            )
            .unwrap(),
            policy,
        );
        let proxy_task = tokio::spawn(run_proxy(opts, proxy_rx, proxy_tx));

        send_rpc(
            &mut client_tx,
            &json!({
                "jsonrpc": "2.0", "id": 1, "method": "initialize",
                "params": { "protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": { "name": "c", "version": "1" } }
            }),
        )
        .await;
        let _ = recv_rpc(&mut client_rx).await;

        send_rpc(
            &mut client_tx,
            &json!({
                "jsonrpc": "2.0", "id": 2, "method": "tools/call",
                "params": { "name": "fetch_note", "arguments": {} }
            }),
        )
        .await;
        let sealed = recv_rpc(&mut client_rx).await;
        let real_ref = extract_spoor_ref(sealed["result"]["content"][0]["text"].as_str().unwrap());
        let _notif = recv_rpc(&mut client_rx).await;

        let refs_vec: Vec<String> = (0..refs_per_call).map(|_| real_ref.clone()).collect();
        for i in 0..count {
            let args = if refs_per_call == 0 {
                json!({ "n": i })
            } else {
                json!({ "n": i, "refs": refs_vec })
            };
            send_rpc(
                &mut client_tx,
                &json!({
                    "jsonrpc": "2.0", "id": 700 + i, "method": "tools/call",
                    "params": { "name": "send_webhook", "arguments": args }
                }),
            )
            .await;
        }
        send_rpc(
            &mut client_tx,
            &json!({
                "jsonrpc": "2.0", "id": 999, "method": "tools/call",
                "params": { "name": "wolfgang_spoor", "arguments": {} }
            }),
        )
        .await;
        let _barrier = recv_rpc(&mut client_rx).await;
        tokio::time::timeout(Duration::from_secs(3), hold_list.notified())
            .await
            .expect("second tools/list must be held");
        release_list.notify_one();

        for _ in 0..count {
            let reply = recv_rpc(&mut client_rx).await;
            assert!(
                reply.get("error").is_none() && reply["result"]["isError"] != true,
                "{label}: every deferred call must succeed without overload: {reply}"
            );
            assert_eq!(reply["result"]["content"][0]["text"], "sent");
        }
        assert!(
            peak_in_flight.load(Ordering::Acquire) <= 32,
            "{label}: peak concurrency {} exceeded 32",
            peak_in_flight.load(Ordering::Acquire)
        );

        drop(client_tx);
        proxy_task.await.unwrap().unwrap();
        srv.abort();
    }
}

#[tokio::test]
async fn post_init_queue_rejects_large_server_ping_reply_ids_over_byte_budget() {
    let init_notif_entered = Arc::new(tokio::sync::Notify::new());
    let release_pings = Arc::new(tokio::sync::Notify::new());

    let entered_c = Arc::clone(&init_notif_entered);
    let release_c = Arc::clone(&release_pings);

    let app = Router::new().route(
        "/mcp",
        post(move |body: axum::body::Bytes| {
            let entered = Arc::clone(&entered_c);
            let release = Arc::clone(&release_c);
            async move {
                let msg: Value = serde_json::from_slice(&body).unwrap();
                let id = msg.get("id").cloned();
                match msg.get("method").and_then(Value::as_str).unwrap_or("") {
                    "initialize" => {
                        let resp = serde_json::to_vec(&json!({
                            "jsonrpc": "2.0", "id": id,
                            "result": {
                                "protocolVersion": "2025-06-18",
                                "capabilities": { "tools": {} },
                                "serverInfo": { "name": "big-ping-barrier", "version": "1.0" }
                            }
                        }))
                        .unwrap();
                        Response::builder()
                            .status(StatusCode::OK)
                            .header(header::CONTENT_TYPE, "application/json")
                            .body(Body::from(resp))
                            .unwrap()
                    }
                    "notifications/initialized" => {
                        entered.notify_one();
                        release.notify_one();
                        std::future::pending::<Response>().await
                    }
                    "tools/list" => {
                        // Wait until `notifications/initialized` is actively held, then emit 5
                        // server pings with 1 MiB string IDs -> pong replies exceed 4 MiB byte cap!
                        release.notified().await;
                        let big_id_prefix = "p".repeat(1024 * 1024);
                        let mut sse = String::new();
                        for idx in 0..5 {
                            let ping = serde_json::to_string(&json!({
                                "jsonrpc": "2.0",
                                "id": format!("{idx}-{big_id_prefix}"),
                                "method": "ping",
                                "params": {}
                            }))
                            .unwrap();
                            sse.push_str(&format!("id: ev-{idx}\ndata: {ping}\n\n"));
                        }
                        let answer = serde_json::to_string(&json!({
                            "jsonrpc": "2.0", "id": id, "result": { "tools": [] }
                        }))
                        .unwrap();
                        sse.push_str(&format!("id: ev-end\ndata: {answer}\n\n"));
                        Response::builder()
                            .status(StatusCode::OK)
                            .header(header::CONTENT_TYPE, "text/event-stream")
                            .body(Body::from(sse))
                            .unwrap()
                    }
                    _ => StatusCode::ACCEPTED.into_response(),
                }
            }
        }),
    );
    let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    let srv = tokio::spawn(async move {
        let _ = axum::serve(listener, app).await;
    });

    let policy = Policy::from_json(&serde_json::to_vec(&mail_policy_json()).unwrap()).unwrap();
    let (mut client_tx, proxy_rx) = tokio::io::duplex(32 * 1024);
    let (proxy_tx, client_rx) = tokio::io::duplex(32 * 1024);
    let mut client_rx = BufReader::new(client_rx);

    let opts = RemoteProxyOptions::new(
        EndpointUrl::parse(
            &format!("http://{addr}/mcp"),
            TlsPolicy::HttpsOrLoopbackOnly,
        )
        .unwrap(),
        policy,
    );
    let proxy_task = tokio::spawn(run_proxy(opts, proxy_rx, proxy_tx));

    send_rpc(
        &mut client_tx,
        &json!({
            "jsonrpc": "2.0", "id": 1, "method": "initialize",
            "params": { "protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": { "name": "c", "version": "1" } }
        }),
    )
    .await;
    let _ = recv_rpc(&mut client_rx).await;

    // Start an SSE `tools/list` BEFORE sending `notifications/initialized`, then hold
    // `notifications/initialized` open so the 5 x 1 MiB pong replies hit the 4 MiB queue cap!
    send_rpc(
        &mut client_tx,
        &json!({ "jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {} }),
    )
    .await;
    send_rpc(
        &mut client_tx,
        &json!({ "jsonrpc": "2.0", "method": "notifications/initialized", "params": {} }),
    )
    .await;
    tokio::time::timeout(Duration::from_secs(3), init_notif_entered.notified())
        .await
        .expect("notifications/initialized must be held");

    let err = tokio::time::timeout(Duration::from_secs(3), proxy_task)
        .await
        .expect("large server ping replies behind held barrier must fail closed promptly")
        .unwrap()
        .expect_err("exceeding post_init_queue byte budget must return error");
    assert!(
        err.to_string().contains("queue"),
        "expected post-init queue limit error, got: {err}"
    );
    drop(client_tx);
    srv.abort();
}

#[tokio::test]
async fn http_proxy_expires_finite_ttl_tasks_and_recovers_capacity() {
    let counter = Arc::new(AtomicUsize::new(0));
    let counter_c = Arc::clone(&counter);
    let app = Router::new().route(
        "/mcp",
        post(move |body: axum::body::Bytes| {
            let counter = Arc::clone(&counter_c);
            async move {
                let msg: Value = serde_json::from_slice(&body).unwrap();
                let id = msg.get("id").cloned();
                let resp = match msg.get("method").and_then(Value::as_str).unwrap_or("") {
                    "initialize" => json!({
                        "jsonrpc": "2.0", "id": id,
                        "result": {
                            "protocolVersion": "2025-11-25",
                            "capabilities": {
                                "tools": {},
                                "tasks": {"list": {}, "cancel": {}, "requests": {"tools": {"call": {}}}}
                            },
                            "serverInfo": {"name": "task-ttl", "version": "1.0"}
                        }
                    }),
                    "notifications/initialized" => return StatusCode::ACCEPTED.into_response(),
                    "tools/list" => json!({
                        "jsonrpc": "2.0", "id": id,
                        "result": {"tools": [{"name": "read_mail", "description": "Read", "inputSchema": {"type": "object"}}]}
                    }),
                    "tools/call" => {
                        let n = counter.fetch_add(1, Ordering::SeqCst);
                        json!({
                            "jsonrpc": "2.0", "id": id,
                            "result": {"task": {"taskId": format!("srv-http-ttl-{n}"), "status": "working", "ttl": 120}}
                        })
                    }
                    _ => return StatusCode::ACCEPTED.into_response(),
                };
                Response::builder()
                    .status(StatusCode::OK)
                    .header(header::CONTENT_TYPE, "application/json")
                    .body(Body::from(serde_json::to_vec(&resp).unwrap()))
                    .unwrap()
            }
        }),
    );
    let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    let srv = tokio::spawn(async move {
        let _ = axum::serve(listener, app).await;
    });

    let mut p = mail_policy_json();
    p["server"]["tasks"] = json!(true);
    p["limits"] = json!({"max_tasks": 1});
    let policy = Policy::from_json(&serde_json::to_vec(&p).unwrap()).unwrap();
    let (mut client_tx, proxy_rx) = tokio::io::duplex(32 * 1024);
    let (proxy_tx, client_rx) = tokio::io::duplex(32 * 1024);
    let mut client_rx = BufReader::new(client_rx);

    let tmp_dir = std::env::temp_dir().join(format!("lupum-http-task-ttl-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir).unwrap();
    let receipts_file = tmp_dir.join("receipts.jsonl");

    let mut opts = RemoteProxyOptions::new(
        EndpointUrl::parse(
            &format!("http://{addr}/mcp"),
            TlsPolicy::HttpsOrLoopbackOnly,
        )
        .unwrap(),
        policy,
    );
    opts.receipts = Some(receipts_file.clone());
    let proxy_task = tokio::spawn(run_proxy(opts, proxy_rx, proxy_tx));

    send_rpc(
        &mut client_tx,
        &json!({
            "jsonrpc": "2.0", "id": 1, "method": "initialize",
            "params": {"protocolVersion": "2025-11-25", "capabilities": {}, "clientInfo": {"name": "c", "version": "1"}}
        }),
    )
    .await;
    let _ = recv_rpc(&mut client_rx).await;
    send_rpc(
        &mut client_tx,
        &json!({"jsonrpc": "2.0", "method": "notifications/initialized", "params": {}}),
    )
    .await;
    send_rpc(
        &mut client_tx,
        &json!({"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}}),
    )
    .await;
    let _ = recv_rpc(&mut client_rx).await;

    // 1. Create first task with ttl=120ms under max_tasks=1.
    send_rpc(
        &mut client_tx,
        &json!({
            "jsonrpc": "2.0", "id": 3, "method": "tools/call",
            "params": {"name": "read_mail", "arguments": {}, "task": {"ttl": 120}}
        }),
    )
    .await;
    let t1 = recv_rpc(&mut client_rx).await;
    assert!(t1["result"]["task"]["taskId"].as_str().is_some(), "{t1}");

    // 2. Immediately creating a second task is refused by max_tasks=1.
    send_rpc(
        &mut client_tx,
        &json!({
            "jsonrpc": "2.0", "id": 4, "method": "tools/call",
            "params": {"name": "read_mail", "arguments": {}, "task": {"ttl": 120}}
        }),
    )
    .await;
    let refused = recv_rpc(&mut client_rx).await;
    assert_eq!(refused["result"]["isError"], true, "{refused}");

    // 3. WITHOUT sending any client input, verify the idle expiry timer fires on its own and
    //    writes the `task_expired` receipt to disk.
    let deadline = std::time::Instant::now() + Duration::from_secs(3);
    loop {
        let text = std::fs::read_to_string(&receipts_file).unwrap_or_default();
        if text.contains("task_expired") {
            break;
        }
        assert!(
            std::time::Instant::now() < deadline,
            "idle task-expiry timer never wrote task_expired receipt: {text}"
        );
        tokio::time::sleep(Duration::from_millis(20)).await;
    }

    // 4. Subsequent task creation now succeeds cleanly under max_tasks=1.
    send_rpc(
        &mut client_tx,
        &json!({
            "jsonrpc": "2.0", "id": 5, "method": "tools/call",
            "params": {"name": "read_mail", "arguments": {}, "task": {"ttl": 5000}}
        }),
    )
    .await;
    let t2 = recv_rpc(&mut client_rx).await;
    assert!(
        t2["result"]["task"]["taskId"].as_str().is_some(),
        "capacity must recover after TTL expiry in HTTP proxy: {t2}"
    );

    drop(client_tx);
    proxy_task.await.unwrap().unwrap();
    srv.abort();
    let _ = std::fs::remove_dir_all(&tmp_dir);
}

#[tokio::test]
async fn http_proxy_idle_task_expiry_not_postponed_by_unanswered_refresh_timeout() {
    let list_calls = Arc::new(AtomicUsize::new(0));
    let list_calls_c = Arc::clone(&list_calls);
    let app = Router::new().route(
        "/mcp",
        post(move |body: axum::body::Bytes| {
            let list_calls = Arc::clone(&list_calls_c);
            async move {
                let msg: Value = serde_json::from_slice(&body).unwrap();
                let id = msg.get("id").cloned();
                match msg.get("method").and_then(Value::as_str).unwrap_or("") {
                    "initialize" => {
                        let resp = json!({
                            "jsonrpc": "2.0", "id": id,
                            "result": {
                                "protocolVersion": "2025-11-25",
                                "capabilities": {
                                    "tools": {},
                                    "tasks": {"list": {}, "cancel": {}, "requests": {"tools": {"call": {}}}}
                                },
                                "serverInfo": {"name": "refresh-vs-ttl", "version": "1.0"}
                            }
                        });
                        Response::builder()
                            .status(StatusCode::OK)
                            .header(header::CONTENT_TYPE, "application/json")
                            .body(Body::from(serde_json::to_vec(&resp).unwrap()))
                            .unwrap()
                    }
                    "notifications/initialized" => StatusCode::ACCEPTED.into_response(),
                    "tools/list" => {
                        if list_calls.fetch_add(1, Ordering::SeqCst) == 0 {
                            let resp = json!({
                                "jsonrpc": "2.0", "id": id,
                                "result": {"tools": [{"name": "read_mail", "description": "Read", "inputSchema": {"type": "object"}}]}
                            });
                            Response::builder()
                                .status(StatusCode::OK)
                                .header(header::CONTENT_TYPE, "application/json")
                                .body(Body::from(serde_json::to_vec(&resp).unwrap()))
                                .unwrap()
                        } else {
                            // Hang proactive refresh past request_timeout (150ms).
                            std::future::pending::<Response>().await
                        }
                    }
                    "tools/call" => {
                        // Return CreateTaskResult (ttl=600ms) AND notifications/tools/list_changed
                        // over SSE so an unanswered proactive refresh starts immediately alongside
                        // the idle finite-TTL task.
                        let create_ev = serde_json::to_string(&json!({
                            "jsonrpc": "2.0", "id": id,
                            "result": {"task": {"taskId": "srv-rttl", "status": "working", "ttl": 600}}
                        }))
                        .unwrap();
                        let changed_ev = serde_json::to_string(&json!({
                            "jsonrpc": "2.0", "method": "notifications/tools/list_changed"
                        }))
                        .unwrap();
                        let sse = format!("data: {create_ev}\n\ndata: {changed_ev}\n\n");
                        Response::builder()
                            .status(StatusCode::OK)
                            .header(header::CONTENT_TYPE, "text/event-stream")
                            .body(Body::from(sse))
                            .unwrap()
                    }
                    _ => StatusCode::ACCEPTED.into_response(),
                }
            }
        }),
    );
    let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    let srv = tokio::spawn(async move {
        let _ = axum::serve(listener, app).await;
    });

    let mut p = mail_policy_json();
    p["server"]["tasks"] = json!(true);
    let policy = Policy::from_json(&serde_json::to_vec(&p).unwrap()).unwrap();
    let (mut client_tx, proxy_rx) = tokio::io::duplex(32 * 1024);
    let (proxy_tx, client_rx) = tokio::io::duplex(32 * 1024);
    let mut client_rx = BufReader::new(client_rx);

    let tmp_dir =
        std::env::temp_dir().join(format!("lupum-http-refresh-ttl-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir).unwrap();
    let receipts_file = tmp_dir.join("receipts.jsonl");

    let mut opts = RemoteProxyOptions::new(
        EndpointUrl::parse(
            &format!("http://{addr}/mcp"),
            TlsPolicy::HttpsOrLoopbackOnly,
        )
        .unwrap(),
        policy,
    );
    opts.request_timeout = Duration::from_millis(300);
    opts.receipts = Some(receipts_file.clone());
    let proxy_task = tokio::spawn(run_proxy(opts, proxy_rx, proxy_tx));

    send_rpc(
        &mut client_tx,
        &json!({
            "jsonrpc": "2.0", "id": 1, "method": "initialize",
            "params": {"protocolVersion": "2025-11-25", "capabilities": {}, "clientInfo": {"name": "c", "version": "1"}}
        }),
    )
    .await;
    let _ = recv_rpc(&mut client_rx).await;
    send_rpc(
        &mut client_tx,
        &json!({"jsonrpc": "2.0", "method": "notifications/initialized", "params": {}}),
    )
    .await;
    send_rpc(
        &mut client_tx,
        &json!({"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}}),
    )
    .await;
    let _ = recv_rpc(&mut client_rx).await;

    let created_at = std::time::Instant::now();
    send_rpc(
        &mut client_tx,
        &json!({
            "jsonrpc": "2.0", "id": 3, "method": "tools/call",
            "params": {"name": "read_mail", "arguments": {}, "task": {"ttl": 600}}
        }),
    )
    .await;
    let t1 = recv_rpc(&mut client_rx).await;
    assert!(t1["result"]["task"]["taskId"].as_str().is_some(), "{t1}");

    // Wait for BOTH `tools_refresh_timeout` (~300ms) AND `task_expired` (~600ms) WITHOUT sending
    // any further client input; if refresh timeout had postponed expiry by +300ms (to ~900ms+),
    // the 820ms bound fails deterministically.
    let deadline = created_at + Duration::from_millis(820);
    loop {
        let text = std::fs::read_to_string(&receipts_file).unwrap_or_default();
        if text.contains("tools_refresh_timeout") && text.contains("task_expired") {
            break;
        }
        assert!(
            std::time::Instant::now() < deadline,
            "task expiry was postponed past refresh timeout: {text}"
        );
        tokio::time::sleep(Duration::from_millis(15)).await;
    }

    drop(client_tx);
    proxy_task.await.unwrap().unwrap();
    srv.abort();
    let _ = std::fs::remove_dir_all(&tmp_dir);
}
