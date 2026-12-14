//! Bounded HTTP/1.1 + SSE client connecting `lupi` to a live `lupum` gateway.

use std::fmt;
use std::time::Duration;

use bytes::Bytes;
use http::header::{ACCEPT, CONTENT_TYPE};
use http::{Method, Request, StatusCode, Uri};
use http_body_util::{BodyExt, Full, Limited};
use hyper_util::client::legacy::Client;
use hyper_util::client::legacy::connect::HttpConnector;
use hyper_util::rt::TokioExecutor;
use serde_json::{Value, json};
use tokio::sync::mpsc;

use crate::state::{EpisodesEnvelope, MetricsView, StreamLine, summarize_sse_payload};

/// Maximum JSON response bytes accepted by `lupi` from a gateway endpoint (2 MiB).
pub const MAX_CLIENT_BODY_BYTES: usize = 2 * 1024 * 1024;
/// Maximum buffered bytes for a single unfinished SSE line before disconnecting (64 KiB).
pub const MAX_SSE_LINE_BYTES: usize = 64 * 1024;

/// Typed client transport errors.
#[derive(Debug)]
pub enum ClientError {
    /// Invalid or non-HTTP gateway base URL.
    InvalidUrl(String),
    /// Network or timeout failure reaching `lupum`.
    Transport(String),
    /// Gateway returned a non-2xx HTTP status.
    HttpStatus {
        /// Returned HTTP status code.
        status: StatusCode,
        /// Redacted body excerpt.
        detail: String,
    },
    /// JSON decoding error.
    Decode(serde_json::Error),
}

impl fmt::Display for ClientError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidUrl(msg) => write!(f, "invalid gateway url: {msg}"),
            Self::Transport(msg) => write!(f, "gateway transport error: {msg}"),
            Self::HttpStatus { status, detail } => {
                write!(f, "gateway returned HTTP {status}: {detail}")
            }
            Self::Decode(err) => write!(f, "failed to decode gateway JSON: {err}"),
        }
    }
}

impl std::error::Error for ClientError {}

/// Async HTTP/1.1 client for querying and controlling a `lupum` gateway.
#[derive(Clone)]
pub struct LuposClient {
    base_url: String,
    timeout: Duration,
    client: Client<HttpConnector, Full<Bytes>>,
}

impl LuposClient {
    /// Validates `base_url` (`http://<host>:<port>`) and creates a client.
    pub fn new(base_url: impl Into<String>, timeout: Duration) -> Result<Self, ClientError> {
        let trimmed = base_url.into().trim_end_matches('/').to_owned();
        let parsed: Uri = trimmed
            .parse()
            .map_err(|e| ClientError::InvalidUrl(format!("{e}")))?;
        if parsed.scheme_str() != Some("http")
            || parsed.authority().is_none()
            || parsed.query().is_some()
            || (!parsed.path().is_empty() && parsed.path() != "/")
        {
            return Err(ClientError::InvalidUrl(
                "lupi expects an http://<host>:<port> gateway base URL without path or query"
                    .into(),
            ));
        }
        if timeout.is_zero() {
            return Err(ClientError::InvalidUrl(
                "lupi timeout must be non-zero".into(),
            ));
        }
        let client = Client::builder(TokioExecutor::new()).build_http();
        Ok(Self {
            base_url: trimmed,
            timeout,
            client,
        })
    }

    /// Returns the normalized base URL.
    pub fn base_url(&self) -> &str {
        &self.base_url
    }

    /// Fetches `GET /v1/metrics`.
    pub async fn fetch_metrics(&self) -> Result<MetricsView, ClientError> {
        let bytes = self.get_bytes("/v1/metrics").await?;
        serde_json::from_slice(&bytes).map_err(ClientError::Decode)
    }

    /// Fetches `GET /v1/episodes?limit=<limit>`.
    pub async fn fetch_episodes(&self, limit: usize) -> Result<EpisodesEnvelope, ClientError> {
        let bytes = self
            .get_bytes(&format!("/v1/episodes?limit={limit}"))
            .await?;
        serde_json::from_slice(&bytes).map_err(ClientError::Decode)
    }

    /// Sends a single normalized prompt via `POST /v1/messages`.
    pub async fn send_message(
        &self,
        session_id: u64,
        request_id: u64,
        prompt: &str,
        route_hint: Option<&str>,
        task_group: Option<&str>,
    ) -> Result<Value, ClientError> {
        let body = json!({
            "session_id": session_id,
            "request_id": request_id,
            "route_hint": route_hint,
            "task_group": task_group,
            "messages": [{"role": "user", "content": prompt}],
        });
        self.post_json("/v1/messages", &body).await
    }

    /// Launches a `loopem` closed-loop autopilot run via `POST /v1/autopilot/runs`.
    pub async fn run_autopilot(
        &self,
        session_id: u64,
        first_request_id: u64,
        goal: &str,
        max_turns: u32,
    ) -> Result<Value, ClientError> {
        let body = json!({
            "session_id": session_id,
            "first_request_id": first_request_id,
            "goal": goal,
            "max_turns": max_turns,
        });
        self.post_json("/v1/autopilot/runs", &body).await
    }

    /// Invokes `POST /v1/optimizer/evaluate` (optionally applying approved updates).
    pub async fn evaluate_optimizer(&self, apply: bool) -> Result<Value, ClientError> {
        self.post_json("/v1/optimizer/evaluate", &json!({"apply": apply}))
            .await
    }

    /// Queries durable log records via `GET /v1/log?from=<from>&limit=<limit>`.
    pub async fn fetch_log_range(&self, from: u64, limit: usize) -> Result<Value, ClientError> {
        let bytes = self
            .get_bytes(&format!("/v1/log?from={from}&limit={limit}"))
            .await?;
        serde_json::from_slice(&bytes).map_err(ClientError::Decode)
    }

    /// Requests checkpoint-validated storage compaction via `POST /v1/storage/compact`.
    pub async fn compact_storage(&self, up_to_offset: u64) -> Result<Value, ClientError> {
        self.post_json(
            "/v1/storage/compact",
            &json!({"up_to_offset": up_to_offset}),
        )
        .await
    }

    /// Connects to `GET /v1/stream` and forwards parsed SSE events onto `tx` until closed or dropped.
    pub async fn stream_events(&self, tx: mpsc::Sender<StreamLine>) -> Result<(), ClientError> {
        let uri: Uri = format!("{}/v1/stream", self.base_url)
            .parse()
            .map_err(|e| ClientError::InvalidUrl(format!("{e}")))?;
        let req = Request::builder()
            .method(Method::GET)
            .uri(uri)
            .header(ACCEPT, "text/event-stream")
            .body(Full::new(Bytes::new()))
            .map_err(|e| ClientError::Transport(e.to_string()))?;

        let resp = tokio::time::timeout(self.timeout, self.client.request(req))
            .await
            .map_err(|_| ClientError::Transport("timed out connecting to /v1/stream".into()))?
            .map_err(|e| ClientError::Transport(e.to_string()))?;
        if !resp.status().is_success() {
            return Err(ClientError::HttpStatus {
                status: resp.status(),
                detail: "failed to open SSE stream".into(),
            });
        }

        let mut body = resp.into_body();
        let mut pending: Vec<u8> = Vec::new();
        let mut current_event = "message".to_owned();
        let mut data_lines: Vec<String> = Vec::new();
        let mut data_bytes: usize = 0;
        while let Some(frame_res) = body.frame().await {
            let frame = frame_res.map_err(|e| ClientError::Transport(e.to_string()))?;
            let Ok(chunk) = frame.into_data() else {
                continue;
            };
            let mut slice = chunk.as_ref();
            while !slice.is_empty() {
                if let Some(nl) = slice.iter().position(|&b| b == b'\n') {
                    let prefix = &slice[..nl];
                    if pending.len().saturating_add(prefix.len()) > MAX_SSE_LINE_BYTES {
                        return Err(ClientError::Transport(
                            "SSE stream line exceeded maximum buffer limit".into(),
                        ));
                    }
                    pending.extend_from_slice(prefix);
                    let trimmed = pending.strip_suffix(b"\r").unwrap_or(&pending);
                    let raw_line = String::from_utf8_lossy(trimmed);
                    if let Some(ev) = raw_line.strip_prefix("event:") {
                        current_event = ev.trim().to_owned();
                    } else if let Some(data) = raw_line.strip_prefix("data:") {
                        let piece = data.strip_prefix(' ').unwrap_or(data);
                        data_bytes = data_bytes.saturating_add(piece.len()).saturating_add(1);
                        if data_bytes > MAX_SSE_LINE_BYTES {
                            return Err(ClientError::Transport(
                                "SSE event data exceeded maximum buffer limit".into(),
                            ));
                        }
                        data_lines.push(piece.to_owned());
                    } else if raw_line.is_empty() {
                        if !data_lines.is_empty() {
                            let joined = data_lines.join("\n");
                            let line = summarize_sse_payload(&current_event, joined.trim());
                            data_lines.clear();
                            data_bytes = 0;
                            if tx.send(line).await.is_err() {
                                return Ok(());
                            }
                        }
                        current_event = "message".to_owned();
                    }
                    pending.clear();
                    slice = &slice[nl + 1..];
                } else {
                    if pending.len().saturating_add(slice.len()) > MAX_SSE_LINE_BYTES {
                        return Err(ClientError::Transport(
                            "SSE stream line exceeded maximum buffer limit".into(),
                        ));
                    }
                    pending.extend_from_slice(slice);
                    break;
                }
            }
        }
        if !data_lines.is_empty() {
            let joined = data_lines.join("\n");
            let line = summarize_sse_payload(&current_event, joined.trim());
            let _ = tx.send(line).await;
        }
        Ok(())
    }

    async fn get_bytes(&self, path: &str) -> Result<Bytes, ClientError> {
        let uri: Uri = format!("{}{}", self.base_url, path)
            .parse()
            .map_err(|e| ClientError::InvalidUrl(format!("{e}")))?;
        let req = Request::builder()
            .method(Method::GET)
            .uri(uri)
            .body(Full::new(Bytes::new()))
            .map_err(|e| ClientError::Transport(e.to_string()))?;
        self.send_bounded(req).await
    }

    async fn post_json(&self, path: &str, payload: &Value) -> Result<Value, ClientError> {
        let uri: Uri = format!("{}{}", self.base_url, path)
            .parse()
            .map_err(|e| ClientError::InvalidUrl(format!("{e}")))?;
        let bytes = serde_json::to_vec(payload).map_err(ClientError::Decode)?;
        let req = Request::builder()
            .method(Method::POST)
            .uri(uri)
            .header(CONTENT_TYPE, "application/json")
            .body(Full::new(Bytes::from(bytes)))
            .map_err(|e| ClientError::Transport(e.to_string()))?;
        let resp_bytes = self.send_bounded(req).await?;
        serde_json::from_slice(&resp_bytes).map_err(ClientError::Decode)
    }

    async fn send_bounded(&self, req: Request<Full<Bytes>>) -> Result<Bytes, ClientError> {
        let deadline = tokio::time::Instant::now() + self.timeout;
        let resp = tokio::time::timeout_at(deadline, self.client.request(req))
            .await
            .map_err(|_| ClientError::Transport("gateway request timed out".into()))?
            .map_err(|e| ClientError::Transport(e.to_string()))?;
        let status = resp.status();
        let limited = Limited::new(resp.into_body(), MAX_CLIENT_BODY_BYTES);
        let collected = tokio::time::timeout_at(deadline, limited.collect())
            .await
            .map_err(|_| ClientError::Transport("timed out reading gateway body".into()))?
            .map_err(|e| ClientError::Transport(format!("body read error: {e}")))?;
        let bytes = collected.to_bytes();
        if !status.is_success() {
            let detail = String::from_utf8_lossy(&bytes).chars().take(256).collect();
            return Err(ClientError::HttpStatus { status, detail });
        }
        Ok(bytes)
    }
}
