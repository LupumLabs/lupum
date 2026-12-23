//! Streamable HTTP remote MCP proxy and pin runner powered by [`wolfgang_mcp`].
//!
//! Bridges a newline-delimited stdio MCP client (or any `AsyncRead`/`AsyncWrite` stream) to a
//! remote MCP Streamable HTTP server through [`wolfgang_mcp::firewall::Firewall`] and
//! [`wolfgang_mcp::streamable_http::StreamableHttpSession`].
//!
//! Invariants:
//! - Redirects are disabled both at the HTTP client (`reqwest::redirect::Policy::none()`) and in
//!   [`StreamableHttpSession::begin_response`], so bearer credentials and payloads never cross
//!   origins.
//! - Blocking ledger and receipt-log persistence runs on a dedicated OS thread with bounded
//!   deadlines so a contended sidecar lock never stalls Tokio worker threads, HTTP timeouts, or
//!   cancellation.
//! - Every `Effects::commit()` trail rise (including error and transport-failure settlements) is
//!   persisted to the shared ledger before any `Effects::to_client` frame is enqueued; ledger
//!   failure fails closed without revealing content.
//! - Deferred calls drain completely across expansion batches with a fresh ledger catch-up before
//!   every step; proactive `tools/list` refreshes share one overall deadline per active refresh
//!   chain via [`Firewall::active_refresh_chain`] and [`Firewall::on_refresh_timeout`].
//! - `notifications/initialized` acts as a strict ordering barrier so subsequent traffic cannot
//!   overtake initialization, and its failure fails the session closed.
//! - Client output is bounded in both frame count and aggregate bytes with bounded write progress;
//!   dropping the `run_proxy` future cancels and aborts every supervised background task.

pub use wolfgang_mcp;

mod outbox;
mod persistence;

use std::{
    collections::{BTreeSet, HashMap, VecDeque},
    fmt,
    fs::File,
    hash::{BuildHasher, Hasher},
    io::{self, Read as _},
    path::PathBuf,
    sync::{
        Arc,
        atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering},
    },
    time::{Duration, Instant},
};

use reqwest::header::{HeaderMap, HeaderName as ReqHeaderName, HeaderValue as ReqHeaderValue};
use serde_json::{Value, json};
use sha2::{Digest as _, Sha256};
use tokio::{
    io::{AsyncBufReadExt, AsyncRead, AsyncWrite, BufReader},
    sync::{Mutex, Notify, OwnedSemaphorePermit, Semaphore, watch},
    task::AbortHandle,
};
use wolfgang_mcp::{
    firewall::{Effects, Firewall, KNOWN_VERSIONS},
    frame::{Frame, FrameKind, FrameLimits, RequestId},
    ledger::TAMPERED,
    policy::Policy,
    roster::definition_digest,
    runtime::Survey,
    streamable_http::{
        EndpointUrl, HeaderName, HeaderValue, HttpLimits, HttpMethod, HttpResponseHead,
        HttpTransportError, PreparedHttpRequest, ResponseReader, StreamableHttpSession,
    },
};

use outbox::{ClientOutbox, OutboxPushError, run_writer_loop};
pub use outbox::{
    DEFAULT_CLIENT_WRITE_TIMEOUT, DEFAULT_OUTBOX_MAX_BYTES, DEFAULT_OUTBOX_MAX_FRAMES,
};
use persistence::PersistenceClient;

/// Default timeout for one remote HTTP request, SSE exchange, or proactive refresh chain.
pub const DEFAULT_REQUEST_TIMEOUT: Duration = Duration::from_secs(60);
/// Default TCP + TLS connect timeout for remote MCP endpoints.
pub const DEFAULT_CONNECT_TIMEOUT: Duration = Duration::from_secs(10);
/// Default timeout for best-effort `DELETE` session cleanup on shutdown.
pub const DEFAULT_SHUTDOWN_DELETE_TIMEOUT: Duration = Duration::from_secs(2);
/// Upper bound accepted for CLI timeout flags (1 hour).
pub const MAX_TIMEOUT_SECS: u64 = 3600;
/// Maximum `tools/list` pages fetched during [`pin_remote`].
pub const MAX_PIN_PAGES: usize = 64;
/// Maximum total retained bytes across all surveyed tool definitions and instructions (4 MiB).
pub const MAX_SURVEY_TOTAL_BYTES: usize = 4 * 1024 * 1024;
/// Maximum total tool definitions retained by [`pin_remote`].
pub const MAX_SURVEY_TOOLS: usize = 4096;
/// Maximum salvage head bytes retained when a client sends an oversized stdio line.
const MAX_SALVAGE_HEAD_BYTES: usize = 64 * 1024;
/// Maximum outbound jobs buffered behind an in-flight `notifications/initialized` barrier.
const MAX_POST_INIT_QUEUE_ITEMS: usize = 64;
/// Maximum aggregate retained bytes buffered behind `notifications/initialized` (4 MiB).
const MAX_POST_INIT_QUEUE_BYTES: usize = 4 * 1024 * 1024;
/// Maximum concurrent in-flight HTTP exchanges per proxy (caps resident prepared request bodies
/// independently of substituted sealed-content sizes).
const MAX_CONCURRENT_HTTP_EXCHANGES: usize = 32;

/// Shared-session ledger backend configuration for [`RemoteProxyOptions`].
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub enum RemoteLedgerConfig {
    /// Standalone single-wrapper session without cross-wrapper ledger sharing.
    #[default]
    None,
    /// Hash-chained append-only ledger directory (`--ledger <dir> --session <id>`).
    FileDir {
        /// Directory holding `<session>.spoor.jsonl`.
        dir: PathBuf,
        /// Validated session identifier.
        session: String,
    },
    /// Isolated Unix-socket ledger daemon (`--ledger-socket <path> --session <id>`).
    Socket {
        /// Path to the daemon's Unix domain socket.
        path: PathBuf,
        /// Validated session identifier.
        session: String,
    },
}

/// Configuration for [`run_proxy`] and [`run_proxy_stdio`].
///
/// `Debug` prints only the endpoint origin, header count, timeouts, and boolean feature flags so
/// URL query parameters and `Authorization` headers never leak into logs.
pub struct RemoteProxyOptions {
    /// Validated remote MCP Streamable HTTP endpoint URL.
    pub endpoint: EndpointUrl,
    /// Compiled `wolfgang-mcp` security policy.
    pub policy: Policy,
    /// Extra validated HTTP headers (for example `Authorization: Bearer ...`).
    pub headers: Vec<(HeaderName, HeaderValue)>,
    /// Optional cross-wrapper shared session ledger.
    pub ledger: RemoteLedgerConfig,
    /// Optional append-only hash-chained receipt log file.
    pub receipts: Option<PathBuf>,
    /// Per-HTTP-exchange and refresh-chain timeout.
    pub request_timeout: Duration,
    /// TCP/TLS connect timeout.
    pub connect_timeout: Duration,
    /// Timeout for client stdout outbox admission and frame write/flush progress.
    pub client_write_timeout: Duration,
    /// Maximum aggregate bytes queued for the client stdout writer.
    pub outbox_max_bytes: usize,
}

impl RemoteProxyOptions {
    /// Constructs options with default connect/write timeouts and outbox byte ceiling.
    pub fn new(endpoint: EndpointUrl, policy: Policy) -> Self {
        Self {
            endpoint,
            policy,
            headers: Vec::new(),
            ledger: RemoteLedgerConfig::None,
            receipts: None,
            request_timeout: DEFAULT_REQUEST_TIMEOUT,
            connect_timeout: DEFAULT_CONNECT_TIMEOUT,
            client_write_timeout: DEFAULT_CLIENT_WRITE_TIMEOUT,
            outbox_max_bytes: DEFAULT_OUTBOX_MAX_BYTES,
        }
    }
}

impl fmt::Debug for RemoteProxyOptions {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RemoteProxyOptions")
            .field("origin", &self.endpoint.origin())
            .field("header_count", &self.headers.len())
            .field(
                "has_ledger",
                &!matches!(self.ledger, RemoteLedgerConfig::None),
            )
            .field("has_receipts", &self.receipts.is_some())
            .field("request_timeout", &self.request_timeout)
            .field("connect_timeout", &self.connect_timeout)
            .field("client_write_timeout", &self.client_write_timeout)
            .field("outbox_max_bytes", &self.outbox_max_bytes)
            .finish()
    }
}

/// Configuration for [`pin_remote`].
///
/// `Debug` prints only the endpoint origin, header count, and timeouts.
pub struct RemotePinOptions {
    /// Validated remote MCP Streamable HTTP endpoint URL.
    pub endpoint: EndpointUrl,
    /// Extra validated HTTP headers (for example `Authorization: Bearer ...`).
    pub headers: Vec<(HeaderName, HeaderValue)>,
    /// Overall survey deadline.
    pub timeout: Duration,
    /// TCP/TLS connect timeout.
    pub connect_timeout: Duration,
}

impl fmt::Debug for RemotePinOptions {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RemotePinOptions")
            .field("origin", &self.endpoint.origin())
            .field("header_count", &self.headers.len())
            .field("timeout", &self.timeout)
            .field("connect_timeout", &self.connect_timeout)
            .finish()
    }
}

/// Typed, redacted error returned by [`run_proxy`], [`run_proxy_stdio`], and [`pin_remote`].
#[derive(Debug)]
pub enum RemoteMcpError {
    /// Invalid option or flag combination.
    InvalidOption(&'static str),
    /// Could not build the `reqwest` HTTP client.
    HttpClientBuild(String),
    /// Streamable HTTP protocol or validation error.
    Transport(HttpTransportError),
    /// `beowulf` / `Firewall` construction failed.
    Enforcer(String),
    /// Shared ledger open, catch-up, or commit failed.
    Ledger(String),
    /// Receipt file open, integrity check, or write failed.
    Receipts(String),
    /// Stdio or network I/O error.
    Io(io::Error),
    /// `--ledger-socket` was requested on a non-Unix target.
    UnsupportedLedgerSocket,
    /// Remote HTTP request failed or timed out during [`pin_remote`] or required notification.
    SurveyFailed(&'static str),
}

impl fmt::Display for RemoteMcpError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidOption(msg) => write!(f, "invalid remote MCP option: {msg}"),
            Self::HttpClientBuild(msg) => write!(f, "failed to build HTTP client: {msg}"),
            Self::Transport(err) => write!(f, "{err}"),
            Self::Enforcer(msg) => write!(f, "firewall policy initialization failed: {msg}"),
            Self::Ledger(msg) => write!(f, "shared ledger failed: {msg}"),
            Self::Receipts(msg) => write!(f, "receipt log failed: {msg}"),
            Self::Io(err) => write!(f, "I/O error: {err}"),
            Self::UnsupportedLedgerSocket => {
                write!(f, "--ledger-socket requires Unix domain sockets")
            }
            Self::SurveyFailed(reason) => write!(f, "remote MCP operation failed: {reason}"),
        }
    }
}

impl std::error::Error for RemoteMcpError {}

impl From<HttpTransportError> for RemoteMcpError {
    fn from(err: HttpTransportError) -> Self {
        Self::Transport(err)
    }
}

impl From<io::Error> for RemoteMcpError {
    fn from(err: io::Error) -> Self {
        Self::Io(err)
    }
}

/// Parses one `--header-env NAME=ENV_VAR` specification, reading the header value from the named
/// environment variable so bearer credentials never appear in process arguments.
pub fn parse_header_from_env(spec: &str) -> Result<(HeaderName, HeaderValue), RemoteMcpError> {
    parse_header_from_lookup(spec, |var| std::env::var(var).ok())
}

fn parse_header_from_lookup<F>(
    spec: &str,
    lookup: F,
) -> Result<(HeaderName, HeaderValue), RemoteMcpError>
where
    F: FnOnce(&str) -> Option<String>,
{
    let Some((raw_name, raw_var)) = spec.split_once('=') else {
        return Err(RemoteMcpError::InvalidOption(
            "--header-env expects NAME=ENV_VAR",
        ));
    };
    let name = HeaderName::parse_custom(raw_name.trim())?;
    let var = raw_var.trim();
    if var.is_empty() || !var.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
        return Err(RemoteMcpError::InvalidOption(
            "--header-env variable name must be ASCII alphanumeric or underscore",
        ));
    }
    let raw_val = lookup(var).ok_or(RemoteMcpError::InvalidOption(
        "environment variable referenced by --header-env is unset",
    ))?;
    let value = HeaderValue::parse(&raw_val)?;
    Ok((name, value))
}

/// Runs the Streamable HTTP MCP firewall proxy attached to this process's stdin/stdout.
pub async fn run_proxy_stdio(options: RemoteProxyOptions) -> Result<(), RemoteMcpError> {
    run_proxy(options, tokio::io::stdin(), tokio::io::stdout()).await
}

/// Runs the Streamable HTTP MCP firewall proxy over arbitrary async `reader` and `writer` streams.
pub async fn run_proxy<R, W>(
    options: RemoteProxyOptions,
    reader: R,
    writer: W,
) -> Result<(), RemoteMcpError>
where
    R: AsyncRead + Unpin,
    W: AsyncWrite + Unpin + Send + 'static,
{
    if options.request_timeout.is_zero()
        || options.connect_timeout.is_zero()
        || options.client_write_timeout.is_zero()
        || options.outbox_max_bytes == 0
    {
        return Err(RemoteMcpError::InvalidOption(
            "timeouts and outbox byte ceiling must be greater than zero",
        ));
    }
    let _ = deadline_after(options.request_timeout)?;
    let _ = deadline_after(options.connect_timeout)?;
    let _ = deadline_after(options.client_write_timeout)?;
    let client = build_http_client(&options.endpoint, options.connect_timeout)?;
    let frame_limits = options.policy.limits().frame;
    let max_in_flight = options
        .policy
        .limits()
        .max_pending
        .saturating_add(4)
        .clamp(1, MAX_CONCURRENT_HTTP_EXCHANGES);

    let mut session = StreamableHttpSession::new(options.endpoint.clone())
        .with_limits(HttpLimits::from_frame_limits(frame_limits));
    for (name, value) in options.headers {
        session.add_header(name, value)?;
    }

    let (nonce, release_seed) = generate_session_secrets();
    let mut firewall = Firewall::new(options.policy, nonce)
        .map_err(|e| RemoteMcpError::Enforcer(e.to_string()))?
        .with_release_seed(release_seed);

    let persistence =
        PersistenceClient::open(options.ledger, options.receipts, options.request_timeout).await?;
    if persistence.has_ledger() {
        let floor = firewall.policy().floor();
        let registry = firewall.policy().sources();
        let cu = persistence.ledger_append(floor, registry).await?;
        if let Some(evidence) = cu.evidence {
            let _ = firewall.absorb(evidence);
        }
    }

    let outbox = ClientOutbox::new(DEFAULT_OUTBOX_MAX_FRAMES, options.outbox_max_bytes);
    let shutting_down = Arc::new(AtomicBool::new(false));
    let (cancel_tx, mut main_cancel_rx) = watch::channel(false);
    let tasks = Arc::new(TaskRegistry::default());
    let refresh_timer = Arc::new(RefreshTimerSlot::default());
    let task_expiry_timer = Arc::new(RefreshTimerSlot::default());
    let session_start = Instant::now();

    let persistence_cancel = persistence.cancel_handle();

    // RAII guard ensures dropping/cancelling `run_proxy` aborts every supervised task immediately.
    let _guard = RunGuard {
        shutting_down: Arc::clone(&shutting_down),
        cancel_tx: cancel_tx.clone(),
        outbox: outbox.clone(),
        persistence_cancel,
        refresh_timer: Arc::clone(&refresh_timer),
        task_expiry_timer: Arc::clone(&task_expiry_timer),
        tasks: Arc::clone(&tasks),
    };

    let writer_shut = Arc::clone(&shutting_down);
    let writer_cancel = cancel_tx.clone();
    let writer_outbox = outbox.clone();
    let write_timeout = options.client_write_timeout;
    let writer_task_id = tasks.reserve();
    let tasks_for_writer = Arc::clone(&tasks);
    let writer_handle = tokio::spawn(async move {
        let _done = TaskCleanup {
            tasks: tasks_for_writer,
            id: writer_task_id,
        };
        run_writer_loop(writer_outbox, writer, write_timeout, move || {
            writer_shut.store(true, Ordering::Release);
            let _ = writer_cancel.send(true);
        })
        .await
    });
    tasks.attach(writer_task_id, writer_handle.abort_handle());

    let ctx = Arc::new(ProxyContext {
        client,
        request_timeout: options.request_timeout,
        client_write_timeout: options.client_write_timeout,
        max_in_flight,
        in_flight_permits: Arc::new(Semaphore::new(max_in_flight)),
        active_tasks: AtomicUsize::new(0),
        tasks_idle: Notify::new(),
        shutting_down,
        cancel_tx,
        refresh_timer,
        task_expiry_timer,
        session_start,
        tasks,
        outbox,
        persistence,
        core: Mutex::new(ProxyCore {
            firewall,
            session,
            refresh_chain: None,
            task_expiry_gen: 0,
            task_expiry_deadline_ms: None,
            drain_scheduled: false,
            initialized_in_flight: false,
            post_init_queue: VecDeque::new(),
            post_init_queued_bytes: 0,
            fatal: None,
        }),
    });

    let mut buf_reader = BufReader::new(reader);
    let max_line = frame_limits.max_bytes;
    let mut read_error: Option<io::Error> = None;

    loop {
        if ctx.shutting_down.load(Ordering::Acquire) {
            break;
        }
        let next = tokio::select! {
            biased;
            _ = wait_cancelled(&mut main_cancel_rx) => break,
            res = read_bounded_line(&mut buf_reader, max_line) => res,
        };
        match next {
            Ok(ClientLine::Eof) => break,
            Ok(ClientLine::Line(line)) => {
                if handle_client_input(&ctx, ClientInput::Line(line))
                    .await
                    .is_err()
                {
                    break;
                }
            }
            Ok(ClientLine::Oversized(head)) => {
                if handle_client_input(&ctx, ClientInput::Oversized(head))
                    .await
                    .is_err()
                {
                    break;
                }
            }
            Err(err) => {
                read_error = Some(err);
                break;
            }
        }
    }

    // On clean client EOF, wait up to `request_timeout` for in-flight exchanges to finish. If
    // pending work remains when the drain budget expires, settle every pending request through
    // `fail_session_locked` and surface an explicit incomplete-drain error instead of returning Ok.
    if !ctx.shutting_down.load(Ordering::Acquire)
        && tokio::time::timeout(options.request_timeout, wait_tasks_idle(&ctx))
            .await
            .is_err()
    {
        let mut core = ctx.core.lock().await;
        fail_session_locked(
            &mut core,
            RemoteMcpError::SurveyFailed(
                "client input closed before pending remote requests completed",
            ),
            &ctx,
        )
        .await;
    }
    ctx.shutting_down.store(true, Ordering::Release);
    ctx.refresh_timer.clear();
    let _ = ctx.cancel_tx.send(true);
    let _ = tokio::time::timeout(Duration::from_secs(1), wait_tasks_idle(&ctx)).await;

    // Best-effort `DELETE` to release server-side session state.
    let delete_req = {
        let core = ctx.core.lock().await;
        core.session.prepare_delete()
    };
    if let Some(req) = delete_req {
        let _ = tokio::time::timeout(
            DEFAULT_SHUTDOWN_DELETE_TIMEOUT,
            send_prepared_request(&ctx.client, &req),
        )
        .await;
    }

    let fatal = {
        let mut core = ctx.core.lock().await;
        core.fatal.take()
    };

    // Signal EOF to the writer and await completion within a bounded timeout.
    ctx.outbox.close_producers();
    let writer_abort = writer_handle.abort_handle();
    let writer_drain_budget = options.client_write_timeout.min(Duration::from_secs(5));
    let write_res = match tokio::time::timeout(writer_drain_budget, writer_handle).await {
        Ok(Ok(res)) => res,
        Ok(Err(_)) => Err(io::Error::other("client stdout writer task failed")),
        Err(_) => {
            writer_abort.abort();
            Err(io::Error::new(
                io::ErrorKind::TimedOut,
                "client stdout writer stalled during shutdown",
            ))
        }
    };
    ctx.tasks.complete(writer_task_id);

    if let Some(err) = fatal {
        return Err(err);
    }
    if let Some(err) = read_error {
        return Err(RemoteMcpError::Io(err));
    }
    if let Err(err) = write_res {
        return Err(RemoteMcpError::Io(err));
    }
    Ok(())
}

/// Surveys a remote MCP Streamable HTTP server (`initialize` -> `notifications/initialized` ->
/// paginated `tools/list` -> `DELETE`) and returns a [`Survey`] compatible with
/// [`wolfgang_mcp::pin::merge_pins`].
pub async fn pin_remote(options: RemotePinOptions) -> Result<Survey, RemoteMcpError> {
    if options.timeout.is_zero() || options.connect_timeout.is_zero() {
        return Err(RemoteMcpError::InvalidOption(
            "timeouts must be greater than zero",
        ));
    }
    let deadline = deadline_after(options.timeout)?;
    let _ = deadline_after(options.connect_timeout)?;
    let client = build_http_client(&options.endpoint, options.connect_timeout)?;
    let mut session = StreamableHttpSession::new(options.endpoint.clone());
    for (name, value) in options.headers {
        session.add_header(name, value)?;
    }

    let outcome = survey_inner(&client, &mut session, deadline).await;

    if let Some(del) = session.prepare_delete() {
        let _ = tokio::time::timeout(
            DEFAULT_SHUTDOWN_DELETE_TIMEOUT,
            send_prepared_request(&client, &del),
        )
        .await;
    }
    outcome
}

async fn survey_inner(
    client: &reqwest::Client,
    session: &mut StreamableHttpSession,
    deadline: Instant,
) -> Result<Survey, RemoteMcpError> {
    let init_id = RequestId::Integer(1);
    let init_frame = Frame::request(
        init_id.clone(),
        "initialize",
        json!({
            "protocolVersion": "2025-06-18",
            "capabilities": {},
            "clientInfo": {
                "name": "wolfgang-mcp-http",
                "version": env!("CARGO_PKG_VERSION"),
            }
        }),
    );
    let init_req = session.prepare_post(&init_frame)?;
    let init_reply = match execute_single_rpc(client, session, &init_req, deadline).await {
        Ok(reply) => reply,
        Err(err) => {
            session.abort_initialize(&init_id);
            return Err(err);
        }
    };
    let Some(init_result) = init_reply.result().and_then(Value::as_object) else {
        session.abort_initialize(&init_id);
        return Err(RemoteMcpError::SurveyFailed(
            "server refused initialize or returned non-object result",
        ));
    };
    let version = init_result
        .get("protocolVersion")
        .and_then(Value::as_str)
        .filter(|v| KNOWN_VERSIONS.contains(v))
        .ok_or_else(|| {
            session.abort_initialize(&init_id);
            RemoteMcpError::SurveyFailed("server returned unsupported protocolVersion")
        })?;
    let Some(capabilities) = init_result.get("capabilities").and_then(Value::as_object) else {
        session.abort_initialize(&init_id);
        return Err(RemoteMcpError::SurveyFailed(
            "initialize result missing capabilities object",
        ));
    };
    if !init_result.get("serverInfo").is_some_and(Value::is_object) {
        session.abort_initialize(&init_id);
        return Err(RemoteMcpError::SurveyFailed(
            "initialize result missing serverInfo object",
        ));
    }
    let instructions = match init_result.get("instructions") {
        None | Some(Value::Null) => None,
        Some(Value::String(text)) => Some(text.clone()),
        Some(_) => {
            session.abort_initialize(&init_id);
            return Err(RemoteMcpError::SurveyFailed(
                "initialize instructions must be a string",
            ));
        }
    };
    session.commit_initialize(&init_id, version)?;

    let initialized_frame = Frame::notification("notifications/initialized", json!({}));
    let initialized_req = session.prepare_post(&initialized_frame)?;
    execute_notification(client, session, &initialized_req, deadline).await?;

    let mut retained_bytes: usize = instructions.as_deref().map_or(0, str::len);
    if retained_bytes > MAX_SURVEY_TOTAL_BYTES {
        return Err(RemoteMcpError::SurveyFailed(
            "survey instructions exceeded aggregate retention budget",
        ));
    }

    // Respect advertised capabilities: if the server does not advertise `tools`, do not call
    // `tools/list`.
    if !capabilities.get("tools").is_some_and(Value::is_object) {
        return Ok(Survey {
            tools: Vec::new(),
            instructions,
            truncated: false,
        });
    }

    let mut tools = Vec::new();
    let mut seen_tool_names: BTreeSet<String> = BTreeSet::new();
    let mut cursor: Option<String> = None;
    let mut seen_cursors: BTreeSet<String> = BTreeSet::new();
    let mut truncated = false;

    for page in 0..MAX_PIN_PAGES {
        let req_id = RequestId::Integer(i64::try_from(page + 2).unwrap_or(i64::MAX));
        let params = match &cursor {
            Some(c) => json!({ "cursor": c }),
            None => json!({}),
        };
        let list_frame = Frame::request(req_id, "tools/list", params);
        let list_req = session.prepare_post(&list_frame)?;
        let list_reply = execute_single_rpc(client, session, &list_req, deadline).await?;
        let Some(result) = list_reply.result() else {
            return Err(RemoteMcpError::SurveyFailed("server refused tools/list"));
        };
        let Some(page_tools) = result.get("tools").and_then(Value::as_array) else {
            return Err(RemoteMcpError::SurveyFailed(
                "tools/list response missing tools array",
            ));
        };
        for item in page_tools {
            let Some((name, _digest)) = definition_digest(item) else {
                return Err(RemoteMcpError::SurveyFailed(
                    "tools/list returned an unpinnable tool definition",
                ));
            };
            if !seen_tool_names.insert(name) {
                return Err(RemoteMcpError::SurveyFailed(
                    "tools/list returned duplicate or conflicting tool name",
                ));
            }
            // Strip top-level `_meta` (unpinned) before budgeting and retaining definitions.
            let mut stripped = item.clone();
            if let Value::Object(map) = &mut stripped {
                map.remove("_meta");
            }
            let tool_bytes = serde_json::to_vec(&stripped)
                .map_err(|_| RemoteMcpError::SurveyFailed("failed to size tool definition"))?
                .len();
            if tools.len() >= MAX_SURVEY_TOOLS
                || retained_bytes.saturating_add(tool_bytes) > MAX_SURVEY_TOTAL_BYTES
            {
                return Err(RemoteMcpError::SurveyFailed(
                    "survey exceeded aggregate tool definition retention budget",
                ));
            }
            retained_bytes = retained_bytes.saturating_add(tool_bytes);
            tools.push(stripped);
        }
        match result.get("nextCursor") {
            None | Some(Value::Null) => break,
            // Treat any string cursor (including `""`) as an opaque continuation token subject to
            // length, loop, and page limits, matching `wolfgang-mcp` survey/firewall semantics.
            Some(Value::String(next)) => {
                if next.len() > wolfgang_mcp::firewall::MAX_CURSOR_BYTES
                    || !seen_cursors.insert(next.clone())
                {
                    return Err(RemoteMcpError::SurveyFailed(
                        "tools/list returned invalid or looping cursor",
                    ));
                }
                if page + 1 == MAX_PIN_PAGES {
                    truncated = true;
                    break;
                }
                cursor = Some(next.clone());
            }
            Some(_) => {
                return Err(RemoteMcpError::SurveyFailed(
                    "tools/list nextCursor must be a string",
                ));
            }
        }
    }

    Ok(Survey {
        tools,
        instructions,
        truncated,
    })
}

async fn execute_notification(
    client: &reqwest::Client,
    session: &mut StreamableHttpSession,
    req: &PreparedHttpRequest,
    deadline: Instant,
) -> Result<(), RemoteMcpError> {
    let rem = remaining_deadline(deadline)?;
    let resp = tokio::time::timeout(rem, send_prepared_request(client, req))
        .await
        .map_err(|_| RemoteMcpError::SurveyFailed("notification timed out"))??;
    let head = extract_response_head(&resp)?;
    match session.begin_response(&head, req)? {
        ResponseReader::Accepted => Ok(()),
        ResponseReader::Json(_) => Err(RemoteMcpError::SurveyFailed(
            "server returned unexpected JSON body for notification or reply",
        )),
        ResponseReader::Sse(mut sse) => {
            let mut resp = resp;
            while let Some(chunk) =
                tokio::time::timeout(remaining_deadline(deadline)?, resp.chunk())
                    .await
                    .map_err(|_| RemoteMcpError::SurveyFailed("SSE stream timed out"))?
                    .map_err(|_| RemoteMcpError::SurveyFailed("SSE read failed"))?
            {
                let step = sse.push(&chunk);
                for frame_line in step.frames {
                    let frame = decode_single_frame(&frame_line)?;
                    if matches!(frame.kind(), FrameKind::Failure { .. }) {
                        return Err(RemoteMcpError::SurveyFailed(
                            "server returned JSON-RPC error for notification or reply",
                        ));
                    }
                }
                if let Some(err) = step.error {
                    return Err(RemoteMcpError::Transport(err));
                }
            }
            let cursor = sse.finish()?;
            session.set_last_event_id(cursor);
            Ok(())
        }
    }
}

async fn execute_single_rpc(
    client: &reqwest::Client,
    session: &mut StreamableHttpSession,
    req: &PreparedHttpRequest,
    deadline: Instant,
) -> Result<Frame, RemoteMcpError> {
    let rem = remaining_deadline(deadline)?;
    let mut resp = tokio::time::timeout(rem, send_prepared_request(client, req))
        .await
        .map_err(|_| RemoteMcpError::SurveyFailed("HTTP request timed out"))??;
    let head = extract_response_head(&resp)?;
    let expected_id = req.request_id.clone();

    match session.begin_response(&head, req)? {
        ResponseReader::Accepted => Err(RemoteMcpError::SurveyFailed(
            "server returned empty 202 for RPC request",
        )),
        ResponseReader::Json(mut col) => {
            while let Some(chunk) =
                tokio::time::timeout(remaining_deadline(deadline)?, resp.chunk())
                    .await
                    .map_err(|_| RemoteMcpError::SurveyFailed("JSON body timed out"))?
                    .map_err(|_| RemoteMcpError::SurveyFailed("JSON body read failed"))?
            {
                col.push(&chunk)?;
            }
            let line = col.finish()?;
            decode_single_frame(&line)
        }
        ResponseReader::Sse(mut sse) => {
            let mut answer: Option<Frame> = None;
            while let Some(chunk) =
                tokio::time::timeout(remaining_deadline(deadline)?, resp.chunk())
                    .await
                    .map_err(|_| RemoteMcpError::SurveyFailed("SSE stream timed out"))?
                    .map_err(|_| RemoteMcpError::SurveyFailed("SSE read failed"))?
            {
                let step = sse.push(&chunk);
                for frame_line in step.frames {
                    let frame = decode_single_frame(&frame_line)?;
                    match frame.kind() {
                        FrameKind::Response { id } | FrameKind::Failure { id: Some(id) }
                            if expected_id.as_ref() == Some(id) =>
                        {
                            answer = Some(frame);
                        }
                        FrameKind::Request { id, method } if method == "ping" => {
                            let pong = Frame::response(id.clone(), json!({}));
                            let pong_req = session.prepare_post(&pong)?;
                            // Propagate all transport & session-invariant failures fail-closed.
                            execute_notification(client, session, &pong_req, deadline).await?;
                        }
                        _ => {}
                    }
                }
                if let Some(err) = step.error {
                    return Err(RemoteMcpError::Transport(err));
                }
            }
            let cursor = sse.finish()?;
            session.set_last_event_id(cursor);
            answer.ok_or(RemoteMcpError::SurveyFailed(
                "SSE stream ended without answering RPC request",
            ))
        }
    }
}

fn decode_single_frame(line: &[u8]) -> Result<Frame, RemoteMcpError> {
    match wolfgang_mcp::frame::read_line(line, FrameLimits::DEFAULT) {
        Ok(wolfgang_mcp::frame::Inbound::Frame(frame)) => Ok(frame),
        _ => Err(RemoteMcpError::SurveyFailed(
            "server returned invalid JSON-RPC frame",
        )),
    }
}

fn deadline_after(duration: Duration) -> Result<Instant, RemoteMcpError> {
    Instant::now()
        .checked_add(duration)
        .ok_or(RemoteMcpError::InvalidOption("timeout overflows clock"))
}

fn saturating_deadline_after(duration: Duration) -> Instant {
    Instant::now()
        .checked_add(duration)
        .unwrap_or_else(|| Instant::now() + Duration::from_secs(MAX_TIMEOUT_SECS))
}

fn remaining_deadline(deadline: Instant) -> Result<Duration, RemoteMcpError> {
    let rem = deadline.saturating_duration_since(Instant::now());
    if rem.is_zero() {
        return Err(RemoteMcpError::SurveyFailed("survey deadline exceeded"));
    }
    Ok(rem)
}

enum ClientLine {
    Eof,
    Line(Vec<u8>),
    Oversized(Vec<u8>),
}

async fn read_bounded_line<R: AsyncRead + Unpin>(
    reader: &mut BufReader<R>,
    max_bytes: usize,
) -> io::Result<ClientLine> {
    loop {
        let mut buf = Vec::new();
        let mut oversized = false;
        let salvage_cap = max_bytes.min(MAX_SALVAGE_HEAD_BYTES);

        loop {
            let available = reader.fill_buf().await?;
            if available.is_empty() {
                if buf.is_empty() && !oversized {
                    return Ok(ClientLine::Eof);
                }
                if oversized {
                    buf.truncate(salvage_cap);
                    return Ok(ClientLine::Oversized(buf));
                }
                if buf.last() == Some(&b'\r') {
                    buf.pop();
                }
                if buf.is_empty() {
                    return Ok(ClientLine::Eof);
                }
                return Ok(ClientLine::Line(buf));
            }

            if let Some(nl) = available.iter().position(|&b| b == b'\n') {
                let slice = &available[..nl];
                if !oversized {
                    if buf.len().saturating_add(slice.len()) > max_bytes {
                        oversized = true;
                        let keep = salvage_cap.saturating_sub(buf.len());
                        buf.extend_from_slice(&slice[..keep.min(slice.len())]);
                        buf.truncate(salvage_cap);
                    } else {
                        buf.extend_from_slice(slice);
                    }
                }
                reader.consume(nl + 1);
                if oversized {
                    return Ok(ClientLine::Oversized(buf));
                }
                if buf.last() == Some(&b'\r') {
                    buf.pop();
                }
                if buf.is_empty() {
                    break;
                }
                return Ok(ClientLine::Line(buf));
            } else {
                let len = available.len();
                if !oversized {
                    if buf.len().saturating_add(len) > max_bytes {
                        oversized = true;
                        let keep = salvage_cap.saturating_sub(buf.len());
                        buf.extend_from_slice(&available[..keep.min(len)]);
                        buf.truncate(salvage_cap);
                    } else {
                        buf.extend_from_slice(available);
                    }
                }
                reader.consume(len);
            }
        }
    }
}

enum TaskSlot {
    Pending,
    Live(AbortHandle),
}

#[derive(Default)]
struct TaskRegistryInner {
    aborted: bool,
    slots: HashMap<u64, TaskSlot>,
}

/// Race-free two-phase task registry (`reserve` before spawn -> `attach` handle / `complete` on
/// drop) so a fast-completing task can never leave a stale handle retained in the registry.
#[derive(Default)]
struct TaskRegistry {
    next_id: AtomicU64,
    inner: std::sync::Mutex<TaskRegistryInner>,
}

impl TaskRegistry {
    fn reserve(&self) -> u64 {
        let id = self.next_id.fetch_add(1, Ordering::Relaxed);
        let mut guard = self.inner.lock().unwrap_or_else(|p| p.into_inner());
        if !guard.aborted {
            guard.slots.insert(id, TaskSlot::Pending);
        }
        id
    }

    fn attach(&self, id: u64, handle: AbortHandle) {
        let mut guard = self.inner.lock().unwrap_or_else(|p| p.into_inner());
        if guard.aborted {
            handle.abort();
            guard.slots.remove(&id);
            return;
        }
        // Only upgrade a slot that is still `Pending`; if `complete(id)` already ran before
        // `attach`, the slot is gone and must not be re-inserted.
        if let Some(slot) = guard.slots.get_mut(&id) {
            *slot = TaskSlot::Live(handle);
        }
    }

    fn complete(&self, id: u64) {
        let mut guard = self.inner.lock().unwrap_or_else(|p| p.into_inner());
        guard.slots.remove(&id);
    }

    fn abort_all(&self) {
        let mut guard = self.inner.lock().unwrap_or_else(|p| p.into_inner());
        guard.aborted = true;
        for (_, slot) in guard.slots.drain() {
            if let TaskSlot::Live(handle) = slot {
                handle.abort();
            }
        }
    }

    #[cfg(test)]
    fn live_count(&self) -> usize {
        self.inner
            .lock()
            .unwrap_or_else(|p| p.into_inner())
            .slots
            .len()
    }
}

struct TaskCleanup {
    tasks: Arc<TaskRegistry>,
    id: u64,
}

impl Drop for TaskCleanup {
    fn drop(&mut self) {
        self.tasks.complete(self.id);
    }
}

#[derive(Default)]
struct RefreshTimerSlot {
    active: std::sync::Mutex<Option<(u64, AbortHandle)>>,
}

impl RefreshTimerSlot {
    fn replace(&self, chain_id: u64, handle: AbortHandle) {
        let mut guard = self.active.lock().unwrap_or_else(|p| p.into_inner());
        if let Some((_, old)) = guard.replace((chain_id, handle)) {
            old.abort();
        }
    }

    /// Replaces the stored timer only when `generation` is strictly newer than any installed
    /// generation; otherwise aborts `handle` immediately and preserves the newer timer.
    fn replace_if_newer(&self, generation: u64, handle: AbortHandle) -> bool {
        let mut guard = self.active.lock().unwrap_or_else(|p| p.into_inner());
        if guard.as_ref().is_some_and(|(cur, _)| *cur >= generation) {
            handle.abort();
            return false;
        }
        if let Some((_, old)) = guard.replace((generation, handle)) {
            old.abort();
        }
        true
    }

    fn clear(&self) {
        let mut guard = self.active.lock().unwrap_or_else(|p| p.into_inner());
        if let Some((_, old)) = guard.take() {
            old.abort();
        }
    }

    fn clear_if_chain(&self, chain_id: u64) {
        let mut guard = self.active.lock().unwrap_or_else(|p| p.into_inner());
        if guard.as_ref().is_some_and(|(id, _)| *id == chain_id) {
            guard.take();
        }
    }

    #[cfg(test)]
    fn is_active(&self) -> bool {
        self.active
            .lock()
            .unwrap_or_else(|p| p.into_inner())
            .is_some()
    }
}

struct RunGuard {
    shutting_down: Arc<AtomicBool>,
    cancel_tx: watch::Sender<bool>,
    outbox: ClientOutbox,
    persistence_cancel: Arc<AtomicBool>,
    refresh_timer: Arc<RefreshTimerSlot>,
    task_expiry_timer: Arc<RefreshTimerSlot>,
    tasks: Arc<TaskRegistry>,
}

impl Drop for RunGuard {
    fn drop(&mut self) {
        self.shutting_down.store(true, Ordering::Release);
        self.persistence_cancel.store(true, Ordering::Release);
        let _ = self.cancel_tx.send(true);
        self.outbox.close_producers();
        self.outbox.close_writer();
        self.refresh_timer.clear();
        self.task_expiry_timer.clear();
        self.tasks.abort_all();
    }
}

enum ClientInput {
    Line(Vec<u8>),
    Oversized(Vec<u8>),
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum OutboundKind {
    Initialize,
    InitializedBarrier,
    Request,
    ServerReplyOrNotification,
}

struct OutboundJob {
    request: PreparedHttpRequest,
    kind: OutboundKind,
    deadline: Option<Instant>,
    queued_bytes: usize,
}

struct ReadyDispatch {
    job: OutboundJob,
    permit: OwnedSemaphorePermit,
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum InitTracking {
    Pending,
    Committed,
    Aborted,
}

struct ProxyContext {
    client: reqwest::Client,
    request_timeout: Duration,
    client_write_timeout: Duration,
    max_in_flight: usize,
    in_flight_permits: Arc<Semaphore>,
    active_tasks: AtomicUsize,
    tasks_idle: Notify,
    shutting_down: Arc<AtomicBool>,
    cancel_tx: watch::Sender<bool>,
    refresh_timer: Arc<RefreshTimerSlot>,
    task_expiry_timer: Arc<RefreshTimerSlot>,
    session_start: Instant,
    tasks: Arc<TaskRegistry>,
    outbox: ClientOutbox,
    persistence: PersistenceClient,
    core: Mutex<ProxyCore>,
}

struct ProxyCore {
    firewall: Firewall,
    session: StreamableHttpSession,
    refresh_chain: Option<(u64, Instant)>,
    task_expiry_gen: u64,
    task_expiry_deadline_ms: Option<u64>,
    drain_scheduled: bool,
    initialized_in_flight: bool,
    post_init_queue: VecDeque<OutboundJob>,
    post_init_queued_bytes: usize,
    fatal: Option<RemoteMcpError>,
}

async fn wait_cancelled(rx: &mut watch::Receiver<bool>) {
    if *rx.borrow() {
        return;
    }
    while rx.changed().await.is_ok() {
        if *rx.borrow() {
            return;
        }
    }
}

async fn handle_client_input(ctx: &Arc<ProxyContext>, input: ClientInput) -> Result<(), ()> {
    let mut cancel_rx = ctx.cancel_tx.subscribe();
    let (to_dispatch, next_timer, spawn_drainer) = {
        let mut core = ctx.core.lock().await;
        if core.fatal.is_some() {
            return Err(());
        }
        advance_task_clock_locked(&mut core, ctx, &mut cancel_rx).await?;
        if let Err(err) = catch_up_ledger_locked(&mut core, &ctx.persistence, &mut cancel_rx).await
        {
            fail_session_locked(&mut core, err, ctx).await;
            return Err(());
        }
        let fx = match input {
            ClientInput::Line(ref line) => core.firewall.on_client_line(line),
            ClientInput::Oversized(ref head) => core.firewall.on_client_oversized(head),
        };
        let mut next_timer = None;
        let mut preacquired = Vec::new();
        let jobs = process_effects_locked(
            &mut core,
            fx,
            ctx,
            &mut cancel_rx,
            &mut next_timer,
            &mut preacquired,
        )
        .await?;
        if let Some(timer) = sync_refresh_deadline_locked(&mut core, ctx) {
            next_timer = Some(timer);
        }
        sync_task_expiry_locked(&mut core, ctx);
        let drainer = maybe_claim_deferred_drainer_locked(&mut core);
        (jobs, next_timer, drainer)
    };

    if let Some((chain_id, deadline)) = next_timer {
        replace_refresh_timer(Arc::clone(ctx), chain_id, deadline);
    }
    for ready in to_dispatch {
        spawn_exchange(Arc::clone(ctx), ready);
    }
    if spawn_drainer {
        spawn_deferred_drainer(Arc::clone(ctx));
    }
    Ok(())
}

fn replace_refresh_timer(ctx: Arc<ProxyContext>, chain_id: u64, deadline: Instant) {
    let mut cancel_rx = ctx.cancel_tx.subscribe();
    let ctx_for_task = Arc::clone(&ctx);
    let handle = tokio::spawn(async move {
        let delay = deadline.saturating_duration_since(Instant::now());
        tokio::select! {
            biased;
            _ = wait_cancelled(&mut cancel_rx) => return,
            _ = tokio::time::sleep(delay) => {}
        }
        ctx_for_task.refresh_timer.clear_if_chain(chain_id);
        fire_refresh_timeout(ctx_for_task, chain_id).await;
    });
    ctx.refresh_timer.replace(chain_id, handle.abort_handle());
}

async fn fire_refresh_timeout(ctx: Arc<ProxyContext>, chain_id: u64) {
    let mut cancel_rx = ctx.cancel_tx.subscribe();
    let (jobs, next_timer, spawn_drainer) = {
        let mut core = ctx.core.lock().await;
        if core.fatal.is_some() || core.firewall.active_refresh_chain() != Some(chain_id) {
            return;
        }
        if advance_task_clock_locked(&mut core, &ctx, &mut cancel_rx)
            .await
            .is_err()
        {
            return;
        }
        let fx = core.firewall.on_refresh_timeout();
        let mut next_timer = None;
        let mut preacquired = Vec::new();
        let jobs = match process_effects_locked(
            &mut core,
            fx,
            &ctx,
            &mut cancel_rx,
            &mut next_timer,
            &mut preacquired,
        )
        .await
        {
            Ok(jobs) => jobs,
            Err(()) => return,
        };
        if let Some(timer) = sync_refresh_deadline_locked(&mut core, &ctx) {
            next_timer = Some(timer);
        }
        sync_task_expiry_locked(&mut core, &ctx);
        let drainer = maybe_claim_deferred_drainer_locked(&mut core);
        (jobs, next_timer, drainer)
    };
    if let Some((next_chain, next_deadline)) = next_timer {
        replace_refresh_timer(Arc::clone(&ctx), next_chain, next_deadline);
    }
    for ready in jobs {
        spawn_exchange(Arc::clone(&ctx), ready);
    }
    if spawn_drainer {
        spawn_deferred_drainer(Arc::clone(&ctx));
    }
}

fn maybe_claim_deferred_drainer_locked(core: &mut ProxyCore) -> bool {
    if core.fatal.is_none() && core.firewall.has_ready_deferred_calls() && !core.drain_scheduled {
        core.drain_scheduled = true;
        true
    } else {
        false
    }
}

/// Runs a single background drainer that releases deferred calls one bounded expansion step at a
/// time, waiting for concurrency permits between steps so multi-step drains never accumulate
/// unbounded prepared request bodies and never reject based on substituted secret sizes.
fn spawn_deferred_drainer(ctx: Arc<ProxyContext>) {
    if ctx.shutting_down.load(Ordering::Acquire) {
        return;
    }
    ctx.active_tasks.fetch_add(1, Ordering::AcqRel);
    let tid = ctx.tasks.reserve();
    let ctx_for_task = Arc::clone(&ctx);
    let handle = tokio::spawn(async move {
        let _done = TaskCleanup {
            tasks: Arc::clone(&ctx_for_task.tasks),
            id: tid,
        };
        run_deferred_drainer(Arc::clone(&ctx_for_task)).await;
        if ctx_for_task.active_tasks.fetch_sub(1, Ordering::AcqRel) == 1 {
            ctx_for_task.tasks_idle.notify_waiters();
        }
    });
    ctx.tasks.attach(tid, handle.abort_handle());
}

async fn run_deferred_drainer(ctx: Arc<ProxyContext>) {
    let mut cancel_rx = ctx.cancel_tx.subscribe();
    let batch_permits = u32::try_from((ctx.max_in_flight / 2).clamp(1, 16)).unwrap_or(1);

    loop {
        // Acquire a bounded dispatch window BEFORE locking `core` and expanding the next step so
        // at most `max_in_flight` prepared HTTP requests exist in memory at once.
        let acquired_batch = tokio::select! {
            biased;
            _ = wait_cancelled(&mut cancel_rx) => {
                let mut core = ctx.core.lock().await;
                core.drain_scheduled = false;
                return;
            }
            res = Arc::clone(&ctx.in_flight_permits).acquire_many_owned(batch_permits) => match res {
                Ok(p) => p,
                Err(_) => {
                    let mut core = ctx.core.lock().await;
                    core.drain_scheduled = false;
                    return;
                }
            }
        };

        let mut preacquired = Vec::with_capacity(batch_permits as usize);
        let mut remaining = acquired_batch;
        while let Some(one) = remaining.split(1) {
            debug_assert_eq!(one.num_permits(), 1);
            preacquired.push(one);
        }
        // `split(1)` leaves an exhausted 0-permit remainder; discard it so every dispatched job
        // owns exactly one real concurrency permit.
        debug_assert_eq!(remaining.num_permits(), 0);
        drop(remaining);

        let (batch_jobs, next_timer, keep_going) = {
            let mut core = ctx.core.lock().await;
            if core.fatal.is_some() || !core.firewall.has_ready_deferred_calls() {
                core.drain_scheduled = false;
                return;
            }
            if let Err(err) =
                catch_up_ledger_locked(&mut core, &ctx.persistence, &mut cancel_rx).await
            {
                core.drain_scheduled = false;
                fail_session_locked(&mut core, err, &ctx).await;
                return;
            }
            if advance_task_clock_locked(&mut core, &ctx, &mut cancel_rx)
                .await
                .is_err()
            {
                core.drain_scheduled = false;
                return;
            }
            let drain_fx = core.firewall.drain_deferred_up_to(batch_permits as usize);
            let mut next_timer = None;
            let jobs = match process_effects_locked(
                &mut core,
                drain_fx,
                &ctx,
                &mut cancel_rx,
                &mut next_timer,
                &mut preacquired,
            )
            .await
            {
                Ok(jobs) => jobs,
                Err(()) => {
                    core.drain_scheduled = false;
                    return;
                }
            };
            if let Some(timer) = sync_refresh_deadline_locked(&mut core, &ctx) {
                next_timer = Some(timer);
            }
            sync_task_expiry_locked(&mut core, &ctx);
            let more = core.firewall.has_ready_deferred_calls();
            if !more {
                core.drain_scheduled = false;
            }
            (jobs, next_timer, more)
        };
        // Drop any unused pre-acquired permits before dispatching so they return immediately.
        drop(preacquired);

        if let Some((chain_id, deadline)) = next_timer {
            replace_refresh_timer(Arc::clone(&ctx), chain_id, deadline);
        }
        for ready in batch_jobs {
            spawn_exchange(Arc::clone(&ctx), ready);
        }
        if !keep_going {
            return;
        }
    }
}

fn spawn_exchange(ctx: Arc<ProxyContext>, ready: ReadyDispatch) {
    if ctx.shutting_down.load(Ordering::Acquire) {
        return;
    }

    let ReadyDispatch { job, permit } = ready;
    ctx.active_tasks.fetch_add(1, Ordering::AcqRel);
    let tid = ctx.tasks.reserve();
    let ctx_for_task = Arc::clone(&ctx);
    let handle = tokio::spawn(async move {
        let _done = TaskCleanup {
            tasks: Arc::clone(&ctx_for_task.tasks),
            id: tid,
        };
        let _permit = permit;
        execute_exchange(Arc::clone(&ctx_for_task), job).await;
        if ctx_for_task.active_tasks.fetch_sub(1, Ordering::AcqRel) == 1 {
            ctx_for_task.tasks_idle.notify_waiters();
        }
    });
    ctx.tasks.attach(tid, handle.abort_handle());
}

async fn execute_exchange(ctx: Arc<ProxyContext>, job: OutboundJob) {
    let req = job.request;
    let is_init = job.kind == OutboundKind::Initialize;
    let is_initialized_barrier = job.kind == OutboundKind::InitializedBarrier;
    let init_id = if is_init {
        req.request_id.clone()
    } else {
        None
    };
    let mut init_state = InitTracking::Pending;
    let mut cancel_rx = ctx.cancel_tx.subscribe();

    let exchange_deadline = job
        .deadline
        .unwrap_or_else(|| saturating_deadline_after(ctx.request_timeout));

    // Network send + response head + chunk reads run under `exchange_deadline`, while
    // `deliver_server_frame` runs OUTSIDE `exchange_deadline` so a short HTTP timeout can never
    // drop an accepted firewall transition when client stdout is backpressured.
    let failure: Option<ExchangeFailure> = 'exchange: {
        let rem = exchange_deadline.saturating_duration_since(Instant::now());
        if rem.is_zero() {
            break 'exchange Some(ExchangeFailure::Request(
                "remote MCP HTTP request timed out",
            ));
        }

        let resp_res = tokio::select! {
            biased;
            _ = wait_cancelled(&mut cancel_rx) => break 'exchange Some(ExchangeFailure::Fatal),
            res = tokio::time::timeout(rem, send_prepared_request(&ctx.client, &req)) => res,
        };
        let mut resp = match resp_res {
            Ok(Ok(r)) => r,
            Ok(Err(RemoteMcpError::Transport(t))) => {
                break 'exchange Some(ExchangeFailure::Transport(t));
            }
            Ok(Err(_)) => {
                break 'exchange Some(ExchangeFailure::Request("remote MCP HTTP request failed"));
            }
            Err(_) => {
                break 'exchange Some(ExchangeFailure::Request(
                    "remote MCP HTTP request timed out",
                ));
            }
        };

        let head = match extract_response_head(&resp) {
            Ok(head) => head,
            Err(err) => break 'exchange Some(ExchangeFailure::Transport(err)),
        };

        let reader = {
            let mut core = ctx.core.lock().await;
            if core.fatal.is_some() {
                break 'exchange Some(ExchangeFailure::Fatal);
            }
            match core.session.begin_response(&head, &req) {
                Ok(reader) => reader,
                Err(err) => break 'exchange Some(ExchangeFailure::Transport(err)),
            }
        };

        match reader {
            ResponseReader::Accepted => None,
            ResponseReader::Json(mut col) => {
                loop {
                    let rem = exchange_deadline.saturating_duration_since(Instant::now());
                    if rem.is_zero() {
                        break 'exchange Some(ExchangeFailure::Request(
                            "remote MCP HTTP request timed out",
                        ));
                    }
                    let chunk_res = tokio::select! {
                        biased;
                        _ = wait_cancelled(&mut cancel_rx) => break 'exchange Some(ExchangeFailure::Fatal),
                        res = tokio::time::timeout(rem, resp.chunk()) => res,
                    };
                    match chunk_res {
                        Ok(Ok(Some(chunk))) => {
                            if let Err(err) = col.push(&chunk) {
                                break 'exchange Some(ExchangeFailure::Transport(err));
                            }
                        }
                        Ok(Ok(None)) => break,
                        Ok(Err(_)) => {
                            break 'exchange Some(ExchangeFailure::Request(
                                "remote MCP JSON stream read failed",
                            ));
                        }
                        Err(_) => {
                            break 'exchange Some(ExchangeFailure::Request(
                                "remote MCP HTTP request timed out",
                            ));
                        }
                    }
                }
                let line = match col.finish() {
                    Ok(line) => line,
                    Err(err) => break 'exchange Some(ExchangeFailure::Transport(err)),
                };
                if let Err(err) =
                    deliver_server_frame(&ctx, &line, init_id.as_ref(), &mut init_state).await
                {
                    break 'exchange Some(err);
                }
                None
            }
            ResponseReader::Sse(mut sse) => {
                loop {
                    let rem = exchange_deadline.saturating_duration_since(Instant::now());
                    if rem.is_zero() {
                        break 'exchange Some(ExchangeFailure::Request(
                            "remote MCP HTTP request timed out",
                        ));
                    }
                    let chunk_res = tokio::select! {
                        biased;
                        _ = wait_cancelled(&mut cancel_rx) => break 'exchange Some(ExchangeFailure::Fatal),
                        res = tokio::time::timeout(rem, resp.chunk()) => res,
                    };
                    let chunk = match chunk_res {
                        Ok(Ok(Some(chunk))) => chunk,
                        Ok(Ok(None)) => break,
                        Ok(Err(_)) => {
                            break 'exchange Some(ExchangeFailure::Request(
                                "remote MCP SSE stream read failed",
                            ));
                        }
                        Err(_) => {
                            break 'exchange Some(ExchangeFailure::Request(
                                "remote MCP HTTP request timed out",
                            ));
                        }
                    };

                    let step = sse.push(&chunk);
                    for frame_line in step.frames {
                        if let Err(err) = deliver_server_frame(
                            &ctx,
                            &frame_line,
                            init_id.as_ref(),
                            &mut init_state,
                        )
                        .await
                        {
                            break 'exchange Some(err);
                        }
                        // Stop consuming a rejected initialize SSE stream immediately so late
                        // events (even in the same chunk) cannot affect a replacement session.
                        if init_state == InitTracking::Aborted {
                            break 'exchange None;
                        }
                    }
                    if let Some(err) = step.error {
                        let cursor = sse.last_event_id().cloned();
                        let mut core = ctx.core.lock().await;
                        core.session.set_last_event_id(cursor);
                        break 'exchange Some(ExchangeFailure::Transport(err));
                    }
                }
                let cursor = match sse.finish() {
                    Ok(cursor) => cursor,
                    Err(err) => break 'exchange Some(ExchangeFailure::Transport(err)),
                };
                let mut core = ctx.core.lock().await;
                core.session.set_last_event_id(cursor);
                None
            }
        }
    };

    if let Some(ref id) = init_id
        && init_state == InitTracking::Pending
    {
        let mut core = ctx.core.lock().await;
        core.session.abort_initialize(id);
    }

    if is_initialized_barrier {
        match failure {
            None => {
                let (queued, next_timer, spawn_drainer) = {
                    let mut core = ctx.core.lock().await;
                    let mut batch = Vec::new();
                    let mut next_timer = None;
                    let mut preacquired = Vec::new();
                    core.initialized_in_flight = false;
                    while let Some(next_job) = core.post_init_queue.pop_front() {
                        core.post_init_queued_bytes = core
                            .post_init_queued_bytes
                            .saturating_sub(next_job.queued_bytes);
                        // Recheck firewall ownership: skip requests cancelled while queued.
                        if let Some(ref fw_id) = next_job.request.request_id
                            && !core.firewall.is_upstream_pending(fw_id)
                        {
                            continue;
                        }
                        let is_barrier = next_job.kind == OutboundKind::InitializedBarrier;
                        match Arc::clone(&ctx.in_flight_permits).try_acquire_owned() {
                            Ok(permit) => {
                                batch.push(ReadyDispatch {
                                    job: next_job,
                                    permit,
                                });
                                if is_barrier {
                                    core.initialized_in_flight = true;
                                    break;
                                }
                            }
                            Err(_) => {
                                if let Some(fw_id) = next_job.request.request_id.as_ref() {
                                    let fail_fx = core.firewall.fail_upstream_request(
                                        fw_id,
                                        "too many concurrent remote MCP HTTP requests",
                                    );
                                    let _ = process_effects_locked(
                                        &mut core,
                                        fail_fx,
                                        &ctx,
                                        &mut cancel_rx,
                                        &mut next_timer,
                                        &mut preacquired,
                                    )
                                    .await;
                                } else {
                                    fail_session_locked(
                                        &mut core,
                                        RemoteMcpError::SurveyFailed(
                                            "overloaded: unable to dispatch required MCP notification or reply",
                                        ),
                                        &ctx,
                                    )
                                    .await;
                                    batch.clear();
                                    break;
                                }
                            }
                        }
                    }
                    if let Some(timer) = sync_refresh_deadline_locked(&mut core, &ctx) {
                        next_timer = Some(timer);
                    }
                    let drainer = maybe_claim_deferred_drainer_locked(&mut core);
                    (batch, next_timer, drainer)
                };
                if let Some((chain_id, deadline)) = next_timer {
                    replace_refresh_timer(Arc::clone(&ctx), chain_id, deadline);
                }
                for ready in queued {
                    spawn_exchange(Arc::clone(&ctx), ready);
                }
                if spawn_drainer {
                    spawn_deferred_drainer(Arc::clone(&ctx));
                }
            }
            Some(ExchangeFailure::Fatal) => {}
            Some(ExchangeFailure::Transport(err)) => {
                let mut core = ctx.core.lock().await;
                core.initialized_in_flight = false;
                core.post_init_queue.clear();
                core.post_init_queued_bytes = 0;
                fail_session_locked(&mut core, RemoteMcpError::Transport(err), &ctx).await;
            }
            Some(ExchangeFailure::Request(msg)) => {
                let mut core = ctx.core.lock().await;
                core.initialized_in_flight = false;
                core.post_init_queue.clear();
                core.post_init_queued_bytes = 0;
                fail_session_locked(&mut core, RemoteMcpError::SurveyFailed(msg), &ctx).await;
            }
        }
        return;
    }

    // Required server replies (for example `pong` to server `ping`) and notifications carry no
    // client `request_id`; fail the session closed when delivery fails instead of dropping errors.
    if req.request_id.is_none() {
        match failure {
            None | Some(ExchangeFailure::Fatal) => {}
            Some(ExchangeFailure::Transport(err)) => {
                let mut core = ctx.core.lock().await;
                fail_session_locked(&mut core, RemoteMcpError::Transport(err), &ctx).await;
            }
            Some(ExchangeFailure::Request(msg)) => {
                let mut core = ctx.core.lock().await;
                fail_session_locked(&mut core, RemoteMcpError::SurveyFailed(msg), &ctx).await;
            }
        }
        return;
    }

    match failure {
        Some(ExchangeFailure::Transport(
            err @ (HttpTransportError::SessionExpired | HttpTransportError::SessionIdChanged),
        )) => {
            let mut core = ctx.core.lock().await;
            fail_session_locked(&mut core, RemoteMcpError::Transport(err), &ctx).await;
            return;
        }
        Some(ExchangeFailure::Fatal) => return,
        Some(ExchangeFailure::Transport(err)) => {
            settle_unanswered(
                &ctx,
                req.request_id.as_ref(),
                transport_client_message(&err),
            )
            .await;
            return;
        }
        Some(ExchangeFailure::Request(msg)) => {
            settle_unanswered(&ctx, req.request_id.as_ref(), msg).await;
            return;
        }
        None => {}
    }

    settle_unanswered(
        &ctx,
        req.request_id.as_ref(),
        "remote MCP server ended HTTP stream without answering",
    )
    .await;
}

enum ExchangeFailure {
    Request(&'static str),
    Transport(HttpTransportError),
    Fatal,
}

fn transport_client_message(err: &HttpTransportError) -> &'static str {
    match err {
        HttpTransportError::RedirectRefused(_) => "remote MCP server attempted a redirect",
        HttpTransportError::Unauthorized => "remote MCP server returned 401 Unauthorized",
        HttpTransportError::Forbidden => "remote MCP server returned 403 Forbidden",
        HttpTransportError::BodyTooLarge { .. }
        | HttpTransportError::SseLineTooLong { .. }
        | HttpTransportError::SseEventTooLarge { .. }
        | HttpTransportError::SseStreamTooLarge { .. } => "remote MCP response exceeded size limit",
        HttpTransportError::ResponseIdMismatch => "remote MCP response id did not match request",
        HttpTransportError::TruncatedSseEvent => "remote MCP SSE stream ended mid-event",
        HttpTransportError::InitializeInProgress => {
            "another MCP initialize request is already in progress"
        }
        _ => "remote MCP HTTP protocol error",
    }
}

async fn deliver_server_frame(
    ctx: &Arc<ProxyContext>,
    line: &[u8],
    init_id: Option<&RequestId>,
    init_state: &mut InitTracking,
) -> Result<(), ExchangeFailure> {
    let mut cancel_rx = ctx.cancel_tx.subscribe();
    let (follow_ups, next_timer, spawn_drainer) = {
        let mut core = ctx.core.lock().await;
        if core.fatal.is_some() {
            return Err(ExchangeFailure::Fatal);
        }
        advance_task_clock_locked(&mut core, ctx, &mut cancel_rx)
            .await
            .map_err(|()| ExchangeFailure::Fatal)?;
        let fx = core.firewall.on_server_line(line);

        if let Some(req_id) = init_id
            && *init_state == InitTracking::Pending
            && !core.firewall.is_upstream_pending(req_id)
        {
            if fx
                .to_client
                .iter()
                .any(|f| matches!(f.kind(), FrameKind::Response { .. }))
                && let Some(ver) = core.firewall.negotiated_protocol_version()
            {
                if let Err(err) = core.session.commit_initialize(req_id, ver) {
                    core.session.abort_initialize(req_id);
                    *init_state = InitTracking::Aborted;
                    fail_session_locked(&mut core, RemoteMcpError::Transport(err), ctx).await;
                    return Err(ExchangeFailure::Fatal);
                }
                *init_state = InitTracking::Committed;
            } else {
                // Provisional initialize settled unsuccessfully (JSON-RPC error or firewall
                // rejection): abort it immediately under lock before revealing the error so a
                // client retry succeeds even if the server keeps this SSE stream open.
                core.session.abort_initialize(req_id);
                *init_state = InitTracking::Aborted;
            }
        }

        let mut next_timer = None;
        let mut preacquired = Vec::new();
        let jobs = process_effects_locked(
            &mut core,
            fx,
            ctx,
            &mut cancel_rx,
            &mut next_timer,
            &mut preacquired,
        )
        .await
        .map_err(|()| ExchangeFailure::Fatal)?;
        if let Some(timer) = sync_refresh_deadline_locked(&mut core, ctx) {
            next_timer = Some(timer);
        }
        sync_task_expiry_locked(&mut core, ctx);
        let drainer = maybe_claim_deferred_drainer_locked(&mut core);
        (jobs, next_timer, drainer)
    };

    if let Some((chain_id, deadline)) = next_timer {
        replace_refresh_timer(Arc::clone(ctx), chain_id, deadline);
    }
    for ready in follow_ups {
        spawn_exchange(Arc::clone(ctx), ready);
    }
    if spawn_drainer {
        spawn_deferred_drainer(Arc::clone(ctx));
    }
    Ok(())
}

async fn settle_unanswered(
    ctx: &Arc<ProxyContext>,
    request_id: Option<&RequestId>,
    message: &'static str,
) {
    let Some(fw_id) = request_id else {
        return;
    };
    let mut cancel_rx = ctx.cancel_tx.subscribe();
    let (follow_ups, next_timer, spawn_drainer) = {
        let mut core = ctx.core.lock().await;
        if core.fatal.is_some() || !core.firewall.is_upstream_pending(fw_id) {
            return;
        }
        if advance_task_clock_locked(&mut core, ctx, &mut cancel_rx)
            .await
            .is_err()
        {
            return;
        }
        let fx = core.firewall.fail_upstream_request(fw_id, message);
        let mut next_timer = None;
        let mut preacquired = Vec::new();
        let jobs = match process_effects_locked(
            &mut core,
            fx,
            ctx,
            &mut cancel_rx,
            &mut next_timer,
            &mut preacquired,
        )
        .await
        {
            Ok(jobs) => jobs,
            Err(()) => return,
        };
        if let Some(timer) = sync_refresh_deadline_locked(&mut core, ctx) {
            next_timer = Some(timer);
        }
        sync_task_expiry_locked(&mut core, ctx);
        let drainer = maybe_claim_deferred_drainer_locked(&mut core);
        (jobs, next_timer, drainer)
    };
    if let Some((chain_id, deadline)) = next_timer {
        replace_refresh_timer(Arc::clone(ctx), chain_id, deadline);
    }
    for ready in follow_ups {
        spawn_exchange(Arc::clone(ctx), ready);
    }
    if spawn_drainer {
        spawn_deferred_drainer(Arc::clone(ctx));
    }
}

/// Processes one [`Effects`] batch (and any nested failure effects produced if `prepare_post`
/// rejects a frame or concurrency permits are exhausted) through the exact same
/// write-before-reveal ledger, receipt, and byte-bounded client-outbox pipeline.
///
/// Admission is strictly content-independent (permit/count-based, never conditioned on
/// substituted sealed-reference lengths).
async fn process_effects_locked(
    core: &mut ProxyCore,
    initial_fx: Effects,
    ctx: &ProxyContext,
    cancel_rx: &mut watch::Receiver<bool>,
    next_timer: &mut Option<(u64, Instant)>,
    preacquired_permits: &mut Vec<OwnedSemaphorePermit>,
) -> Result<Vec<ReadyDispatch>, ()> {
    let mut queue = VecDeque::new();
    queue.push_back(initial_fx);
    let mut ready_jobs: Vec<ReadyDispatch> = Vec::new();

    while let Some(fx) = queue.pop_front() {
        // 1. Persist trail rise to shared ledger BEFORE writing any frame to the client.
        if let Some(rise) = fx.commit()
            && ctx.persistence.has_ledger()
        {
            let registry = core.firewall.policy().sources();
            let append_res = tokio::select! {
                biased;
                _ = wait_cancelled(cancel_rx) => Err(RemoteMcpError::Ledger("proxy cancelled during ledger commit".into())),
                res = ctx.persistence.ledger_append(rise, registry) => res,
            };
            match append_res {
                Ok(cu) => {
                    if let Some(evidence) = cu.evidence {
                        let _ = core.firewall.absorb(evidence);
                    }
                }
                Err(err) => {
                    let _ = core.firewall.absorb(TAMPERED);
                    fail_session_locked(core, err, ctx).await;
                    return Err(());
                }
            }
        }

        // 2. Append redacted receipts via the locked receipt log worker.
        if ctx.persistence.has_receipts() && !fx.receipts.is_empty() {
            let registry = core.firewall.policy().sources();
            let receipt_res = tokio::select! {
                biased;
                _ = wait_cancelled(cancel_rx) => Err(RemoteMcpError::Receipts("proxy cancelled during receipt write".into())),
                res = ctx.persistence.append_receipts(&fx.receipts, registry) => res,
            };
            if let Err(err) = receipt_res {
                fail_session_locked(core, err, ctx).await;
                return Err(());
            }
        }

        // 3. Enqueue client frames into the byte-bounded outbox, propagating timeout or writer
        // closure immediately.
        for frame in &fx.to_client {
            match ctx
                .outbox
                .push(frame.to_line(), ctx.client_write_timeout, cancel_rx)
                .await
            {
                Ok(()) => {}
                Err(OutboxPushError::Closed) => {
                    fail_session_locked(
                        core,
                        RemoteMcpError::Io(io::Error::new(
                            io::ErrorKind::BrokenPipe,
                            "client output writer closed",
                        )),
                        ctx,
                    )
                    .await;
                    return Err(());
                }
                Err(OutboxPushError::TimedOut) => {
                    ctx.outbox.close_writer();
                    fail_session_locked(
                        core,
                        RemoteMcpError::Io(io::Error::new(
                            io::ErrorKind::TimedOut,
                            "client output stalled past write timeout",
                        )),
                        ctx,
                    )
                    .await;
                    return Err(());
                }
                Err(OutboxPushError::Cancelled) => return Err(()),
            }
        }

        // 4. Sync the active refresh-chain deadline before preparing outbound frames so page 1,
        // subsequent pages, and the refresh timer share the exact same `Instant`. Associate that
        // deadline ONLY with the firewall's internal refresh request id so independent client
        // `tools/list` requests keep their own configured `request_timeout`.
        if let Some(timer) = sync_refresh_deadline_locked(core, ctx) {
            *next_timer = Some(timer);
        }
        let refresh_req_id = core.firewall.active_refresh_request_id();
        let refresh_deadline = core.firewall.active_refresh_chain().and_then(|active_id| {
            core.refresh_chain
                .filter(|(id, _)| *id == active_id)
                .map(|(_, d)| d)
        });

        // Prepare outbound HTTP POSTs with synchronous concurrency-permit checks BEFORE cloning
        // headers; admission never inspects substituted sealed-content sizes.
        for frame in &fx.to_server {
            // If `notifications/cancelled` targets a request still undispatched in the current
            // batch (`ready_jobs`) OR buffered behind `notifications/initialized`, drop that
            // undispatched request locally and suppress the remote cancellation.
            if let Some(cancelled_id) = extract_cancelled_request_id(frame)
                && (remove_ready_job(&mut ready_jobs, &cancelled_id)
                    || (core.initialized_in_flight
                        && remove_queued_post_init_request(core, &cancelled_id)))
            {
                continue;
            }

            let kind = match frame.kind() {
                FrameKind::Request { method, .. } if method == "initialize" => {
                    OutboundKind::Initialize
                }
                FrameKind::Notification { method } if method == "notifications/initialized" => {
                    OutboundKind::InitializedBarrier
                }
                FrameKind::Request { .. } => OutboundKind::Request,
                _ => OutboundKind::ServerReplyOrNotification,
            };

            let queue_behind_init = core.initialized_in_flight && kind != OutboundKind::Initialize;

            // Check count/concurrency limits BEFORE `prepare_post` clones headers or serializes.
            let acquired_permit = if queue_behind_init {
                if core.post_init_queue.len() >= MAX_POST_INIT_QUEUE_ITEMS {
                    fail_session_locked(
                        core,
                        RemoteMcpError::SurveyFailed(
                            "outbound queue behind notifications/initialized exceeded limit",
                        ),
                        ctx,
                    )
                    .await;
                    return Err(());
                }
                None
            } else {
                let permit_res = preacquired_permits.pop().ok_or(()).or_else(|()| {
                    Arc::clone(&ctx.in_flight_permits)
                        .try_acquire_owned()
                        .map_err(|_| ())
                });
                match permit_res {
                    Ok(permit) => Some(permit),
                    Err(()) => {
                        // ONLY `FrameKind::Request` has an upstream firewall entry; server replies
                        // (such as `pong`) also carry an `id` that must NEVER be passed to
                        // `fail_upstream_request`.
                        if let Some(fw_id) = request_id_of(frame) {
                            let fail_fx = core.firewall.fail_upstream_request(
                                fw_id,
                                "too many concurrent remote MCP HTTP requests",
                            );
                            queue.push_back(fail_fx);
                            continue;
                        }
                        fail_session_locked(
                            core,
                            RemoteMcpError::SurveyFailed(
                                "overloaded: unable to dispatch required MCP notification or reply",
                            ),
                            ctx,
                        )
                        .await;
                        return Err(());
                    }
                }
            };

            match core.session.prepare_post(frame) {
                Ok(request) => {
                    let deadline = if refresh_req_id.is_some()
                        && request.request_id.as_ref() == refresh_req_id.as_ref()
                    {
                        refresh_deadline
                    } else {
                        None
                    };
                    let queued_bytes = if queue_behind_init {
                        post_init_charge_bytes(frame, &request, core.firewall.policy())
                    } else {
                        0
                    };
                    let job = OutboundJob {
                        request,
                        kind,
                        deadline,
                        queued_bytes,
                    };
                    if queue_behind_init {
                        if core.post_init_queued_bytes.saturating_add(queued_bytes)
                            > MAX_POST_INIT_QUEUE_BYTES
                        {
                            fail_session_locked(
                                core,
                                RemoteMcpError::SurveyFailed(
                                    "outbound queue behind notifications/initialized exceeded limit",
                                ),
                                ctx,
                            )
                            .await;
                            return Err(());
                        }
                        core.post_init_queued_bytes =
                            core.post_init_queued_bytes.saturating_add(queued_bytes);
                        core.post_init_queue.push_back(job);
                    } else {
                        let permit = acquired_permit.expect("permit acquired for immediate job");
                        debug_assert_eq!(permit.num_permits(), 1);
                        if kind == OutboundKind::InitializedBarrier {
                            core.initialized_in_flight = true;
                        }
                        ready_jobs.push(ReadyDispatch { job, permit });
                    }
                }
                Err(err) => {
                    drop(acquired_permit);
                    if let Some(fw_id) = request_id_of(frame) {
                        let fail_fx = core.firewall.fail_upstream_request(
                            fw_id,
                            "outbound MCP frame violated Streamable HTTP session invariants",
                        );
                        queue.push_back(fail_fx);
                    } else {
                        fail_session_locked(core, RemoteMcpError::Transport(err), ctx).await;
                        return Err(());
                    }
                }
            }
        }
    }

    // Final ownership recheck: never dispatch a request that is no longer pending in the firewall.
    ready_jobs.retain(|ready| {
        ready
            .job
            .request
            .request_id
            .as_ref()
            .is_none_or(|fw_id| core.firewall.is_upstream_pending(fw_id))
    });

    Ok(ready_jobs)
}

/// Returns the request id ONLY when `frame` is a JSON-RPC request (`FrameKind::Request`), never
/// for server replies (`Response`/`Failure`) whose ids belong to the remote server's namespace.
fn request_id_of(frame: &Frame) -> Option<&RequestId> {
    match frame.kind() {
        FrameKind::Request { id, .. } => Some(id),
        _ => None,
    }
}

fn extract_cancelled_request_id(frame: &Frame) -> Option<RequestId> {
    if !matches!(
        frame.kind(),
        FrameKind::Notification { method } if method == "notifications/cancelled"
    ) {
        return None;
    }
    let raw = frame.params()?.get("requestId")?;
    if let Some(n) = raw.as_i64() {
        Some(RequestId::Integer(n))
    } else {
        raw.as_str().map(|s| RequestId::Text(s.to_owned()))
    }
}

fn remove_ready_job(ready_jobs: &mut Vec<ReadyDispatch>, target: &RequestId) -> bool {
    if let Some(pos) = ready_jobs
        .iter()
        .position(|ready| ready.job.request.request_id.as_ref() == Some(target))
    {
        ready_jobs.remove(pos);
        return true;
    }
    false
}

fn post_init_charge_bytes(frame: &Frame, req: &PreparedHttpRequest, policy: &Policy) -> usize {
    let header_bytes: usize = req
        .headers
        .iter()
        .map(|(k, v)| k.as_str().len().saturating_add(v.as_str().len()))
        .sum();
    if matches!(frame.kind(), FrameKind::Request { method, .. } if method == "tools/call") {
        // Content-independent conservative charge derived solely from policy limits so queued
        // `tools/call` frames never leak substituted sealed-reference lengths.
        let den_entry = policy
            .limits()
            .den_bytes
            .checked_div(policy.limits().den_entries)
            .unwrap_or(64 * 1024);
        let static_call_allowance = policy
            .grant()
            .tool_policy
            .max_arg_bytes
            .saturating_add(den_entry)
            .clamp(64 * 1024, MAX_POST_INIT_QUEUE_BYTES / 4);
        header_bytes.saturating_add(static_call_allowance)
    } else {
        // Non-tool-call frames (such as server `ping` replies or notifications) carry no sealed
        // substitutions; charge their exact serialized wire footprint.
        header_bytes.saturating_add(req.body.len())
    }
}

fn remove_queued_post_init_request(core: &mut ProxyCore, target: &RequestId) -> bool {
    if let Some(pos) = core
        .post_init_queue
        .iter()
        .position(|job| job.request.request_id.as_ref() == Some(target))
        && let Some(removed) = core.post_init_queue.remove(pos)
    {
        core.post_init_queued_bytes = core
            .post_init_queued_bytes
            .saturating_sub(removed.queued_bytes);
        return true;
    }
    false
}

fn sync_refresh_deadline_locked(
    core: &mut ProxyCore,
    ctx: &ProxyContext,
) -> Option<(u64, Instant)> {
    match core.firewall.active_refresh_chain() {
        Some(chain_id) => {
            if core
                .refresh_chain
                .is_some_and(|(existing, _)| existing == chain_id)
            {
                return None;
            }
            let deadline = saturating_deadline_after(ctx.request_timeout);
            core.refresh_chain = Some((chain_id, deadline));
            Some((chain_id, deadline))
        }
        None => {
            core.refresh_chain = None;
            ctx.refresh_timer.clear();
            None
        }
    }
}

async fn advance_task_clock_locked(
    core: &mut ProxyCore,
    ctx: &ProxyContext,
    cancel_rx: &mut watch::Receiver<bool>,
) -> Result<(), ()> {
    let now_ms = u64::try_from(ctx.session_start.elapsed().as_millis()).unwrap_or(u64::MAX);
    let fx = core.firewall.expire_tasks_at(now_ms);
    if ctx.persistence.has_receipts() && !fx.receipts.is_empty() {
        let registry = core.firewall.policy().sources();
        let receipt_res = tokio::select! {
            biased;
            _ = wait_cancelled(cancel_rx) => Err(RemoteMcpError::Receipts("proxy cancelled during task expiry receipt write".into())),
            res = ctx.persistence.append_receipts(&fx.receipts, registry) => res,
        };
        if let Err(err) = receipt_res {
            fail_session_locked(core, err, ctx).await;
            return Err(());
        }
    }
    Ok(())
}

/// Synchronizes the idle task-expiry timer atomically under the `core` mutex using the
/// firewall's absolute session-relative deadline so neither concurrent handlers nor unrelated
/// timers (such as a roster-refresh timeout) can postpone task expiry.
fn sync_task_expiry_locked(core: &mut ProxyCore, ctx: &Arc<ProxyContext>) {
    match core.firewall.next_task_expiry_deadline_ms() {
        Some(deadline_ms) => {
            if core
                .task_expiry_deadline_ms
                .is_some_and(|existing| existing == deadline_ms)
            {
                return;
            }
            let now_ms = u64::try_from(ctx.session_start.elapsed().as_millis()).unwrap_or(u64::MAX);
            let remaining_ms = deadline_ms.saturating_sub(now_ms);
            core.task_expiry_gen = core.task_expiry_gen.saturating_add(1);
            core.task_expiry_deadline_ms = Some(deadline_ms);
            let generation = core.task_expiry_gen;
            let delay = Duration::from_millis(remaining_ms);
            let mut cancel_rx = ctx.cancel_tx.subscribe();
            let ctx_for_task = Arc::clone(ctx);
            let handle = tokio::spawn(async move {
                tokio::select! {
                    biased;
                    _ = wait_cancelled(&mut cancel_rx) => return,
                    _ = tokio::time::sleep(delay) => {}
                }
                ctx_for_task.task_expiry_timer.clear_if_chain(generation);
                fire_task_expiry(ctx_for_task, generation).await;
            });
            ctx.task_expiry_timer
                .replace_if_newer(generation, handle.abort_handle());
        }
        None => {
            core.task_expiry_deadline_ms = None;
            ctx.task_expiry_timer.clear();
        }
    }
}

async fn fire_task_expiry(ctx: Arc<ProxyContext>, generation: u64) {
    let mut cancel_rx = ctx.cancel_tx.subscribe();
    let mut core = ctx.core.lock().await;
    if core.fatal.is_some() || core.task_expiry_gen != generation {
        return;
    }
    core.task_expiry_deadline_ms = None;
    if advance_task_clock_locked(&mut core, &ctx, &mut cancel_rx)
        .await
        .is_err()
    {
        return;
    }
    sync_task_expiry_locked(&mut core, &ctx);
}

async fn fail_session_locked(core: &mut ProxyCore, err: RemoteMcpError, ctx: &ProxyContext) {
    if core.fatal.is_none() {
        core.fatal = Some(err);
    }
    ctx.shutting_down.store(true, Ordering::Release);
    ctx.refresh_timer.clear();
    ctx.task_expiry_timer.clear();
    let _ = ctx.cancel_tx.send(true);
    core.initialized_in_flight = false;
    core.post_init_queue.clear();
    core.post_init_queued_bytes = 0;
    let exit_fx = core.firewall.on_server_exit();
    if ctx.persistence.has_receipts() && !exit_fx.receipts.is_empty() {
        let registry = core.firewall.policy().sources();
        let _ = ctx
            .persistence
            .append_receipts(&exit_fx.receipts, registry)
            .await;
    }
    let best_effort_budget = ctx.client_write_timeout.min(Duration::from_secs(2));
    for frame in &exit_fx.to_client {
        if !ctx
            .outbox
            .push_best_effort(frame.to_line(), best_effort_budget)
            .await
        {
            break;
        }
    }
}

async fn catch_up_ledger_locked(
    core: &mut ProxyCore,
    persistence: &PersistenceClient,
    cancel_rx: &mut watch::Receiver<bool>,
) -> Result<(), RemoteMcpError> {
    if !persistence.has_ledger() {
        return Ok(());
    }
    let registry = core.firewall.policy().sources();
    let res = tokio::select! {
        biased;
        _ = wait_cancelled(cancel_rx) => Err(RemoteMcpError::Ledger("proxy cancelled during ledger catch-up".into())),
        res = persistence.ledger_catch_up(registry) => res,
    };
    match res {
        Ok(cu) => {
            if let Some(evidence) = cu.evidence {
                let _ = core.firewall.absorb(evidence);
            }
            Ok(())
        }
        Err(err) => {
            let _ = core.firewall.absorb(TAMPERED);
            Err(err)
        }
    }
}

async fn wait_tasks_idle(ctx: &ProxyContext) {
    loop {
        let notified = ctx.tasks_idle.notified();
        if ctx.active_tasks.load(Ordering::Acquire) == 0 {
            return;
        }
        notified.await;
    }
}

fn build_http_client(
    endpoint: &EndpointUrl,
    connect_timeout: Duration,
) -> Result<reqwest::Client, RemoteMcpError> {
    let mut builder = reqwest::Client::builder()
        .redirect(reqwest::redirect::Policy::none())
        .connect_timeout(connect_timeout)
        .user_agent(concat!("wolfgang-mcp-http/", env!("CARGO_PKG_VERSION")));
    if endpoint.is_loopback() {
        builder = builder.no_proxy();
    }
    builder
        .build()
        .map_err(|e| RemoteMcpError::HttpClientBuild(e.to_string()))
}

async fn send_prepared_request(
    client: &reqwest::Client,
    req: &PreparedHttpRequest,
) -> Result<reqwest::Response, RemoteMcpError> {
    let mut headers = HeaderMap::with_capacity(req.headers.len());
    for (name, value) in &req.headers {
        let hname = ReqHeaderName::from_bytes(name.as_str().as_bytes())
            .map_err(|_| HttpTransportError::InvalidHeader("invalid outbound header name"))?;
        let hval = ReqHeaderValue::from_str(value.as_str())
            .map_err(|_| HttpTransportError::InvalidHeader("invalid outbound header value"))?;
        headers.insert(hname, hval);
    }
    let builder = match req.method {
        HttpMethod::Post => client
            .post(req.url.as_str())
            .headers(headers)
            .body(req.body.clone()),
        HttpMethod::Delete => client.delete(req.url.as_str()).headers(headers),
    };
    builder
        .send()
        .await
        .map_err(|_| RemoteMcpError::SurveyFailed("remote HTTP transport send failed"))
}

fn extract_response_head(resp: &reqwest::Response) -> Result<HttpResponseHead, HttpTransportError> {
    let mut headers = Vec::new();
    for (name, value) in resp.headers() {
        let name_str = name.as_str();
        match value.to_str() {
            Ok(val_str) => headers.push((name_str.to_owned(), val_str.to_owned())),
            Err(_) => {
                if name_str.eq_ignore_ascii_case("content-type")
                    || name_str.eq_ignore_ascii_case("mcp-session-id")
                {
                    return Err(HttpTransportError::InvalidHeader(
                        "non-ASCII response header value",
                    ));
                }
            }
        }
    }
    Ok(HttpResponseHead::new(resp.status().as_u16(), headers))
}

fn generate_session_secrets() -> (u64, [u8; 32]) {
    let mut raw = [0u8; 40];
    let filled = File::open("/dev/urandom")
        .and_then(|mut f| f.read_exact(&mut raw))
        .is_ok();
    if !filled {
        for (idx, chunk) in raw.chunks_mut(8).enumerate() {
            let mut hasher = Sha256::new();
            hasher.update(b"wolfgang-mcp-http:seed:v1");
            hasher.update(std::process::id().to_be_bytes());
            hasher.update((idx as u64).to_be_bytes());
            let mut rs = std::collections::hash_map::RandomState::new().build_hasher();
            rs.write_usize(idx);
            hasher.update(rs.finish().to_be_bytes());
            let digest = hasher.finalize();
            chunk.copy_from_slice(&digest[..chunk.len()]);
        }
    }
    let nonce = u64::from_le_bytes(raw[..8].try_into().expect("8 bytes"));
    let mut seed = [0u8; 32];
    seed.copy_from_slice(&raw[8..40]);
    (nonce, seed)
}

#[cfg(test)]
mod tests {
    use super::*;
    use wolfgang_mcp::streamable_http::TlsPolicy;

    #[test]
    fn parse_header_from_env_validates_and_redacts_options_debug() {
        let (name, val) = parse_header_from_lookup("Authorization=MY_TOKEN", |var| {
            assert_eq!(var, "MY_TOKEN");
            Some("Bearer cred-value-999".into())
        })
        .unwrap();
        assert_eq!(name.as_str(), "authorization");
        assert_eq!(val.as_str(), "Bearer cred-value-999");

        assert!(parse_header_from_lookup("Authorization=MISSING", |_| None).is_err());
        assert!(parse_header_from_lookup("MCP-Session-Id=TOK", |_| Some("abc".into())).is_err());
        assert!(parse_header_from_lookup("Authorization=BAD-VAR", |_| Some("x".into())).is_err());
        assert!(
            parse_header_from_lookup("Authorization=TOK", |_| Some("Bearer a\r\nEvil: 1".into()))
                .is_err()
        );

        let endpoint = EndpointUrl::parse(
            "https://mcp.example.com/v1/mcp?api_key=query-cred-111",
            TlsPolicy::default(),
        )
        .unwrap();
        let pin_opts = RemotePinOptions {
            endpoint,
            headers: vec![(name, val)],
            timeout: DEFAULT_REQUEST_TIMEOUT,
            connect_timeout: DEFAULT_CONNECT_TIMEOUT,
        };
        let dbg = format!("{pin_opts:?}");
        assert!(!dbg.contains("query-cred-111"));
        assert!(!dbg.contains("cred-value-999"));
    }

    #[tokio::test]
    async fn oversized_client_line_truncates_salvage_head_to_cap() {
        let mut payload = vec![b'a'; MAX_SALVAGE_HEAD_BYTES * 2];
        payload.push(b'\n');
        let mut reader = BufReader::new(payload.as_slice());
        match read_bounded_line(&mut reader, MAX_SALVAGE_HEAD_BYTES + 1024)
            .await
            .unwrap()
        {
            ClientLine::Oversized(head) => assert_eq!(head.len(), MAX_SALVAGE_HEAD_BYTES),
            _ => panic!("expected oversized"),
        }
    }

    #[tokio::test]
    async fn refresh_timer_slot_replaces_and_clears_sleeping_timers_without_accumulation() {
        let slot = RefreshTimerSlot::default();
        let live_timers = Arc::new(AtomicUsize::new(0));

        struct LiveGuard(Arc<AtomicUsize>);
        impl Drop for LiveGuard {
            fn drop(&mut self) {
                self.0.fetch_sub(1, Ordering::AcqRel);
            }
        }

        // Simulate 30 rapid refresh chains with a 60s timeout, each replaced or cleared on finish.
        for chain_id in 1..=30u64 {
            let live = Arc::clone(&live_timers);
            live.fetch_add(1, Ordering::AcqRel);
            let handle = tokio::spawn(async move {
                let _g = LiveGuard(live);
                tokio::time::sleep(Duration::from_secs(60)).await;
            });
            slot.replace(chain_id, handle.abort_handle());
            tokio::task::yield_now().await;
            assert!(slot.is_active());
            slot.clear();
            tokio::task::yield_now().await;
            assert!(!slot.is_active());
        }

        // Every aborted sleeping timer must have exited cleanly: 0 timers retained.
        let deadline = Instant::now() + Duration::from_secs(2);
        while live_timers.load(Ordering::Acquire) != 0 {
            assert!(Instant::now() < deadline, "aborted refresh timers leaked");
            tokio::time::sleep(Duration::from_millis(5)).await;
        }
        assert_eq!(live_timers.load(Ordering::Acquire), 0);
    }

    #[tokio::test]
    async fn task_registry_two_phase_protocol_cannot_leak_on_completion_or_abort_race() {
        // Case A: Task finishes and calls `complete(tid)` BEFORE parent calls `attach(tid, handle)`.
        let reg = TaskRegistry::default();
        let tid = reg.reserve();
        assert_eq!(reg.live_count(), 1);
        let handle = tokio::spawn(async {});
        let abort_handle = handle.abort_handle();
        handle.await.unwrap();
        reg.complete(tid);
        assert_eq!(reg.live_count(), 0);
        // Late `attach` after completion must NOT resurrect the finished handle.
        reg.attach(tid, abort_handle);
        assert_eq!(reg.live_count(), 0);

        // Case B: `abort_all()` fires AFTER `reserve()` and BEFORE `attach()`.
        let reg2 = TaskRegistry::default();
        let tid2 = reg2.reserve();
        reg2.abort_all();
        let handle2 = tokio::spawn(async move {
            std::future::pending::<()>().await;
        });
        reg2.attach(tid2, handle2.abort_handle());
        assert_eq!(reg2.live_count(), 0);
        let join_err = tokio::time::timeout(Duration::from_secs(2), handle2)
            .await
            .expect("late attach after abort_all must abort the task immediately")
            .expect_err("aborted task must return JoinError");
        assert!(join_err.is_cancelled());

        // Also verify `request_id_of` never matches server replies (Response/Failure).
        assert!(request_id_of(&Frame::request(RequestId::Integer(7), "ping", json!({}))).is_some());
        assert!(request_id_of(&Frame::response(RequestId::Integer(7), json!({}))).is_none());
        assert!(
            request_id_of(&Frame::failure(
                Some(RequestId::Integer(7)),
                wolfgang_mcp::frame::RpcErrorCode::InternalError,
                "err",
            ))
            .is_none()
        );
    }

    #[tokio::test]
    async fn refresh_timer_slot_replace_if_newer_ignores_out_of_order_stale_generation() {
        let slot = RefreshTimerSlot::default();
        let newer = tokio::spawn(async { std::future::pending::<()>().await });
        assert!(slot.replace_if_newer(2, newer.abort_handle()));
        let stale = tokio::spawn(async { std::future::pending::<()>().await });
        assert!(!slot.replace_if_newer(1, stale.abort_handle()));
        // Stale generation 1 must be aborted immediately while generation 2 remains active.
        let stale_err = tokio::time::timeout(Duration::from_secs(2), stale)
            .await
            .expect("stale timer must abort promptly")
            .expect_err("stale timer must be cancelled");
        assert!(stale_err.is_cancelled());
        assert!(slot.is_active());
        assert!(!newer.is_finished());
        slot.clear();
        let newer_err = tokio::time::timeout(Duration::from_secs(2), newer)
            .await
            .expect("clearing slot must abort active timer")
            .expect_err("active timer must be cancelled");
        assert!(newer_err.is_cancelled());
    }
}
