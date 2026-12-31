//! The firewall: a deterministic state machine between one MCP client and one wrapped server.
//!
//! Invariants:
//! - Closed routing. Every (direction, kind, method) has a rule; anything else is answered
//!   locally or dropped. A response's meaning comes from the pending entry it answers,
//!   never from its own payload.
//! - The firewall owns every forwarded request id and every list cursor, in both directions.
//!   A response is relayed only if it consumes a live entry, so unknown, duplicate, and
//!   post-cancel answers die here; a cancel removes its entry at once.
//! - Every request is answered exactly once while the session lives: a server answer the
//!   firewall cannot admit (malformed, oversized) still resolves its entry with an error.
//! - Everything the server writes is content unless an operator pin covers it exactly. Content
//!   is inspected in full and labelled with the server's (or tool's) emission, joined with
//!   everything the server has been given ([`Firewall`]'s `held` label) and with what
//!   inspection found; the trail rises by that label before the content is released:
//!   [`Effects::commit`] names the label the runtime must persist before writing to the client.
//! - Every client request that carries data (tool arguments, resource reads, prompt and
//!   completion arguments, answers to server requests) is egress: the call label (the trail
//!   joined with any sealed references substituted into it) must pass the sink's
//!   [`wolves::Clearance`], and the payload must pass beowulf's `enforce_tool_call`. Only the
//!   permit's sanitized payload is forwarded. A tool explicitly opted into `release: "elicit"`
//!   may request a single-use human-release token via MCP form elicitation when denied only by
//!   clearance (never `beowulf` and never `RestrictedBeyondBoundary`); the trail never lowers
//!   and the receipt records `"human_release"` in `vouches`.
//! - Sealed content given to the server stays labelled: unless the tool is vouched not to echo
//!   its arguments, the server's `held` label rises by it, and everything the server says
//!   afterwards carries it.
//! - A refusal that read no sealed content changes nothing but the receipts. A refusal that did
//!   read sealed content raises the trail by the label of every reference involved first.
//! - Sealed outcomes are indistinguishable to the client: results, errors, withheld and
//!   oversized content all produce the same handle, carrying only the tool's declared label.
//! - Tasks are off by default (`server.tasks = false`): capabilities are stripped, `task`
//!   parameters removed, task results withheld, and `tasks/*` refused. When `server.tasks = true`,
//!   only admitted `tools/call` requests may create tasks; every server task id is replaced by a
//!   firewall-minted handle bound to the originating tool's spoor profile, `tasks/list` is
//!   answered locally from tracked handles, and sealed-tool tasks conceal server metadata and
//!   error distinctions while sealing their final `tasks/result` behind the usual `spoor:` handle.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use beowulf::{EnforcementRejection, EnforcerConfigError, PolicyEnforcer, mask_sensitive_text};
use serde_json::{Map, Value, json};
use wolves::{FlowViolation, PolicyViolation, Reach, Spoor, Trail};

use crate::{
    canon::Digest,
    den::{Den, ENTRY_OVERHEAD, Entry, SealRef, Sealed},
    frame::{
        Envelope, Frame, FrameKind, IdEvidence, Inbound, RequestId, RpcErrorCode, Salvage, Shape,
        read_line, salvage,
    },
    inspect::inspect,
    policy::{Policy, ReleaseMode, ResultMode, ToolProfile},
    receipt::{Direction, Receipt, Verdict, label_json},
    release::{
        ReleaseAnswer, ReleaseToken, build_elicitation_params, is_releaseable_flow,
        parse_release_answer,
    },
    roster::{Roster, Standing, TaskSupport},
    strict,
    tasks::{
        MAX_TASKS_LIST_PAGE, RevealTaskMeta, TaskHandle, TaskInsertError, TaskStatus, TaskTable,
        sanitize_task_param, sealed_task_object, validate_server_task_id,
    },
};

const SEALED_CANCEL_UNCONFIRMED: &str = "wolfgang-mcp could not confirm task cancellation";

/// Protocol revisions whose message shapes the firewall models.
pub const KNOWN_VERSIONS: [&str; 5] = [
    "2024-11-05",
    "2025-03-26",
    "2025-06-18",
    "2025-11-25",
    "2026-07-28",
];
/// Firewall tool that reveals a sealed result.
pub const UNSEAL_TOOL: &str = "wolfgang_unseal";
/// Firewall tool that reports the session's spoor.
pub const SPOOR_TOOL: &str = "wolfgang_spoor";
/// `serverInfo.version` the client sees: the firewall's, since the server's would be content.
pub const RELAYED_VERSION: &str = concat!("wolfgang-mcp/", env!("CARGO_PKG_VERSION"));

/// JSON-RPC code 2026-07-28 assigns to an unsupported protocol version.
const UNSUPPORTED_PROTOCOL_VERSION: i64 = -32022;
const PROTOCOL_VERSION_META: &str = "io.modelcontextprotocol/protocolVersion";
const CLIENT_CAPABILITIES_META: &str = "io.modelcontextprotocol/clientCapabilities";
const CLIENT_INFO_META: &str = "io.modelcontextprotocol/clientInfo";
/// Server cursors remembered per session; older firewall cursors stop resolving.
const MAX_CURSORS: usize = 64;
/// Longest server cursor relayed; longer ones end pagination rather than being stored.
pub const MAX_CURSOR_BYTES: usize = 4096;
/// Longest client progress token kept; longer ones are dropped (no progress is relayed).
pub const MAX_PROGRESS_TOKEN_BYTES: usize = 128;
/// Stored items (unsealed results, substituted references, resumed cursors, reports) one
/// inbound line may copy out. A count, not a size, so refusing never reveals a sealed size.
pub const MAX_EXPANSIONS_PER_LINE: u32 = 16;
/// Sealed references listed by `wolfgang_spoor`: the most recent, oldest first.
const MAX_REPORTED_REFERENCES: usize = 64;
/// Most pages a firewall-initiated `tools/list` refresh will fetch before failing closed.
const MAX_REFRESH_PAGES: usize = 64;
/// Most `notifications/tools/list_changed` restarts allowed in one refresh chain before failing
/// closed so a server spamming notifications cannot loop forever.
const MAX_REFRESH_RESTARTS: usize = 4;
/// Aggregate retained byte budget across all `tools/call` requests awaiting a roster refresh.
pub const MAX_DEFERRED_BYTES: usize = 4 << 20;
/// Most concurrent human-release elicitations awaiting operator approval.
pub const MAX_PENDING_RELEASES: usize = 16;
/// Aggregate retained byte budget across all `tools/call` requests awaiting human release.
pub const MAX_PENDING_RELEASE_BYTES: usize = 4 << 20;
/// Upper bound on the wire length of a single sealed reference (`spoor:<16 hex>:<u64>`).
const MAX_SEAL_REF_BYTES: usize = 48;
const CURSOR_PREFIX: &str = "wolfgang:";
const TASK_CURSOR_PREFIX: &str = "wolfgang-tasks:";

/// What one step asks the runtime to do.
///
/// Write order matters: persist [`Effects::commit`] (when present) before writing any frame in
/// `to_client`, because those frames may reveal content the committed label covers.
#[must_use = "effects carry frames and the label to commit before revealing them"]
#[derive(Default)]
pub struct Effects {
    /// Frames for the client, in order.
    pub to_client: Vec<Frame>,
    /// Frames for the server, in order.
    pub to_server: Vec<Frame>,
    /// One record per decision.
    pub receipts: Vec<Receipt>,
    commit: Option<Spoor>,
}

impl Effects {
    /// The trail's new label if this step raised it.
    pub fn commit(&self) -> Option<Spoor> {
        self.commit
    }
}

/// Counts only: frames carry content, so debug output never prints them.
impl core::fmt::Debug for Effects {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Effects")
            .field("to_client", &self.to_client.len())
            .field("to_server", &self.to_server.len())
            .field("receipts", &self.receipts.len())
            .field("commit", &self.commit.is_some())
            .finish()
    }
}

/// The firewall for one session with one server.
pub struct Firewall {
    policy: Policy,
    enforcer: PolicyEnforcer,
    trail: Trail,
    /// Join of every sealed label the server has been given (it may say it again).
    held: Spoor,
    roster: Roster,
    /// Whether the roster reflects a complete `tools/list` sweep with no newer `list_changed`.
    roster_fresh: bool,
    /// Monotonic generation bumped on every `notifications/tools/list_changed` so a stale
    /// client-initiated `tools/list` answer from an earlier generation cannot clobber a newer sweep.
    roster_epoch: u64,
    /// Admitted tool names observed in the latest complete `tools/list` sweep (so tools removed
    /// by the server on `list_changed` cannot still be called while `roster` retains sticky
    /// first-sighting digests and quarantines).
    listed_tools: Option<BTreeSet<String>>,
    /// Active firewall-initiated `tools/list` refresh awaiting the server's page answer.
    refresh: Option<InternalRefresh>,
    /// Monotonic id for each fresh internal refresh chain (shared across pages and restarts).
    next_refresh_chain: u64,
    /// Client `tools/call` requests held until the active roster refresh finishes.
    deferred_calls: DeferredQueue,
    /// Refresh chain lineage carried by deferred calls that have not yet drained, so a
    /// same-batch or pre-drain invalidation preserves chain id, restart count, and protocol meta.
    deferred_lineage: Option<RefreshLineage>,
    /// Latest sanitized 2026-07-28 per-request protocol context (excluding progress tokens),
    /// preserved on firewall-initiated `tools/list` requests so modern servers accept them.
    protocol_meta: Option<Value>,
    /// Whether the client advertised form elicitation in `initialize`.
    init_form_elicitation: bool,
    /// Protocol version agreed in the latest accepted `initialize` response.
    negotiated_version: Option<&'static str>,
    /// Independent per-process 256-bit secret seed for single-use human-release tokens.
    /// `None` disables human-release elicitation (fail closed) until supplied via
    /// [`Firewall::with_release_seed`].
    release_seed: Option<[u8; 32]>,
    next_release_serial: u64,
    den: Den,
    tasks: TaskTable<TaskRecord>,
    /// Monotonic firewall clock in milliseconds, advanced by the runtime via `expire_tasks_at`.
    clock_ms: u64,
    next_id: i64,
    upstream: BTreeMap<i64, Upstream>,
    client_index: BTreeMap<RequestId, i64>,
    downstream: DownstreamTable,
    cursors: VecDeque<(u64, Value)>,
    next_cursor: u64,
    /// Separate bounded cursor table for local `tasks/list` keyset pagination (stores the last
    /// emitted monotonic [`TaskHandle::serial`]), isolated from server-backed cursors.
    task_cursors: VecDeque<(u64, u64)>,
    next_task_cursor: u64,
    calls: u16,
    /// Stored items this step has copied out; see [`MAX_EXPANSIONS_PER_LINE`].
    expansions: u32,
    /// Locally settled sealed-task operations queued until the current batch finishes so
    /// in-batch `tasks/list`, `wolfgang_spoor`, `duplicate_id`, `max_pending`, and same-batch
    /// `notifications/cancelled` behave identically for local and remote sealed tasks.
    step_local_task_ops: Vec<DeferredLocalTaskOp>,
    /// Index of client request ids currently held in `step_local_task_ops` for O(log n)
    /// duplicate-id checks during large batches.
    step_local_task_ids: BTreeSet<RequestId>,
}

#[derive(Debug)]
enum DeferredLocalTaskOp {
    Get {
        client_id: RequestId,
        handle: TaskHandle,
        status_view: &'static str,
        requested_ttl: Option<u64>,
        tool: Option<String>,
    },
    Cancel {
        client_id: RequestId,
        handle: TaskHandle,
        tool: Option<String>,
    },
    Result {
        client_id: RequestId,
        handle: TaskHandle,
        modern: bool,
    },
}

impl DeferredLocalTaskOp {
    fn client_id(&self) -> &RequestId {
        match self {
            Self::Get { client_id, .. }
            | Self::Cancel { client_id, .. }
            | Self::Result { client_id, .. } => client_id,
        }
    }

    fn handle(&self) -> TaskHandle {
        match self {
            Self::Get { handle, .. }
            | Self::Cancel { handle, .. }
            | Self::Result { handle, .. } => *handle,
        }
    }
}

/// Counts and the trail only: pending entries, cursors, and the den hold content.
impl core::fmt::Debug for Firewall {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Firewall")
            .field("spoor", &self.trail.current())
            .field("upstream", &self.upstream.len())
            .field("deferred_calls", &self.deferred_calls.len())
            .field("refreshing", &self.refresh.is_some())
            .field("downstream", &self.downstream.len())
            .field("sealed", &self.den.len())
            .field("tasks", &self.tasks.len())
            .field("calls", &self.calls)
            .finish_non_exhaustive()
    }
}

/// A client request forwarded to the server.
#[derive(Debug)]
struct Upstream {
    client_id: RequestId,
    kind: UpstreamKind,
    progress: Option<Value>,
    modern: bool,
}

#[derive(Debug)]
enum UpstreamKind {
    Initialize,
    Discover,
    Ping,
    ToolsList { first_page: bool, epoch: u64 },
    ToolsCall(Box<Call>),
    TasksGet { handle: TaskHandle },
    TasksResult { handle: TaskHandle },
    TasksCancel { handle: TaskHandle },
    Content { method: &'static str, mrtr: bool },
}

impl UpstreamKind {
    /// The method the client called.
    fn method(&self) -> &'static str {
        match self {
            Self::Initialize => "initialize",
            Self::Discover => "server/discover",
            Self::Ping => "ping",
            Self::ToolsList { .. } => "tools/list",
            Self::ToolsCall(_) => "tools/call",
            Self::TasksGet { .. } => "tasks/get",
            Self::TasksResult { .. } => "tasks/result",
            Self::TasksCancel { .. } => "tasks/cancel",
            Self::Content { method, .. } => method,
        }
    }

    /// The tool called, as receipts may record it.
    fn tool(&self) -> Option<String> {
        match self {
            Self::ToolsCall(call) => receipt_name(&call.tool),
            _ => None,
        }
    }
}

#[derive(Clone, Debug)]
struct Call {
    tool: String,
    profile: ToolProfile,
    context: Spoor,
    task_requested: bool,
    requested_ttl_ms: Option<u64>,
}

enum TaskBacking {
    /// Tracked remotely on the wrapped server (server `taskId` held in `TaskTable`).
    Remote,
    /// Locally settled terminal sealed task (compacted and byte-budgeted immediately), keeping
    /// sealed creation outcomes uniform until `tasks/result` seals the outcome behind `spoor:`.
    Local { sealed: Sealed, label: Spoor },
}

impl core::fmt::Debug for TaskBacking {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Remote => f.write_str("Remote"),
            Self::Local { label, .. } => f
                .debug_struct("Local")
                .field("label", label)
                .finish_non_exhaustive(),
        }
    }
}

#[derive(Debug)]
struct TaskRecord {
    call: Call,
    status: TaskStatus,
    backing: TaskBacking,
    /// Sanitized Reveal metadata for complete MCP 2025-11-25 `Task` objects (`None` for sealed).
    reveal_meta: Option<RevealTaskMeta>,
    /// Monotonic `clock_ms` deadline at which this task expires, if bounded by a TTL.
    expires_at_ms: Option<u64>,
    /// Labels observed on server task metadata (`CreateTaskResult`, `tasks/get`, `tasks/cancel`,
    /// `notifications/tasks/status`) for sealed tasks, joined when the final outcome is sealed.
    observed_meta_label: Spoor,
    /// Set when inspection blocked or invalidated server task metadata on a sealed task, forcing
    /// the eventual `tasks/result` outcome to be sealed as `Outcome::Withheld`.
    meta_blocked: bool,
    /// Set once the client has issued `tasks/cancel` for this handle, allowing later validated
    /// `cancelled` status observations (`tasks/get` or `notifications/tasks/status`) to retire a
    /// sealed task without leaking unrequested server-side cancellation.
    cancel_requested: bool,
    /// Set once the task is confirmed cancelled or TTL-expired while a sibling op is in flight.
    retired: bool,
}

#[derive(Debug)]
struct InternalRefresh {
    fw_id: i64,
    chain: u64,
    pages: usize,
    restarts: usize,
    dirty: bool,
    meta: Option<Value>,
    sweep_seen: BTreeSet<String>,
}

#[derive(Debug)]
struct RefreshLineage {
    chain: u64,
    restarts: usize,
    meta: Option<Value>,
}

#[derive(Debug)]
struct DeferredToolCall {
    id: RequestId,
    name: String,
    arguments: Value,
    input_responses: Option<Value>,
    request_state: Option<Value>,
    task: Option<Value>,
    meta: Option<Value>,
    progress: Option<Value>,
    modern: bool,
    can_elicit: bool,
    arg_refs: usize,
    retained_bytes: usize,
}

/// Bounded queue of deferred `tools/call` requests awaiting a roster refresh.
///
/// Invariant: `bytes` always equals the sum of `retained_bytes` across `calls`.
#[derive(Debug, Default)]
struct DeferredQueue {
    calls: VecDeque<DeferredToolCall>,
    bytes: usize,
}

impl DeferredQueue {
    fn len(&self) -> usize {
        self.calls.len()
    }

    fn is_empty(&self) -> bool {
        self.calls.is_empty()
    }

    fn contains_id(&self, id: &RequestId) -> bool {
        self.calls.iter().any(|call| call.id == *id)
    }

    fn front(&self) -> Option<&DeferredToolCall> {
        self.calls.front()
    }

    fn remaining_bytes(&self, limit: usize) -> usize {
        limit.saturating_sub(self.bytes)
    }

    fn push(&mut self, call: DeferredToolCall) {
        self.bytes = self.bytes.saturating_add(call.retained_bytes);
        self.calls.push_back(call);
    }

    fn pop_front(&mut self) -> Option<DeferredToolCall> {
        let call = self.calls.pop_front()?;
        self.bytes = self.bytes.saturating_sub(call.retained_bytes);
        debug_assert!(!self.calls.is_empty() || self.bytes == 0);
        Some(call)
    }

    fn remove_by_id(&mut self, id: &RequestId) -> Option<DeferredToolCall> {
        let idx = self.calls.iter().position(|call| call.id == *id)?;
        let call = self.calls.remove(idx)?;
        self.bytes = self.bytes.saturating_sub(call.retained_bytes);
        debug_assert!(!self.calls.is_empty() || self.bytes == 0);
        Some(call)
    }

    fn take_all(&mut self) -> VecDeque<DeferredToolCall> {
        self.bytes = 0;
        core::mem::take(&mut self.calls)
    }
}

/// A request sent from the firewall toward the client.
#[derive(Debug)]
enum Downstream {
    /// Forwarded from the wrapped server.
    Relayed {
        server_id: RequestId,
        method: &'static str,
    },
    /// Firewall-initiated human-release elicitation for a held `tools/call`.
    HumanRelease(Box<PendingRelease>),
}

/// One `tools/call` awaiting a single-use human-release approval token.
#[derive(Debug)]
struct PendingRelease {
    client_id: RequestId,
    tool: Box<str>,
    profile: ToolProfile,
    approved_label: Spoor,
    refs: Option<Spoor>,
    flow_reasons: Vec<&'static str>,
    roster_epoch: u64,
    checked_json: Box<str>,
    task: Option<Value>,
    args_digest: Digest,
    token: ReleaseToken,
    meta: Option<Value>,
    progress: Option<Value>,
    modern: bool,
    retained_bytes: usize,
}

/// Requests awaiting an answer from the client, keeping server-id, client-id, and retained-byte
/// indexes synchronized across every insertion and removal path.
#[derive(Debug, Default)]
struct DownstreamTable {
    entries: BTreeMap<i64, Downstream>,
    server_index: BTreeMap<RequestId, i64>,
    release_index: BTreeMap<RequestId, i64>,
    release_bytes: usize,
}

impl DownstreamTable {
    fn len(&self) -> usize {
        self.entries.len()
    }

    fn release_count(&self) -> usize {
        self.release_index.len()
    }

    fn remaining_release_bytes(&self, limit: usize) -> usize {
        limit.saturating_sub(self.release_bytes)
    }

    fn contains_server_id(&self, id: &RequestId) -> bool {
        self.server_index.contains_key(id)
    }

    fn contains_release_client_id(&self, id: &RequestId) -> bool {
        self.release_index.contains_key(id)
    }

    fn keys(&self) -> Vec<i64> {
        self.entries.keys().copied().collect()
    }

    fn insert_relayed(&mut self, fw: i64, server_id: RequestId, method: &'static str) {
        self.server_index.insert(server_id.clone(), fw);
        self.entries
            .insert(fw, Downstream::Relayed { server_id, method });
    }

    fn insert_release(&mut self, fw: i64, pending: PendingRelease) {
        self.release_bytes = self.release_bytes.saturating_add(pending.retained_bytes);
        self.release_index.insert(pending.client_id.clone(), fw);
        self.entries
            .insert(fw, Downstream::HumanRelease(Box::new(pending)));
    }

    fn remove(&mut self, fw: i64) -> Option<Downstream> {
        let entry = self.entries.remove(&fw)?;
        match &entry {
            Downstream::Relayed { server_id, .. } => {
                self.server_index.remove(server_id);
            }
            Downstream::HumanRelease(pending) => {
                self.release_index.remove(&pending.client_id);
                self.release_bytes = self.release_bytes.saturating_sub(pending.retained_bytes);
                debug_assert!(!self.release_index.is_empty() || self.release_bytes == 0);
            }
        }
        Some(entry)
    }

    fn remove_by_server_id(&mut self, server_id: &RequestId) -> Option<i64> {
        let fw = self.server_index.remove(server_id)?;
        let removed = self.entries.remove(&fw);
        debug_assert!(matches!(removed, Some(Downstream::Relayed { .. })));
        Some(fw)
    }

    fn remove_release_by_client_id(
        &mut self,
        client_id: &RequestId,
    ) -> Option<(i64, Box<PendingRelease>)> {
        let fw = self.release_index.remove(client_id)?;
        match self.entries.remove(&fw) {
            Some(Downstream::HumanRelease(pending)) => {
                self.release_bytes = self.release_bytes.saturating_sub(pending.retained_bytes);
                debug_assert!(!self.release_index.is_empty() || self.release_bytes == 0);
                Some((fw, pending))
            }
            other => {
                debug_assert!(other.is_none());
                None
            }
        }
    }

    fn take_all(&mut self) -> BTreeMap<i64, Downstream> {
        self.server_index.clear();
        self.release_index.clear();
        self.release_bytes = 0;
        core::mem::take(&mut self.entries)
    }
}

enum Outcome {
    Result(Value),
    Error(Value),
    Withheld,
}

impl Firewall {
    /// Builds a firewall for `policy`; sealed references carry `nonce`.
    ///
    /// Human-release elicitation stays disabled until an independent 256-bit secret seed is
    /// configured via [`Firewall::with_release_seed`], so observing sealed `spoor:` references
    /// can never make release tokens predictable.
    pub fn new(policy: Policy, nonce: u64) -> Result<Self, EnforcerConfigError> {
        let enforcer = PolicyEnforcer::new(policy.grant().clone(), policy.inspection().clone())?;
        let limits = policy.limits();
        Ok(Self {
            trail: Trail::new(policy.floor()),
            held: Spoor::PRISTINE,
            den: Den::new(nonce, limits.den_entries, limits.den_bytes),
            tasks: TaskTable::new(nonce),
            clock_ms: 0,
            roster: Roster::default(),
            roster_fresh: false,
            roster_epoch: 0,
            listed_tools: None,
            refresh: None,
            next_refresh_chain: 1,
            deferred_calls: DeferredQueue::default(),
            deferred_lineage: None,
            protocol_meta: None,
            init_form_elicitation: false,
            negotiated_version: None,
            release_seed: None,
            next_release_serial: 0,
            enforcer,
            policy,
            next_id: 1,
            upstream: BTreeMap::new(),
            client_index: BTreeMap::new(),
            downstream: DownstreamTable::default(),
            cursors: VecDeque::new(),
            next_cursor: 0,
            task_cursors: VecDeque::new(),
            next_task_cursor: 0,
            calls: 0,
            expansions: 0,
            step_local_task_ops: Vec::new(),
            step_local_task_ids: BTreeSet::new(),
        })
    }

    /// Configures an independent 256-bit secret seed for single-use human-release tokens,
    /// enabling `release: "elicit"` prompts when policy and client capabilities also permit them.
    pub fn with_release_seed(mut self, seed: [u8; 32]) -> Self {
        self.release_seed = Some(seed);
        self
    }

    /// The session's current label.
    pub fn spoor(&self) -> Spoor {
        self.trail.current()
    }

    /// The compiled policy.
    pub fn policy(&self) -> &Policy {
        &self.policy
    }

    /// Protocol revision accepted in the latest `initialize` response, if any.
    pub fn negotiated_protocol_version(&self) -> Option<&'static str> {
        self.negotiated_version
    }

    /// Returns `true` when `fw_id` still matches an unsettled upstream request or internal
    /// `tools/list` refresh.
    pub fn is_upstream_pending(&self, fw_id: &RequestId) -> bool {
        firewall_id(fw_id).is_some_and(|fw| {
            self.upstream.contains_key(&fw) || self.refresh.as_ref().is_some_and(|r| r.fw_id == fw)
        })
    }

    /// Fails one unsettled upstream request (for example when a remote HTTP transport drops or
    /// returns an error without producing a JSON-RPC answer).
    ///
    /// Idempotent: if `fw_id` was already answered or cancelled, returns empty [`Effects`]. The
    /// static `message` prevents untrusted transport bodies from reaching the client. For task
    /// operations (`tasks/get`, `tasks/result`, `tasks/cancel`), settles only the failed request
    /// while retaining the tracked task and its provenance so the client can retry.
    pub fn fail_upstream_request(&mut self, fw_id: &RequestId, message: &'static str) -> Effects {
        if !self.is_upstream_pending(fw_id) {
            return Effects::default();
        }
        let mut fx = Effects::default();
        if let Some(fw) = firewall_id(fw_id)
            && let Some(entry) = self.upstream.get(&fw)
            && matches!(
                entry.kind,
                UpstreamKind::TasksGet { .. }
                    | UpstreamKind::TasksResult { .. }
                    | UpstreamKind::TasksCancel { .. }
            )
        {
            let entry = self.upstream.remove(&fw).expect("checked above");
            self.client_index.remove(&entry.client_id);
            let handle = match entry.kind {
                UpstreamKind::TasksGet { handle }
                | UpstreamKind::TasksResult { handle }
                | UpstreamKind::TasksCancel { handle } => handle,
                _ => unreachable!("checked above"),
            };
            let mut r = Receipt::new(
                Direction::ServerToClient,
                Some(entry.kind.method()),
                Verdict::Answered,
            );
            r.reasons.push("transport_failed");
            if let Some((_, task)) = self.tasks.get(handle) {
                let sealed = task.call.profile.results == ResultMode::Seal;
                let base = self.emission(
                    task.call
                        .profile
                        .profile
                        .emits
                        .join(task.call.context)
                        .join(task.observed_meta_label),
                );
                r.tool = receipt_name(&task.call.tool);
                r.label = Some(base);
                if !sealed {
                    r.rise = Some(self.raise(base, &mut fx));
                }
            }
            self.gc_retired_task(handle);
            fx.receipts.push(r);
            fx.to_client.push(Frame::failure(
                Some(entry.client_id),
                RpcErrorCode::InternalError,
                message,
            ));
            return fx;
        }
        let cutoff = self.next_id;
        let error = json!({
            "code": RpcErrorCode::InternalError.code(),
            "message": message,
        });
        self.server_answer(fw_id, Err(error), cutoff, &mut fx);
        fx
    }

    /// Advances the firewall's monotonic task clock to `now_ms` (saturating non-decreasing) and
    /// retires or removes any tracked tasks whose TTL deadline has elapsed.
    ///
    /// Tasks with an in-flight operation are marked retired so that operation keeps its full
    /// provenance until settled, then removed immediately once idle.
    pub fn expire_tasks_at(&mut self, now_ms: u64) -> Effects {
        if now_ms > self.clock_ms {
            self.clock_ms = now_ms;
        }
        let mut fx = Effects::default();
        let expired: Vec<TaskHandle> = self
            .tasks
            .iter()
            .filter_map(|(handle, _, task)| {
                task.expires_at_ms
                    .is_some_and(|exp| self.clock_ms >= exp)
                    .then_some(handle)
            })
            .collect();
        for handle in expired {
            if self.has_in_flight_task_op(handle) {
                if let Some((_, task)) = self.tasks.get_mut(handle) {
                    task.retired = true;
                }
            } else if let Some((_, task)) = self.tasks.remove(handle) {
                let mut r = Receipt::new(Direction::ServerToClient, None, Verdict::Dropped);
                r.tool = receipt_name(&task.call.tool);
                r.reasons.push("task_expired");
                fx.receipts.push(r);
            }
        }
        fx
    }

    /// Absolute session-relative clock deadline (`clock_ms`) of the earliest non-retired tracked
    /// task with a finite TTL, if any.
    pub fn next_task_expiry_deadline_ms(&self) -> Option<u64> {
        self.tasks
            .iter()
            .filter(|(_, _, task)| !task.retired)
            .filter_map(|(_, _, task)| task.expires_at_ms)
            .min()
    }

    /// Milliseconds remaining until the earliest non-retired tracked task reaches its TTL
    /// deadline, if any tracked task has a finite TTL.
    pub fn next_task_expiry_ms(&self) -> Option<u64> {
        self.next_task_expiry_deadline_ms()
            .map(|exp| exp.saturating_sub(self.clock_ms))
    }

    /// Joins evidence from outside this process (a shared ledger) into the trail.
    pub fn absorb(&mut self, evidence: Spoor) -> Option<Spoor> {
        self.trail
            .raise(evidence)
            .changed()
            .then(|| self.trail.current())
    }

    /// Handles one line from the client.
    ///
    /// Answers in a batch can resolve only downstream requests outstanding before the line began.
    pub fn on_client_line(&mut self, line: &[u8]) -> Effects {
        self.begin_step();
        let batch_cutoff = self.next_id;
        let mut fx = Effects::default();
        match read_line(line, self.policy.limits().frame) {
            Ok(Inbound::Frame(frame)) => self.client_frame(frame, batch_cutoff, &mut fx),
            Ok(Inbound::Batch(elements)) => {
                for element in elements {
                    let envelope = Envelope::of_value(&element);
                    match Frame::from_value(element) {
                        Ok(frame) => self.client_frame(frame, batch_cutoff, &mut fx),
                        Err(error) => self.client_unreadable(
                            one(envelope),
                            batch_cutoff,
                            error.rpc_code(),
                            &error.to_string(),
                            &mut fx,
                        ),
                    }
                }
            }
            Err(error) => self.client_unreadable(
                salvage(line),
                batch_cutoff,
                error.rpc_code(),
                &error.to_string(),
                &mut fx,
            ),
        }
        self.finish_step(&mut fx);
        fx
    }

    /// Resolves a client line too long to read, by the id found in its first bytes.
    pub fn on_client_oversized(&mut self, head: &[u8]) -> Effects {
        let mut fx = Effects::default();
        let cutoff = self.next_id;
        self.client_unreadable(
            salvage(head),
            cutoff,
            RpcErrorCode::InvalidRequest,
            "line exceeds the frame limit",
            &mut fx,
        );
        fx
    }

    /// Handles one line from the server.
    ///
    /// Answers in a batch can resolve only requests outstanding before the line began. When an
    /// internal roster refresh finishes, deferred `tools/call` requests stay queued until the
    /// caller runs [`Firewall::drain_deferred`] (after syncing any shared ledger).
    pub fn on_server_line(&mut self, line: &[u8]) -> Effects {
        self.begin_step();
        let batch_cutoff = self.next_id;
        let mut fx = Effects::default();
        match read_line(line, self.policy.limits().frame) {
            Ok(Inbound::Frame(frame)) => self.server_frame(frame, batch_cutoff, &mut fx),
            Ok(Inbound::Batch(elements)) => {
                for element in elements {
                    let envelope = Envelope::of_value(&element);
                    match Frame::from_value(element) {
                        Ok(frame) => self.server_frame(frame, batch_cutoff, &mut fx),
                        Err(_) => self.server_unreadable(one(envelope), batch_cutoff, &mut fx),
                    }
                }
            }
            Err(_) => self.server_unreadable(salvage(line), batch_cutoff, &mut fx),
        }
        self.restart_or_fail_deferred_refresh(&mut fx);
        debug_assert!(
            self.deferred_calls.is_empty() || self.roster_fresh || self.refresh.is_some(),
            "non-empty deferred queue must be ready to drain or covered by an active refresh"
        );
        fx
    }

    /// Resolves the request a server line too long to read was answering.
    pub fn on_server_oversized(&mut self, head: &[u8]) -> Effects {
        let mut fx = Effects::default();
        let cutoff = self.next_id;
        self.server_unreadable(salvage(head), cutoff, &mut fx);
        self.restart_or_fail_deferred_refresh(&mut fx);
        debug_assert!(
            self.deferred_calls.is_empty() || self.roster_fresh || self.refresh.is_some(),
            "non-empty deferred queue must be ready to drain or covered by an active refresh"
        );
        fx
    }

    /// Returns `true` when the roster is fresh and deferred `tools/call` requests are ready to
    /// dispatch via [`Firewall::drain_deferred`].
    pub fn has_ready_deferred_calls(&self) -> bool {
        self.roster_fresh && !self.deferred_calls.is_empty()
    }

    /// Dispatches the next bounded step of deferred `tools/call` requests once the roster is
    /// fresh.
    ///
    /// Each step copies out at most [`MAX_EXPANSIONS_PER_LINE`] stored items; callers with a
    /// shared ledger must catch it up and call [`Firewall::absorb`] before every step until
    /// [`Firewall::has_ready_deferred_calls`] is `false`.
    pub fn drain_deferred(&mut self) -> Effects {
        self.drain_deferred_up_to(usize::MAX)
    }

    /// Dispatches at most `max_calls` ready deferred `tools/call` requests within one
    /// [`MAX_EXPANSIONS_PER_LINE`] expansion step, leaving any excess calls queued for subsequent
    /// ledger-checked drain steps.
    pub fn drain_deferred_up_to(&mut self, max_calls: usize) -> Effects {
        self.begin_step();
        let mut fx = Effects::default();
        if !self.roster_fresh || max_calls == 0 {
            return fx;
        }
        let mut dispatched = 0usize;
        while dispatched < max_calls
            && let Some(front) = self.deferred_calls.front()
        {
            if !self.expand(front.arg_refs) {
                break;
            }
            let call = self.deferred_calls.pop_front().expect("checked front");
            dispatched += 1;
            self.dispatch_tool_call(
                call.id,
                &call.name,
                call.arguments,
                call.input_responses,
                call.request_state,
                call.task,
                call.meta,
                call.progress,
                call.modern,
                call.can_elicit,
                false,
                &mut fx,
            );
        }
        if self.deferred_calls.is_empty() {
            self.deferred_lineage = None;
        }
        fx
    }

    /// The active internal `tools/list` refresh chain id, if a refresh is awaiting the server.
    ///
    /// Stays constant across pagination and `list_changed` restarts within one chain so the
    /// runtime bounds the entire chain under one deadline, and changes on each new refresh chain.
    pub fn active_refresh_chain(&self) -> Option<u64> {
        self.refresh.as_ref().map(|r| r.chain)
    }

    /// The firewall-assigned upstream request id of the active internal `tools/list` refresh, if
    /// one is in flight.
    pub fn active_refresh_request_id(&self) -> Option<RequestId> {
        self.refresh.as_ref().map(|r| RequestId::Integer(r.fw_id))
    }

    /// Expires an in-flight internal `tools/list` refresh that went unanswered past its deadline.
    ///
    /// Retires the refresh id (so any late answer is dropped), settles waiting calls with an
    /// error, and allows a later call or client listing to refresh the roster cleanly.
    pub fn on_refresh_timeout(&mut self) -> Effects {
        let mut fx = Effects::default();
        if self.refresh.take().is_none() {
            return fx;
        }
        let mut r = Receipt::new(
            Direction::ServerToClient,
            Some("tools/list"),
            Verdict::Withheld,
        );
        r.reasons.push("tools_refresh_timeout");
        fx.receipts.push(r);
        self.fail_refresh("tools_refresh_timeout", &mut fx);
        fx
    }

    /// Answers every request still awaiting the server, which has exited.
    pub fn on_server_exit(&mut self) -> Effects {
        let mut fx = Effects::default();
        for (_, entry) in core::mem::take(&mut self.upstream) {
            let mut r = Receipt::new(
                Direction::ServerToClient,
                Some(entry.kind.method()),
                Verdict::Answered,
            );
            r.tool = entry.kind.tool();
            r.reasons.push("server_exited");
            fx.receipts.push(r);
            let frame = match entry.kind {
                UpstreamKind::ToolsCall(_) => Frame::response(
                    entry.client_id,
                    tool_result("The wrapped MCP server exited.", true, entry.modern),
                ),
                _ => Frame::failure(
                    Some(entry.client_id),
                    RpcErrorCode::InternalError,
                    "the wrapped MCP server exited",
                ),
            };
            fx.to_client.push(frame);
        }
        self.client_index.clear();
        for (fw, entry) in self.downstream.take_all() {
            if let Downstream::HumanRelease(pending) = entry {
                let mut r = Receipt::new(
                    Direction::ServerToClient,
                    Some("tools/call"),
                    Verdict::Answered,
                );
                r.tool = receipt_name(&pending.tool);
                r.reasons.push("server_exited");
                fx.receipts.push(r);
                fx.to_client.push(Frame::notification(
                    "notifications/cancelled",
                    json!({ "requestId": fw }),
                ));
                fx.to_client.push(Frame::response(
                    pending.client_id,
                    tool_result("The wrapped MCP server exited.", true, pending.modern),
                ));
            }
        }
        self.refresh = None;
        self.roster_fresh = false;
        self.deferred_lineage = None;
        for call in self.deferred_calls.take_all() {
            let mut r = Receipt::new(
                Direction::ServerToClient,
                Some("tools/call"),
                Verdict::Answered,
            );
            if matches!(
                self.roster.standing(&call.name),
                Some(Standing::Admitted { .. })
            ) {
                r.tool = receipt_name(&call.name);
            }
            r.reasons.push("server_exited");
            fx.receipts.push(r);
            fx.to_client.push(Frame::response(
                call.id,
                tool_result("The wrapped MCP server exited.", true, call.modern),
            ));
        }
        fx
    }

    /// Each inbound line may copy out at most [`MAX_EXPANSIONS_PER_LINE`] stored items, each of
    /// them bounded (den entries by the per-entry allowance, cursors by [`MAX_CURSOR_BYTES`]),
    /// however many batch elements or references it carries.
    fn begin_step(&mut self) {
        self.expansions = 0;
        self.step_local_task_ops.clear();
        self.step_local_task_ids.clear();
    }

    /// Settles locally queued sealed-task operations after the current client line/batch ends so
    /// in-batch `tasks/list`, `wolfgang_spoor`, `duplicate_id`, and `max_pending` checks behave
    /// identically for locally settled and remote sealed tasks.
    fn finish_step(&mut self, fx: &mut Effects) {
        let ops = core::mem::take(&mut self.step_local_task_ops);
        self.step_local_task_ids.clear();
        for op in ops {
            match op {
                DeferredLocalTaskOp::Get {
                    client_id,
                    handle,
                    status_view,
                    requested_ttl,
                    tool,
                } => {
                    let mut r = Receipt::new(
                        Direction::ClientToServer,
                        Some("tasks/get"),
                        Verdict::Sealed,
                    );
                    r.tool = tool;
                    fx.receipts.push(r);
                    fx.to_client.push(Frame::response(
                        client_id,
                        sealed_task_object(handle, status_view, requested_ttl),
                    ));
                }
                DeferredLocalTaskOp::Cancel {
                    client_id, tool, ..
                } => {
                    let mut r = Receipt::new(
                        Direction::ClientToServer,
                        Some("tasks/cancel"),
                        Verdict::Refused,
                    );
                    r.tool = tool;
                    r.reasons.push("cancel_unconfirmed");
                    fx.receipts.push(r);
                    fx.to_client.push(Frame::failure(
                        Some(client_id),
                        RpcErrorCode::Refused,
                        SEALED_CANCEL_UNCONFIRMED,
                    ));
                }
                DeferredLocalTaskOp::Result {
                    client_id,
                    handle,
                    modern,
                } => {
                    let Some((_, task)) = self.tasks.remove(handle) else {
                        continue;
                    };
                    let TaskBacking::Local { sealed, label } = task.backing else {
                        unreachable!("DeferredLocalTaskOp::Result targets only TaskBacking::Local");
                    };
                    let mut res_r = Receipt::new(
                        Direction::ServerToClient,
                        Some("tasks/result"),
                        Verdict::Sealed,
                    );
                    res_r.tool = receipt_name(&task.call.tool);
                    res_r.label = Some(label);
                    fx.receipts.push(res_r);
                    self.seal_sealed_outcome(client_id, task.call, sealed, label, modern, fx);
                }
            }
        }
    }

    /// Reserves `count` expansions for this step, or refuses without reserving any. The answer
    /// depends only on how many items were asked for, never on what they hold.
    fn expand(&mut self, count: usize) -> bool {
        let next = u32::try_from(count)
            .ok()
            .and_then(|count| self.expansions.checked_add(count));
        match next {
            Some(next) if next <= MAX_EXPANSIONS_PER_LINE => {
                self.expansions = next;
                true
            }
            _ => false,
        }
    }

    fn raise(&mut self, label: Spoor, fx: &mut Effects) -> wolves::Rise {
        let rise = self.trail.raise(label);
        if rise.changed() {
            fx.commit = Some(rise.after());
        }
        rise
    }

    /// Label of anything the server says under `declared`: it may repeat what it was given.
    fn emission(&self, declared: Spoor) -> Spoor {
        declared.join(self.held)
    }

    fn mint_id(&mut self) -> i64 {
        let id = self.next_id;
        self.next_id += 1;
        id
    }

    /// Replaces a server cursor with a firewall cursor; the server's never reaches the client.
    /// Only strings up to [`MAX_CURSOR_BYTES`] are kept; anything else ends pagination.
    fn mint_cursor(&mut self, server_cursor: Value, r: &mut Receipt) -> Option<Value> {
        if !server_cursor
            .as_str()
            .is_some_and(|c| c.len() <= MAX_CURSOR_BYTES)
        {
            // Reasons stay sorted and distinct, wherever in the path this runs.
            r.reasons.push("cursor_dropped");
            r.reasons.sort_unstable();
            r.reasons.dedup();
            return None;
        }
        let id = self.next_cursor;
        self.next_cursor += 1;
        if self.cursors.len() >= MAX_CURSORS {
            self.cursors.pop_front();
        }
        self.cursors.push_back((id, server_cursor));
        Some(json!(format!("{CURSOR_PREFIX}{id}")))
    }

    fn server_cursor(&self, client_cursor: &str) -> Option<Value> {
        let id: u64 = client_cursor.strip_prefix(CURSOR_PREFIX)?.parse().ok()?;
        self.cursors
            .iter()
            .find(|(minted, _)| *minted == id)
            .map(|(_, cursor)| cursor.clone())
    }

    fn mint_task_cursor(&mut self, after_serial: u64) -> Value {
        let id = self.next_task_cursor;
        self.next_task_cursor = self.next_task_cursor.saturating_add(1);
        if self.task_cursors.len() >= MAX_CURSORS {
            self.task_cursors.pop_front();
        }
        self.task_cursors.push_back((id, after_serial));
        json!(format!("{TASK_CURSOR_PREFIX}{id}"))
    }

    fn task_cursor(&self, client_cursor: &str) -> Option<u64> {
        let id: u64 = client_cursor
            .strip_prefix(TASK_CURSOR_PREFIX)?
            .parse()
            .ok()?;
        self.task_cursors
            .iter()
            .find(|(minted, _)| *minted == id)
            .map(|(_, after_serial)| *after_serial)
    }

    // ---------------------------------------------------------------- client → server

    fn client_frame(&mut self, frame: Frame, batch_cutoff: i64, fx: &mut Effects) {
        match frame.kind().clone() {
            FrameKind::Request { id, method } => self.client_request(id, &method, &frame, fx),
            FrameKind::Notification { method } => self.client_notification(&method, &frame, fx),
            FrameKind::Response { id } => self.client_answer(&id, Ok(&frame), batch_cutoff, fx),
            FrameKind::Failure { id: Some(id) } => {
                self.client_answer(&id, Err(&frame), batch_cutoff, fx)
            }
            FrameKind::Failure { id: None } => {
                receipt(fx, Direction::ClientToServer, None, Verdict::Dropped);
            }
        }
    }

    fn client_request(&mut self, id: RequestId, method: &str, frame: &Frame, fx: &mut Effects) {
        let params = frame.params().cloned().unwrap_or_else(|| json!({}));
        let modern = is_modern(&params);
        let refuse = |fx: &mut Effects, code: RpcErrorCode, message: &str, reason: &'static str| {
            fx.to_client
                .push(Frame::failure(Some(id.clone()), code, message));
            let mut r = Receipt::new(Direction::ClientToServer, Some(method), Verdict::Refused);
            r.reasons.push(reason);
            fx.receipts.push(r);
        };
        if self.client_index.contains_key(&id)
            || self.deferred_calls.contains_id(&id)
            || self.downstream.contains_release_client_id(&id)
            || self.step_local_task_ids.contains(&id)
        {
            return refuse(
                fx,
                RpcErrorCode::InvalidRequest,
                "duplicate request id in flight",
                "duplicate_id",
            );
        }
        if self
            .upstream
            .len()
            .saturating_add(self.deferred_calls.len())
            .saturating_add(self.downstream.release_count())
            .saturating_add(self.step_local_task_ops.len())
            >= self.policy.limits().max_pending
        {
            return refuse(
                fx,
                RpcErrorCode::Refused,
                "too many requests in flight",
                "pending_full",
            );
        }
        if let Some(version) = params
            .get("_meta")
            .and_then(|m| m.get(PROTOCOL_VERSION_META))
            .and_then(Value::as_str)
            && !KNOWN_VERSIONS.contains(&version)
        {
            fx.to_client.push(Frame::failure_code(
                Some(id),
                UNSUPPORTED_PROTOCOL_VERSION,
                "protocol version not relayed by wolfgang-mcp",
                Some(json!({ "supported": KNOWN_VERSIONS })),
            ));
            let mut r = Receipt::new(Direction::ClientToServer, Some(method), Verdict::Refused);
            r.reasons.push("unsupported_version");
            fx.receipts.push(r);
            return;
        }
        if method == "initialize"
            && !params
                .get("protocolVersion")
                .and_then(Value::as_str)
                .is_some_and(|v| KNOWN_VERSIONS.contains(&v))
        {
            fx.to_client.push(Frame::failure_code(
                Some(id),
                UNSUPPORTED_PROTOCOL_VERSION,
                "protocol version not relayed by wolfgang-mcp",
                Some(json!({ "supported": KNOWN_VERSIONS })),
            ));
            let mut r = Receipt::new(Direction::ClientToServer, Some(method), Verdict::Refused);
            r.reasons.push("unsupported_version");
            fx.receipts.push(r);
            return;
        }
        let meta = sanitize_meta(params.get("_meta"));
        let progress = meta.as_ref().and_then(|m| m.get("progressToken")).cloned();
        let list_kind = match method {
            "tools/list" => Some(("tools/list", None)),
            "resources/list" => Some(("resources/list", Some("resources/list"))),
            "resources/templates/list" => {
                Some(("resources/templates/list", Some("resources/templates/list")))
            }
            "prompts/list" => Some(("prompts/list", Some("prompts/list"))),
            _ => None,
        };
        if let Some((list_method, content)) = list_kind {
            let mut kept = Map::new();
            let first_page = match params.get("cursor") {
                None => true,
                Some(cursor) => {
                    if !self.expand(1) {
                        return refuse(
                            fx,
                            RpcErrorCode::Refused,
                            "this line asked for too many stored items; send them separately",
                            "expansion_limit",
                        );
                    }
                    let Some(server_cursor) = cursor.as_str().and_then(|c| self.server_cursor(c))
                    else {
                        return refuse(
                            fx,
                            RpcErrorCode::InvalidParams,
                            "unknown or expired cursor",
                            "unknown_cursor",
                        );
                    };
                    kept.insert("cursor".into(), server_cursor);
                    false
                }
            };
            let kind = match content {
                None => UpstreamKind::ToolsList {
                    first_page,
                    epoch: self.roster_epoch,
                },
                Some(method) => UpstreamKind::Content {
                    method,
                    mrtr: false,
                },
            };
            receipt(
                fx,
                Direction::ClientToServer,
                Some(list_method),
                Verdict::Forwarded,
            );
            self.record_protocol_meta(meta.as_ref());
            self.forward(
                id,
                list_method,
                with_meta(kept, meta),
                kind,
                progress,
                modern,
                fx,
            );
            return;
        }
        match method {
            "initialize" => {
                receipt(
                    fx,
                    Direction::ClientToServer,
                    Some("initialize"),
                    Verdict::Forwarded,
                );
                let forwarded = sanitize_initialize_params(&params);
                self.init_form_elicitation = forwarded
                    .get("capabilities")
                    .and_then(|caps| caps.get("elicitation"))
                    .is_some();
                self.forward(
                    id,
                    "initialize",
                    forwarded,
                    UpstreamKind::Initialize,
                    progress,
                    modern,
                    fx,
                );
            }
            "server/discover" => {
                receipt(
                    fx,
                    Direction::ClientToServer,
                    Some("server/discover"),
                    Verdict::Forwarded,
                );
                let forwarded = with_meta(Map::new(), meta);
                self.record_protocol_meta(forwarded.get("_meta"));
                self.forward(
                    id,
                    "server/discover",
                    forwarded,
                    UpstreamKind::Discover,
                    progress,
                    modern,
                    fx,
                );
            }
            "ping" => {
                receipt(
                    fx,
                    Direction::ClientToServer,
                    Some("ping"),
                    Verdict::Forwarded,
                );
                let forwarded = with_meta(Map::new(), meta);
                self.record_protocol_meta(forwarded.get("_meta"));
                self.forward(
                    id,
                    "ping",
                    forwarded,
                    UpstreamKind::Ping,
                    progress,
                    modern,
                    fx,
                );
            }
            "tools/call" => self.tool_call(id, &params, meta, progress, modern, fx),
            "tasks/get" if self.policy.tasks() => {
                self.task_op(id, "tasks/get", &params, meta, progress, modern, fx);
            }
            "tasks/result" if self.policy.tasks() => {
                self.task_op(id, "tasks/result", &params, meta, progress, modern, fx);
            }
            "tasks/cancel" if self.policy.tasks() => {
                self.task_op(id, "tasks/cancel", &params, meta, progress, modern, fx);
            }
            "tasks/list" if self.policy.tasks() => self.tasks_list(id, &params, fx),
            "resources/read" => {
                if !is_safe_resource_uri(params.get("uri")) {
                    return refuse(
                        fx,
                        RpcErrorCode::InvalidParams,
                        "resources/read requires a valid URI without path traversal or control characters",
                        "invalid_resource_uri",
                    );
                }
                self.egress_request(id, "resources/read", &params, meta, progress, modern, fx);
            }
            "prompts/get" => {
                self.egress_request(id, "prompts/get", &params, meta, progress, modern, fx);
            }
            "completion/complete" => {
                let method = "completion/complete";
                self.egress_request(id, method, &params, meta, progress, modern, fx);
            }
            _ => refuse(
                fx,
                RpcErrorCode::MethodNotFound,
                "method not relayed by wolfgang-mcp",
                "method_not_relayed",
            ),
        }
    }

    /// Forwards a request under a firewall id. A client progress token is replaced by that id,
    /// so progress maps back to exactly one live entry and no client text reaches the server.
    #[allow(clippy::too_many_arguments)]
    fn forward(
        &mut self,
        client_id: RequestId,
        method: &str,
        mut params: Value,
        kind: UpstreamKind,
        progress: Option<Value>,
        modern: bool,
        fx: &mut Effects,
    ) {
        let id = self.mint_id();
        if let Some(Value::Object(meta)) = params.get_mut("_meta") {
            if progress.is_some() {
                meta.insert("progressToken".into(), json!(id));
            } else {
                meta.remove("progressToken");
            }
        }
        self.client_index.insert(client_id.clone(), id);
        self.upstream.insert(
            id,
            Upstream {
                client_id,
                kind,
                progress,
                modern,
            },
        );
        fx.to_server
            .push(Frame::request(RequestId::Integer(id), method, params));
    }

    fn tool_call(
        &mut self,
        id: RequestId,
        params: &Value,
        meta: Option<Value>,
        progress: Option<Value>,
        modern: bool,
        fx: &mut Effects,
    ) {
        let Some(name) = params.get("name").and_then(Value::as_str) else {
            fx.to_client.push(Frame::failure(
                Some(id),
                RpcErrorCode::InvalidParams,
                "tools/call requires a string name",
            ));
            receipt(
                fx,
                Direction::ClientToServer,
                Some("tools/call"),
                Verdict::Refused,
            );
            return;
        };
        match name {
            UNSEAL_TOOL => return self.unseal(id, params, modern, fx),
            SPOOR_TOOL => return self.report(id, modern, fx),
            _ => {}
        }
        // Quarantine is sticky for the session, so a quarantined tool never needs a refresh.
        if let Some(Standing::Quarantined(quarantine)) = self.roster.standing(name) {
            let reason = quarantine.as_str();
            let mut r = Receipt::new(
                Direction::ClientToServer,
                Some("tools/call"),
                Verdict::Refused,
            );
            r.reasons.push(reason);
            fx.receipts.push(r);
            let text =
                format!("wolfgang-mcp refused this call: the tool is unavailable ({reason}).");
            fx.to_client
                .push(Frame::response(id, tool_result(&text, true, modern)));
            return;
        }
        // Account for per-line sealed reference expansions before deferring so batched calls
        // cannot bypass MAX_EXPANSIONS_PER_LINE by waiting for a roster refresh.
        let arg_refs = params.get("arguments").map_or(0, count_references);
        if !self.expand(arg_refs) {
            let mut r = Receipt::new(
                Direction::ClientToServer,
                Some("tools/call"),
                Verdict::Refused,
            );
            if matches!(self.roster.standing(name), Some(Standing::Admitted { .. })) {
                r.tool = receipt_name(name);
            }
            r.reasons.push("expansion_limit");
            fx.receipts.push(r);
            fx.to_client.push(Frame::response(
                id,
                tool_result(
                    "wolfgang-mcp refused this call: this line uses too many sealed references; \
                     send them separately.",
                    true,
                    modern,
                ),
            ));
            return;
        }
        let args_ref = params.get("arguments");
        let ir_ref = params.get("inputResponses");
        let rs_ref = params.get("requestState");
        let task_param = if self.policy.tasks() {
            match params.get("task") {
                None => None,
                Some(raw_task) => match sanitize_task_param(raw_task) {
                    Ok(clean) => Some(clean),
                    Err(reason) => {
                        let mut r = Receipt::new(
                            Direction::ClientToServer,
                            Some("tools/call"),
                            Verdict::Refused,
                        );
                        if matches!(self.roster.standing(name), Some(Standing::Admitted { .. })) {
                            r.tool = receipt_name(name);
                        }
                        r.reasons.push(reason);
                        fx.receipts.push(r);
                        fx.to_client.push(Frame::failure(
                            Some(id),
                            RpcErrorCode::InvalidParams,
                            "invalid task parameter",
                        ));
                        return;
                    }
                },
            }
        } else {
            None
        };
        let can_elicit = self.supports_form_elicitation(modern, meta.as_ref());
        if !self.roster_fresh || !self.deferred_calls.is_empty() {
            if !wolves::capability::is_valid_tool_name(name) {
                let mut r = Receipt::new(
                    Direction::ClientToServer,
                    Some("tools/call"),
                    Verdict::Refused,
                );
                r.reasons.push("not_listed");
                fx.receipts.push(r);
                fx.to_client.push(Frame::response(
                    id,
                    tool_result(
                        "wolfgang-mcp refused this call: the tool is unavailable (not_listed).",
                        true,
                        modern,
                    ),
                ));
                return;
            }
            let max_arg_bytes = self.policy.grant().tool_policy.max_arg_bytes;
            let pre_sub_limit =
                max_arg_bytes.saturating_add(arg_refs.saturating_mul(MAX_SEAL_REF_BYTES));
            if serialized_dispatch_size_exceeds(args_ref, ir_ref, rs_ref, pre_sub_limit) {
                let mut r = Receipt::new(
                    Direction::ClientToServer,
                    Some("tools/call"),
                    Verdict::Refused,
                );
                if matches!(self.roster.standing(name), Some(Standing::Admitted { .. })) {
                    r.tool = receipt_name(name);
                }
                r.reasons.push("policy.arguments_too_large");
                fx.receipts.push(r);
                fx.to_client.push(Frame::response(
                    id,
                    tool_result(
                        &format!(
                            "wolfgang-mcp refused this call (policy.arguments_too_large). The \
                             session's spoor or the arguments exceed what this tool accepts; \
                             call {SPOOR_TOOL} to see the session's label."
                        ),
                        true,
                        modern,
                    ),
                ));
                return;
            }
            let remaining = self.deferred_calls.remaining_bytes(MAX_DEFERRED_BYTES);
            let Some(retained_bytes) = estimate_deferred_bytes(
                &id,
                name,
                args_ref,
                ir_ref,
                rs_ref,
                task_param.as_ref(),
                meta.as_ref(),
                progress.as_ref(),
                remaining,
            ) else {
                let mut r = Receipt::new(
                    Direction::ClientToServer,
                    Some("tools/call"),
                    Verdict::Refused,
                );
                r.reasons.push("deferred_full");
                fx.receipts.push(r);
                fx.to_client.push(Frame::failure(
                    Some(id),
                    RpcErrorCode::Refused,
                    "too many deferred tool call bytes awaiting roster refresh",
                ));
                return;
            };
            self.record_protocol_meta(meta.as_ref());
            if !self.roster_fresh && self.refresh.is_none() {
                let snapshot = self.protocol_meta.clone();
                self.start_internal_refresh(None, 0, snapshot, fx);
            }
            self.deferred_calls.push(DeferredToolCall {
                id,
                name: name.to_owned(),
                arguments: args_ref.cloned().unwrap_or_else(|| json!({})),
                input_responses: ir_ref.cloned(),
                request_state: rs_ref.cloned(),
                task: task_param,
                meta,
                progress,
                modern,
                can_elicit,
                arg_refs,
                retained_bytes,
            });
            return;
        }
        self.dispatch_tool_call(
            id,
            name,
            args_ref.cloned().unwrap_or_else(|| json!({})),
            ir_ref.cloned(),
            rs_ref.cloned(),
            task_param,
            meta,
            progress,
            modern,
            can_elicit,
            true,
            fx,
        );
    }

    #[allow(clippy::too_many_arguments)]
    fn dispatch_tool_call(
        &mut self,
        id: RequestId,
        name: &str,
        mut arguments: Value,
        input_responses: Option<Value>,
        request_state: Option<Value>,
        task: Option<Value>,
        meta: Option<Value>,
        progress: Option<Value>,
        modern: bool,
        can_elicit: bool,
        record_meta: bool,
        fx: &mut Effects,
    ) {
        let mut r = Receipt::new(
            Direction::ClientToServer,
            Some("tools/call"),
            Verdict::Refused,
        );
        let is_listed = self
            .listed_tools
            .as_ref()
            .is_none_or(|listed| listed.contains(name));
        match self.roster.standing(name) {
            Some(Standing::Admitted { .. }) if is_listed => r.tool = receipt_name(name),
            standing => {
                let reason = match standing {
                    Some(Standing::Quarantined(quarantine)) => quarantine.as_str(),
                    _ => "not_listed",
                };
                r.reasons.push(reason);
                fx.receipts.push(r);
                let text =
                    format!("wolfgang-mcp refused this call: the tool is unavailable ({reason}).");
                fx.to_client
                    .push(Frame::response(id, tool_result(&text, true, modern)));
                return;
            }
        }
        let profile = self.policy.tool(name);
        if let Some(support) = self.roster.task_support(name) {
            match (support, task.is_some()) {
                (TaskSupport::Required, false) => {
                    r.reasons.push("task_required");
                    fx.receipts.push(r);
                    fx.to_client.push(Frame::response(
                        id,
                        tool_result(
                            "wolfgang-mcp refused this call: this tool requires task execution \
                             (task_required).",
                            true,
                            modern,
                        ),
                    ));
                    return;
                }
                (TaskSupport::Forbidden, true) => {
                    r.reasons.push("task_forbidden");
                    fx.receipts.push(r);
                    fx.to_client.push(Frame::response(
                        id,
                        tool_result(
                            "wolfgang-mcp refused this call: this tool forbids task execution \
                             (task_forbidden).",
                            true,
                            modern,
                        ),
                    ));
                    return;
                }
                _ => {}
            }
        }
        if task.is_some() && !self.can_reserve_task_slot() {
            r.reasons.push("task_limit");
            fx.receipts.push(r);
            fx.to_client.push(Frame::response(
                id,
                tool_result(
                    "wolfgang-mcp refused this call: too many active tasks (task_limit).",
                    true,
                    modern,
                ),
            ));
            return;
        }

        let budget = self.policy.grant().tool_policy.max_arg_bytes;
        let refs = match substitute(&mut arguments, &self.den, budget) {
            Ok(refs) => refs,
            Err(Unusable::Unknown) => {
                r.reasons.push("unknown_reference");
                fx.receipts.push(r);
                fx.to_client.push(Frame::response(
                    id,
                    tool_result(
                        "wolfgang-mcp refused this call: a sealed reference is unknown or expired.",
                        true,
                        modern,
                    ),
                ));
                return;
            }
            Err(Unusable::Refused(label)) => {
                r.reasons.push("reference_not_substitutable");
                r.rise = Some(self.raise(label, fx));
                fx.receipts.push(r);
                fx.to_client.push(Frame::response(
                    id,
                    tool_result(SEALED_REFUSAL, true, modern),
                ));
                return;
            }
        };
        let context = self.trail.current();
        let call_label = refs.map_or(context, |refs| context.join(refs));
        r.label = Some(call_label);

        let mut checked = Map::new();
        checked.insert("arguments".into(), arguments);
        if let Some(value) = input_responses {
            checked.insert("inputResponses".into(), value);
        }
        if let Some(value) = request_state {
            checked.insert("requestState".into(), value);
        }
        let checked = serde_json::to_string(&Value::Object(checked)).unwrap_or_default();
        let clearance = profile.profile.accepts;
        let flow = clearance.admit(call_label);
        let enforcement = self.enforcer.enforce_tool_call(
            name,
            &checked,
            call_label.confidentiality(),
            clearance.reach() == Reach::External,
            self.calls,
        );
        match (flow, enforcement) {
            (Ok(()), Ok(permit)) => {
                let (admitted, _, _) = permit.into_parts();
                let (_, sanitized, _) = admitted.into_parts();
                let Ok(Value::Object(mut sanitized)) =
                    strict::parse(sanitized.as_bytes(), self.policy.limits().frame.json)
                else {
                    // beowulf only admits JSON it re-emitted; failing to read it back is a bug.
                    r.reasons.push("internal");
                    fx.receipts.push(r);
                    fx.to_client.push(Frame::failure(
                        Some(id),
                        RpcErrorCode::InternalError,
                        "sanitized arguments could not be read back",
                    ));
                    return;
                };
                let mut forwarded = Map::new();
                forwarded.insert("name".into(), Value::String(name.to_owned()));
                for key in ["arguments", "inputResponses", "requestState"] {
                    if let Some(value) = sanitized.remove(key) {
                        forwarded.insert(key.into(), value);
                    }
                }
                let task_requested = task.is_some();
                let requested_ttl_ms = task
                    .as_ref()
                    .and_then(|t| t.get("ttl"))
                    .and_then(Value::as_u64);
                if let Some(task_val) = task {
                    forwarded.insert("task".into(), task_val);
                }
                self.calls = self.calls.saturating_add(1);
                r.verdict = Verdict::Forwarded;
                if let Some(refs) = refs {
                    if profile.echoes_arguments {
                        self.held = self.held.join(refs);
                    } else {
                        r.vouches.push("echoes_arguments=false");
                    }
                }
                fx.receipts.push(r);
                let call = Call {
                    tool: name.to_owned(),
                    profile,
                    context,
                    task_requested,
                    requested_ttl_ms,
                };
                if record_meta {
                    self.record_protocol_meta(meta.as_ref());
                }
                let wire_progress = if profile.results == ResultMode::Seal {
                    None
                } else {
                    progress
                };
                self.forward(
                    id,
                    "tools/call",
                    with_meta(forwarded, meta),
                    UpstreamKind::ToolsCall(Box::new(call)),
                    wire_progress,
                    modern,
                    fx,
                );
            }
            (Err(denial), Ok(permit))
                if profile.release == ReleaseMode::Elicit
                    && can_elicit
                    && is_releaseable_flow(&denial)
                    && self.release_seed.is_some()
                    && self.downstream.release_count() < MAX_PENDING_RELEASES
                    && self.downstream.len() < self.policy.limits().max_pending =>
            {
                let seed = self.release_seed.expect("checked above");
                let (admitted, _, _) = permit.into_parts();
                let (_, sanitized, _) = admitted.into_parts();
                let mut flow_reasons: Vec<&'static str> =
                    denial.violations().map(flow_reason).collect();
                flow_reasons.sort_unstable();
                flow_reasons.dedup();
                let remaining = self
                    .downstream
                    .remaining_release_bytes(MAX_PENDING_RELEASE_BYTES);
                let parsed_digest =
                    strict::parse(sanitized.as_bytes(), self.policy.limits().frame.json)
                        .ok()
                        .and_then(|v| match v {
                            Value::Object(mut map) => {
                                let mut digest_map = Map::new();
                                digest_map.insert("name".into(), Value::String(name.to_owned()));
                                for key in ["arguments", "inputResponses", "requestState"] {
                                    if let Some(value) = map.remove(key) {
                                        digest_map.insert(key.into(), value);
                                    }
                                }
                                if let Some(ref task_val) = task {
                                    digest_map.insert("task".into(), task_val.clone());
                                }
                                Some(Digest::of_value(&Value::Object(digest_map)))
                            }
                            _ => None,
                        });
                let retained = parsed_digest.and_then(|args_digest| {
                    estimate_release_bytes(
                        &id,
                        name,
                        &checked,
                        flow_reasons.len(),
                        task.as_ref(),
                        meta.as_ref(),
                        progress.as_ref(),
                        remaining,
                    )
                    .map(|bytes| (args_digest, bytes))
                });
                if let Some((args_digest, retained_bytes)) = retained {
                    if record_meta {
                        self.record_protocol_meta(meta.as_ref());
                    }
                    let rise = refs.map(|ref_label| self.raise(ref_label, fx));
                    let fw = self.mint_id();
                    let token = self.mint_release_token(&seed);
                    let mut elicit_receipt = Receipt::new(
                        Direction::ServerToClient,
                        Some("elicitation/create"),
                        Verdict::Forwarded,
                    );
                    elicit_receipt.tool = receipt_name(name);
                    elicit_receipt.label = Some(call_label);
                    elicit_receipt.rise = rise;
                    elicit_receipt.reasons.push("human_release_requested");
                    elicit_receipt.reasons.extend(flow_reasons.iter().copied());
                    elicit_receipt.reasons.sort_unstable();
                    elicit_receipt.reasons.dedup();
                    fx.receipts.push(elicit_receipt);

                    let elicit_params = build_elicitation_params(
                        name,
                        &flow_reasons,
                        call_label,
                        self.policy.sources(),
                        args_digest,
                        token,
                    );
                    self.downstream.insert_release(
                        fw,
                        PendingRelease {
                            client_id: id,
                            tool: name.to_owned().into_boxed_str(),
                            profile,
                            approved_label: call_label,
                            refs,
                            flow_reasons,
                            roster_epoch: self.roster_epoch,
                            checked_json: checked.into_boxed_str(),
                            task,
                            args_digest,
                            token,
                            meta,
                            progress,
                            modern,
                            retained_bytes,
                        },
                    );
                    fx.to_client.push(Frame::request(
                        RequestId::Integer(fw),
                        "elicitation/create",
                        elicit_params,
                    ));
                    return;
                }
                r.reasons.extend(flow_reasons);
                let text = match refs {
                    Some(refs) => {
                        r.rise = Some(self.raise(refs, fx));
                        SEALED_REFUSAL.to_owned()
                    }
                    None => format!(
                        "wolfgang-mcp refused this call ({}). The session's spoor or the \
                         arguments exceed what this tool accepts; call {SPOOR_TOOL} to see the \
                         session's label.",
                        r.reasons.join(", ")
                    ),
                };
                fx.receipts.push(r);
                fx.to_client
                    .push(Frame::response(id, tool_result(&text, true, modern)));
            }
            (flow, enforcement) => {
                if let Err(denial) = &flow {
                    r.reasons.extend(denial.violations().map(flow_reason));
                }
                if let Err(rejection) = &enforcement {
                    r.reasons.extend(rejection_reasons(rejection));
                }
                r.reasons.sort_unstable();
                r.reasons.dedup();
                let text = match refs {
                    Some(refs) => {
                        r.rise = Some(self.raise(refs, fx));
                        SEALED_REFUSAL.to_owned()
                    }
                    None => format!(
                        "wolfgang-mcp refused this call ({}). The session's spoor or the \
                         arguments exceed what this tool accepts; call {SPOOR_TOOL} to see the \
                         session's label.",
                        r.reasons.join(", ")
                    ),
                };
                fx.receipts.push(r);
                fx.to_client
                    .push(Frame::response(id, tool_result(&text, true, modern)));
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn egress_request(
        &mut self,
        id: RequestId,
        method: &'static str,
        params: &Value,
        meta: Option<Value>,
        progress: Option<Value>,
        modern: bool,
        fx: &mut Effects,
    ) {
        let mut payload = params.as_object().cloned().unwrap_or_default();
        payload.remove("_meta");
        // Tasks are only relayed on tools/call when server.tasks is enabled.
        payload.remove("task");
        let payload = serde_json::to_string(&Value::Object(payload)).unwrap_or_default();
        let label = self.trail.current();
        let mut r = Receipt::new(Direction::ClientToServer, Some(method), Verdict::Refused);
        r.label = Some(label);
        match self.check_egress(method, &payload, label, &mut r) {
            Some(Value::Object(forwarded)) => {
                self.calls = self.calls.saturating_add(1);
                r.verdict = Verdict::Forwarded;
                fx.receipts.push(r);
                let kind = UpstreamKind::Content {
                    method,
                    mrtr: matches!(method, "resources/read" | "prompts/get"),
                };
                self.record_protocol_meta(meta.as_ref());
                self.forward(
                    id,
                    method,
                    with_meta(forwarded, meta),
                    kind,
                    progress,
                    modern,
                    fx,
                );
            }
            _ => {
                let message = format!("refused by wolfgang-mcp ({})", r.reasons.join(", "));
                fx.receipts.push(r);
                fx.to_client
                    .push(Frame::failure(Some(id), RpcErrorCode::Refused, &message));
            }
        }
    }

    /// Server-level clearance and beowulf over a serialized payload; the sanitized payload
    /// when both admit it, with refusal reasons recorded on `r` otherwise.
    fn check_egress(
        &self,
        method: &str,
        payload: &str,
        label: Spoor,
        r: &mut Receipt,
    ) -> Option<Value> {
        let clearance = self.policy.server_profile().accepts;
        let flow = clearance.admit(label);
        let enforcement = self.enforcer.enforce_tool_call(
            method,
            payload,
            label.confidentiality(),
            clearance.reach() == Reach::External,
            self.calls,
        );
        match (flow, enforcement) {
            (Ok(()), Ok(permit)) => {
                let (admitted, _, _) = permit.into_parts();
                let (_, sanitized, _) = admitted.into_parts();
                strict::parse(sanitized.as_bytes(), self.policy.limits().frame.json).ok()
            }
            (flow, enforcement) => {
                if let Err(denial) = &flow {
                    r.reasons.extend(denial.violations().map(flow_reason));
                }
                if let Err(rejection) = &enforcement {
                    r.reasons.extend(rejection_reasons(rejection));
                }
                r.reasons.sort_unstable();
                r.reasons.dedup();
                None
            }
        }
    }

    fn unseal(&mut self, id: RequestId, params: &Value, modern: bool, fx: &mut Effects) {
        let mut r = Receipt::new(
            Direction::ClientToServer,
            Some("tools/call"),
            Verdict::Answered,
        );
        r.tool = Some(UNSEAL_TOOL.into());
        if !self.expand(1) {
            r.verdict = Verdict::Refused;
            r.reasons.push("expansion_limit");
            fx.receipts.push(r);
            fx.to_client.push(Frame::response(
                id,
                tool_result(
                    "This line asked for too many stored items; unseal in a separate request.",
                    true,
                    modern,
                ),
            ));
            return;
        }
        let entry = params
            .pointer("/arguments/ref")
            .and_then(Value::as_str)
            .and_then(SealRef::parse)
            .and_then(|reference| self.den.get(reference))
            .cloned();
        let Some(entry) = entry else {
            r.verdict = Verdict::Refused;
            r.reasons.push("unknown_reference");
            fx.receipts.push(r);
            fx.to_client.push(Frame::response(
                id,
                tool_result("No sealed result has that reference.", true, modern),
            ));
            return;
        };
        r.label = Some(entry.label);
        r.rise = Some(self.raise(entry.label, fx));
        let limits = self.policy.limits().frame.json;
        let result = match entry.sealed {
            Sealed::Result { result, .. } => match strict::parse(result.as_bytes(), limits) {
                Ok(mut result) => {
                    if let Value::Object(map) = &mut result {
                        map.remove("resultType");
                        if modern {
                            map.insert("resultType".into(), json!("complete"));
                        }
                    }
                    result
                }
                // The den holds only what the firewall serialized; failing to read it is a bug.
                Err(_) => tool_result("The sealed result could not be read.", true, modern),
            },
            Sealed::Error { error } => {
                let error = strict::parse(error.as_bytes(), limits).unwrap_or(Value::Null);
                let message = error.get("message").and_then(Value::as_str).unwrap_or("");
                tool_result(&format!("The sealed call failed: {message}"), true, modern)
            }
            Sealed::Withheld => tool_result(
                "The sealed result was withheld: inspection blocked its content, or it asked for \
                 input, which sealed calls cannot relay.",
                true,
                modern,
            ),
            Sealed::TooLarge => tool_result(
                "The sealed result was too large for wolfgang-mcp to keep.",
                true,
                modern,
            ),
        };
        fx.receipts.push(r);
        fx.to_client.push(Frame::response(id, result));
    }

    fn report(&mut self, id: RequestId, modern: bool, fx: &mut Effects) {
        if !self.expand(1) {
            let mut r = Receipt::new(
                Direction::ClientToServer,
                Some("tools/call"),
                Verdict::Refused,
            );
            r.tool = Some(SPOOR_TOOL.into());
            r.reasons.push("expansion_limit");
            fx.receipts.push(r);
            fx.to_client.push(Frame::response(
                id,
                tool_result("This line asked for too many stored items.", true, modern),
            ));
            return;
        }
        let registry = self.policy.sources();
        let skip = self.den.len().saturating_sub(MAX_REPORTED_REFERENCES);
        let sealed: Vec<Value> = self
            .den
            .iter()
            .skip(skip)
            .map(|(reference, entry)| {
                json!({
                    "ref": reference.to_string(),
                    "tool": entry.tool,
                    "declared": label_json(entry.static_label, registry),
                })
            })
            .collect();
        let report = json!({
            "spoor": label_json(self.trail.current(), registry),
            "sealed": sealed,
            "sealed_total": self.den.len(),
            "tasks_total": self.tasks.iter().filter(|(_, _, t)| !t.retired).count(),
        });
        let mut result = tool_result(&report.to_string(), false, modern);
        result["structuredContent"] = report;
        let mut r = Receipt::new(
            Direction::ClientToServer,
            Some("tools/call"),
            Verdict::Answered,
        );
        r.tool = Some(SPOOR_TOOL.into());
        fx.receipts.push(r);
        fx.to_client.push(Frame::response(id, result));
    }

    fn client_notification(&mut self, method: &str, frame: &Frame, fx: &mut Effects) {
        let mut r = Receipt::new(Direction::ClientToServer, Some(method), Verdict::Forwarded);
        match method {
            "notifications/initialized" | "notifications/roots/list_changed" => {
                fx.to_server.push(Frame::notification(method, json!({})));
            }
            "notifications/cancelled" => {
                let target = frame
                    .params()
                    .and_then(|p| p.get("requestId"))
                    .and_then(request_id_of);
                let fw = target.as_ref().and_then(|id| self.client_index.remove(id));
                match fw.and_then(|fw| self.upstream.remove(&fw).map(|entry| (fw, entry))) {
                    Some((fw, entry)) => {
                        if let UpstreamKind::TasksGet { handle }
                        | UpstreamKind::TasksResult { handle }
                        | UpstreamKind::TasksCancel { handle } = entry.kind
                        {
                            self.gc_retired_task(handle);
                        }
                        fx.to_server
                            .push(Frame::notification(method, json!({ "requestId": fw })));
                    }
                    None => {
                        let removed_local = target.as_ref().and_then(|id| {
                            if !self.step_local_task_ids.remove(id) {
                                return None;
                            }
                            self.step_local_task_ops
                                .iter()
                                .position(|op| op.client_id() == id)
                                .map(|pos| self.step_local_task_ops.remove(pos))
                        });
                        if removed_local.is_some() {
                            r.verdict = Verdict::Answered;
                        } else if target
                            .as_ref()
                            .and_then(|id| self.deferred_calls.remove_by_id(id))
                            .is_some()
                        {
                            if self.deferred_calls.is_empty() {
                                self.deferred_lineage = None;
                            }
                            r.verdict = Verdict::Answered;
                        } else if let Some((elicit_fw, _pending)) = target
                            .as_ref()
                            .and_then(|id| self.downstream.remove_release_by_client_id(id))
                        {
                            fx.to_client.push(Frame::notification(
                                "notifications/cancelled",
                                json!({ "requestId": elicit_fw }),
                            ));
                            r.verdict = Verdict::Answered;
                        } else {
                            r.verdict = Verdict::Dropped;
                        }
                    }
                }
            }
            _ => r.verdict = Verdict::Dropped,
        }
        fx.receipts.push(r);
    }

    fn client_answer(
        &mut self,
        id: &RequestId,
        answer: Result<&Frame, &Frame>,
        batch_cutoff: i64,
        fx: &mut Effects,
    ) {
        let entry = firewall_id(id)
            .filter(|&fw| fw < batch_cutoff)
            .and_then(|fw| self.downstream.remove(fw));
        let Some(entry) = entry else {
            receipt(fx, Direction::ClientToServer, None, Verdict::Dropped);
            return;
        };
        let (server_id, method) = match entry {
            Downstream::Relayed { server_id, method } => (server_id, method),
            Downstream::HumanRelease(pending) => {
                self.resolve_human_release(*pending, answer, fx);
                return;
            }
        };
        let mut r = Receipt::new(Direction::ClientToServer, Some(method), Verdict::Forwarded);
        match answer {
            Ok(frame) => {
                let result = frame.result().cloned().unwrap_or_else(|| json!({}));
                let payload = serde_json::to_string(&result).unwrap_or_default();
                let label = self.trail.current();
                r.label = Some(label);
                let admitted = if is_task_shaped(&result) {
                    r.reasons.push("task");
                    None
                } else {
                    self.check_egress(method, &payload, label, &mut r)
                };
                match admitted {
                    Some(sanitized) => {
                        // Answers carry data out like calls do, so they count against the budget.
                        self.calls = self.calls.saturating_add(1);
                        fx.to_server.push(Frame::response(server_id, sanitized));
                    }
                    None => {
                        r.verdict = Verdict::Refused;
                        fx.to_server.push(Frame::failure(
                            Some(server_id),
                            RpcErrorCode::Refused,
                            "the client's answer was refused by wolfgang-mcp",
                        ));
                    }
                }
            }
            Err(_) => {
                // Nothing the client wrote in its error leaves: a fixed code and message.
                r.verdict = Verdict::Answered;
                fx.to_server.push(Frame::failure(
                    Some(server_id),
                    RpcErrorCode::Refused,
                    "declined by the client",
                ));
            }
        }
        fx.receipts.push(r);
    }

    fn resolve_human_release(
        &mut self,
        pending: PendingRelease,
        answer: Result<&Frame, &Frame>,
        fx: &mut Effects,
    ) {
        let current_label = pending
            .refs
            .map_or(self.trail.current(), |refs| self.trail.current().join(refs));
        let mut r = Receipt::new(
            Direction::ClientToServer,
            Some("tools/call"),
            Verdict::Refused,
        );
        r.tool = receipt_name(&pending.tool);
        r.label = Some(current_label);

        let sealed_refs = pending.refs.is_some();
        let modern = pending.modern;
        let refuse_release =
            |client_id: RequestId, mut r: Receipt, reasons: &[&'static str], fx: &mut Effects| {
                r.reasons.extend(reasons.iter().copied());
                r.reasons.sort_unstable();
                r.reasons.dedup();
                let text = if sealed_refs {
                    SEALED_REFUSAL.to_owned()
                } else {
                    format!(
                        "wolfgang-mcp refused this call ({}). The human release did not succeed; \
                     call {SPOOR_TOOL} to see the session's label.",
                        r.reasons.join(", ")
                    )
                };
                fx.receipts.push(r);
                fx.to_client
                    .push(Frame::response(client_id, tool_result(&text, true, modern)));
            };

        let status = match answer {
            Ok(frame) => {
                let result = frame.result().unwrap_or(&Value::Null);
                parse_release_answer(result, pending.token)
            }
            Err(_) => ReleaseAnswer::Declined,
        };
        match status {
            ReleaseAnswer::Declined => {
                return refuse_release(pending.client_id, r, &["human_release_declined"], fx);
            }
            ReleaseAnswer::InvalidToken => {
                return refuse_release(pending.client_id, r, &["human_release_invalid_token"], fx);
            }
            ReleaseAnswer::Accepted => {}
        }

        if current_label != pending.approved_label {
            return refuse_release(pending.client_id, r, &["release_label_drifted"], fx);
        }
        let still_listed = self
            .listed_tools
            .as_ref()
            .is_none_or(|listed| listed.contains(&*pending.tool));
        if !self.roster_fresh
            || self.roster_epoch != pending.roster_epoch
            || !still_listed
            || !matches!(
                self.roster.standing(&pending.tool),
                Some(Standing::Admitted { .. })
            )
        {
            return refuse_release(pending.client_id, r, &["release_roster_drifted"], fx);
        }

        let clearance = pending.profile.profile.accepts;
        let permit = match self.enforcer.enforce_tool_call(
            &pending.tool,
            &pending.checked_json,
            current_label.confidentiality(),
            clearance.reach() == Reach::External,
            self.calls,
        ) {
            Ok(permit) => permit,
            Err(rejection) => {
                let reasons: Vec<&'static str> = rejection_reasons(&rejection).collect();
                return refuse_release(pending.client_id, r, &reasons, fx);
            }
        };
        let (admitted, _, _) = permit.into_parts();
        let (_, sanitized, _) = admitted.into_parts();
        let Ok(Value::Object(mut sanitized)) =
            strict::parse(sanitized.as_bytes(), self.policy.limits().frame.json)
        else {
            return refuse_release(pending.client_id, r, &["internal"], fx);
        };
        let mut forwarded = Map::new();
        forwarded.insert("name".into(), Value::String(pending.tool.to_string()));
        for key in ["arguments", "inputResponses", "requestState"] {
            if let Some(value) = sanitized.remove(key) {
                forwarded.insert(key.into(), value);
            }
        }
        let task_requested = pending.task.is_some();
        let requested_ttl_ms = pending
            .task
            .as_ref()
            .and_then(|t| t.get("ttl"))
            .and_then(Value::as_u64);
        if let Some(task_val) = pending.task {
            forwarded.insert("task".into(), task_val);
        }
        if Digest::of_value(&Value::Object(forwarded.clone())) != pending.args_digest {
            return refuse_release(pending.client_id, r, &["internal"], fx);
        }
        if task_requested && !self.can_reserve_task_slot() {
            return refuse_release(pending.client_id, r, &["task_limit"], fx);
        }

        self.calls = self.calls.saturating_add(1);
        r.verdict = Verdict::Forwarded;
        r.reasons.extend(pending.flow_reasons);
        r.vouches.push("human_release");
        if let Some(refs) = pending.refs {
            if pending.profile.echoes_arguments {
                self.held = self.held.join(refs);
            } else {
                r.vouches.push("echoes_arguments=false");
            }
        }
        fx.receipts.push(r);
        let call = Call {
            tool: pending.tool.into_string(),
            profile: pending.profile,
            context: self.trail.current(),
            task_requested,
            requested_ttl_ms,
        };
        let wire_progress = if call.profile.results == ResultMode::Seal {
            None
        } else {
            pending.progress
        };
        self.forward(
            pending.client_id,
            "tools/call",
            with_meta(forwarded, pending.meta),
            UpstreamKind::ToolsCall(Box::new(call)),
            wire_progress,
            pending.modern,
            fx,
        );
    }

    /// Settles what a client line the firewall could not admit evidently carried.
    ///
    /// A request (or anything that is not evidently an answer) gets an error. An answer
    /// resolves the server request it names. When an answer names none, a message was cut off
    /// before it showed an id or what it was, or a batch went on past what could be read,
    /// every server request awaiting the client is resolved, since any may have been answered.
    fn client_unreadable(
        &mut self,
        salvaged: Salvage,
        batch_cutoff: i64,
        error: RpcErrorCode,
        message: &str,
        fx: &mut Effects,
    ) {
        let mut r = Receipt::new(Direction::ClientToServer, None, Verdict::Dropped);
        r.reasons.push("unreadable");
        fx.receipts.push(r);
        if salvaged.envelopes.is_empty() && !salvaged.unseen {
            fx.to_client.push(Frame::failure(None, error, message));
        }
        let mut sweep = salvaged.unseen;
        for envelope in salvaged.envelopes {
            match (envelope.shape, envelope.id) {
                (Shape::Answer, IdEvidence::Known(id)) => {
                    if let Some(fw) = firewall_id(&id).filter(|&fw| fw < batch_cutoff) {
                        self.resolve_downstream(fw, fx);
                    }
                }
                (Shape::Answer, IdEvidence::Absent | IdEvidence::Unusable) => sweep = true,
                (Shape::Request, id) => {
                    fx.to_client
                        .push(Frame::failure(id.known(), error, message))
                }
                // Whole, it is a malformed request.
                (Shape::Unknown, id) if envelope.complete => {
                    fx.to_client
                        .push(Frame::failure(id.known(), error, message));
                }
                // Cut off before it showed what it was, it may be a request or an answer. As an
                // answer it settles at most the entry its id names; as a request it is refused
                // by that id, unless the client has a live request under it, which would then
                // be answered twice. Snapshot client liveness before resolving the downstream
                // entry in case a held call's numeric client id equals its elicitation id.
                (Shape::Unknown, IdEvidence::Known(id)) => {
                    let client_live = self.client_index.contains_key(&id)
                        || self.deferred_calls.contains_id(&id)
                        || self.downstream.contains_release_client_id(&id);
                    if let Some(fw) = firewall_id(&id).filter(|&fw| fw < batch_cutoff) {
                        self.resolve_downstream(fw, fx);
                    }
                    if !client_live {
                        fx.to_client.push(Frame::failure(Some(id), error, message));
                    }
                }
                (Shape::Unknown, IdEvidence::Absent | IdEvidence::Unusable) => {
                    sweep = true;
                    fx.to_client.push(Frame::failure(None, error, message));
                }
            }
        }
        if sweep {
            let pending: Vec<i64> = self
                .downstream
                .keys()
                .into_iter()
                .filter(|&fw| fw < batch_cutoff)
                .collect();
            for fw in pending {
                self.resolve_downstream(fw, fx);
            }
        }
    }

    /// Refuses the downstream request behind firewall id `fw`, whose answer could not be read.
    fn resolve_downstream(&mut self, fw: i64, fx: &mut Effects) {
        let Some(entry) = self.downstream.remove(fw) else {
            return;
        };
        match entry {
            Downstream::Relayed { server_id, method } => {
                let mut r = Receipt::new(Direction::ClientToServer, Some(method), Verdict::Refused);
                r.reasons.push("unreadable");
                fx.receipts.push(r);
                fx.to_server.push(Frame::failure(
                    Some(server_id),
                    RpcErrorCode::Refused,
                    "the client's answer could not be read",
                ));
            }
            Downstream::HumanRelease(pending) => {
                let mut r = Receipt::new(
                    Direction::ClientToServer,
                    Some("tools/call"),
                    Verdict::Refused,
                );
                r.tool = receipt_name(&pending.tool);
                r.label = Some(pending.approved_label);
                r.reasons.push("unreadable");
                fx.receipts.push(r);
                let text = if pending.refs.is_some() {
                    SEALED_REFUSAL
                } else {
                    "wolfgang-mcp refused this call (unreadable). The human release answer could \
                     not be read."
                };
                fx.to_client.push(Frame::response(
                    pending.client_id,
                    tool_result(text, true, pending.modern),
                ));
            }
        }
    }

    // ---------------------------------------------------------------- server → client

    fn server_frame(&mut self, frame: Frame, batch_cutoff: i64, fx: &mut Effects) {
        match frame.kind().clone() {
            FrameKind::Request { id, method } => self.server_request(id, &method, &frame, fx),
            FrameKind::Notification { method } => {
                self.server_notification(&method, &frame, batch_cutoff, fx)
            }
            FrameKind::Response { id } => {
                let result = frame.result().cloned().unwrap_or(Value::Null);
                self.server_answer(&id, Ok(result), batch_cutoff, fx);
            }
            FrameKind::Failure { id: Some(id) } => {
                let error = frame.error().cloned().unwrap_or(Value::Null);
                self.server_answer(&id, Err(error), batch_cutoff, fx);
            }
            FrameKind::Failure { id: None } => {
                receipt(fx, Direction::ServerToClient, None, Verdict::Dropped);
            }
        }
    }

    /// Settles what a server line the firewall could not admit evidently carried.
    ///
    /// A request with an id gets an error, so the server is not left waiting; notifications
    /// and noise are dropped. Neither touches the client's pending requests, whose ids live in
    /// another space. An answer resolves the request it names. When an answer names none, a
    /// message was cut off before it showed an id or what it was, or a batch went on past
    /// what could be read, every pending request outstanding before this line is resolved, since
    /// any may have been answered.
    fn server_unreadable(&mut self, salvaged: Salvage, batch_cutoff: i64, fx: &mut Effects) {
        let mut r = Receipt::new(Direction::ServerToClient, None, Verdict::Dropped);
        r.reasons.push("unreadable");
        fx.receipts.push(r);
        let mut sweep = salvaged.unseen;
        let mut targets = Vec::new();
        for envelope in salvaged.envelopes {
            match (envelope.shape, envelope.id) {
                (Shape::Request, IdEvidence::Known(id)) => {
                    let mut r = Receipt::new(Direction::ServerToClient, None, Verdict::Refused);
                    r.reasons.push("unreadable");
                    fx.receipts.push(r);
                    fx.to_server.push(Frame::failure(
                        Some(id),
                        RpcErrorCode::InvalidRequest,
                        "wolfgang-mcp could not read this request",
                    ));
                }
                (Shape::Request, IdEvidence::Absent | IdEvidence::Unusable) => {}
                (Shape::Answer, IdEvidence::Known(id)) => {
                    targets.extend(firewall_id(&id).filter(|&fw| fw < batch_cutoff));
                }
                (Shape::Answer, IdEvidence::Absent | IdEvidence::Unusable) => sweep = true,
                (Shape::Unknown, _) if envelope.complete => {}
                // Cut off before it showed what it was: as an answer it settles at most the
                // entry its id names, and as a request it is refused by that id unless the
                // server has a live request under it. Without an id, anything may be answered.
                (Shape::Unknown, IdEvidence::Known(id)) => {
                    targets.extend(firewall_id(&id).filter(|&fw| fw < batch_cutoff));
                    if !self.downstream.contains_server_id(&id) {
                        fx.to_server.push(Frame::failure(
                            Some(id),
                            RpcErrorCode::InvalidRequest,
                            "wolfgang-mcp could not read this request",
                        ));
                    }
                }
                (Shape::Unknown, IdEvidence::Absent | IdEvidence::Unusable) => sweep = true,
            }
        }
        if sweep {
            targets = self
                .upstream
                .keys()
                .copied()
                .filter(|&fw| fw < batch_cutoff)
                .collect();
        }
        let refresh_hit = self.refresh.as_ref().is_some_and(|refresh| {
            refresh.fw_id < batch_cutoff && (sweep || targets.contains(&refresh.fw_id))
        });
        if refresh_hit {
            self.refresh = None;
            let mut r = Receipt::new(
                Direction::ServerToClient,
                Some("tools/list"),
                Verdict::Withheld,
            );
            r.reasons.push("unreadable");
            fx.receipts.push(r);
            self.fail_refresh("tools_refresh_failed", fx);
        }
        for fw in targets {
            if let Some(entry) = self.upstream.remove(&fw) {
                self.client_index.remove(&entry.client_id);
                self.resolve_unreadable(entry, fx);
            }
        }
    }

    fn resolve_unreadable(&mut self, entry: Upstream, fx: &mut Effects) {
        // That the answer was unreadable depends on what the server wrote, so it is content.
        let label = self.emission(self.declared(&entry.kind));
        let mut r = Receipt::new(
            Direction::ServerToClient,
            Some(entry.kind.method()),
            Verdict::Withheld,
        );
        r.tool = self.upstream_tool_name(&entry.kind);
        r.reasons.push("unreadable");
        r.label = Some(label);
        let frame = match entry.kind {
            UpstreamKind::ToolsCall(call) if call.profile.results == ResultMode::Seal => {
                // Sealed: the outcome is kept like any other, behind the usual handle.
                if call.task_requested {
                    self.insert_local_sealed_task(
                        entry.client_id,
                        *call,
                        Outcome::Withheld,
                        label,
                        entry.modern,
                        r,
                        fx,
                    );
                } else {
                    fx.receipts.push(r);
                    self.seal_outcome(
                        entry.client_id,
                        *call,
                        Outcome::Withheld,
                        label,
                        entry.modern,
                        fx,
                    );
                }
                return;
            }
            UpstreamKind::ToolsCall(_) => Frame::response(
                entry.client_id,
                tool_result(
                    "wolfgang-mcp could not relay the server's answer.",
                    true,
                    entry.modern,
                ),
            ),
            UpstreamKind::TasksResult { handle }
                if self
                    .tasks
                    .get(handle)
                    .is_some_and(|(_, t)| t.call.profile.results == ResultMode::Seal) =>
            {
                let (_, task) = self.tasks.remove(handle).expect("checked above");
                let label = label.join(task.observed_meta_label);
                r.label = Some(label);
                r.verdict = Verdict::Sealed;
                fx.receipts.push(r);
                self.seal_outcome(
                    entry.client_id,
                    task.call,
                    Outcome::Withheld,
                    label,
                    entry.modern,
                    fx,
                );
                return;
            }
            UpstreamKind::TasksResult { handle } => {
                let _ = self.tasks.remove(handle);
                Frame::failure(
                    Some(entry.client_id),
                    RpcErrorCode::InternalError,
                    "wolfgang-mcp could not relay the server's answer",
                )
            }
            UpstreamKind::TasksGet { handle }
                if self
                    .tasks
                    .get(handle)
                    .is_some_and(|(_, t)| t.call.profile.results == ResultMode::Seal) =>
            {
                let (status_view, ttl_ms) = {
                    let (_, task) = self.tasks.get_mut(handle).expect("checked above");
                    task.observed_meta_label = task.observed_meta_label.join(label);
                    task.meta_blocked = true;
                    (task.status.sealed_view(), task.call.requested_ttl_ms)
                };
                self.gc_retired_task(handle);
                r.verdict = Verdict::Sealed;
                fx.receipts.push(r);
                fx.to_client.push(Frame::response(
                    entry.client_id,
                    sealed_task_object(handle, status_view, ttl_ms),
                ));
                return;
            }
            UpstreamKind::TasksCancel { handle }
                if self
                    .tasks
                    .get(handle)
                    .is_some_and(|(_, t)| t.call.profile.results == ResultMode::Seal) =>
            {
                if let Some((_, task)) = self.tasks.get_mut(handle) {
                    task.observed_meta_label = task.observed_meta_label.join(label);
                    task.meta_blocked = true;
                }
                self.gc_retired_task(handle);
                r.verdict = Verdict::Withheld;
                r.reasons.push("cancel_unconfirmed");
                fx.receipts.push(r);
                fx.to_client.push(Frame::failure(
                    Some(entry.client_id),
                    RpcErrorCode::Refused,
                    SEALED_CANCEL_UNCONFIRMED,
                ));
                return;
            }
            UpstreamKind::TasksGet { handle } | UpstreamKind::TasksCancel { handle } => {
                self.gc_retired_task(handle);
                Frame::failure(
                    Some(entry.client_id),
                    RpcErrorCode::InternalError,
                    "wolfgang-mcp could not relay the server's answer",
                )
            }
            _ => Frame::failure(
                Some(entry.client_id),
                RpcErrorCode::InternalError,
                "wolfgang-mcp could not relay the server's answer",
            ),
        };
        r.rise = Some(self.raise(label, fx));
        fx.receipts.push(r);
        fx.to_client.push(frame);
    }

    fn upstream_tool_name(&self, kind: &UpstreamKind) -> Option<String> {
        match kind {
            UpstreamKind::TasksGet { handle }
            | UpstreamKind::TasksResult { handle }
            | UpstreamKind::TasksCancel { handle } => self
                .tasks
                .get(*handle)
                .and_then(|(_, t)| receipt_name(&t.call.tool)),
            other => other.tool(),
        }
    }

    /// The declared label of a pending entry, before `held` and findings.
    fn declared(&self, kind: &UpstreamKind) -> Spoor {
        match kind {
            UpstreamKind::ToolsCall(call) => call.profile.profile.emits.join(call.context),
            UpstreamKind::TasksGet { handle }
            | UpstreamKind::TasksResult { handle }
            | UpstreamKind::TasksCancel { handle } => {
                self.tasks
                    .get(*handle)
                    .map_or(self.policy.server_profile().emits, |(_, t)| {
                        t.call
                            .profile
                            .profile
                            .emits
                            .join(t.call.context)
                            .join(t.observed_meta_label)
                    })
            }
            UpstreamKind::Content { .. }
            | UpstreamKind::Initialize
            | UpstreamKind::Discover
            | UpstreamKind::Ping
            | UpstreamKind::ToolsList { .. } => self.policy.server_profile().emits,
        }
    }

    fn in_flight_task_handles(&self) -> BTreeSet<TaskHandle> {
        self.upstream
            .values()
            .filter_map(|u| match u.kind {
                UpstreamKind::TasksGet { handle }
                | UpstreamKind::TasksResult { handle }
                | UpstreamKind::TasksCancel { handle } => Some(handle),
                _ => None,
            })
            .collect()
    }

    fn has_in_flight_task_op(&self, handle: TaskHandle) -> bool {
        self.upstream.values().any(|u| {
            matches!(
                u.kind,
                UpstreamKind::TasksGet { handle: h }
                    | UpstreamKind::TasksResult { handle: h }
                    | UpstreamKind::TasksCancel { handle: h }
                    if h == handle
            )
        }) || self
            .step_local_task_ops
            .iter()
            .any(|op| op.handle() == handle)
    }

    fn has_in_flight_task_result(&self, handle: TaskHandle) -> bool {
        self.upstream
            .values()
            .any(|u| matches!(u.kind, UpstreamKind::TasksResult { handle: h } if h == handle))
            || self.step_local_task_ops.iter().any(
                |op| matches!(op, DeferredLocalTaskOp::Result { handle: h, .. } if *h == handle),
            )
    }

    /// Removes a retired (confirmed-cancelled or TTL-expired) task once no sibling operation for
    /// `handle` remains in flight.
    fn gc_retired_task(&mut self, handle: TaskHandle) {
        if self.tasks.get(handle).is_some_and(|(_, t)| t.retired)
            && !self.has_in_flight_task_op(handle)
        {
            let _ = self.tasks.remove(handle);
        }
    }

    fn can_reserve_task_slot(&self) -> bool {
        let in_flight_task_calls = self
            .upstream
            .values()
            .filter(|u| matches!(&u.kind, UpstreamKind::ToolsCall(c) if c.task_requested))
            .count();
        self.tasks.can_reserve(
            in_flight_task_calls,
            self.policy.limits().max_tasks,
            |h, t| t.retired && !self.has_in_flight_task_op(h),
        )
    }

    /// Join of declared emissions across every in-flight sealed tool call and live (or retired
    /// with an in-flight operation) sealed task, folded into server-initiated requests
    /// (`elicitation/create`, `sampling/createMessage`) so a server cannot bypass
    /// `ResultMode::Seal` by echoing sealed output through a callback.
    fn in_flight_sealed_emission(&self) -> Spoor {
        let mut acc = Spoor::PRISTINE;
        for entry in self.upstream.values() {
            if let UpstreamKind::ToolsCall(call) = &entry.kind
                && call.profile.results == ResultMode::Seal
            {
                acc = acc.join(call.profile.profile.emits).join(call.context);
            }
        }
        for (handle, _, task) in self.tasks.iter() {
            if task.call.profile.results == ResultMode::Seal
                && (!task.retired || self.has_in_flight_task_op(handle))
            {
                acc = acc
                    .join(task.call.profile.profile.emits)
                    .join(task.call.context)
                    .join(task.observed_meta_label);
            }
        }
        acc
    }

    /// Content-independent per-slot byte allowance for a locally settled sealed task.
    ///
    /// Strictly bounded by `min(den_bytes / max_tasks, den.entry_bytes())` so aggregate retained
    /// payload across `max_tasks` local tasks never exceeds `den_bytes`, while each task's
    /// keep-vs-`TooLarge` decision depends solely on its own size and fixed policy limits.
    fn local_task_entry_allowance(&self) -> usize {
        let max_tasks = self.policy.limits().max_tasks.max(1);
        (self.policy.limits().den_bytes / max_tasks).min(self.den.entry_bytes())
    }

    #[allow(clippy::too_many_arguments)]
    fn task_op(
        &mut self,
        id: RequestId,
        method: &'static str,
        params: &Value,
        meta: Option<Value>,
        progress: Option<Value>,
        modern: bool,
        fx: &mut Effects,
    ) {
        let mut r = Receipt::new(Direction::ClientToServer, Some(method), Verdict::Refused);
        let handle = params
            .get("taskId")
            .and_then(Value::as_str)
            .and_then(TaskHandle::parse);
        let Some(handle) = handle else {
            r.reasons.push("unknown_task");
            fx.receipts.push(r);
            fx.to_client.push(Frame::failure(
                Some(id),
                RpcErrorCode::InvalidParams,
                "unknown or invalid taskId",
            ));
            return;
        };
        let Some((server_task_id, sealed, tool_name, retired, status_view, requested_ttl)) =
            self.tasks.get(handle).map(|(sid, t)| {
                (
                    sid.map(str::to_owned),
                    t.call.profile.results == ResultMode::Seal,
                    receipt_name(&t.call.tool),
                    t.retired,
                    t.status.sealed_view(),
                    t.call.requested_ttl_ms,
                )
            })
        else {
            r.reasons.push("unknown_task");
            fx.receipts.push(r);
            fx.to_client.push(Frame::failure(
                Some(id),
                RpcErrorCode::InvalidParams,
                "unknown or expired taskId",
            ));
            return;
        };
        r.tool = tool_name.clone();
        if retired {
            r.reasons.push("unknown_task");
            fx.receipts.push(r);
            fx.to_client.push(Frame::failure(
                Some(id),
                RpcErrorCode::InvalidParams,
                "unknown or expired taskId",
            ));
            return;
        }
        // Serialize `tasks/result` against every metadata op (`tasks/get`, `tasks/cancel`) on the
        // same handle (across both upstream and deferred local ops) so late metadata responses can
        // never arrive after a sealed result is issued and batched local/remote ops match.
        if method == "tasks/result" {
            if self.has_in_flight_task_op(handle) {
                r.reasons.push("task_operation_pending");
                fx.receipts.push(r);
                fx.to_client.push(Frame::failure(
                    Some(id),
                    RpcErrorCode::InvalidParams,
                    "another task operation is already pending for this taskId",
                ));
                return;
            }
        } else if self.has_in_flight_task_result(handle) {
            r.reasons.push("task_result_pending");
            fx.receipts.push(r);
            fx.to_client.push(Frame::failure(
                Some(id),
                RpcErrorCode::InvalidParams,
                "a tasks/result request is already pending for this taskId",
            ));
            return;
        }
        if method == "tasks/cancel"
            && let Some((_, task)) = self.tasks.get_mut(handle)
        {
            task.cancel_requested = true;
        }
        // Locally settled sealed tasks (immediate error/malformed/duplicate/synchronous outcome)
        // have no server-side taskId; defer settlement until `finish_step` so in-batch queries
        // (`tasks/list`, `wolfgang_spoor`, `max_pending`, `duplicate_id`, `notifications/cancelled`)
        // behave identically to remote tasks.
        let Some(server_task_id) = server_task_id else {
            self.step_local_task_ids.insert(id.clone());
            let op = match method {
                "tasks/get" => DeferredLocalTaskOp::Get {
                    client_id: id,
                    handle,
                    status_view,
                    requested_ttl,
                    tool: tool_name,
                },
                "tasks/cancel" => DeferredLocalTaskOp::Cancel {
                    client_id: id,
                    handle,
                    tool: tool_name,
                },
                "tasks/result" => DeferredLocalTaskOp::Result {
                    client_id: id,
                    handle,
                    modern,
                },
                _ => unreachable!("task_op only handles tasks/get, tasks/result, tasks/cancel"),
            };
            self.step_local_task_ops.push(op);
            return;
        };
        let kind = match method {
            "tasks/get" => UpstreamKind::TasksGet { handle },
            "tasks/result" => UpstreamKind::TasksResult { handle },
            "tasks/cancel" => UpstreamKind::TasksCancel { handle },
            _ => unreachable!("task_op only handles tasks/get, tasks/result, tasks/cancel"),
        };
        r.verdict = Verdict::Forwarded;
        fx.receipts.push(r);
        self.record_protocol_meta(meta.as_ref());
        let mut forwarded = Map::new();
        forwarded.insert("taskId".into(), Value::String(server_task_id));
        let wire_progress = if sealed { None } else { progress };
        self.forward(
            id,
            method,
            with_meta(forwarded, meta),
            kind,
            wire_progress,
            modern,
            fx,
        );
    }

    fn tasks_list(&mut self, id: RequestId, params: &Value, fx: &mut Effects) {
        let mut r = Receipt::new(
            Direction::ClientToServer,
            Some("tasks/list"),
            Verdict::Answered,
        );
        if !self.expand(1) {
            r.verdict = Verdict::Refused;
            r.reasons.push("expansion_limit");
            fx.receipts.push(r);
            fx.to_client.push(Frame::failure(
                Some(id),
                RpcErrorCode::Refused,
                "this line asked for too many stored items; send tasks/list separately",
            ));
            return;
        }
        let after_serial = match params.get("cursor") {
            None | Some(Value::Null) => None,
            Some(Value::String(cursor)) => match self.task_cursor(cursor) {
                Some(serial) => Some(serial),
                None => {
                    r.verdict = Verdict::Refused;
                    r.reasons.push("unknown_cursor");
                    fx.receipts.push(r);
                    fx.to_client.push(Frame::failure(
                        Some(id),
                        RpcErrorCode::InvalidParams,
                        "unknown or expired cursor",
                    ));
                    return;
                }
            },
            Some(_) => {
                r.verdict = Verdict::Refused;
                r.reasons.push("unknown_cursor");
                fx.receipts.push(r);
                fx.to_client.push(Frame::failure(
                    Some(id),
                    RpcErrorCode::InvalidParams,
                    "unknown or expired cursor",
                ));
                return;
            }
        };
        let active: Vec<(TaskHandle, Value)> = self
            .tasks
            .iter()
            .filter(|(handle, _, task)| {
                !task.retired && after_serial.is_none_or(|last| handle.serial() > last)
            })
            .take(MAX_TASKS_LIST_PAGE + 1)
            .map(|(handle, _, task)| {
                let obj = if task.call.profile.results == ResultMode::Seal {
                    sealed_task_object(
                        handle,
                        task.status.sealed_view(),
                        task.call.requested_ttl_ms,
                    )
                } else if let Some(meta) = &task.reveal_meta {
                    meta.to_task_object(handle, task.status)
                } else {
                    sealed_task_object(handle, task.status.as_str(), task.call.requested_ttl_ms)
                };
                (handle, obj)
            })
            .collect();
        let has_more = active.len() > MAX_TASKS_LIST_PAGE;
        let last_serial = active
            .iter()
            .take(MAX_TASKS_LIST_PAGE)
            .next_back()
            .map(|(handle, _)| handle.serial());
        let page: Vec<Value> = active
            .into_iter()
            .take(MAX_TASKS_LIST_PAGE)
            .map(|(_, obj)| obj)
            .collect();
        let mut body = Map::new();
        body.insert("tasks".into(), Value::Array(page));
        if has_more && let Some(serial) = last_serial {
            body.insert("nextCursor".into(), self.mint_task_cursor(serial));
        }
        fx.receipts.push(r);
        fx.to_client.push(Frame::response(id, Value::Object(body)));
    }

    fn server_request(&mut self, id: RequestId, method: &str, frame: &Frame, fx: &mut Effects) {
        let mut r = Receipt::new(Direction::ServerToClient, Some(method), Verdict::Refused);
        let refuse = |fx: &mut Effects, code: RpcErrorCode, message: &str| {
            fx.to_server
                .push(Frame::failure(Some(id.clone()), code, message));
        };
        if method == "ping" {
            // Liveness carries no data: answered here, never relayed or egress-checked.
            r.verdict = Verdict::Answered;
            fx.receipts.push(r);
            fx.to_server.push(Frame::response(id, json!({})));
            return;
        }
        if self.downstream.contains_server_id(&id) {
            r.reasons.push("duplicate_id");
            fx.receipts.push(r);
            return refuse(
                fx,
                RpcErrorCode::InvalidRequest,
                "duplicate request id in flight",
            );
        }
        if self.downstream.len() >= self.policy.limits().max_pending {
            r.reasons.push("pending_full");
            fx.receipts.push(r);
            return refuse(fx, RpcErrorCode::Refused, "too many requests in flight");
        }
        let mut params = frame.params().cloned().unwrap_or_else(|| json!({}));
        let method: &'static str = match method {
            "roots/list" => {
                // roots/list defines no parameters; whatever the server put there is dropped.
                params = json!({});
                "roots/list"
            }
            "sampling/createMessage" => {
                let context = params.get("includeContext").and_then(Value::as_str);
                if !matches!(context, None | Some("none")) {
                    r.reasons.push("sampling_context");
                    fx.receipts.push(r);
                    return refuse(
                        fx,
                        RpcErrorCode::Refused,
                        "wolfgang-mcp relays sampling only with includeContext \"none\"",
                    );
                }
                "sampling/createMessage"
            }
            "elicitation/create" => {
                if params.get("mode").and_then(Value::as_str) == Some("url")
                    || params.get("url").is_some()
                {
                    r.reasons.push("elicitation_url");
                    fx.receipts.push(r);
                    return refuse(
                        fx,
                        RpcErrorCode::Refused,
                        "wolfgang-mcp relays form elicitation only",
                    );
                }
                "elicitation/create"
            }
            _ => {
                r.reasons.push("method_not_relayed");
                fx.receipts.push(r);
                return refuse(
                    fx,
                    RpcErrorCode::MethodNotFound,
                    "method not relayed by wolfgang-mcp",
                );
            }
        };
        if let Value::Object(map) = &mut params {
            map.remove("_meta");
            // Tasks are not relayed on any route.
            map.remove("task");
        }
        if method != "roots/list" {
            let observation = inspect(&mut params, self.policy.inspection());
            let label = self
                .emission(
                    self.policy
                        .server_profile()
                        .emits
                        .join(self.in_flight_sealed_emission()),
                )
                .join(observation.label());
            r.label = Some(label);
            r.reasons.extend(observation.rules.iter().copied());
            if observation.blocked {
                r.verdict = Verdict::Withheld;
                fx.receipts.push(r);
                return refuse(
                    fx,
                    RpcErrorCode::Refused,
                    "withheld by wolfgang-mcp inspection",
                );
            }
            r.rise = Some(self.raise(label, fx));
        }
        let fw = self.mint_id();
        self.downstream.insert_relayed(fw, id, method);
        r.verdict = Verdict::Forwarded;
        fx.receipts.push(r);
        fx.to_client
            .push(Frame::request(RequestId::Integer(fw), method, params));
    }

    fn server_notification(
        &mut self,
        method: &str,
        frame: &Frame,
        batch_cutoff: i64,
        fx: &mut Effects,
    ) {
        let mut r = Receipt::new(Direction::ServerToClient, Some(method), Verdict::Forwarded);
        let params = frame.params().cloned().unwrap_or_else(|| json!({}));
        match method {
            "notifications/tools/list_changed" => {
                fx.to_client.push(Frame::notification(method, json!({})));
                self.roster_epoch = self.roster_epoch.saturating_add(1);
                self.roster_fresh = false;
                if let Some(active) = self.refresh.as_mut() {
                    active.dirty = true;
                } else if !self.deferred_calls.is_empty() {
                    self.restart_or_fail_deferred_refresh(fx);
                } else {
                    let snapshot = self.protocol_meta.clone();
                    self.start_internal_refresh(None, 0, snapshot, fx);
                }
            }
            "notifications/resources/list_changed" | "notifications/prompts/list_changed" => {
                fx.to_client.push(Frame::notification(method, json!({})));
            }
            "notifications/progress" => {
                // The token upstream is the firewall's id for exactly one pending request.
                let entry = params
                    .get("progressToken")
                    .and_then(Value::as_i64)
                    .filter(|&fw| fw < batch_cutoff)
                    .and_then(|fw| self.upstream.get(&fw));
                let relayable = entry.and_then(|entry| {
                    let sealed = match &entry.kind {
                        UpstreamKind::ToolsCall(call) => call.profile.results == ResultMode::Seal,
                        UpstreamKind::TasksGet { handle }
                        | UpstreamKind::TasksResult { handle }
                        | UpstreamKind::TasksCancel { handle } => self
                            .tasks
                            .get(*handle)
                            .is_none_or(|(_, t)| t.call.profile.results == ResultMode::Seal),
                        _ => false,
                    };
                    let token = entry.progress.clone()?;
                    (!sealed).then(|| (token, self.emission(self.declared(&entry.kind))))
                });
                match relayable {
                    Some((token, declared)) => {
                        let mut numbers = Map::new();
                        for key in ["progress", "total"] {
                            if let Some(number) = params.get(key).filter(|v| v.is_number()) {
                                numbers.insert(key.into(), number.clone());
                            }
                        }
                        // Numbers are server-authored content like any other.
                        let mut numbers = Value::Object(numbers);
                        let observation = inspect(&mut numbers, self.policy.inspection());
                        let label = declared.join(observation.label());
                        r.label = Some(label);
                        r.rise = Some(self.raise(label, fx));
                        if let Value::Object(map) = &mut numbers {
                            map.insert("progressToken".into(), token);
                        }
                        fx.to_client.push(Frame::notification(method, numbers));
                    }
                    None => r.verdict = Verdict::Dropped,
                }
            }
            "notifications/tasks/status" if self.policy.tasks() => {
                let mut params = params;
                // Extract the raw server taskId before `inspect` can mask sensitive substrings.
                let handle = params
                    .get("taskId")
                    .and_then(Value::as_str)
                    .and_then(|sid| self.tasks.handle_for_server_id(sid));
                let Some(handle) = handle else {
                    r.verdict = Verdict::Dropped;
                    fx.receipts.push(r);
                    return;
                };
                let Some((retired, sealed, base, tool_name, prev_created, prev_ttl, cancel_req)) =
                    self.tasks.get(handle).map(|(_, task)| {
                        (
                            task.retired,
                            task.call.profile.results == ResultMode::Seal,
                            self.emission(
                                task.call
                                    .profile
                                    .profile
                                    .emits
                                    .join(task.call.context)
                                    .join(task.observed_meta_label),
                            ),
                            receipt_name(&task.call.tool),
                            task.reveal_meta.as_ref().map(|m| m.created_at.to_string()),
                            task.reveal_meta
                                .as_ref()
                                .and_then(|m| m.ttl_ms)
                                .or(task.call.requested_ttl_ms),
                            task.cancel_requested,
                        )
                    })
                else {
                    r.verdict = Verdict::Dropped;
                    fx.receipts.push(r);
                    return;
                };
                // Retain provenance inspection for retired tasks that still have an in-flight
                // operation (such as a pending `tasks/result` spanning TTL expiry).
                let has_in_flight = self.has_in_flight_task_op(handle);
                if retired && !has_in_flight {
                    r.verdict = Verdict::Dropped;
                    fx.receipts.push(r);
                    return;
                }
                strip_meta(&mut params);
                let observation = inspect(&mut params, self.policy.inspection());
                let status = params
                    .get("status")
                    .and_then(Value::as_str)
                    .and_then(TaskStatus::parse);
                let label = base.join(observation.label());
                r.tool = tool_name;
                r.label = Some(label);
                r.reasons.extend(observation.rules.iter().copied());
                if sealed {
                    if let Some((_, task)) = self.tasks.get_mut(handle) {
                        task.observed_meta_label = task.observed_meta_label.join(label);
                        if observation.blocked {
                            task.meta_blocked = true;
                        }
                        if let Some(st) = status {
                            task.status = st;
                            if st == TaskStatus::Cancelled && cancel_req && !observation.blocked {
                                task.retired = true;
                            }
                        }
                    }
                    self.gc_retired_task(handle);
                    r.verdict = Verdict::Dropped;
                    fx.receipts.push(r);
                    return;
                }
                r.rise = Some(self.raise(label, fx));
                if retired {
                    r.verdict = Verdict::Dropped;
                    fx.receipts.push(r);
                    return;
                }
                let Some(st) = status else {
                    r.verdict = Verdict::Withheld;
                    r.reasons.push("invalid_task_status");
                    fx.receipts.push(r);
                    return;
                };
                if observation.blocked {
                    r.verdict = Verdict::Withheld;
                    fx.receipts.push(r);
                    return;
                }
                if let Value::Object(map) = &params {
                    let meta =
                        RevealTaskMeta::from_inspected(map, prev_created.as_deref(), prev_ttl);
                    let rebuilt = meta.to_task_object_with_message(
                        handle,
                        st,
                        map.get("statusMessage").and_then(Value::as_str),
                    );
                    let next_exp = meta.ttl_ms.map(|ttl| self.clock_ms.saturating_add(ttl));
                    if let Some((_, task)) = self.tasks.get_mut(handle) {
                        task.status = st;
                        if let Some(exp) = next_exp {
                            task.expires_at_ms =
                                Some(task.expires_at_ms.map_or(exp, |cur| cur.min(exp)));
                        }
                        if st == TaskStatus::Cancelled {
                            task.retired = true;
                        }
                        task.reveal_meta = Some(meta);
                    }
                    self.gc_retired_task(handle);
                    fx.to_client.push(Frame::notification(method, rebuilt));
                } else {
                    r.verdict = Verdict::Withheld;
                }
            }
            "notifications/cancelled" => {
                let target = params.get("requestId").and_then(request_id_of);
                match target.and_then(|id| self.downstream.remove_by_server_id(&id)) {
                    Some(fw) => {
                        fx.to_client
                            .push(Frame::notification(method, json!({ "requestId": fw })));
                    }
                    None => r.verdict = Verdict::Dropped,
                }
            }
            _ => r.verdict = Verdict::Dropped,
        }
        fx.receipts.push(r);
    }

    fn server_answer(
        &mut self,
        id: &RequestId,
        answer: Result<Value, Value>,
        batch_cutoff: i64,
        fx: &mut Effects,
    ) {
        let fw = firewall_id(id).filter(|&fw| fw < batch_cutoff);
        if let Some(fw) = fw
            && self.refresh.as_ref().is_some_and(|r| r.fw_id == fw)
        {
            let refresh = self.refresh.take().expect("checked above");
            self.internal_tools_list_answer(refresh, answer, fx);
            return;
        }
        let entry = fw.and_then(|fw| self.upstream.remove(&fw));
        let Some(entry) = entry else {
            receipt(fx, Direction::ServerToClient, None, Verdict::Dropped);
            return;
        };
        self.client_index.remove(&entry.client_id);
        let Upstream {
            client_id,
            kind,
            modern,
            ..
        } = entry;
        let server_emits = self.policy.server_profile().emits;
        match kind {
            UpstreamKind::ToolsCall(call) => self.call_answer(client_id, *call, answer, modern, fx),
            UpstreamKind::TasksGet { handle } => {
                self.task_get_answer(client_id, handle, answer, fx);
            }
            UpstreamKind::TasksResult { handle } => {
                self.task_result_answer(client_id, handle, answer, modern, fx);
            }
            UpstreamKind::TasksCancel { handle } => {
                self.task_cancel_answer(client_id, handle, answer, fx);
            }
            UpstreamKind::ToolsList { first_page, epoch } => match answer {
                Ok(result) => self.tools_list_answer(client_id, first_page, epoch, &result, fx),
                Err(error) => self.relay_error(client_id, "tools/list", server_emits, error, fx),
            },
            UpstreamKind::Initialize => match answer {
                Ok(result) => self.initialize_answer(client_id, &result, fx),
                Err(error) => self.relay_error(client_id, "initialize", server_emits, error, fx),
            },
            UpstreamKind::Discover => match answer {
                Ok(result) => self.discover_answer(client_id, &result, fx),
                Err(error) => {
                    self.relay_error(client_id, "server/discover", server_emits, error, fx);
                }
            },
            UpstreamKind::Ping => {
                fx.to_client.push(match answer {
                    Ok(_) => Frame::response(client_id, json!({})),
                    Err(_) => {
                        Frame::failure(Some(client_id), RpcErrorCode::InternalError, "ping failed")
                    }
                });
                receipt(
                    fx,
                    Direction::ServerToClient,
                    Some("ping"),
                    Verdict::Forwarded,
                );
            }
            UpstreamKind::Content { method, mrtr } => match answer {
                Ok(result) => self.content_answer(client_id, method, mrtr, result, fx),
                Err(error) => self.relay_error(client_id, method, server_emits, error, fx),
            },
        }
    }

    fn content_answer(
        &mut self,
        client_id: RequestId,
        method: &'static str,
        mrtr: bool,
        mut result: Value,
        fx: &mut Effects,
    ) {
        let mut r = Receipt::new(Direction::ServerToClient, Some(method), Verdict::Forwarded);
        let acceptable = !is_task_shaped(&result)
            && match result_type(&result) {
                ResultType::Complete => true,
                ResultType::InputRequired => mrtr,
                ResultType::Other => false,
            };
        strip_meta(&mut result);
        let cursor = match &mut result {
            Value::Object(map) => map.remove("nextCursor"),
            _ => None,
        };
        let observation = inspect(&mut result, self.policy.inspection());
        let label = self
            .emission(self.policy.server_profile().emits)
            .join(observation.label());
        r.label = Some(label);
        r.reasons.extend(observation.rules.iter().copied());
        r.rise = Some(self.raise(label, fx));
        if observation.blocked || !acceptable {
            r.verdict = Verdict::Withheld;
            fx.to_client.push(Frame::failure(
                Some(client_id),
                RpcErrorCode::Refused,
                "withheld by wolfgang-mcp",
            ));
        } else {
            if let Some(cursor) = cursor
                && let Some(minted) = self.mint_cursor(cursor, &mut r)
                && let Value::Object(map) = &mut result
            {
                map.insert("nextCursor".into(), minted);
            }
            fx.to_client.push(Frame::response(client_id, result));
        }
        fx.receipts.push(r);
    }

    fn relay_error(
        &mut self,
        client_id: RequestId,
        method: &'static str,
        declared: Spoor,
        error: Value,
        fx: &mut Effects,
    ) {
        let mut error = rebuild_error(&error);
        let observation = inspect(&mut error, self.policy.inspection());
        let label = self.emission(declared).join(observation.label());
        let mut r = Receipt::new(Direction::ServerToClient, Some(method), Verdict::Forwarded);
        r.label = Some(label);
        r.reasons.extend(observation.rules.iter().copied());
        r.rise = Some(self.raise(label, fx));
        let message = if observation.blocked {
            r.verdict = Verdict::Withheld;
            "withheld by wolfgang-mcp".to_owned()
        } else {
            error
                .get("message")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_owned()
        };
        let code = error.get("code").and_then(Value::as_i64).unwrap_or(-32603);
        fx.receipts.push(r);
        fx.to_client
            .push(Frame::failure_code(Some(client_id), code, &message, None));
    }

    fn tools_list_answer(
        &mut self,
        client_id: RequestId,
        first_page: bool,
        epoch: u64,
        result: &Value,
        fx: &mut Effects,
    ) {
        let mut r = Receipt::new(
            Direction::ServerToClient,
            Some("tools/list"),
            Verdict::Forwarded,
        );
        let Some(page) = result
            .get("tools")
            .and_then(Value::as_array)
            .filter(|_| result_type(result) == ResultType::Complete)
        else {
            if self.refresh.is_none() && epoch == self.roster_epoch {
                self.roster_fresh = false;
            }
            let label = self.emission(self.policy.server_profile().emits);
            r.verdict = Verdict::Withheld;
            r.label = Some(label);
            r.rise = Some(self.raise(label, fx));
            fx.receipts.push(r);
            fx.to_client.push(Frame::failure(
                Some(client_id),
                RpcErrorCode::Refused,
                "withheld by wolfgang-mcp",
            ));
            return;
        };
        let review = self.roster.review(&self.policy, page);
        let unvouched = self.emission(self.policy.server_profile().emits);
        let mut label: Option<Spoor> = None;
        for tool in &review.listed {
            // Pinned bytes cannot carry anything the server was given; the rest can.
            let tool_label = if tool.vouched {
                tool.label
            } else {
                unvouched.join(tool.label)
            };
            if tool_label != Spoor::PRISTINE {
                label = Some(label.map_or(tool_label, |l| l.join(tool_label)));
            }
            r.reasons.extend(tool.rules.iter().copied());
        }
        r.reasons
            .extend(review.quarantined.iter().map(|(_, q)| q.as_str()));
        r.reasons.sort_unstable();
        r.reasons.dedup();
        let listed_names: BTreeSet<String> = review.listed.iter().map(|t| t.name.clone()).collect();
        let mut tools: Vec<Value> = review.listed.into_iter().map(|t| t.definition).collect();
        let has_next_cursor = result.get("nextCursor").is_some_and(|c| !c.is_null());
        if self.refresh.is_none() && epoch == self.roster_epoch {
            if first_page && !has_next_cursor {
                self.listed_tools = Some(listed_names);
                self.roster_fresh = true;
            } else {
                // A paginated client listing may expose tools absent from an earlier snapshot or
                // omit removed ones; force an authoritative internal sweep before the next call.
                self.roster_fresh = false;
            }
        }
        if first_page {
            tools.extend(meta_tools());
        }
        let mut rebuilt = Map::new();
        rebuilt.insert("tools".into(), Value::Array(tools));
        if let Some(cursor) = result.get("nextCursor")
            && let Some(minted) = self.mint_cursor(cursor.clone(), &mut r)
        {
            rebuilt.insert("nextCursor".into(), minted);
        }
        copy_cache_hints(result, &mut rebuilt);
        if let Some(label) = label {
            r.label = Some(label);
            r.rise = Some(self.raise(label, fx));
        }
        fx.receipts.push(r);
        fx.to_client
            .push(Frame::response(client_id, Value::Object(rebuilt)));
    }

    fn record_protocol_meta(&mut self, meta: Option<&Value>) {
        if let Some(context) = protocol_context_meta(meta) {
            self.protocol_meta = Some(context);
        }
    }

    /// Returns whether this call's client supports form elicitation. Modern 2026-07-28 requests
    /// must declare form elicitation on their own per-request capabilities; legacy requests use
    /// the capability negotiated during `initialize`.
    fn supports_form_elicitation(&self, modern: bool, meta: Option<&Value>) -> bool {
        if modern {
            meta.and_then(|m| m.get(CLIENT_CAPABILITIES_META))
                .and_then(|caps| caps.get("elicitation"))
                .is_some()
        } else {
            self.init_form_elicitation
        }
    }

    fn mint_release_token(&mut self, seed: &[u8; 32]) -> ReleaseToken {
        let serial = self.next_release_serial;
        self.next_release_serial = self.next_release_serial.saturating_add(1);
        ReleaseToken::derive(seed, serial)
    }

    fn start_internal_refresh(
        &mut self,
        chain: Option<u64>,
        restarts: usize,
        meta: Option<Value>,
        fx: &mut Effects,
    ) {
        let fw_id = self.mint_id();
        let chain = chain.unwrap_or_else(|| {
            let id = self.next_refresh_chain;
            self.next_refresh_chain = self.next_refresh_chain.saturating_add(1);
            id
        });
        let wire_meta = meta.clone();
        self.refresh = Some(InternalRefresh {
            fw_id,
            chain,
            pages: 1,
            restarts,
            dirty: false,
            meta,
            sweep_seen: BTreeSet::new(),
        });
        let mut r = Receipt::new(
            Direction::ClientToServer,
            Some("tools/list"),
            Verdict::Forwarded,
        );
        r.reasons.push("roster_refresh");
        fx.receipts.push(r);
        fx.to_server.push(Frame::request(
            RequestId::Integer(fw_id),
            "tools/list",
            with_meta(Map::new(), wire_meta),
        ));
    }

    /// Ensures a non-empty deferred queue with a stale roster either continues its existing
    /// refresh chain (up to [`MAX_REFRESH_RESTARTS`]) or fails closed.
    fn restart_or_fail_deferred_refresh(&mut self, fx: &mut Effects) {
        if self.deferred_calls.is_empty() || self.roster_fresh || self.refresh.is_some() {
            return;
        }
        match self.deferred_lineage.take() {
            Some(lineage) if lineage.restarts < MAX_REFRESH_RESTARTS => {
                self.start_internal_refresh(
                    Some(lineage.chain),
                    lineage.restarts + 1,
                    lineage.meta,
                    fx,
                );
            }
            Some(_) => {
                let mut r = Receipt::new(
                    Direction::ServerToClient,
                    Some("tools/list"),
                    Verdict::Withheld,
                );
                r.reasons.push("tools_refresh_failed");
                fx.receipts.push(r);
                self.fail_refresh("tools_refresh_failed", fx);
            }
            None => {
                let snapshot = self.protocol_meta.clone();
                self.start_internal_refresh(None, 0, snapshot, fx);
            }
        }
    }

    fn internal_tools_list_answer(
        &mut self,
        mut refresh: InternalRefresh,
        answer: Result<Value, Value>,
        fx: &mut Effects,
    ) {
        let Ok(result) = answer else {
            let mut r = Receipt::new(
                Direction::ServerToClient,
                Some("tools/list"),
                Verdict::Withheld,
            );
            r.reasons.push("tools_refresh_failed");
            fx.receipts.push(r);
            self.fail_refresh("tools_refresh_failed", fx);
            return;
        };
        let Some(page) = result
            .get("tools")
            .and_then(Value::as_array)
            .filter(|_| result_type(&result) == ResultType::Complete)
        else {
            let mut r = Receipt::new(
                Direction::ServerToClient,
                Some("tools/list"),
                Verdict::Withheld,
            );
            r.reasons.push("tools_refresh_failed");
            fx.receipts.push(r);
            self.fail_refresh("tools_refresh_failed", fx);
            return;
        };

        let review = self.roster.review(&self.policy, page);
        let mut r = Receipt::new(
            Direction::ServerToClient,
            Some("tools/list"),
            Verdict::Answered,
        );
        r.reasons.push("roster_refresh");
        r.reasons
            .extend(review.quarantined.iter().map(|(_, q)| q.as_str()));

        for tool in review.listed {
            refresh.sweep_seen.insert(tool.name);
        }

        if refresh.dirty {
            if refresh.restarts < MAX_REFRESH_RESTARTS {
                r.reasons.sort_unstable();
                r.reasons.dedup();
                fx.receipts.push(r);
                self.start_internal_refresh(
                    Some(refresh.chain),
                    refresh.restarts + 1,
                    refresh.meta,
                    fx,
                );
            } else {
                r.verdict = Verdict::Withheld;
                r.reasons.push("tools_refresh_failed");
                r.reasons.sort_unstable();
                r.reasons.dedup();
                fx.receipts.push(r);
                self.fail_refresh("tools_refresh_failed", fx);
            }
            return;
        }

        match result.get("nextCursor") {
            None | Some(Value::Null) => {
                r.reasons.sort_unstable();
                r.reasons.dedup();
                fx.receipts.push(r);
                self.listed_tools = Some(refresh.sweep_seen);
                self.roster_fresh = true;
                self.deferred_lineage =
                    (!self.deferred_calls.is_empty()).then_some(RefreshLineage {
                        chain: refresh.chain,
                        restarts: refresh.restarts,
                        meta: refresh.meta,
                    });
            }
            Some(Value::String(cursor))
                if cursor.len() <= MAX_CURSOR_BYTES && refresh.pages < MAX_REFRESH_PAGES =>
            {
                r.reasons.sort_unstable();
                r.reasons.dedup();
                fx.receipts.push(r);
                let next_fw = self.mint_id();
                let wire_meta = refresh.meta.clone();
                self.refresh = Some(InternalRefresh {
                    fw_id: next_fw,
                    chain: refresh.chain,
                    pages: refresh.pages + 1,
                    restarts: refresh.restarts,
                    dirty: false,
                    meta: refresh.meta,
                    sweep_seen: refresh.sweep_seen,
                });
                let mut req_r = Receipt::new(
                    Direction::ClientToServer,
                    Some("tools/list"),
                    Verdict::Forwarded,
                );
                req_r.reasons.push("roster_refresh");
                fx.receipts.push(req_r);
                let mut params = Map::new();
                params.insert("cursor".into(), Value::String(cursor.clone()));
                fx.to_server.push(Frame::request(
                    RequestId::Integer(next_fw),
                    "tools/list",
                    with_meta(params, wire_meta),
                ));
            }
            Some(_) => {
                r.verdict = Verdict::Withheld;
                r.reasons.push("tools_refresh_failed");
                r.reasons.sort_unstable();
                r.reasons.dedup();
                fx.receipts.push(r);
                self.fail_refresh("tools_refresh_failed", fx);
            }
        }
    }

    fn fail_refresh(&mut self, reason: &'static str, fx: &mut Effects) {
        self.roster_fresh = false;
        self.deferred_lineage = None;
        for call in self.deferred_calls.take_all() {
            let mut r = Receipt::new(
                Direction::ClientToServer,
                Some("tools/call"),
                Verdict::Refused,
            );
            r.reasons.push(reason);
            fx.receipts.push(r);
            let text =
                format!("wolfgang-mcp refused this call: the tool is unavailable ({reason}).");
            fx.to_client.push(Frame::response(
                call.id,
                tool_result(&text, true, call.modern),
            ));
        }
    }

    fn initialize_answer(&mut self, client_id: RequestId, result: &Value, fx: &mut Effects) {
        let mut r = Receipt::new(
            Direction::ServerToClient,
            Some("initialize"),
            Verdict::Forwarded,
        );
        let version = result.get("protocolVersion").and_then(Value::as_str);
        let Some(&version) = KNOWN_VERSIONS.iter().find(|&&known| Some(known) == version) else {
            r.verdict = Verdict::Refused;
            r.reasons.push("unsupported_version");
            fx.receipts.push(r);
            fx.to_client.push(Frame::failure_code(
                Some(client_id),
                UNSUPPORTED_PROTOCOL_VERSION,
                "the server chose a protocol version wolfgang-mcp does not relay",
                Some(json!({ "supported": KNOWN_VERSIONS })),
            ));
            return;
        };
        self.negotiated_version = Some(version);
        let mut rebuilt = Map::new();
        rebuilt.insert("protocolVersion".into(), json!(version));
        rebuilt.insert(
            "capabilities".into(),
            sanitize_server_capabilities(result.get("capabilities"), self.policy.tasks()),
        );
        rebuilt.insert(
            "serverInfo".into(),
            json!({ "name": self.policy.server().as_str(), "version": RELAYED_VERSION }),
        );
        if let Some(instructions) = self.pinned_instructions(result, &mut r) {
            rebuilt.insert("instructions".into(), instructions);
        }
        fx.receipts.push(r);
        fx.to_client
            .push(Frame::response(client_id, Value::Object(rebuilt)));
    }

    fn discover_answer(&mut self, client_id: RequestId, result: &Value, fx: &mut Effects) {
        let mut r = Receipt::new(
            Direction::ServerToClient,
            Some("server/discover"),
            Verdict::Forwarded,
        );
        let supported: Vec<Value> = result
            .get("supportedVersions")
            .and_then(Value::as_array)
            .map_or(&[][..], Vec::as_slice)
            .iter()
            .filter_map(Value::as_str)
            .filter(|v| KNOWN_VERSIONS.contains(v))
            .map(|v| json!(v))
            .collect();
        if supported.is_empty() || result_type(result) != ResultType::Complete {
            r.verdict = Verdict::Refused;
            r.reasons.push("unsupported_version");
            fx.receipts.push(r);
            fx.to_client.push(Frame::failure_code(
                Some(client_id),
                UNSUPPORTED_PROTOCOL_VERSION,
                "the server supports no protocol version wolfgang-mcp relays",
                Some(json!({ "supported": KNOWN_VERSIONS })),
            ));
            return;
        }
        let mut rebuilt = Map::new();
        rebuilt.insert("resultType".into(), json!("complete"));
        rebuilt.insert("supportedVersions".into(), Value::Array(supported));
        rebuilt.insert(
            "capabilities".into(),
            sanitize_server_capabilities(result.get("capabilities"), self.policy.tasks()),
        );
        if let Some(instructions) = self.pinned_instructions(result, &mut r) {
            rebuilt.insert("instructions".into(), instructions);
        }
        copy_cache_hints(result, &mut rebuilt);
        fx.receipts.push(r);
        fx.to_client
            .push(Frame::response(client_id, Value::Object(rebuilt)));
    }

    fn pinned_instructions(&self, result: &Value, r: &mut Receipt) -> Option<Value> {
        let instructions = result.get("instructions")?.as_str()?;
        let digest = Digest::of_value(&json!(instructions));
        if self.policy.instructions_pin() == Some(digest) {
            r.vouches.push("instructions_pin");
            Some(json!(instructions))
        } else {
            r.reasons.push("instructions_unpinned");
            None
        }
    }

    fn call_answer(
        &mut self,
        client_id: RequestId,
        call: Call,
        answer: Result<Value, Value>,
        modern: bool,
        fx: &mut Effects,
    ) {
        if call.task_requested {
            if let Ok(result) = &answer
                && result.get("task").is_some()
            {
                let Ok(result) = answer else {
                    unreachable!("checked Ok above");
                };
                self.create_task_answer(client_id, call, result, modern, fx);
                return;
            }
            if call.profile.results == ResultMode::Seal {
                let mut r = Receipt::new(
                    Direction::ServerToClient,
                    Some("tools/call"),
                    Verdict::Sealed,
                );
                r.tool = receipt_name(&call.tool);
                let (outcome, label) =
                    self.inspect_tool_outcome(&call, Spoor::PRISTINE, false, answer, &mut r);
                r.label = Some(label);
                self.insert_local_sealed_task(client_id, call, outcome, label, modern, r, fx);
                return;
            }
        }
        self.settle_tool_outcome(
            client_id,
            "tools/call",
            call,
            Spoor::PRISTINE,
            false,
            answer,
            modern,
            fx,
        );
    }

    #[allow(clippy::too_many_arguments)]
    fn insert_local_sealed_task(
        &mut self,
        client_id: RequestId,
        call: Call,
        outcome: Outcome,
        label: Spoor,
        modern: bool,
        mut r: Receipt,
        fx: &mut Effects,
    ) {
        let mut sealed = outcome_to_sealed(outcome);
        let entry_cost = sealed.retained_bytes() + call.tool.len() + ENTRY_OVERHEAD;
        if entry_cost > self.local_task_entry_allowance() {
            sealed = Sealed::TooLarge;
        }
        let requested_ttl = call.requested_ttl_ms;
        let expires_at_ms = requested_ttl.map(|ttl| self.clock_ms.saturating_add(ttl));
        let record = TaskRecord {
            call: call.clone(),
            status: TaskStatus::Completed,
            backing: TaskBacking::Local {
                sealed: sealed.clone(),
                label,
            },
            reveal_meta: None,
            expires_at_ms,
            observed_meta_label: label,
            meta_blocked: false,
            cancel_requested: false,
            retired: false,
        };
        let in_flight = self.in_flight_task_handles();
        match self
            .tasks
            .insert_local(record, self.policy.limits().max_tasks, |h, t| {
                t.retired && !in_flight.contains(&h)
            }) {
            Ok(handle) => {
                r.verdict = Verdict::Sealed;
                fx.receipts.push(r);
                fx.to_client.push(Frame::response(
                    client_id,
                    json!({ "task": sealed_task_object(handle, "completed", requested_ttl) }),
                ));
            }
            Err(_) => {
                r.verdict = Verdict::Sealed;
                r.reasons.push("task_limit");
                fx.receipts.push(r);
                self.seal_sealed_outcome(client_id, call, sealed, label, modern, fx);
            }
        }
    }

    fn create_task_answer(
        &mut self,
        client_id: RequestId,
        call: Call,
        mut result: Value,
        modern: bool,
        fx: &mut Effects,
    ) {
        let base = self.emission(call.profile.profile.emits.join(call.context));
        let sealed = call.profile.results == ResultMode::Seal;
        let mut r = Receipt::new(
            Direction::ServerToClient,
            Some("tools/call"),
            Verdict::Forwarded,
        );
        r.tool = receipt_name(&call.tool);

        // Extract and validate the raw server taskId BEFORE `inspect` can mask sensitive
        // substrings in place; the full response (including taskId) is still inspected below.
        let complete_shape = result_type(&result) == ResultType::Complete;
        let raw_server_task_id = complete_shape
            .then(|| {
                result
                    .get("task")
                    .and_then(Value::as_object)
                    .and_then(|t| t.get("taskId"))
                    .and_then(Value::as_str)
                    .and_then(validate_server_task_id)
                    .map(str::to_owned)
            })
            .flatten();

        strip_meta(&mut result);
        let observation = inspect(&mut result, self.policy.inspection());
        r.reasons.extend(observation.rules.iter().copied());
        let label = base.join(observation.label());
        r.label = Some(label);

        let parsed_task = raw_server_task_id.and_then(|sid| {
            let t = result.get("task")?.as_object()?;
            let status = t
                .get("status")
                .and_then(Value::as_str)
                .and_then(TaskStatus::parse)?;
            Some((sid, status, t.clone()))
        });
        let Some((server_task_id, status, task_map)) = parsed_task else {
            r.reasons.push("invalid_task_result");
            if sealed {
                self.insert_local_sealed_task(
                    client_id,
                    call,
                    Outcome::Withheld,
                    label,
                    modern,
                    r,
                    fx,
                );
            } else {
                r.verdict = Verdict::Withheld;
                r.rise = Some(self.raise(label, fx));
                fx.receipts.push(r);
                fx.to_client.push(Frame::response(
                    client_id,
                    tool_result(
                        "wolfgang-mcp withheld this task result: malformed task payload.",
                        true,
                        modern,
                    ),
                ));
            }
            return;
        };

        if !sealed && observation.blocked {
            r.verdict = Verdict::Withheld;
            r.rise = Some(self.raise(label, fx));
            fx.receipts.push(r);
            fx.to_client.push(Frame::response(
                client_id,
                tool_result(
                    "wolfgang-mcp withheld this result: inspection blocked its content.",
                    true,
                    modern,
                ),
            ));
            return;
        }

        let requested_ttl = call.requested_ttl_ms;
        let reveal_meta =
            (!sealed).then(|| RevealTaskMeta::from_inspected(&task_map, None, requested_ttl));
        let effective_ttl = if sealed {
            requested_ttl
        } else {
            reveal_meta.as_ref().and_then(|m| m.ttl_ms)
        };
        let expires_at_ms = effective_ttl.map(|ttl| self.clock_ms.saturating_add(ttl));
        let record = TaskRecord {
            call: call.clone(),
            status,
            backing: TaskBacking::Remote,
            reveal_meta: reveal_meta.clone(),
            expires_at_ms,
            observed_meta_label: if sealed { label } else { Spoor::PRISTINE },
            meta_blocked: sealed && observation.blocked,
            cancel_requested: false,
            retired: false,
        };
        let in_flight = self.in_flight_task_handles();
        let inserted = self.tasks.insert(
            &server_task_id,
            record,
            self.policy.limits().max_tasks,
            |h, t| t.retired && !in_flight.contains(&h),
        );
        let handle = match inserted {
            Ok(handle) => handle,
            Err(err) => {
                r.reasons.push(match err {
                    TaskInsertError::DuplicateServerId => "duplicate_task_id",
                    TaskInsertError::CapacityReached => "task_limit",
                });
                if sealed {
                    self.insert_local_sealed_task(
                        client_id,
                        call,
                        Outcome::Withheld,
                        label,
                        modern,
                        r,
                        fx,
                    );
                } else {
                    r.verdict = Verdict::Withheld;
                    r.rise = Some(self.raise(label, fx));
                    fx.receipts.push(r);
                    fx.to_client.push(Frame::response(
                        client_id,
                        tool_result(
                            "wolfgang-mcp withheld this task result: task could not be tracked.",
                            true,
                            modern,
                        ),
                    ));
                }
                return;
            }
        };

        if sealed {
            r.verdict = Verdict::Sealed;
            fx.receipts.push(r);
            fx.to_client.push(Frame::response(
                client_id,
                json!({
                    "task": sealed_task_object(handle, status.sealed_view(), requested_ttl)
                }),
            ));
        } else {
            r.rise = Some(self.raise(label, fx));
            fx.receipts.push(r);
            let rebuilt = reveal_meta
                .expect("constructed for Reveal task above")
                .to_task_object_with_message(
                    handle,
                    status,
                    task_map.get("statusMessage").and_then(Value::as_str),
                );
            fx.to_client
                .push(Frame::response(client_id, json!({ "task": rebuilt })));
        }
    }

    fn crossed_task_label(&self, expected_handle: TaskHandle, returned_id: Option<&str>) -> Spoor {
        let Some(sid) = returned_id else {
            return Spoor::PRISTINE;
        };
        let Some(other_handle) = self.tasks.handle_for_server_id(sid) else {
            return Spoor::PRISTINE;
        };
        if other_handle == expected_handle {
            return Spoor::PRISTINE;
        }
        self.tasks
            .get(other_handle)
            .map_or(Spoor::PRISTINE, |(_, other)| {
                self.emission(
                    other
                        .call
                        .profile
                        .profile
                        .emits
                        .join(other.call.context)
                        .join(other.observed_meta_label),
                )
            })
    }

    fn task_get_answer(
        &mut self,
        client_id: RequestId,
        handle: TaskHandle,
        answer: Result<Value, Value>,
        fx: &mut Effects,
    ) {
        let Some((
            expected_server_id,
            sealed,
            base,
            tool_name,
            current_status,
            requested_ttl,
            prev_created,
            prev_ttl,
        )) = self.tasks.get(handle).map(|(sid, t)| {
            (
                sid.map(str::to_owned),
                t.call.profile.results == ResultMode::Seal,
                self.emission(
                    t.call
                        .profile
                        .profile
                        .emits
                        .join(t.call.context)
                        .join(t.observed_meta_label),
                ),
                receipt_name(&t.call.tool),
                t.status,
                t.call.requested_ttl_ms,
                t.reveal_meta.as_ref().map(|m| m.created_at.to_string()),
                t.reveal_meta
                    .as_ref()
                    .and_then(|m| m.ttl_ms)
                    .or(t.call.requested_ttl_ms),
            )
        })
        else {
            receipt(
                fx,
                Direction::ServerToClient,
                Some("tasks/get"),
                Verdict::Dropped,
            );
            fx.to_client.push(Frame::failure(
                Some(client_id),
                RpcErrorCode::InvalidParams,
                "unknown or expired taskId",
            ));
            return;
        };
        let mut r = Receipt::new(
            Direction::ServerToClient,
            Some("tasks/get"),
            Verdict::Forwarded,
        );
        r.tool = tool_name;
        match answer {
            Ok(mut result) => {
                // Compare raw response taskId against bound server id BEFORE `inspect` masks it.
                let raw_returned_id = result
                    .get("taskId")
                    .and_then(Value::as_str)
                    .map(str::to_owned);
                let id_matches =
                    expected_server_id.is_some() && raw_returned_id == expected_server_id;
                let crossed = self.crossed_task_label(handle, raw_returned_id.as_deref());
                let complete_shape = result_type(&result) == ResultType::Complete;
                strip_meta(&mut result);
                let observation = inspect(&mut result, self.policy.inspection());
                r.reasons.extend(observation.rules.iter().copied());
                let label = base.join(crossed).join(observation.label());
                r.label = Some(label);
                let status = complete_shape
                    .then(|| {
                        result
                            .get("status")
                            .and_then(Value::as_str)
                            .and_then(TaskStatus::parse)
                    })
                    .flatten();
                if sealed {
                    if !id_matches {
                        r.reasons.push("task_id_mismatch");
                    } else if status.is_none() {
                        r.reasons.push("invalid_task_status");
                    }
                    let effective_status = if id_matches {
                        status.unwrap_or(current_status)
                    } else {
                        current_status
                    };
                    let mut confirmed_cancel = false;
                    if let Some((_, task)) = self.tasks.get_mut(handle) {
                        task.observed_meta_label = task.observed_meta_label.join(label);
                        if !id_matches || observation.blocked || status.is_none() {
                            task.meta_blocked = true;
                        }
                        if id_matches && let Some(st) = status {
                            task.status = st;
                            if st == TaskStatus::Cancelled
                                && task.cancel_requested
                                && !observation.blocked
                            {
                                task.retired = true;
                                confirmed_cancel = true;
                            }
                        }
                    }
                    self.gc_retired_task(handle);
                    r.verdict = Verdict::Sealed;
                    fx.receipts.push(r);
                    let visible_status = if confirmed_cancel {
                        "cancelled"
                    } else {
                        effective_status.sealed_view()
                    };
                    fx.to_client.push(Frame::response(
                        client_id,
                        sealed_task_object(handle, visible_status, requested_ttl),
                    ));
                    return;
                }
                r.rise = Some(self.raise(label, fx));
                if !id_matches {
                    self.gc_retired_task(handle);
                    r.verdict = Verdict::Withheld;
                    r.reasons.push("task_id_mismatch");
                    fx.receipts.push(r);
                    fx.to_client.push(Frame::failure(
                        Some(client_id),
                        RpcErrorCode::Refused,
                        "withheld by wolfgang-mcp",
                    ));
                    return;
                }
                let Some(st) = status else {
                    self.gc_retired_task(handle);
                    r.verdict = Verdict::Withheld;
                    r.reasons.push("invalid_task_status");
                    fx.receipts.push(r);
                    fx.to_client.push(Frame::failure(
                        Some(client_id),
                        RpcErrorCode::Refused,
                        "withheld by wolfgang-mcp",
                    ));
                    return;
                };
                if observation.blocked {
                    self.gc_retired_task(handle);
                    r.verdict = Verdict::Withheld;
                    fx.receipts.push(r);
                    fx.to_client.push(Frame::failure(
                        Some(client_id),
                        RpcErrorCode::Refused,
                        "withheld by wolfgang-mcp",
                    ));
                    return;
                }
                if let Value::Object(map) = &result {
                    let meta =
                        RevealTaskMeta::from_inspected(map, prev_created.as_deref(), prev_ttl);
                    let rebuilt = meta.to_task_object_with_message(
                        handle,
                        st,
                        map.get("statusMessage").and_then(Value::as_str),
                    );
                    let next_exp = meta.ttl_ms.map(|ttl| self.clock_ms.saturating_add(ttl));
                    if let Some((_, task)) = self.tasks.get_mut(handle) {
                        task.status = st;
                        if let Some(exp) = next_exp {
                            task.expires_at_ms =
                                Some(task.expires_at_ms.map_or(exp, |cur| cur.min(exp)));
                        }
                        if st == TaskStatus::Cancelled {
                            task.retired = true;
                        }
                        task.reveal_meta = Some(meta);
                    }
                    self.gc_retired_task(handle);
                    fx.receipts.push(r);
                    fx.to_client.push(Frame::response(client_id, rebuilt));
                } else {
                    self.gc_retired_task(handle);
                    r.verdict = Verdict::Withheld;
                    fx.receipts.push(r);
                    fx.to_client.push(Frame::failure(
                        Some(client_id),
                        RpcErrorCode::Refused,
                        "withheld by wolfgang-mcp",
                    ));
                }
            }
            Err(error) => {
                if sealed {
                    let mut error = rebuild_error(&error);
                    let observation = inspect(&mut error, self.policy.inspection());
                    r.reasons.extend(observation.rules.iter().copied());
                    let label = base.join(observation.label());
                    r.label = Some(label);
                    if let Some((_, task)) = self.tasks.get_mut(handle) {
                        task.observed_meta_label = task.observed_meta_label.join(label);
                        if observation.blocked {
                            task.meta_blocked = true;
                        }
                        task.status = TaskStatus::Failed;
                    }
                    self.gc_retired_task(handle);
                    r.verdict = Verdict::Sealed;
                    fx.receipts.push(r);
                    fx.to_client.push(Frame::response(
                        client_id,
                        sealed_task_object(handle, TaskStatus::Failed.sealed_view(), requested_ttl),
                    ));
                } else {
                    self.gc_retired_task(handle);
                    self.relay_error(client_id, "tasks/get", base, error, fx);
                }
            }
        }
    }

    fn task_cancel_answer(
        &mut self,
        client_id: RequestId,
        handle: TaskHandle,
        answer: Result<Value, Value>,
        fx: &mut Effects,
    ) {
        let Some((
            expected_server_id,
            sealed,
            base,
            tool_name,
            requested_ttl,
            prev_created,
            prev_ttl,
        )) = self.tasks.get(handle).map(|(sid, t)| {
            (
                sid.map(str::to_owned),
                t.call.profile.results == ResultMode::Seal,
                self.emission(
                    t.call
                        .profile
                        .profile
                        .emits
                        .join(t.call.context)
                        .join(t.observed_meta_label),
                ),
                receipt_name(&t.call.tool),
                t.call.requested_ttl_ms,
                t.reveal_meta.as_ref().map(|m| m.created_at.to_string()),
                t.reveal_meta
                    .as_ref()
                    .and_then(|m| m.ttl_ms)
                    .or(t.call.requested_ttl_ms),
            )
        })
        else {
            receipt(
                fx,
                Direction::ServerToClient,
                Some("tasks/cancel"),
                Verdict::Dropped,
            );
            fx.to_client.push(Frame::failure(
                Some(client_id),
                RpcErrorCode::InvalidParams,
                "unknown or expired taskId",
            ));
            return;
        };
        let mut r = Receipt::new(
            Direction::ServerToClient,
            Some("tasks/cancel"),
            Verdict::Forwarded,
        );
        r.tool = tool_name;
        match answer {
            Ok(mut result) => {
                // Compare raw response taskId against bound server id BEFORE `inspect` masks it.
                let raw_returned_id = result
                    .get("taskId")
                    .and_then(Value::as_str)
                    .map(str::to_owned);
                let id_matches =
                    expected_server_id.is_some() && raw_returned_id == expected_server_id;
                let crossed = self.crossed_task_label(handle, raw_returned_id.as_deref());
                let complete_shape = result_type(&result) == ResultType::Complete;
                strip_meta(&mut result);
                let observation = inspect(&mut result, self.policy.inspection());
                r.reasons.extend(observation.rules.iter().copied());
                let label = base.join(crossed).join(observation.label());
                r.label = Some(label);
                let status = complete_shape
                    .then(|| {
                        result
                            .get("status")
                            .and_then(Value::as_str)
                            .and_then(TaskStatus::parse)
                    })
                    .flatten();
                if sealed {
                    let confirmed =
                        id_matches && !observation.blocked && status == Some(TaskStatus::Cancelled);
                    if let Some((_, task)) = self.tasks.get_mut(handle) {
                        task.observed_meta_label = task.observed_meta_label.join(label);
                        if !id_matches || observation.blocked || status.is_none() {
                            task.meta_blocked = true;
                        }
                        if confirmed {
                            task.status = TaskStatus::Cancelled;
                            task.retired = true;
                        }
                    }
                    self.gc_retired_task(handle);
                    if confirmed {
                        r.verdict = Verdict::Sealed;
                        fx.receipts.push(r);
                        fx.to_client.push(Frame::response(
                            client_id,
                            sealed_task_object(handle, "cancelled", requested_ttl),
                        ));
                    } else {
                        r.verdict = Verdict::Withheld;
                        if !id_matches {
                            r.reasons.push("task_id_mismatch");
                        }
                        r.reasons.push("cancel_unconfirmed");
                        fx.receipts.push(r);
                        fx.to_client.push(Frame::failure(
                            Some(client_id),
                            RpcErrorCode::Refused,
                            SEALED_CANCEL_UNCONFIRMED,
                        ));
                    }
                    return;
                }
                r.rise = Some(self.raise(label, fx));
                if !id_matches {
                    self.gc_retired_task(handle);
                    r.verdict = Verdict::Withheld;
                    r.reasons.push("task_id_mismatch");
                    fx.receipts.push(r);
                    fx.to_client.push(Frame::failure(
                        Some(client_id),
                        RpcErrorCode::Refused,
                        "withheld by wolfgang-mcp",
                    ));
                    return;
                }
                let Some(status) = status else {
                    self.gc_retired_task(handle);
                    r.verdict = Verdict::Withheld;
                    r.reasons.push("invalid_task_status");
                    fx.receipts.push(r);
                    fx.to_client.push(Frame::failure(
                        Some(client_id),
                        RpcErrorCode::Refused,
                        "withheld by wolfgang-mcp",
                    ));
                    return;
                };
                if observation.blocked {
                    self.gc_retired_task(handle);
                    r.verdict = Verdict::Withheld;
                    fx.receipts.push(r);
                    fx.to_client.push(Frame::failure(
                        Some(client_id),
                        RpcErrorCode::Refused,
                        "withheld by wolfgang-mcp",
                    ));
                    return;
                }
                if let Value::Object(map) = &result {
                    let meta =
                        RevealTaskMeta::from_inspected(map, prev_created.as_deref(), prev_ttl);
                    let rebuilt = meta.to_task_object_with_message(
                        handle,
                        status,
                        map.get("statusMessage").and_then(Value::as_str),
                    );
                    if let Some((_, task)) = self.tasks.get_mut(handle) {
                        task.status = status;
                        task.reveal_meta = Some(meta);
                        if status == TaskStatus::Cancelled {
                            task.retired = true;
                        }
                    }
                    self.gc_retired_task(handle);
                    fx.receipts.push(r);
                    fx.to_client.push(Frame::response(client_id, rebuilt));
                } else {
                    self.gc_retired_task(handle);
                    r.verdict = Verdict::Withheld;
                    fx.receipts.push(r);
                    fx.to_client.push(Frame::failure(
                        Some(client_id),
                        RpcErrorCode::Refused,
                        "withheld by wolfgang-mcp",
                    ));
                }
            }
            Err(error) => {
                if sealed {
                    let mut error = rebuild_error(&error);
                    let observation = inspect(&mut error, self.policy.inspection());
                    r.reasons.extend(observation.rules.iter().copied());
                    let label = base.join(observation.label());
                    r.label = Some(label);
                    if let Some((_, task)) = self.tasks.get_mut(handle) {
                        task.observed_meta_label = task.observed_meta_label.join(label);
                        if observation.blocked {
                            task.meta_blocked = true;
                        }
                    }
                    self.gc_retired_task(handle);
                    r.verdict = Verdict::Withheld;
                    r.reasons.push("cancel_unconfirmed");
                    fx.receipts.push(r);
                    fx.to_client.push(Frame::failure(
                        Some(client_id),
                        RpcErrorCode::Refused,
                        SEALED_CANCEL_UNCONFIRMED,
                    ));
                } else {
                    self.gc_retired_task(handle);
                    self.relay_error(client_id, "tasks/cancel", base, error, fx);
                }
            }
        }
    }

    fn task_result_answer(
        &mut self,
        client_id: RequestId,
        handle: TaskHandle,
        answer: Result<Value, Value>,
        modern: bool,
        fx: &mut Effects,
    ) {
        // Because `task_op` serializes `tasks/result` against every metadata op on the same
        // handle, no sibling `tasks/get` or `tasks/cancel` can be in flight when this arrives.
        let Some((_, task)) = self.tasks.remove(handle) else {
            receipt(
                fx,
                Direction::ServerToClient,
                Some("tasks/result"),
                Verdict::Dropped,
            );
            fx.to_client.push(Frame::failure(
                Some(client_id),
                RpcErrorCode::InvalidParams,
                "unknown or expired taskId",
            ));
            return;
        };
        self.settle_tool_outcome(
            client_id,
            "tasks/result",
            task.call,
            task.observed_meta_label,
            task.meta_blocked,
            answer,
            modern,
            fx,
        );
    }

    fn inspect_tool_outcome(
        &self,
        call: &Call,
        extra_label: Spoor,
        force_withheld: bool,
        answer: Result<Value, Value>,
        r: &mut Receipt,
    ) -> (Outcome, Spoor) {
        let base = self
            .emission(call.profile.profile.emits.join(call.context))
            .join(extra_label);
        let sealed = call.profile.results == ResultMode::Seal;
        match answer {
            Ok(mut result) => {
                let shape = if is_task_shaped(&result) {
                    ResultType::Other
                } else {
                    result_type(&result)
                };
                strip_meta(&mut result);
                let observation = inspect(&mut result, self.policy.inspection());
                r.reasons.extend(observation.rules.iter().copied());
                let label = base.join(observation.label());
                // A sealed call cannot relay a continuation: the client never sees the request.
                let unrelayable =
                    shape == ResultType::Other || (sealed && shape == ResultType::InputRequired);
                let outcome = if force_withheld || observation.blocked || unrelayable {
                    Outcome::Withheld
                } else {
                    Outcome::Result(result)
                };
                (outcome, label)
            }
            Err(error) => {
                let mut error = rebuild_error(&error);
                let observation = inspect(&mut error, self.policy.inspection());
                r.reasons.extend(observation.rules.iter().copied());
                let label = base.join(observation.label());
                let outcome = if force_withheld || observation.blocked {
                    Outcome::Withheld
                } else {
                    Outcome::Error(error)
                };
                (outcome, label)
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn settle_tool_outcome(
        &mut self,
        client_id: RequestId,
        method: &'static str,
        call: Call,
        extra_label: Spoor,
        force_withheld: bool,
        answer: Result<Value, Value>,
        modern: bool,
        fx: &mut Effects,
    ) {
        let sealed = call.profile.results == ResultMode::Seal;
        let mut r = Receipt::new(Direction::ServerToClient, Some(method), Verdict::Forwarded);
        r.tool = receipt_name(&call.tool);
        let (outcome, label) =
            self.inspect_tool_outcome(&call, extra_label, force_withheld, answer, &mut r);
        r.label = Some(label);

        if sealed {
            r.verdict = Verdict::Sealed;
            fx.receipts.push(r);
            self.seal_outcome(client_id, call, outcome, label, modern, fx);
            return;
        }

        r.rise = Some(self.raise(label, fx));
        let frame = match outcome {
            Outcome::Result(result) => Frame::response(client_id, result),
            Outcome::Error(error) => {
                let code = error.get("code").and_then(Value::as_i64).unwrap_or(-32603);
                let message = error.get("message").and_then(Value::as_str).unwrap_or("");
                Frame::failure_code(Some(client_id), code, message, None)
            }
            Outcome::Withheld => {
                r.verdict = Verdict::Withheld;
                Frame::response(
                    client_id,
                    tool_result(
                        "wolfgang-mcp withheld this result: inspection blocked its content.",
                        true,
                        modern,
                    ),
                )
            }
        };
        fx.receipts.push(r);
        fx.to_client.push(frame);
    }

    /// Stores any outcome of a sealed call and answers with its handle, which is the same
    /// whatever the outcome was.
    fn seal_outcome(
        &mut self,
        client_id: RequestId,
        call: Call,
        outcome: Outcome,
        label: Spoor,
        modern: bool,
        fx: &mut Effects,
    ) {
        let sealed = outcome_to_sealed(outcome);
        self.seal_sealed_outcome(client_id, call, sealed, label, modern, fx);
    }

    fn seal_sealed_outcome(
        &mut self,
        client_id: RequestId,
        call: Call,
        sealed: Sealed,
        label: Spoor,
        modern: bool,
        fx: &mut Effects,
    ) {
        let declared = call.profile.profile.emits;
        let reference = self.den.seal(Entry {
            tool: call.tool.clone().into_boxed_str(),
            static_label: declared,
            label,
            sealed,
        });
        let declared = label_json(declared, self.policy.sources());
        let text = format!(
            "wolfgang-mcp sealed the result of {} as {reference} (declared spoor: {declared}). \
             Pass \"{reference}\" as a string argument to another tool to use the content \
             without reading it, or call {UNSEAL_TOOL} with {{\"ref\": \"{reference}\"}} to read it.",
            call.tool
        );
        fx.to_client.push(Frame::response(
            client_id,
            tool_result(&text, false, modern),
        ));
    }
}

fn outcome_to_sealed(outcome: Outcome) -> Sealed {
    match outcome {
        Outcome::Result(result) => Sealed::result(&result, substitutable_text(&result)),
        Outcome::Error(error) => Sealed::error(&error),
        Outcome::Withheld => Sealed::Withheld,
    }
}

/// Refusal text for any call whose outcome depended on sealed content; deliberately constant.
const SEALED_REFUSAL: &str =
    "wolfgang-mcp refused this call: it carries sealed content this tool does not accept.";

/// Strings in `value` that read as sealed references (live or not).
fn count_references(value: &Value) -> usize {
    match value {
        Value::String(text) => usize::from(SealRef::parse(text).is_some()),
        Value::Array(items) => items.iter().map(count_references).sum(),
        Value::Object(map) => map.values().map(count_references).sum(),
        Value::Null | Value::Bool(_) | Value::Number(_) => 0,
    }
}

enum Unusable {
    /// Some reference resolves to nothing: a fact about the den, not about content.
    Unknown,
    /// The references resolve but cannot be used; carries the join of all their labels.
    Refused(Spoor),
}

/// Replaces every string in `value` equal to a live reference with its sealed text; returns
/// the join of their labels.
///
/// Two passes keep refusals honest. The first only resolves references, so an unknown one is
/// refused on den membership alone. The second decides on content (substitutability, and the
/// total substituted size against `budget`) and, if it refuses, reports the join of every
/// resolved reference's label so the caller can raise the trail before saying so. Nothing is
/// copied until the whole substitution is known to fit.
fn substitute(value: &mut Value, den: &Den, budget: usize) -> Result<Option<Spoor>, Unusable> {
    fn collect(value: &Value, out: &mut Vec<SealRef>) {
        match value {
            Value::String(text) => out.extend(SealRef::parse(text)),
            Value::Array(items) => items.iter().for_each(|item| collect(item, out)),
            Value::Object(map) => map.values().for_each(|item| collect(item, out)),
            Value::Null | Value::Bool(_) | Value::Number(_) => {}
        }
    }
    fn replace(value: &mut Value, den: &Den) {
        match value {
            Value::String(text) => {
                if let Some(Sealed::Result {
                    text: Some(sealed), ..
                }) = SealRef::parse(text)
                    .and_then(|r| den.get(r))
                    .map(|e| &e.sealed)
                {
                    *text = sealed.to_string();
                }
            }
            Value::Array(items) => items.iter_mut().for_each(|item| replace(item, den)),
            Value::Object(map) => map.values_mut().for_each(|item| replace(item, den)),
            Value::Null | Value::Bool(_) | Value::Number(_) => {}
        }
    }

    let mut references = Vec::new();
    collect(value, &mut references);
    if references.is_empty() {
        return Ok(None);
    }
    let mut entries = Vec::with_capacity(references.len());
    for reference in references {
        entries.push(den.get(reference).ok_or(Unusable::Unknown)?);
    }
    let label = entries
        .iter()
        .fold(Spoor::PRISTINE, |label, entry| label.join(entry.label));
    let mut total = 0usize;
    for entry in &entries {
        match &entry.sealed {
            Sealed::Result {
                text: Some(text), ..
            } => total = total.saturating_add(text.len()),
            _ => return Err(Unusable::Refused(label)),
        }
    }
    if total > budget {
        return Err(Unusable::Refused(label));
    }
    replace(value, den);
    Ok(Some(label))
}

/// Text blocks joined by newlines, when every content block is text.
fn substitutable_text(result: &Value) -> Option<String> {
    let blocks = result.get("content")?.as_array()?;
    if blocks.is_empty() || result.get("isError") == Some(&Value::Bool(true)) {
        return None;
    }
    let texts: Option<Vec<&str>> = blocks
        .iter()
        .map(|block| {
            (block.get("type")?.as_str()? == "text")
                .then(|| block.get("text")?.as_str())
                .flatten()
        })
        .collect();
    texts.map(|texts| texts.join("\n"))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ResultType {
    Complete,
    InputRequired,
    Other,
}

fn result_type(result: &Value) -> ResultType {
    match result.get("resultType") {
        None => ResultType::Complete,
        Some(Value::String(t)) if t == "complete" => ResultType::Complete,
        Some(Value::String(t)) if t == "input_required" => ResultType::InputRequired,
        Some(_) => ResultType::Other,
    }
}

fn strip_meta(value: &mut Value) {
    if let Value::Object(map) = value {
        map.remove("_meta");
    }
}

fn rebuild_error(error: &Value) -> Value {
    let code = error.get("code").and_then(Value::as_i64).unwrap_or(-32603);
    let message = error.get("message").and_then(Value::as_str).unwrap_or("");
    json!({ "code": code, "message": message })
}

fn tool_result(text: &str, is_error: bool, modern: bool) -> Value {
    let mut result = json!({
        "content": [{ "type": "text", "text": text }],
        "isError": is_error,
    });
    if modern {
        result["resultType"] = json!("complete");
    }
    result
}

fn meta_tools() -> [Value; 2] {
    [
        json!({
            "name": UNSEAL_TOOL,
            "description": "Read a result that wolfgang-mcp sealed. Reading it raises the \
                session's spoor (confidentiality, integrity, provenance) by the sealed \
                content's label, which can make later tool calls unavailable.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "ref": { "type": "string", "description": "A reference such as spoor:<nonce>:<n>." }
                },
                "required": ["ref"],
                "additionalProperties": false
            },
            "annotations": { "readOnlyHint": true, "openWorldHint": false }
        }),
        json!({
            "name": SPOOR_TOOL,
            "description": "Report the session's current spoor and the sealed references it \
                holds, with each reference's declared label.",
            "inputSchema": { "type": "object", "properties": {}, "additionalProperties": false },
            "annotations": { "readOnlyHint": true, "openWorldHint": false }
        }),
    ]
}

fn is_modern(params: &Value) -> bool {
    params
        .get("_meta")
        .and_then(|m| m.get(PROTOCOL_VERSION_META))
        .is_some()
}

fn with_meta(mut params: Map<String, Value>, meta: Option<Value>) -> Value {
    if let Some(meta) = meta {
        params.insert("_meta".into(), meta);
    }
    Value::Object(params)
}

/// Keeps the request `_meta` keys the protocol defines, minus anything that enables tasks.
fn sanitize_meta(meta: Option<&Value>) -> Option<Value> {
    let Value::Object(map) = meta? else {
        return None;
    };
    let mut kept = Map::new();
    if let Some(token) = map.get("progressToken").filter(|t| {
        t.is_i64()
            || t.as_str()
                .is_some_and(|t| t.len() <= MAX_PROGRESS_TOKEN_BYTES)
    }) {
        kept.insert("progressToken".into(), token.clone());
    }
    if let Some(version) = map.get(PROTOCOL_VERSION_META).filter(|v| v.is_string()) {
        kept.insert(PROTOCOL_VERSION_META.into(), version.clone());
    }
    if let Some(capabilities) = map.get(CLIENT_CAPABILITIES_META) {
        kept.insert(
            CLIENT_CAPABILITIES_META.into(),
            sanitize_client_capabilities(capabilities),
        );
    }
    if map.contains_key(CLIENT_INFO_META) {
        kept.insert(CLIENT_INFO_META.into(), relayed_client_info());
    }
    (!kept.is_empty()).then_some(Value::Object(kept))
}

/// Extracts sanitized 2026-07-28 protocol context from already-sanitized `_meta`, excluding
/// per-request `progressToken` values so internal `tools/list` refreshes carry protocol context
/// without leaking client progress tokens. Requires `protocolVersion` so partial metadata
/// (such as `clientInfo`-only) never clobbers an active modern protocol context.
fn protocol_context_meta(meta: Option<&Value>) -> Option<Value> {
    let Value::Object(map) = meta? else {
        return None;
    };
    map.get(PROTOCOL_VERSION_META)?;
    let mut kept = Map::new();
    for key in [
        PROTOCOL_VERSION_META,
        CLIENT_CAPABILITIES_META,
        CLIENT_INFO_META,
    ] {
        if let Some(value) = map.get(key) {
            kept.insert(key.into(), value.clone());
        }
    }
    Some(Value::Object(kept))
}

/// Counts bytes written by `serde_json::to_writer`, failing immediately once `limit` is exceeded.
struct BoundedCounter {
    count: usize,
    limit: usize,
}

impl std::io::Write for BoundedCounter {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        self.count = self.count.saturating_add(buf.len());
        if self.count > self.limit {
            return Err(std::io::Error::other("limit exceeded"));
        }
        Ok(buf.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// Returns `true` when the serialized JSON object of dispatch fields (`arguments`, optional
/// `inputResponses`, optional `requestState`) exceeds `limit` bytes, without allocating.
fn serialized_dispatch_size_exceeds(
    arguments: Option<&Value>,
    input_responses: Option<&Value>,
    request_state: Option<&Value>,
    limit: usize,
) -> bool {
    use std::io::Write as _;
    let mut counter = BoundedCounter { count: 0, limit };
    let empty_obj = Value::Object(Map::new());
    let mut write_field = |prefix: &[u8], value: &Value| -> bool {
        counter.write_all(prefix).is_ok() && serde_json::to_writer(&mut counter, value).is_ok()
    };
    if !write_field(br#"{"arguments":"#, arguments.unwrap_or(&empty_obj)) {
        return true;
    }
    if let Some(value) = input_responses
        && !write_field(br#","inputResponses":"#, value)
    {
        return true;
    }
    if let Some(value) = request_state
        && !write_field(br#","requestState":"#, value)
    {
        return true;
    }
    counter.write_all(b"}").is_err()
}

struct FmtCounter(usize);

impl core::fmt::Write for FmtCounter {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        self.0 = self.0.saturating_add(s.len());
        Ok(())
    }
}

/// Estimates retained heap + node bytes for `value`, returning `None` as soon as `remaining`
/// would be exceeded. Never allocates.
fn retained_value_bytes(value: &Value, remaining: usize) -> Option<usize> {
    fn walk(value: &Value, total: &mut usize, limit: usize) -> bool {
        *total = total.saturating_add(core::mem::size_of::<Value>());
        if *total > limit {
            return false;
        }
        match value {
            Value::Null | Value::Bool(_) => true,
            Value::Number(n) => {
                use core::fmt::Write as _;
                let mut counter = FmtCounter(0);
                let _ = write!(counter, "{n}");
                *total = total.saturating_add(counter.0);
                *total <= limit
            }
            Value::String(s) => {
                *total = total.saturating_add(s.len());
                *total <= limit
            }
            Value::Array(items) => {
                for item in items {
                    if !walk(item, total, limit) {
                        return false;
                    }
                }
                true
            }
            Value::Object(map) => {
                for (k, v) in map {
                    *total = total
                        .saturating_add(core::mem::size_of::<String>())
                        .saturating_add(k.len());
                    if *total > limit || !walk(v, total, limit) {
                        return false;
                    }
                }
                true
            }
        }
    }
    let mut total = 0usize;
    walk(value, &mut total, remaining).then_some(total)
}

/// Estimates retained bytes for a deferred call before cloning any payload, returning `None` if
/// it would exceed `remaining`.
#[allow(clippy::too_many_arguments)]
fn estimate_deferred_bytes(
    id: &RequestId,
    name: &str,
    arguments: Option<&Value>,
    input_responses: Option<&Value>,
    request_state: Option<&Value>,
    task: Option<&Value>,
    meta: Option<&Value>,
    progress: Option<&Value>,
    remaining: usize,
) -> Option<usize> {
    let id_bytes = match id {
        RequestId::Integer(_) => core::mem::size_of::<i64>(),
        RequestId::Text(text) => text.len(),
    };
    let mut total = core::mem::size_of::<DeferredToolCall>()
        .saturating_add(name.len())
        .saturating_add(id_bytes);
    if total > remaining {
        return None;
    }
    for value in [
        arguments,
        input_responses,
        request_state,
        task,
        meta,
        progress,
    ]
    .into_iter()
    .flatten()
    {
        let part = retained_value_bytes(value, remaining.saturating_sub(total))?;
        total = total.saturating_add(part);
    }
    Some(total)
}

/// Estimates retained bytes for a pending human-release elicitation, returning `None` if it would
/// exceed `remaining`. Charges both copies of `id` (held in `PendingRelease` and in
/// `DownstreamTable::release_index`) along with compact boxed `tool` and `checked_json`.
#[allow(clippy::too_many_arguments)]
fn estimate_release_bytes(
    id: &RequestId,
    tool: &str,
    checked_json: &str,
    flow_reasons: usize,
    task: Option<&Value>,
    meta: Option<&Value>,
    progress: Option<&Value>,
    remaining: usize,
) -> Option<usize> {
    let id_heap_bytes = match id {
        RequestId::Integer(_) => 0,
        RequestId::Text(text) => text.len(),
    };
    let mut total = core::mem::size_of::<PendingRelease>()
        .saturating_add(core::mem::size_of::<RequestId>())
        .saturating_add(id_heap_bytes.saturating_mul(2))
        .saturating_add(tool.len())
        .saturating_add(checked_json.len())
        .saturating_add(flow_reasons.saturating_mul(core::mem::size_of::<&str>()));
    if total > remaining {
        return None;
    }
    for value in [task, meta, progress].into_iter().flatten() {
        let part = retained_value_bytes(value, remaining.saturating_sub(total))?;
        total = total.saturating_add(part);
    }
    Some(total)
}

/// The client identity relayed upstream: the firewall's own, since the client's is client text.
fn relayed_client_info() -> Value {
    json!({ "name": "wolfgang-mcp", "version": RELAYED_VERSION })
}

fn sanitize_initialize_params(params: &Value) -> Value {
    let mut kept = Map::new();
    if let Some(version) = params.get("protocolVersion").filter(|v| v.is_string()) {
        kept.insert("protocolVersion".into(), version.clone());
    }
    kept.insert(
        "capabilities".into(),
        sanitize_client_capabilities(params.get("capabilities").unwrap_or(&Value::Null)),
    );
    kept.insert("clientInfo".into(), relayed_client_info());
    Value::Object(kept)
}

/// Client capabilities the firewall relays: roots, sampling without context, form elicitation.
/// URL elicitation is not advertised: its errors carry data the firewall does not relay.
fn sanitize_client_capabilities(capabilities: &Value) -> Value {
    let mut kept = Map::new();
    if let Some(Value::Object(roots)) = capabilities.get("roots") {
        let mut roots_kept = Map::new();
        if roots.get("listChanged") == Some(&Value::Bool(true)) {
            roots_kept.insert("listChanged".into(), Value::Bool(true));
        }
        kept.insert("roots".into(), Value::Object(roots_kept));
    }
    if capabilities.get("sampling").is_some_and(Value::is_object) {
        kept.insert("sampling".into(), json!({}));
    }
    if let Some(Value::Object(elicitation)) = capabilities.get("elicitation") {
        // An empty object is the 2025-06-18 spelling of form-only elicitation.
        if elicitation.is_empty() || elicitation.get("form").is_some_and(Value::is_object) {
            kept.insert("elicitation".into(), json!({ "form": {} }));
        }
    }
    Value::Object(kept)
}

/// Server capabilities the firewall relays. Logging and resource subscriptions are dropped
/// because their notifications are; tasks are relayed (tools/call subset only) solely when the
/// policy opts into `server.tasks = true`.
fn sanitize_server_capabilities(capabilities: Option<&Value>, allow_tasks: bool) -> Value {
    let mut kept = Map::new();
    let Some(Value::Object(capabilities)) = capabilities else {
        return Value::Object(kept);
    };
    for key in ["tools", "prompts", "resources"] {
        if let Some(Value::Object(feature)) = capabilities.get(key) {
            let mut feature_kept = Map::new();
            if feature.get("listChanged") == Some(&Value::Bool(true)) {
                feature_kept.insert("listChanged".into(), Value::Bool(true));
            }
            kept.insert(key.into(), Value::Object(feature_kept));
        }
    }
    if capabilities
        .get("completions")
        .is_some_and(Value::is_object)
    {
        kept.insert("completions".into(), json!({}));
    }
    if allow_tasks && let Some(Value::Object(tasks)) = capabilities.get("tasks") {
        let mut tasks_kept = Map::new();
        if tasks.get("list").is_some_and(Value::is_object) {
            tasks_kept.insert("list".into(), json!({}));
        }
        if tasks.get("cancel").is_some_and(Value::is_object) {
            tasks_kept.insert("cancel".into(), json!({}));
        }
        if tasks
            .get("requests")
            .and_then(|r| r.get("tools"))
            .and_then(|t| t.get("call"))
            .is_some_and(Value::is_object)
        {
            tasks_kept.insert("requests".into(), json!({ "tools": { "call": {} } }));
        }
        if !tasks_kept.is_empty() {
            kept.insert("tasks".into(), Value::Object(tasks_kept));
        }
    }
    Value::Object(kept)
}

/// Cache hints the client receives: fixed values when the server sent any, never the server's
/// own (`ttlMs` is a server-chosen number, and could carry anything).
fn copy_cache_hints(result: &Value, rebuilt: &mut Map<String, Value>) {
    if result.get("ttlMs").is_some() {
        rebuilt.insert("ttlMs".into(), json!(0));
    }
    if result.get("cacheScope").is_some() {
        rebuilt.insert("cacheScope".into(), json!("private"));
    }
}

/// A tool name worth recording: grammatical and free of anything masking would remove.
fn receipt_name(name: &str) -> Option<String> {
    let plain = wolves::capability::is_valid_tool_name(name)
        && mask_sensitive_text(name, true).redactions.is_empty();
    plain.then(|| name.to_owned())
}

/// A result that creates or reports a task, which no route relays.
fn is_task_shaped(result: &Value) -> bool {
    result.get("task").is_some() || result_type(result) == ResultType::Other
}

fn firewall_id(id: &RequestId) -> Option<i64> {
    match id {
        RequestId::Integer(n) => Some(*n),
        RequestId::Text(_) => None,
    }
}

/// Maximum length permitted for `resources/read` `params.uri`.
const MAX_RESOURCE_URI_BYTES: usize = 8192;

/// Validates `resources/read` `params.uri`: requires a non-empty bounded RFC 3986 scheme URI free
/// of control characters, percent-encoded NUL bytes, backslashes, and raw or percent-encoded
/// `..` path-traversal segments.
pub fn is_safe_resource_uri(raw: Option<&Value>) -> bool {
    let Some(uri) = raw.and_then(Value::as_str) else {
        return false;
    };
    if uri.is_empty() || uri.len() > MAX_RESOURCE_URI_BYTES {
        return false;
    }
    if uri.bytes().any(|b| b < 0x20 || b == 0x7f) {
        return false;
    }
    if contains_percent_nul(uri) {
        return false;
    }
    let Some((scheme, after_scheme)) = uri.split_once(':') else {
        return false;
    };
    if !is_valid_uri_scheme(scheme) || after_scheme.is_empty() {
        return false;
    }
    let hier = after_scheme.split(['?', '#']).next().unwrap_or("");
    if hier.contains('\\') {
        return false;
    }
    let (authority, path_part) = if let Some(after_slashes) = hier.strip_prefix("//") {
        match after_slashes.find('/') {
            Some(idx) => (Some(&after_slashes[..idx]), &after_slashes[idx + 1..]),
            None => (Some(after_slashes), ""),
        }
    } else {
        (None, hier)
    };
    if let Some(auth) = authority
        && has_traversal_segment(auth)
    {
        return false;
    }
    !has_traversal_segment(path_part)
}

fn is_valid_uri_scheme(scheme: &str) -> bool {
    let Some(&first) = scheme.as_bytes().first() else {
        return false;
    };
    first.is_ascii_alphabetic()
        && scheme
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'+' | b'-' | b'.'))
}

fn contains_percent_nul(text: &str) -> bool {
    let bytes = text.as_bytes();
    bytes
        .windows(3)
        .any(|w| w[0] == b'%' && w[1] == b'0' && w[2] == b'0')
}

fn has_traversal_segment(component: &str) -> bool {
    let mut current = component.to_owned();
    for pass in 0..5 {
        if current.split(['/', '\\']).any(|seg| seg == "..") {
            return true;
        }
        if pass == 4 {
            break;
        }
        let Some(decoded) = decode_percent_once(&current) else {
            break;
        };
        if decoded.bytes().any(|b| b < 0x20 || b == 0x7f) {
            return true;
        }
        current = decoded;
    }
    false
}

fn decode_percent_once(input: &str) -> Option<String> {
    let bytes = input.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut changed = false;
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%'
            && i + 2 < bytes.len()
            && let (Some(hi), Some(lo)) = (hex_nibble(bytes[i + 1]), hex_nibble(bytes[i + 2]))
        {
            out.push((hi << 4) | lo);
            changed = true;
            i += 3;
            continue;
        }
        out.push(bytes[i]);
        i += 1;
    }
    if !changed {
        return None;
    }
    Some(String::from_utf8_lossy(&out).into_owned())
}

const fn hex_nibble(byte: u8) -> Option<u8> {
    match byte {
        b'0'..=b'9' => Some(byte - b'0'),
        b'a'..=b'f' => Some(byte - b'a' + 10),
        b'A'..=b'F' => Some(byte - b'A' + 10),
        _ => None,
    }
}

/// The salvage of one admitted batch element.
fn one(envelope: Envelope) -> Salvage {
    Salvage {
        envelopes: vec![envelope],
        unseen: false,
    }
}

fn request_id_of(value: &Value) -> Option<RequestId> {
    match value {
        Value::Number(n) => n.as_i64().map(RequestId::Integer),
        Value::String(s) => Some(RequestId::Text(s.clone())),
        _ => None,
    }
}

fn receipt(fx: &mut Effects, direction: Direction, method: Option<&str>, verdict: Verdict) {
    fx.receipts.push(Receipt::new(direction, method, verdict));
}

const fn flow_reason(violation: FlowViolation) -> &'static str {
    match violation {
        FlowViolation::ConfidentialityAboveClearance { .. } => {
            "flow.confidentiality_above_clearance"
        }
        FlowViolation::RestrictedBeyondBoundary => "flow.restricted_beyond_boundary",
        FlowViolation::IntegrityBelowClearance { .. } => "flow.integrity_below_clearance",
        FlowViolation::BarredSources { .. } => "flow.barred_sources",
    }
}

fn rejection_reasons(rejection: &EnforcementRejection) -> impl Iterator<Item = &'static str> + '_ {
    rejection
        .decision
        .violations()
        .iter()
        .map(policy_reason)
        .chain(rejection.security.findings.iter().map(|f| f.rule_id))
}

const fn policy_reason(violation: &PolicyViolation) -> &'static str {
    match violation {
        PolicyViolation::InvalidPolicyGrant => "policy.invalid_grant",
        PolicyViolation::MissingCapabilities { .. } => "policy.missing_capabilities",
        PolicyViolation::ClassificationExceedsEgressCeiling { .. } => {
            "policy.classification_exceeds_egress_ceiling"
        }
        PolicyViolation::ConfidentialEgressRequiresMasking => {
            "policy.confidential_egress_requires_masking"
        }
        PolicyViolation::ToolDenied => "policy.tool_denied",
        PolicyViolation::ToolArgsTooLarge { .. } => "policy.arguments_too_large",
        PolicyViolation::ToolNameMissing => "policy.tool_name_missing",
        PolicyViolation::ToolArgsInvalidJson => "policy.arguments_invalid_json",
        PolicyViolation::MissingCostEstimate { .. } => "policy.missing_cost_estimate",
        PolicyViolation::CostCeilingExceeded { .. } => "policy.cost_ceiling_exceeded",
        PolicyViolation::MissingTokenEstimate { .. } => "policy.missing_token_estimate",
        PolicyViolation::TokenCeilingExceeded { .. } => "policy.token_ceiling_exceeded",
        PolicyViolation::MissingToolCallCount { .. } => "policy.missing_tool_call_count",
        PolicyViolation::ToolCallLimitExceeded { .. } => "policy.tool_call_limit_exceeded",
        PolicyViolation::SecurityFindingsBlocked { .. } => "policy.security_findings_blocked",
    }
}

/// Private state opened to [`crate::fuzz_harness`] as a read-only census; built only for fuzzing
/// and tests.
#[cfg(any(test, fuzzing))]
pub(crate) mod fuzz_door {
    use std::collections::{BTreeMap, BTreeSet};

    use super::{Downstream, Firewall, ResultMode, UpstreamKind};
    use crate::frame::RequestId;
    use wolves::Spoor;

    /// What one firewall holds between steps: counts, sizes, and ids, never content.
    #[derive(Clone, Debug, Default, Eq, PartialEq)]
    pub struct Census {
        /// Client requests awaiting the server, each with its firewall id.
        pub forwarded: Vec<(RequestId, i64)>,
        /// Client calls held until the roster refresh ends, in the order they will leave.
        pub deferred: Vec<RequestId>,
        /// Client calls held for a human, each with its elicitation's firewall id.
        pub releasing: Vec<(RequestId, i64)>,
        /// Client ids of local task operations; a client line settles its own before it ends.
        pub local_ops: Vec<RequestId>,
        /// Server requests awaiting the client, each with its firewall id.
        pub relayed: Vec<(RequestId, i64)>,
        /// Tasks tracked, retired ones included, oldest first.
        pub tasks: Vec<Tracked>,
        /// Task slots spoken for: tasks not free to evict, and forwarded calls that may make one.
        pub task_slots: usize,
        /// Sealed outcomes held.
        pub sealed: usize,
        /// Server cursors remembered.
        pub cursors: usize,
        /// The roster is current, so calls are decided rather than held.
        pub fresh: bool,
        /// The firewall id of the roster refresh awaiting the server.
        pub refreshing: Option<i64>,
        /// Tables that contradict themselves: an index out of step with its entries, a byte
        /// counter off the sum of what it charges, an operation on an untracked task.
        pub contradictions: Vec<&'static str>,
    }

    impl Census {
        /// Every client id held, once per place holding it, sorted.
        pub fn client_live(&self) -> Vec<RequestId> {
            let mut ids: Vec<RequestId> = self
                .forwarded
                .iter()
                .chain(&self.releasing)
                .map(|(id, _)| id)
                .chain(&self.deferred)
                .chain(&self.local_ops)
                .cloned()
                .collect();
            ids.sort_unstable();
            ids
        }
    }

    /// A task the firewall tracks.
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct Tracked {
        /// The client's name for it.
        pub handle: String,
        /// The tool whose call made it.
        pub tool: String,
        /// The server's id for it; none if its call was settled at once, so the firewall itself
        /// settles what the client asks of it.
        pub server_id: Option<String>,
        /// Its tool's outcomes are sealed.
        pub seals: bool,
        /// Cancelled or expired, so nothing more is relayed of it.
        pub retired: bool,
        /// Label of all the server was seen to say of it, kept only for a sealing tool's.
        pub observed: Spoor,
    }

    /// Takes the census of `firewall`.
    pub fn census(firewall: &Firewall) -> Census {
        let table = &firewall.downstream;
        let pairs = |index: &BTreeMap<RequestId, i64>| -> Vec<(RequestId, i64)> {
            index.iter().map(|(id, fw)| (id.clone(), *fw)).collect()
        };
        let mut contradictions = Vec::new();
        let mut check = |holds: bool, table: &'static str| {
            if !holds {
                contradictions.push(table);
            }
        };
        check(
            firewall.client_index.len() == firewall.upstream.len()
                && firewall
                    .upstream
                    .iter()
                    .all(|(fw, entry)| firewall.client_index.get(&entry.client_id) == Some(fw)),
            "client_index",
        );
        check(
            table.server_index.len() + table.release_index.len() == table.entries.len()
                && table.entries.iter().all(|(fw, entry)| match entry {
                    Downstream::Relayed { server_id, .. } => {
                        table.server_index.get(server_id) == Some(fw)
                    }
                    Downstream::HumanRelease(pending) => {
                        table.release_index.get(&pending.client_id) == Some(fw)
                    }
                }),
            "server_index and release_index",
        );
        check(
            firewall
                .step_local_task_ops
                .iter()
                .map(|op| op.client_id())
                .collect::<BTreeSet<_>>()
                .into_iter()
                .eq(&firewall.step_local_task_ids),
            "step_local_task_ids",
        );
        check(
            firewall.deferred_calls.bytes
                == firewall
                    .deferred_calls
                    .calls
                    .iter()
                    .map(|call| call.retained_bytes)
                    .sum::<usize>(),
            "deferred bytes",
        );
        check(
            table.release_bytes
                == table
                    .entries
                    .values()
                    .map(|entry| match entry {
                        Downstream::Relayed { .. } => 0,
                        Downstream::HumanRelease(pending) => pending.retained_bytes,
                    })
                    .sum::<usize>(),
            "release_bytes",
        );
        check(
            firewall.tasks.iter().count() == firewall.tasks.len()
                && firewall.tasks.iter().all(|(handle, server_id, _)| {
                    server_id
                        .is_none_or(|id| firewall.tasks.handle_for_server_id(id) == Some(handle))
                }),
            "task server ids",
        );
        let working = firewall.in_flight_task_handles();
        check(
            working
                .iter()
                .all(|&handle| firewall.tasks.get(handle).is_some()),
            "task operations",
        );
        let kept = firewall
            .tasks
            .iter()
            .filter(|(handle, _, task)| !task.retired || working.contains(handle))
            .count();
        let calls = firewall
            .upstream
            .values()
            .filter(
                |entry| matches!(&entry.kind, UpstreamKind::ToolsCall(call) if call.task_requested),
            )
            .count();
        Census {
            forwarded: pairs(&firewall.client_index),
            deferred: firewall
                .deferred_calls
                .calls
                .iter()
                .map(|call| call.id.clone())
                .collect(),
            releasing: pairs(&table.release_index),
            local_ops: firewall
                .step_local_task_ops
                .iter()
                .map(|op| op.client_id().clone())
                .collect(),
            relayed: pairs(&table.server_index),
            tasks: firewall
                .tasks
                .iter()
                .map(|(handle, server_id, task)| Tracked {
                    handle: handle.to_string(),
                    tool: task.call.tool.clone(),
                    server_id: server_id.map(str::to_owned),
                    seals: task.call.profile.results == ResultMode::Seal,
                    retired: task.retired,
                    observed: task.observed_meta_label,
                })
                .collect(),
            task_slots: kept + calls,
            sealed: firewall.den.len(),
            cursors: firewall.cursors.len(),
            fresh: firewall.roster_fresh,
            refreshing: firewall.refresh.as_ref().map(|refresh| refresh.fw_id),
            contradictions,
        }
    }
}
