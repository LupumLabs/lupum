//! Accounts of all a firewall writes, for targets that drive a whole one.
//!
//! [`Step::take`] drives one [`Line`] and checks what holds after any. [`Accounts::settle`] reads
//! the line as the firewall reads it and walks its messages in the order the firewall settles
//! them. Each message takes the next receipt, the next frame to the client, and the next frame to
//! the server that it must leave, so none may be missing, left over, or out of order. What the
//! accounts then hold must be what the census shows: requests by id and firewall id, held calls in
//! order, tasks one by one, the refresh by its firewall id, and how many outcomes and cursors are
//! stored. So must what its runtime goes by: whether calls may leave, which refresh to time, when
//! the next task expires, the version agreed.
//!
//! - A receipt is the one owed in every field, but for the order of its reasons. The accounts
//!   follow a trail of their own, which a rise is measured on and which must end each step where
//!   the firewall's does.
//! - A frame is the one owed. What the server says is relayed as inspection leaves it, and what the
//!   client says goes on as enforcement leaves it, with the text of each sealed outcome in the place
//!   of its reference. An id, a cursor, a den reference, or a task handle the firewall mints is the
//!   next of its count, and no peer sees what it stands for.
//! - In place of what the firewall hides it says what the request alone decides, to the word. A
//!   call refused once a sealed outcome was read for it raises the trail to that outcome, and is
//!   told the same whatever the outcome is. An unseal shows it as inspection left it, or that it was
//!   withheld or too large, and the spoor report names no more of it than its tool and declared
//!   label.
//! - A sealed task is shown only as running or ended, by its handle and the ttl its call asked
//!   for, which it lives for.
//! - What a step must do follows from its input, the policy, and the accounts before it, never from
//!   what the firewall made of it. The roster's review, inspection, and enforcement are the crate's
//!   own, run again on the same input, so the accounts check how the firewall uses them and not what
//!   they decide.
//!
//! Not covered, though a receipt or frame must have it in its place: how the firewall words a
//! refusal that tells of no sealed outcome, though its shape and code are owed, and how it
//! describes its own two tools.
//! The times, ttl, and poll interval shown of a task that is not sealed, and the paging of
//! `tasks/list`.
//!
//! Not covered at all: the grant's call budget, a pin on the server's instructions, and the ledger
//! shared with other sessions, which the targets leave out; the byte limit on held calls, which no
//! input within [`MAX_HELD`] reaches; and the order between a step's receipts, client frames, and
//! server frames, which it returns apart.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use beowulf::{PolicyEnforcer, mask_sensitive_text};
use serde_json::{Value, json};
use wolfgang_mcp::{
    den::{MIN_ENTRY_BYTES, SealRef},
    firewall::{
        Effects, Firewall, KNOWN_VERSIONS, MAX_CURSOR_BYTES, MAX_DEFERRED_BYTES,
        MAX_EXPANSIONS_PER_LINE, MAX_PROGRESS_TOKEN_BYTES, RELAYED_VERSION, SPOOR_TOOL,
        UNSEAL_TOOL, is_safe_resource_uri,
    },
    frame::{
        Envelope, Frame, FrameError, FrameKind, FrameLimits, IdEvidence, Inbound, RequestId,
        RpcErrorCode, Salvage, Shape, read_line, salvage,
    },
    fuzz_harness::firewall::{Census, Tracked, census},
    inspect::{Observation, inspect},
    policy::{Policy, ResultMode},
    receipt::{Direction, Receipt, Verdict, label_json},
    roster::{Roster, Standing, TaskSupport},
    strict,
    tasks::{TaskStatus, sanitize_task_param, validate_server_task_id},
};
use wolves::{
    Clearance, FlowViolation, PolicyViolation, Reach, Spoor, Trail, capability::is_valid_tool_name,
};

/// The nonce of every firewall the targets drive.
pub const NONCE: u64 = 0x00c0_ffee;
/// The most client input a target may have its firewall hold at once. A held call is charged at
/// most one [`Value`] for each byte of its line, so half of a byte limit takes all of them, and the
/// other half what each is charged besides. That is 64 KiB, or less in a build where some crate has
/// serde_json keep the order of keys, which makes every [`Value`] larger.
pub const MAX_HELD: usize = MAX_DEFERRED_BYTES / (2 * size_of::<Value>());

const UP: Direction = Direction::ClientToServer;
const DOWN: Direction = Direction::ServerToClient;

/// What a call is told whose outcome inspection blocked.
const WITHHELD: &str = "wolfgang-mcp withheld this result: inspection blocked its content.";
/// What a call is told that is refused once a sealed outcome was read for it, whatever that is.
const SEALED: &str =
    "wolfgang-mcp refused this call: it carries sealed content this tool does not accept.";

const CALL: &str = "tools/call";
const CANCEL: &str = "notifications/cancelled";
const PROGRESS: &str = "notifications/progress";
const REPORT: &str = "notifications/tasks/status";
const TOOLS_CHANGED: &str = "notifications/tools/list_changed";
const CHANGES: [&str; 3] = [
    TOOLS_CHANGED,
    "notifications/resources/list_changed",
    "notifications/prompts/list_changed",
];

/// List methods: their requests may page with a cursor. Their answers, and those to [`EGRESS`],
/// may carry one.
const LISTS: [&str; 4] = [
    "tools/list",
    "resources/list",
    "resources/templates/list",
    "prompts/list",
];
const EGRESS: [&str; 3] = ["resources/read", "prompts/get", "completion/complete"];
const TASK_OPS: [&str; 3] = ["tasks/get", "tasks/result", "tasks/cancel"];
/// What a server may ask of the client.
const ASKED: [&str; 3] = ["roots/list", "sampling/createMessage", "elicitation/create"];

/// The metadata the protocol defines for a request, beside its progress token.
const VERSION: &str = "io.modelcontextprotocol/protocolVersion";
const CAPABILITIES: &str = "io.modelcontextprotocol/clientCapabilities";
const CLIENT: &str = "io.modelcontextprotocol/clientInfo";
/// The code that answers a protocol version the firewall does not relay.
const UNSUPPORTED: i64 = -32022;
/// What a cursor of the firewall's starts with, before its serial.
const CURSOR: &str = "wolfgang:";

/// Private limits of src/firewall.rs and src/den.rs.
const MAX_CURSORS: usize = 64;
const MAX_REFRESH_PAGES: usize = 64;
const MAX_REFRESH_RESTARTS: usize = 4;
const MAX_SEAL_REF_BYTES: usize = 48;
const ENTRY_OVERHEAD: usize = 128;

/// One step's input to a firewall, as its runtime drives it.
#[derive(Clone)]
pub enum Line {
    Client(Vec<u8>),
    Server(Vec<u8>),
    /// The bytes read of a client line too long to read.
    ClientHead(Vec<u8>),
    ServerHead(Vec<u8>),
    /// The refresh deadline passed.
    Timeout,
    /// The task clock reached this many milliseconds.
    Clock(u64),
    /// The transport lost the request under this firewall id.
    Unsent(i64),
    /// At most this many calls held for the roster may leave.
    Drain(usize),
    Exit,
}

/// What the client is told of a request the transport lost.
const LOST: &str = "the request was not delivered";

impl Line {
    fn drive(&self, fw: &mut Firewall) -> Effects {
        match self {
            Self::Client(bytes) => fw.on_client_line(bytes),
            Self::Server(bytes) => fw.on_server_line(bytes),
            Self::ClientHead(bytes) => fw.on_client_oversized(bytes),
            Self::ServerHead(bytes) => fw.on_server_oversized(bytes),
            Self::Timeout => fw.on_refresh_timeout(),
            Self::Clock(now) => fw.expire_tasks_at(*now),
            Self::Unsent(fw_id) => fw.fail_upstream_request(&RequestId::Integer(*fw_id), LOST),
            Self::Drain(most) => fw.drain_deferred_up_to(*most),
            Self::Exit => fw.on_server_exit(),
        }
    }

    /// Its messages, in order, as the firewall reads them: each a frame, or what is evident of
    /// one it cannot read.
    fn messages(&self, limits: FrameLimits) -> Vec<Result<Frame, Garbled>> {
        let line = match self {
            Self::Client(line) | Self::Server(line) => line,
            Self::ClientHead(head) | Self::ServerHead(head) => {
                let words = "line exceeds the frame limit".to_owned();
                return vec![Err((salvage(head), RpcErrorCode::InvalidRequest, words))];
            }
            _ => return Vec::new(),
        };
        match read_line(line, limits) {
            Ok(Inbound::Frame(frame)) => vec![Ok(frame)],
            Ok(Inbound::Batch(elements)) => elements
                .into_iter()
                .map(|element| {
                    let envelope = Envelope::of_value(&element);
                    let salvaged = Salvage {
                        envelopes: vec![envelope],
                        unseen: false,
                    };
                    let garbled =
                        |error: FrameError| (salvaged, error.rpc_code(), error.to_string());
                    Frame::from_value(element).map_err(garbled)
                })
                .collect(),
            Err(error) => vec![Err((salvage(line), error.rpc_code(), error.to_string()))],
        }
    }
}

/// What is evident of a message the firewall cannot read, and what it says of that.
type Garbled = (Salvage, RpcErrorCode, String);

/// One step of a firewall, and what the firewall held after it.
pub struct Step<'l> {
    pub line: &'l Line,
    pub now: Census,
    pub fx: Effects,
    /// The trail after it.
    spoor: Spoor,
    /// What its runtime then goes by: whether held calls may leave, the chain of refreshes
    /// underway, how long the next task to expire has, and the protocol version agreed.
    runtime: (bool, Option<u64>, Option<u64>, Option<&'static str>),
}

impl<'l> Step<'l> {
    /// Drives `fw` through `line`. Its tables hold together after every step.
    pub fn take(fw: &mut Firewall, line: &'l Line) -> Self {
        let before = fw.spoor();
        let fx = line.drive(fw);
        let (after, now) = (fw.spoor(), census(fw));
        tables(&now, fw.policy().limits().max_pending);
        assert!(before.flows_to(after), "the trail never descends");
        assert_eq!(
            fx.commit(),
            (before != after).then_some(after),
            "a commit is issued exactly when the trail rises, and is its new label"
        );
        Self {
            line,
            now,
            fx,
            spoor: after,
            runtime: (
                fw.has_ready_deferred_calls(),
                fw.active_refresh_chain(),
                fw.next_task_expiry_ms(),
                fw.negotiated_protocol_version(),
            ),
        }
    }
}

/// The tables hold together: no index or byte counter is off, each client id is held in one
/// place, and requests in flight stay within `max_pending` in each direction.
fn tables(now: &Census, max_pending: usize) {
    assert!(
        now.contradictions.is_empty(),
        "every index and byte counter agrees with its entries: {:?}",
        now.contradictions
    );
    let live = now.client_live();
    assert!(
        live.windows(2).all(|pair| pair[0] < pair[1]),
        "each client id is held in exactly one place: {live:?}"
    );
    assert!(
        now.local_ops.is_empty(),
        "a local task operation never outlives its line"
    );
    assert!(
        live.len() <= max_pending && now.relayed.len() + now.releasing.len() <= max_pending,
        "requests in flight, held ones included, stay within max_pending in each direction"
    );
    assert!(
        now.deferred.is_empty() || now.fresh || now.refreshing.is_some(),
        "calls are held only while a refresh is underway or they may leave"
    );
}

/// A client request awaiting the server.
struct Sent {
    id: RequestId,
    asked: Frame,
    /// The trail it was sent under, which a tool may repeat.
    context: Spoor,
    /// Changes to the tools announced before it was sent.
    changes: usize,
}

/// The tool listing, followed from what is asked of the server and what it answers.
#[derive(Default)]
struct Listing {
    /// The standing of every tool the server ever listed.
    known: Roster,
    /// The tools that review admitted from the listing now current.
    listed: BTreeSet<String>,
    fresh: bool,
    refresh: Option<Refresh>,
    /// Refreshes begun, not counting those that started over.
    chains: u64,
    /// Times the refresh last underway started over.
    restarts: usize,
    /// Changes to the tools the server announced.
    changes: usize,
    /// The metadata of the last request that named a version and was not refused on arrival.
    context: Option<Value>,
    /// The context the refresh last underway was first asked in, which it repeats.
    asked_in: Option<Value>,
}

/// The firewall's own listing underway.
struct Refresh {
    /// Its page awaiting the server.
    fw: i64,
    pages: usize,
    /// The tools changed since it started, so its pages count for nothing.
    dirty: bool,
    listed: BTreeSet<String>,
}

/// A task the client was handed.
struct Task {
    /// What the census should show of it.
    known: Tracked,
    /// The trail its call was sent under.
    context: Spoor,
    /// As the server last put it.
    status: TaskStatus,
    /// The client asked to cancel it.
    stopping: bool,
    /// How long its call asked for it to live.
    ttl: Option<u64>,
    /// When it expires, if ever.
    due: Option<u64>,
    /// What the client was last told of an open one.
    told: Value,
    /// How a sealed one ended that the server does not hold.
    outcome: Word,
    /// The server said something of a sealed one that inspection blocked, or that made no sense: its
    /// result never shows.
    hidden: bool,
}

/// An outcome the den holds.
pub struct Sealed {
    tool: String,
    label: Spoor,
    outcome: Word,
}

/// What a firewall holds and has handed out, followed step by step.
#[derive(Default)]
pub struct Accounts {
    /// The client's requests awaiting the server, by firewall id.
    forwarded: BTreeMap<i64, Sent>,
    /// Its calls held for the roster, in order.
    deferred: VecDeque<(RequestId, Frame)>,
    /// The server's requests awaiting the client, by firewall id, and what each asks.
    relayed: BTreeMap<i64, (RequestId, String)>,
    roster: Listing,
    tasks: Vec<Task>,
    /// Tasks made in all.
    made: usize,
    clock: u64,
    /// The server's cursor behind each the client was handed, by serial.
    pub cursors: Vec<String>,
    /// Every outcome sealed, by den serial.
    pub seals: Vec<Sealed>,
    /// Label of the outcomes sent to tools that may repeat their arguments.
    echoed: Option<Spoor>,
    /// The trail, once a step was accounted for. It starts at the policy's floor.
    trail: Option<Spoor>,
    /// The protocol version of the last handshake that agreed on one.
    version: Option<&'static str>,
    /// The last id the firewall minted.
    minted: i64,
}

impl Accounts {
    /// The outcome `reference` names, and its den serial.
    fn issued(&self, reference: &str) -> Option<(usize, &Sealed)> {
        SealRef::parse(reference)?;
        let serial = reference.strip_prefix(&format!("spoor:{NONCE:016x}:"))?;
        let serial = serial.parse().ok()?;
        Some((serial, self.seals.get(serial)?))
    }

    /// The server's cursor behind one the client names, if the table holds it: one of the last
    /// `MAX_CURSORS` minted, by id, so aliases such as `wolfgang:05` count.
    fn kept(&self, cursor: &Value) -> Option<&String> {
        let serial: usize = cursor.as_str()?.strip_prefix(CURSOR)?.parse().ok()?;
        let gone = self.cursors.len().saturating_sub(MAX_CURSORS);
        self.cursors.get(serial).filter(|_| serial >= gone)
    }

    /// The label all the server says takes on: it may repeat what it was sent.
    fn echoed(&self) -> Spoor {
        self.echoed.unwrap_or(Spoor::PRISTINE)
    }

    fn holds(&self, id: &RequestId) -> bool {
        self.forwarded.values().any(|sent| sent.id == *id)
            || self.deferred.iter().any(|(held, _)| held == id)
    }

    /// The task a task operation names.
    fn task(&self, asked: &Frame) -> Option<usize> {
        asked.method().filter(|method| TASK_OPS.contains(method))?;
        let handle = param(asked, "taskId")?.as_str()?;
        let names = |task: &Task| task.known.handle == handle;
        self.tasks.iter().position(names)
    }

    /// The task the server names in `said`.
    fn reported(&self, said: &Value) -> Option<usize> {
        let id = said.get("taskId")?.as_str()?;
        let names = |task: &Task| task.known.server_id.as_deref() == Some(id);
        self.tasks.iter().position(names)
    }

    /// Whether an operation on the task at `index` awaits the server.
    fn busy(&self, index: usize) -> bool {
        let mut sent = self.forwarded.values();
        sent.any(|sent| self.task(&sent.asked) == Some(index))
    }

    /// Lets go of a task that is over once nothing awaits the server on it.
    fn reap(&mut self, index: usize) {
        if self.tasks[index].known.retired && !self.busy(index) {
            self.tasks.remove(index);
        }
    }

    /// Accounts for one step: everything the firewall wrote, recorded, and holds after it.
    pub fn settle(&mut self, policy: &Policy, step: &Step<'_>) {
        let mut walk = Walk {
            cutoff: self.minted,
            trail: Trail::new(self.trail.unwrap_or(policy.floor())),
            accounts: self,
            policy,
            now: &step.now,
            fx: &step.fx,
            receipts: 0,
            to_client: 0,
            to_server: 0,
            copied: 0,
            local: Vec::new(),
        };
        let messages = step.line.messages(policy.limits().frame);
        match step.line {
            Line::Client(_) | Line::ClientHead(_) => {
                for message in messages {
                    walk.client(message);
                }
                walk.settles();
            }
            Line::Server(_) | Line::ServerHead(_) => {
                for message in messages {
                    walk.server(message);
                }
                // A client's own listing can leave the roster stale under calls about to leave.
                let roster = &walk.accounts.roster;
                if !walk.accounts.deferred.is_empty() && !roster.fresh && roster.refresh.is_none() {
                    walk.refreshes(true);
                }
            }
            Line::Timeout => {
                if walk.accounts.roster.refresh.take().is_some() {
                    walk.fails(vec!["tools_refresh_timeout"], "tools_refresh_timeout");
                }
            }
            Line::Clock(now) => walk.expires(*now),
            Line::Unsent(fw) => walk.loses(*fw),
            Line::Drain(most) => walk.drains(*most),
            Line::Exit => walk.exits(),
        }
        let trail = walk.trail.current();
        assert_eq!(
            trail, step.spoor,
            "the trail rises by what the client read, and by nothing else"
        );
        walk.accounts.trail = Some(trail);
        let (all, roster) = (&*walk.accounts, &walk.accounts.roster);
        let chain = roster.refresh.as_ref().map(|_| roster.chains);
        let live = all.tasks.iter().filter(|task| !task.known.retired);
        let due = live.filter_map(|task| task.due).min();
        let left = due.map(|due| due.saturating_sub(all.clock));
        assert_eq!(
            step.runtime,
            (
                roster.fresh && !all.deferred.is_empty(),
                chain,
                left,
                all.version
            ),
            "the runtime lets calls leave, times refreshes and tasks, and speaks as agreed"
        );
        walk.finish();
    }
}

impl Listing {
    /// Whether `name` was admitted from the listing now current, and still is.
    fn admits(&self, name: &str) -> bool {
        self.listed.contains(name)
            && matches!(self.known.standing(name), Some(Standing::Admitted { .. }))
    }
}

/// What the server said to end a request, or how a sealed one ended.
#[derive(Clone)]
enum Word {
    Result(Value),
    Error(Value),
    /// It may have answered, but the firewall could not read it, or none of it may ever show.
    Unread,
    /// Too much for the den.
    Large,
}

/// Why a request is refused.
enum Bar {
    /// For this, before the firewall looks up the tool or the task it names.
    Unseen(&'static str),
    /// For this, before it reads any sealed outcome the request names.
    Early(&'static str),
    /// A sealed outcome it names cannot stand in a call.
    Unfit,
    /// By its sink's clearance, the grant, or inspection, for these.
    Judged(Vec<&'static str>),
}

/// Why something may not pass, if so, and what enforcement leaves of it, if that lets it.
type Judgement = (Vec<&'static str>, Option<Value>);

/// Accounts for one step message by message, in the order the firewall settles them. Whether a
/// limit lets something happen is asked before anything is taken for it.
struct Walk<'a, 'f> {
    accounts: &'a mut Accounts,
    policy: &'a Policy,
    now: &'f Census,
    fx: &'f Effects,
    trail: Trail,
    /// Receipts, client frames, and server frames accounted for so far.
    receipts: usize,
    to_client: usize,
    to_server: usize,
    /// The last id minted before the step. Only what was asked by then can be answered on it.
    cutoff: i64,
    /// Stored items set aside for requests to copy out.
    copied: usize,
    /// Operations this line still has to settle, on tasks the server does not hold.
    local: Vec<(RequestId, Frame)>,
}

/// The receipts and frames of a step, each taken once.
impl<'f> Walk<'_, 'f> {
    /// Takes the next receipt, which must be `owed`. Its reasons count as a set.
    fn owes(&mut self, owed: Receipt) {
        let as_set = |mut receipt: Receipt| {
            receipt.reasons.sort_unstable();
            receipt.reasons.dedup();
            receipt
        };
        let left = self.fx.receipts.get(self.receipts);
        let left = left.expect("each message leaves a receipt, unless it is held");
        assert_eq!(
            as_set(left.clone()),
            as_set(owed),
            "a receipt records whose message was decided on, how, over which label, and why"
        );
        self.receipts += 1;
    }

    /// Takes the next receipt, which must be `owed` over `label` and raise the trail to that.
    fn raises(&mut self, label: Spoor, owed: Receipt) {
        let rise = Some(self.trail.raise(label));
        self.owes(Receipt {
            label: Some(label),
            rise,
            ..owed
        });
    }

    /// The id of the next request the firewall writes to either side.
    fn mint(&mut self) -> i64 {
        self.accounts.minted += 1;
        self.accounts.minted
    }

    /// The next frame to the client.
    fn told(&mut self) -> &'f Frame {
        self.to_client += 1;
        let frame = self.fx.to_client.get(self.to_client - 1);
        frame.expect("what the client is owed is written to it")
    }

    /// The next frame to the server.
    fn sent(&mut self) -> &'f Frame {
        self.to_server += 1;
        let frame = self.fx.to_server.get(self.to_server - 1);
        frame.expect("what the server is owed is written to it")
    }

    /// The next frame to the client, which must be `owed`.
    fn tells(&mut self, owed: &Frame) {
        assert_eq!(
            self.told(),
            owed,
            "the client is told what the server said as inspection leaves it, or what became of it"
        );
    }

    /// The next frame to the server, which must be `owed`.
    fn passes(&mut self, owed: &Frame) {
        assert_eq!(
            self.sent(),
            owed,
            "the server is sent what the client said as enforcement leaves it, or what became of it"
        );
    }

    /// Accounts for refusing the request `id`, whatever it names, for `bar`. Once a sealed outcome was
    /// read for it, the trail rises to that and the words tell nothing of it.
    fn refuses(&mut self, id: &RequestId, asked: &Frame, bar: Bar) {
        let refs = self
            .references(asked)
            .filter(|_| !matches!(bar, Bar::Unseen(_) | Bar::Early(_)) && !named(asked).is_empty());
        let label = self.trail.current().join(refs.unwrap_or(Spoor::PRISTINE));
        let label = matches!(bar, Bar::Judged(..)).then_some(label);
        let tool = self
            .recorded(asked)
            .filter(|_| !matches!(bar, Bar::Unseen(_)));
        let rise = refs.map(|refs| self.trail.raise(refs));
        let why = match bar {
            Bar::Unseen(why) | Bar::Early(why) => why,
            Bar::Unfit | Bar::Judged(_) => "",
        };
        let reasons = match bar {
            Bar::Unseen("") => Vec::new(),
            Bar::Unseen(why) | Bar::Early(why) => vec![why],
            Bar::Unfit => vec!["reference_not_substitutable"],
            Bar::Judged(why) => why,
        };
        self.owes(Receipt {
            tool,
            reasons,
            label,
            rise,
            ..receipt(UP, asked.method(), Verdict::Refused)
        });
        let told = self.told();
        let words = if refs.is_some() {
            SEALED
        } else {
            words(Some(told))
        };
        let id = id.clone();
        let owed = match refusal(asked, why) {
            Some(code) => {
                let known = (code == UNSUPPORTED).then(|| json!({"supported": KNOWN_VERSIONS}));
                Frame::failure_code(Some(id), code, words, known)
            }
            None => Frame::response(id, says(asked, words, true)),
        };
        assert_eq!(
            *told, owed,
            "a refusal reads as a failure, and tells nothing of a sealed outcome"
        );
    }

    /// The receipt of a line or batch element nobody could read.
    fn noise(&mut self, way: Direction) {
        self.owes(because("unreadable", receipt(way, None, Verdict::Dropped)));
    }

    /// Nothing is left over, and the firewall holds exactly what the step left it.
    fn finish(self) {
        let slots = self.slots();
        let (fx, now, all) = (self.fx, self.now, self.accounts);
        assert_eq!(
            (self.receipts, self.to_client, self.to_server),
            (fx.receipts.len(), fx.to_client.len(), fx.to_server.len()),
            "the step's messages account for every receipt and every frame to either side"
        );
        let held = |ids: &[(RequestId, i64)]| -> BTreeMap<i64, RequestId> {
            ids.iter().map(|(id, fw)| (*fw, id.clone())).collect()
        };
        let forwarded = all.forwarded.iter();
        assert_eq!(
            held(&now.forwarded),
            forwarded.map(|(fw, sent)| (*fw, sent.id.clone())).collect(),
            "exactly the client requests sent and not ended await the server"
        );
        let relayed = all.relayed.iter();
        assert_eq!(
            held(&now.relayed),
            relayed.map(|(fw, (id, _))| (*fw, id.clone())).collect(),
            "exactly the server requests relayed and not ended await the client"
        );
        let deferred = all.deferred.iter();
        assert!(
            now.deferred.iter().eq(deferred.map(|(id, _)| id)),
            "calls held for the roster stay in order: {:?}",
            now.deferred
        );
        assert_eq!(
            (now.fresh, now.refreshing),
            (
                all.roster.fresh,
                all.roster.refresh.as_ref().map(|refresh| refresh.fw)
            ),
            "the roster is current, stale, or refreshed by one request, as the step leaves it"
        );
        let limits = self.policy.limits();
        assert_eq!(
            (now.sealed, now.cursors),
            (
                all.seals.len().min(limits.den_entries),
                all.cursors.len().min(MAX_CURSORS)
            ),
            "the den and the cursor table hold all they were given, up to their capacity"
        );
        assert!(
            now.releasing.is_empty(),
            "a policy that releases no call asks no human"
        );
        assert!(
            now.tasks
                .iter()
                .eq(all.tasks.iter().map(|task| &task.known)),
            "tasks are tracked from when they are made until they are over: {:?}, not {:?}",
            now.tasks,
            all.tasks.iter().map(|task| &task.known).collect::<Vec<_>>()
        );
        assert_eq!(
            now.task_slots, slots,
            "a slot is held by each task not over, and each call that may make one"
        );
    }
}

/// What the client says.
impl<'f> Walk<'_, 'f> {
    fn client(&mut self, message: Result<Frame, Garbled>) {
        let frame = match message {
            Ok(frame) => frame,
            Err(garbled) => return self.unreadable(garbled),
        };
        match frame.kind().clone() {
            FrameKind::Request { id, method } => self.request(id, &method, frame),
            FrameKind::Notification { method } => self.notification(&method, &frame),
            FrameKind::Response { id } | FrameKind::Failure { id: Some(id) } => {
                self.answer(&id, frame);
            }
            FrameKind::Failure { id: None } => self.owes(receipt(UP, None, Verdict::Dropped)),
        }
    }

    fn request(&mut self, id: RequestId, method: &str, asked: Frame) {
        let all = &*self.accounts;
        // A call waits while the roster is stale or others wait.
        let waits = method == CALL
            && !matches!(tool(&asked), Some(UNSEAL_TOOL | SPOOR_TOOL))
            && (!all.roster.fresh || !all.deferred.is_empty());
        let held = all.holds(&id) || self.local.iter().any(|(held, _)| *held == id);
        let taken = if held {
            Err(Bar::Unseen("duplicate_id"))
        } else {
            self.admits(method, &asked, waits)
        };
        if let Err(bar) = taken {
            return self.refuses(&id, &asked, bar);
        }
        // An operation on a task the server does not hold waits for the line to end.
        let all = &mut *self.accounts;
        if let Some(task) = all.task(&asked).map(|at| &mut all.tasks[at]) {
            task.stopping |= method == "tasks/cancel";
            if task.known.server_id.is_none() {
                return self.local.push((id, asked));
            }
        }
        let context = metadata(&asked, None).filter(|meta| meta.get(VERSION).is_some());
        let context = context.filter(|_| method != "initialize");
        if waits {
            let roster = &mut self.accounts.roster;
            roster.context = context.or(roster.context.take());
            if !roster.fresh && roster.refresh.is_none() {
                self.refreshes(false);
            }
            self.accounts.deferred.push_back((id, asked));
        } else {
            let minted = self.accounts.minted;
            self.decides(id, method, asked);
            // One refused takes no id.
            if self.accounts.minted > minted {
                let roster = &mut self.accounts.roster;
                roster.context = context.or(roster.context.take());
            }
        }
    }

    /// Whether the firewall takes a request up, and sets aside what it copies out for it. A call that
    /// `waits` is measured before it is held.
    fn admits(&mut self, method: &str, asked: &Frame, waits: bool) -> Result<(), Bar> {
        let all = &*self.accounts;
        let held = all.forwarded.len() + all.deferred.len();
        let held = held + self.local.len();
        if held >= self.policy.limits().max_pending {
            return Err(Bar::Unseen("pending_full"));
        }
        let version = param(asked, "_meta").and_then(|meta| meta.get(VERSION)?.as_str());
        let chosen = param(asked, "protocolVersion").and_then(Value::as_str);
        let relayed = |version| KNOWN_VERSIONS.contains(&version);
        if !version.is_none_or(relayed) || method == "initialize" && !chosen.is_some_and(relayed) {
            return Err(Bar::Unseen("unsupported_version"));
        }
        match method {
            CALL => self.admits_call(asked, waits),
            "initialize" | "server/discover" | "ping" => Ok(()),
            "resources/read" if !is_safe_resource_uri(param(asked, "uri")) => {
                Err(Bar::Unseen("invalid_resource_uri"))
            }
            _ if EGRESS.contains(&method) => Ok(()),
            _ if LISTS.contains(&method) => {
                let Some(cursor) = param(asked, "cursor") else {
                    return Ok(());
                };
                self.expands(1)?;
                let kept = self.accounts.kept(cursor);
                kept.map(drop).ok_or(Bar::Unseen("unknown_cursor"))
            }
            _ if !self.policy.tasks() => Err(Bar::Unseen("method_not_relayed")),
            "tasks/list" => {
                self.expands(1)?;
                // No target tracks enough tasks to page through.
                match param(asked, "cursor") {
                    None | Some(Value::Null) => Ok(()),
                    Some(_) => Err(Bar::Unseen("unknown_cursor")),
                }
            }
            _ if TASK_OPS.contains(&method) => self.admits_op(method, asked),
            _ => Err(Bar::Unseen("method_not_relayed")),
        }
    }

    fn admits_call(&mut self, asked: &Frame, waits: bool) -> Result<(), Bar> {
        let name = tool(asked).ok_or(Bar::Unseen(""))?;
        let standing = self.accounts.roster.known.standing(name);
        if name == SPOOR_TOOL {
            return self.expands(1);
        }
        if name == UNSEAL_TOOL {
            self.expands(1)?;
            let known = self.references(asked);
            return known.map(drop).ok_or(Bar::Early("unknown_reference"));
        }
        if let Some(Standing::Quarantined(quarantine)) = standing {
            return Err(Bar::Unseen(quarantine.as_str()));
        }
        let named = named(asked).len();
        self.expands(named)?;
        let task = param(asked, "task").filter(|_| self.policy.tasks());
        if task.is_some_and(|task| sanitize_task_param(task).is_err()) {
            return Err(Bar::Early("invalid_task"));
        }
        if waits && !is_valid_tool_name(name) {
            return Err(Bar::Unseen("not_listed"));
        }
        // `MAX_HELD` keeps all of them within the bytes set aside for held calls.
        let room = self.policy.grant().tool_policy.max_arg_bytes + named * MAX_SEAL_REF_BYTES;
        if waits && parts(asked).to_string().len() > room {
            return Err(Bar::Early("policy.arguments_too_large"));
        }
        Ok(())
    }

    fn admits_op(&self, method: &str, asked: &Frame) -> Result<(), Bar> {
        let (all, unknown) = (&*self.accounts, Bar::Early("unknown_task"));
        let task = all.task(asked).ok_or(unknown)?;
        if all.tasks[task].known.retired {
            return Err(Bar::Early("unknown_task"));
        }
        let sent = all.forwarded.values().map(|sent| &sent.asked);
        let mut under = sent.chain(self.local.iter().map(|(_, asked)| asked));
        let on = |asked: &Frame| all.task(asked) == Some(task);
        if method == "tasks/result" {
            if under.any(on) {
                return Err(Bar::Early("task_operation_pending"));
            }
        } else if under.any(|asked| on(asked) && asked.method() == Some("tasks/result")) {
            return Err(Bar::Early("task_result_pending"));
        }
        Ok(())
    }

    /// Sets aside `count` stored items to copy out, of those one line or one drain may.
    fn expands(&mut self, count: usize) -> Result<(), Bar> {
        if self.copied + count > MAX_EXPANSIONS_PER_LINE as usize {
            return Err(Bar::Early("expansion_limit"));
        }
        self.copied += count;
        Ok(())
    }

    /// Accounts for the decision on a request taken up: the firewall answers it, sends it on, or
    /// refuses it.
    fn decides(&mut self, id: RequestId, method: &str, asked: Frame) {
        let trail = self.trail.current();
        let owed = receipt(UP, Some(method), Verdict::Forwarded);
        let owed = match method {
            CALL => match tool(&asked) {
                Some(UNSEAL_TOOL | SPOOR_TOOL) => return self.replies(id, &asked),
                _ => return self.calls(id, asked),
            },
            "tasks/list" => return self.lists_tasks(id),
            _ if TASK_OPS.contains(&method) => {
                let tool = self.recorded(&asked);
                let task = self.accounts.task(&asked).expect("admitted for its task");
                self.owes(Receipt { tool, ..owed });
                json!({"taskId": self.accounts.tasks[task].known.server_id})
            }
            _ if EGRESS.contains(&method) => {
                let said = asked.params().filter(|params| params.is_object());
                let said = without(said, &["_meta", "task"]);
                let accepts = self.policy.server_profile().accepts;
                let (why, left) = self.judges(method, &said, trail, &accepts);
                let Some(said) = left.filter(|_| why.is_empty()) else {
                    return self.refuses(&id, &asked, Bar::Judged(why));
                };
                self.owes(Receipt {
                    label: Some(trail),
                    ..owed
                });
                said
            }
            _ => {
                self.owes(owed);
                let cursor = param(&asked, "cursor").filter(|_| LISTS.contains(&method));
                cursor.map_or_else(
                    || json!({}),
                    |cursor| json!({"cursor": self.accounts.kept(cursor)}),
                )
            }
        };
        self.forwards(id, asked, owed);
    }

    /// Answers a call of one of the firewall's own tools.
    fn replies(&mut self, id: RequestId, asked: &Frame) {
        let owed = Receipt {
            tool: self.recorded(asked),
            ..receipt(UP, Some(CALL), Verdict::Answered)
        };
        let shown = if tool(asked) == Some(UNSEAL_TOOL) {
            let label = self.references(asked);
            self.raises(label.expect("admitted for an outcome the den holds"), owed);
            self.reveals(asked)
        } else {
            self.owes(owed);
            self.tallies(asked)
        };
        self.tells(&Frame::response(id, shown));
    }

    /// Accounts for a call taken up while the roster is current.
    fn calls(&mut self, id: RequestId, asked: Frame) {
        match self.clears(&asked) {
            Ok((why, Some(said))) if why.is_empty() => {
                let refs = self
                    .references(&asked)
                    .filter(|_| !named(&asked).is_empty());
                let owed = receipt(UP, Some(CALL), Verdict::Forwarded);
                self.passes_call(id, asked, refs, said, owed);
            }
            Ok((why, _)) => self.refuses(&id, &asked, Bar::Judged(why)),
            Err(bar) => self.refuses(&id, &asked, bar),
        }
    }

    /// Accounts for sending a call on with `said`, which carries the outcomes labelled `refs`.
    fn passes_call(
        &mut self,
        id: RequestId,
        asked: Frame,
        refs: Option<Spoor>,
        said: Value,
        mut owed: Receipt,
    ) {
        let trail = self.trail.current();
        let tool = tool(&asked).unwrap_or_default();
        if let Some(refs) = refs {
            if self.policy.tool(tool).echoes_arguments {
                self.accounts.echoed = Some(self.accounts.echoed().join(refs));
            } else {
                owed.vouches.push("echoes_arguments=false");
            }
        }
        self.owes(Receipt {
            tool: plain(tool),
            label: Some(trail.join(refs.unwrap_or(Spoor::PRISTINE))),
            ..owed
        });
        self.forwards(id, asked, said);
    }

    /// What a call would pass on, with the outcomes it names in place, and why it may not, if so.
    fn clears(&self, asked: &Frame) -> Result<Judgement, Bar> {
        let name = tool(asked).expect("admitted by its name");
        let roster = &self.accounts.roster;
        if !roster.admits(name) {
            return Err(Bar::Unseen(match roster.known.standing(name) {
                Some(Standing::Quarantined(quarantine)) => quarantine.as_str(),
                _ => "not_listed",
            }));
        }
        let task = param(asked, "task").filter(|_| self.policy.tasks());
        match (roster.known.task_support(name), task) {
            (Some(TaskSupport::Required), None) => return Err(Bar::Early("task_required")),
            (Some(TaskSupport::Forbidden), Some(_)) => return Err(Bar::Early("task_forbidden")),
            (_, Some(_)) if self.slots() >= self.policy.limits().max_tasks => {
                return Err(Bar::Early("task_limit"));
            }
            _ => {}
        }
        let refs = self
            .references(asked)
            .ok_or(Bar::Early("unknown_reference"))?;
        let mut said = parts(asked);
        let room = self.policy.grant().tool_policy.max_arg_bytes;
        let filled = self.fills(&mut said["arguments"]);
        filled.filter(|filled| *filled <= room).ok_or(Bar::Unfit)?;
        let label = self.trail.current().join(refs);
        let accepts = self.policy.tool(name).profile.accepts;
        let (why, mut left) = self.judges(name, &said, label, &accepts);
        if let Some(left) = &mut left {
            left["name"] = json!(name);
            if let Some(task) = task {
                left["task"] =
                    sanitize_task_param(task).expect("admitted with a task it may ask for");
            }
        }
        Ok((why, left))
    }

    /// Why `said` may not go to the sink `to` under `label`, if so, and what enforcement leaves of
    /// it, if that lets it go.
    fn judges(&self, to: &str, said: &Value, label: Spoor, accepts: &Clearance) -> Judgement {
        let policy = self.policy;
        let enforcer = PolicyEnforcer::new(policy.grant().clone(), policy.inspection().clone());
        let enforcer = enforcer.expect("the firewall built one of the same policy");
        let external = accepts.reach() == Reach::External;
        let said = said.to_string();
        // No target sets a budget of calls.
        let judged = enforcer.enforce_tool_call(to, &said, label.confidentiality(), external, 0);
        let mut why = Vec::new();
        if let Err(denial) = accepts.admit(label) {
            why.extend(denial.violations().map(flow_reason));
        }
        let left = match judged {
            Ok(permit) => {
                let (_, left, _) = permit.into_parts().0.into_parts();
                let left = strict::parse(left.as_bytes(), policy.limits().frame.json);
                Some(left.expect("enforcement leaves the JSON it was given"))
            }
            Err(rejection) => {
                why.extend(rejection.decision.violations().iter().map(grant_reason));
                why.extend(
                    rejection
                        .security
                        .findings
                        .iter()
                        .map(|found| found.rule_id),
                );
                None
            }
        };
        (why, left)
    }

    /// Puts the text of each outcome `value` names in its place, and returns how much that was, if
    /// all of them are text.
    fn fills(&self, value: &mut Value) -> Option<usize> {
        match value {
            Value::String(text) if SealRef::parse(text).is_some() => {
                let (_, sealed) = self.accounts.issued(text)?;
                let Word::Result(said) = &sealed.outcome else {
                    return None;
                };
                *text = all_text(said)?;
                Some(text.len())
            }
            Value::Array(items) => items.iter_mut().map(|item| self.fills(item)).sum(),
            Value::Object(map) => map.values_mut().map(|item| self.fills(item)).sum(),
            _ => Some(0),
        }
    }

    /// How many outcomes the den let go of, the oldest first.
    fn gone(&self) -> usize {
        let sealed = self.accounts.seals.len();
        sealed.saturating_sub(self.policy.limits().den_entries)
    }

    /// The join of the labels of the sealed outcomes a request names, unless the den does not hold
    /// one of them.
    fn references(&self, asked: &Frame) -> Option<Spoor> {
        named(asked)
            .iter()
            .try_fold(Spoor::PRISTINE, |joined, reference| {
                let (serial, sealed) = self.accounts.issued(reference)?;
                (serial >= self.gone()).then(|| joined.join(sealed.label))
            })
    }

    /// The tool the receipt of a request names: one of the firewall's own or one review admitted, or a
    /// task's.
    fn recorded(&self, asked: &Frame) -> Option<String> {
        let all = &*self.accounts;
        if let Some(task) = all.task(asked) {
            return plain(&all.tasks[task].known.tool);
        }
        let name = tool(asked)?;
        let standing = all.roster.known.standing(name);
        let known = matches!(standing, Some(Standing::Admitted { .. }));
        plain(name).filter(|_| known || matches!(name, UNSEAL_TOOL | SPOOR_TOOL))
    }

    /// What an unseal shows of the outcome it names.
    fn reveals(&self, asked: &Frame) -> Value {
        let sealed = named(asked)
            .first()
            .and_then(|named| self.accounts.issued(named));
        let (_, sealed) = sealed.expect("admitted for an outcome the den holds");
        let words = match &sealed.outcome {
            Word::Result(said) => {
                // The den holds it as text.
                let json = self.policy.limits().frame.json;
                let said = strict::parse(said.to_string().as_bytes(), json);
                let mut said = without(said.ok().as_ref(), &["resultType"]);
                if modern(asked) && said.is_object() {
                    said["resultType"] = json!("complete");
                }
                return said;
            }
            Word::Error(error) => {
                let message = error["message"].as_str().unwrap_or_default();
                format!("The sealed call failed: {message}")
            }
            Word::Unread => {
                "The sealed result was withheld: inspection blocked its content, or it asked for \
                             input, which sealed calls cannot relay."
                    .to_owned()
            }
            Word::Large => "The sealed result was too large for wolfgang-mcp to keep.".to_owned(),
        };
        says(asked, &words, true)
    }

    /// What the spoor report says. No target's den outgrows a report.
    fn tallies(&self, asked: &Frame) -> Value {
        let (all, sources) = (&*self.accounts, self.policy.sources());
        let sealed = all.seals.iter().enumerate().skip(self.gone());
        let sealed = sealed.map(|(serial, sealed)| {
            let declared = self.policy.tool(&sealed.tool).profile.emits;
            json!({"ref": format!("spoor:{NONCE:016x}:{serial}"), "tool": sealed.tool, "declared": label_json(declared, sources)})
        });
        let sealed: Vec<Value> = sealed.collect();
        let total = sealed.len();
        let tasks = all.tasks.iter().filter(|task| !task.known.retired).count();
        let report = json!({
            "spoor": label_json(self.trail.current(), sources),
            "sealed": sealed,
            "sealed_total": total,
            "tasks_total": tasks,
        });
        let mut told = says(asked, &report.to_string(), false);
        told["structuredContent"] = report;
        told
    }

    /// Accounts for sending a request on under a firewall id: what it asks is `owed`, and its metadata
    /// is the client's as far as the protocol defines it.
    fn forwards(&mut self, id: RequestId, asked: Frame, mut owed: Value) {
        let method = asked.method().unwrap_or_default().to_owned();
        let context = if method == CALL {
            self.trail.current()
        } else {
            Spoor::PRISTINE
        };
        let changes = self.accounts.roster.changes;
        let request = Sent {
            id,
            asked,
            context,
            changes,
        };
        let (_, _, seals) = self.source(&request);
        let fw = self.mint();
        if method == "initialize" {
            let offers = param(&request.asked, "capabilities");
            owed = json!({
                "protocolVersion": param(&request.asked, "protocolVersion"),
                "capabilities": client_offers(offers),
                "clientInfo": relayed_as("wolfgang-mcp"),
            });
        } else if let Some(meta) = metadata(&request.asked, (!seals).then_some(fw)) {
            owed["_meta"] = meta;
        }
        assert_eq!(
            *self.sent(),
            Frame::request(RequestId::Integer(fw), &method, owed),
            "a request goes on for what the client named, as enforcement leaves it, and nothing else"
        );
        self.accounts.forwarded.insert(fw, request);
    }

    /// Accounts for the calls, at most `most`, that leave the front of the queue: those whose sealed
    /// outcomes one step may copy out.
    fn drains(&mut self, most: usize) {
        for _ in 0..most {
            let front = self
                .accounts
                .deferred
                .front()
                .filter(|_| self.accounts.roster.fresh);
            let Some(named) = front.map(|(_, asked)| named(asked).len()) else {
                break;
            };
            if self.expands(named).is_err() {
                break;
            }
            let (id, asked) = self.accounts.deferred.pop_front().expect("seen above");
            self.calls(id, asked);
        }
    }

    fn notification(&mut self, method: &str, frame: &Frame) {
        let verdict = match method {
            "notifications/initialized" | "notifications/roots/list_changed" => {
                self.passes(&Frame::notification(method, json!({})));
                Verdict::Forwarded
            }
            CANCEL => self.cancel(frame),
            _ => Verdict::Dropped,
        };
        self.owes(receipt(UP, Some(method), verdict));
    }

    /// A cancel ends the one entry its id names, wherever it is held.
    fn cancel(&mut self, frame: &Frame) -> Verdict {
        let Some(target) = target(frame) else {
            return Verdict::Dropped;
        };
        let mut forwarded = self.accounts.forwarded.iter();
        if let Some(fw) = forwarded.find_map(|(fw, sent)| (sent.id == target).then_some(*fw)) {
            let ended = self.accounts.forwarded.remove(&fw);
            self.passes(&cancels(fw));
            if let Some(task) = ended.and_then(|sent| self.accounts.task(&sent.asked)) {
                self.accounts.reap(task);
            }
            return Verdict::Forwarded;
        }
        let waiting = self.accounts.deferred.len() + self.local.len();
        self.accounts.deferred.retain(|(id, _)| *id != target);
        self.local.retain(|(id, _)| *id != target);
        if self.accounts.deferred.len() + self.local.len() < waiting {
            Verdict::Answered
        } else {
            Verdict::Dropped
        }
    }

    /// An answer settles the request of the server's its id names if that was awaiting the client
    /// when the line began, and nothing otherwise. It goes on like any other egress.
    fn answer(&mut self, id: &RequestId, frame: Frame) {
        let fw = self.outstanding(id);
        let asked = fw.and_then(|fw| self.accounts.relayed.remove(&fw));
        let Some((id, method)) = asked else {
            return self.owes(receipt(UP, None, Verdict::Dropped));
        };
        let Some(said) = frame.result() else {
            self.owes(receipt(UP, Some(&method), Verdict::Answered));
            let words = "declined by the client";
            return self.passes(&Frame::failure(Some(id), RpcErrorCode::Refused, words));
        };
        let label = self.trail.current();
        let accepts = self.policy.server_profile().accepts;
        let (reasons, left) = if said.get("task").is_some() || result_type(said).is_none() {
            (vec!["task"], None)
        } else {
            self.judges(&method, said, label, &accepts)
        };
        let words = "the client's answer was refused by wolfgang-mcp";
        let (verdict, owed) = match left.filter(|_| reasons.is_empty()) {
            Some(said) => (Verdict::Forwarded, Frame::response(id, said)),
            None => {
                let owed = Frame::failure(Some(id), RpcErrorCode::Refused, words);
                (Verdict::Refused, owed)
            }
        };
        self.owes(Receipt {
            label: Some(label),
            reasons,
            ..receipt(UP, Some(&method), verdict)
        });
        self.passes(&owed);
    }

    /// The firewall id an answer names, if it was minted before the line began.
    fn outstanding(&self, id: &RequestId) -> Option<i64> {
        match id {
            RequestId::Integer(fw) => Some(*fw).filter(|fw| *fw <= self.cutoff),
            RequestId::Text(_) => None,
        }
    }

    /// Settles what a line the firewall could not read evidently carried.
    fn unreadable(&mut self, (salvaged, code, words): Garbled) {
        self.noise(UP);
        let unasked = |id| Frame::failure(id, code, &words);
        if salvaged.envelopes.is_empty() && !salvaged.unseen {
            self.tells(&unasked(None));
        }
        let mut sweep = salvaged.unseen;
        for envelope in salvaged.envelopes {
            match (envelope.shape, envelope.id) {
                (Shape::Answer, IdEvidence::Known(id)) => self.unanswered(&id),
                (Shape::Answer, _) => sweep = true,
                (Shape::Unknown, IdEvidence::Known(id)) if !envelope.complete => {
                    // Cut off, it may answer or ask under its id. Refusing it while that id is
                    // held would answer the held request twice.
                    let live = self.accounts.holds(&id);
                    self.unanswered(&id);
                    if !live {
                        self.tells(&unasked(Some(id)));
                    }
                }
                (shape, id) => {
                    sweep |= shape == Shape::Unknown && !envelope.complete;
                    self.tells(&unasked(id.known()));
                }
            }
        }
        if sweep {
            let awaiting: BTreeSet<i64> = self.accounts.relayed.keys().copied().collect();
            for fw in awaiting {
                self.unanswered(&RequestId::Integer(fw));
            }
        }
    }

    /// Refuses what an unreadable answer named, if that still awaits the client.
    fn unanswered(&mut self, id: &RequestId) {
        let Some(fw) = self.outstanding(id) else {
            return;
        };
        if let Some((id, method)) = self.accounts.relayed.remove(&fw) {
            let owed = receipt(UP, Some(&method), Verdict::Refused);
            self.owes(because("unreadable", owed));
            let words = "the client's answer could not be read";
            self.passes(&Frame::failure(Some(id), RpcErrorCode::Refused, words));
        }
    }
}

/// What the server says.
impl<'f> Walk<'_, 'f> {
    fn server(&mut self, message: Result<Frame, Garbled>) {
        let frame = match message {
            Ok(frame) => frame,
            Err((salvaged, ..)) => return self.garbles(salvaged),
        };
        match frame.kind().clone() {
            FrameKind::Request { id, method } => self.asks(id, &method, &frame),
            FrameKind::Notification { method } => self.notes(&method, &frame),
            FrameKind::Response { id } => {
                let result = frame.result().cloned().unwrap_or_default();
                self.answers(&id, &Word::Result(result));
            }
            FrameKind::Failure { id: Some(id) } => {
                let error = frame.error().cloned().unwrap_or_default();
                self.answers(&id, &Word::Error(error));
            }
            FrameKind::Failure { id: None } => self.owes(receipt(DOWN, None, Verdict::Dropped)),
        }
    }

    /// A request is answered at once, or relayed under a firewall id as the server put it.
    fn asks(&mut self, id: RequestId, method: &str, frame: &Frame) {
        if method == "ping" {
            self.owes(receipt(DOWN, Some(method), Verdict::Answered));
            return self.passes(&Frame::response(id, json!({})));
        }
        if let Some((why, code)) = self.bars(&id, method, frame) {
            self.owes(because(why, receipt(DOWN, Some(method), Verdict::Refused)));
            let words = words(self.fx.to_server.get(self.to_server));
            return self.passes(&Frame::failure(Some(id), code, words));
        }
        let open = method == "roots/list";
        let (said, seen) = if open {
            (json!({}), Observation::default())
        } else {
            self.inspected(frame.params(), &["_meta", "task"])
        };
        // It may repeat what a sealed outcome underway says.
        let mut label = self.policy.server_profile().emits;
        label = label.join(self.accounts.echoed()).join(seen.label());
        for sent in self.accounts.forwarded.values() {
            let (_, floor, seals) = self.source(sent);
            label = if seals { label.join(floor) } else { label };
        }
        for (at, task) in self.accounts.tasks.iter().enumerate() {
            if task.known.seals && (!task.known.retired || self.accounts.busy(at)) {
                label = label.join(task.floor(self.policy));
            }
        }
        let mut owed = found(&seen, receipt(DOWN, Some(method), Verdict::Forwarded));
        if seen.blocked {
            owed.verdict = Verdict::Withheld;
            owed.label = Some(label);
            self.owes(owed);
            let words = "withheld by wolfgang-mcp inspection";
            return self.passes(&Frame::failure(Some(id), RpcErrorCode::Refused, words));
        }
        if open {
            self.owes(owed);
        } else {
            self.raises(label, owed);
        }
        let fw = self.mint();
        self.tells(&Frame::request(RequestId::Integer(fw), method, said));
        self.accounts.relayed.insert(fw, (id, method.to_owned()));
    }

    /// Why a request of the server's is not relayed, whatever inspection finds in it.
    fn bars(
        &self,
        id: &RequestId,
        method: &str,
        frame: &Frame,
    ) -> Option<(&'static str, RpcErrorCode)> {
        let all = &*self.accounts;
        let live = all.relayed.len();
        let says = |key| param(frame, key).and_then(Value::as_str);
        let links = says("mode") == Some("url") || param(frame, "url").is_some();
        if all.relayed.values().any(|(live, _)| live == id) {
            Some(("duplicate_id", RpcErrorCode::InvalidRequest))
        } else if live >= self.policy.limits().max_pending {
            Some(("pending_full", RpcErrorCode::Refused))
        } else if !ASKED.contains(&method) {
            Some(("method_not_relayed", RpcErrorCode::MethodNotFound))
        } else if method == ASKED[1] && !matches!(says("includeContext"), None | Some("none")) {
            Some(("sampling_context", RpcErrorCode::Refused))
        } else if method == ASKED[2] && links {
            Some(("elicitation_url", RpcErrorCode::Refused))
        } else {
            None
        }
    }

    fn notes(&mut self, method: &str, frame: &Frame) {
        let verdict = match method {
            PROGRESS => return self.progresses(frame),
            REPORT if self.policy.tasks() => return self.reports(frame),
            CANCEL => self.withdraws(frame),
            _ if CHANGES.contains(&method) => {
                // The client is told, and the roster refreshed, before the receipt is left.
                self.tells(&Frame::notification(method, json!({})));
                if method == TOOLS_CHANGED {
                    self.changed();
                }
                Verdict::Forwarded
            }
            _ => Verdict::Dropped,
        };
        self.owes(receipt(DOWN, Some(method), verdict));
    }

    /// The server withdraws the request it made under the id named, on this line or before.
    fn withdraws(&mut self, frame: &Frame) -> Verdict {
        let target = target(frame);
        let mut relayed = self.accounts.relayed.iter();
        let named = relayed.find_map(|(fw, (id, _))| (Some(id) == target.as_ref()).then_some(*fw));
        let Some(fw) = named else {
            return Verdict::Dropped;
        };
        self.accounts.relayed.remove(&fw);
        self.tells(&cancels(fw));
        Verdict::Forwarded
    }

    /// Progress on a request in flight that asked for it is relayed under that request's own
    /// token, labelled as its answer would be, unless its outcome is sealed.
    fn progresses(&mut self, frame: &Frame) {
        let fw = param(frame, "progressToken").and_then(Value::as_i64);
        let fw = fw.filter(|fw| *fw <= self.cutoff);
        let sent = fw.and_then(|fw| self.accounts.forwarded.get(&fw));
        let known = sent.and_then(|sent| {
            let (_, floor, seals) = self.source(sent);
            let token = token(&sent.asked).filter(|_| !seals);
            Some((token?.clone(), floor))
        });
        let Some((token, floor)) = known else {
            return self.owes(receipt(DOWN, Some(PROGRESS), Verdict::Dropped));
        };
        let mut numbers = json!({});
        for key in ["progress", "total"] {
            if let Some(number) = param(frame, key).filter(|value| value.is_number()) {
                numbers[key] = number.clone();
            }
        }
        let (mut said, seen) = self.inspected(Some(&numbers), &[]);
        said["progressToken"] = token;
        let owed = receipt(DOWN, Some(PROGRESS), Verdict::Forwarded);
        self.raises(floor.join(seen.label()), owed);
        self.tells(&Frame::notification(PROGRESS, said));
    }

    /// An answer ends the request its id names, if that awaited one when the line began.
    fn answers(&mut self, id: &RequestId, word: &Word) {
        let fw = self.outstanding(id);
        let refresh = &mut self.accounts.roster.refresh;
        if let Some(refresh) = refresh.take_if(|refresh| Some(refresh.fw) == fw) {
            return self.turned(refresh, word);
        }
        match fw.and_then(|fw| self.accounts.forwarded.remove(&fw)) {
            Some(sent) => self.ends(&sent, word),
            None => self.owes(receipt(DOWN, None, Verdict::Dropped)),
        }
    }

    /// Settles what a line the firewall could not read evidently carried: a request is refused, and
    /// what it may have answered is ended, the refresh first.
    fn garbles(&mut self, salvaged: Salvage) {
        self.noise(DOWN);
        let (mut named, mut sweep) = (Vec::new(), salvaged.unseen);
        for envelope in salvaged.envelopes {
            // Cut off before it showed what it was, it may answer or ask. Refusing it under an id
            // the server has in flight would answer that request twice.
            let cut = envelope.shape == Shape::Unknown && !envelope.complete;
            let id = envelope.id.known();
            if let Some(id) = &id {
                let asked = envelope.shape == Shape::Request;
                if asked {
                    self.owes(because("unreadable", receipt(DOWN, None, Verdict::Refused)));
                }
                let live = |(live, _): &(RequestId, String)| live == id;
                if asked || cut && !self.accounts.relayed.values().any(live) {
                    let (id, words) = (id.clone(), "wolfgang-mcp could not read this request");
                    self.passes(&Frame::failure(
                        Some(id),
                        RpcErrorCode::InvalidRequest,
                        words,
                    ));
                }
            }
            if cut || envelope.shape == Shape::Answer {
                sweep |= id.is_none();
                named.extend(id.and_then(|id| self.outstanding(&id)));
            }
        }
        // It may answer any asked before the line, those it named included, and they end in the
        // order they were sent.
        let asked = ..=self.cutoff;
        let refresh = &mut self.accounts.roster.refresh;
        let hit = |fw: &i64| asked.contains(fw) && (sweep || named.contains(fw));
        if refresh.take_if(|refresh| hit(&refresh.fw)).is_some() {
            self.fails(vec!["unreadable"], "tools_refresh_failed");
        }
        if sweep {
            named = self
                .accounts
                .forwarded
                .range(asked)
                .map(|(fw, _)| *fw)
                .collect();
        }
        for fw in named {
            if let Some(sent) = self.accounts.forwarded.remove(&fw) {
                self.ends(&sent, &Word::Unread);
            }
        }
    }

    /// Whose word answers `sent`: its tool, if one does; the label of whatever that says, before
    /// inspection; and whether it is sealed.
    fn source(&self, sent: &Sent) -> (Option<String>, Spoor, bool) {
        let (all, policy) = (&*self.accounts, self.policy);
        if let Some(task) = all.task(&sent.asked).map(|at| &all.tasks[at]) {
            let floor = task.floor(policy).join(all.echoed());
            return (Some(task.known.tool.clone()), floor, task.known.seals);
        }
        let name = tool(&sent.asked);
        let (emits, seals) = match name.map(|name| policy.tool(name)) {
            Some(tool) => (tool.profile.emits, tool.results == ResultMode::Seal),
            None => (policy.server_profile().emits, false),
        };
        let floor = emits.join(sent.context).join(all.echoed());
        (name.map(str::to_owned), floor, seals)
    }

    /// What the client may read of `said`, without the members `dropped`, and what inspection
    /// found in it.
    fn inspected(&self, said: Option<&Value>, dropped: &[&str]) -> (Value, Observation) {
        let mut said = without(said, dropped);
        let seen = inspect(&mut said, self.policy.inspection());
        (said, seen)
    }

    /// Accounts for what the client is told of its request `sent`, which the server's `word` ended:
    /// that word as inspection leaves it, a failure, or the reference it is sealed under.
    fn ends(&mut self, sent: &Sent, word: &Word) {
        let method = sent.asked.method().unwrap_or_default();
        let owed = receipt(DOWN, Some(method), Verdict::Forwarded);
        match (method, word) {
            ("ping", Word::Result(_) | Word::Error(_)) => {
                self.owes(owed);
                let (id, words) = (sent.id.clone(), "ping failed");
                return self.tells(&match word {
                    Word::Result(_) => Frame::response(id, json!({})),
                    _ => Frame::failure(Some(id), RpcErrorCode::InternalError, words),
                });
            }
            ("initialize" | "server/discover", Word::Result(said)) => {
                return self.greets(sent, said);
            }
            ("tools/list", Word::Result(said)) => return self.lists(sent, said),
            _ => {}
        }
        let (name, floor, seals) = self.source(sent);
        let pages = LISTS.contains(&method) || EGRESS.contains(&method);
        let (said, seen) = match word {
            Word::Result(said) if pages => self.inspected(Some(said), &["_meta", "nextCursor"]),
            Word::Result(said) => self.inspected(Some(said), &["_meta"]),
            Word::Error(error) => {
                let said = json!({"code": error["code"].as_i64(), "message": error["message"]});
                self.inspected(Some(&said), &[])
            }
            Word::Unread | Word::Large => (Value::Null, Observation::default()),
        };
        let mut owed = found(&seen, owed);
        owed.tool = name.as_deref().and_then(plain);
        if matches!(word, Word::Unread) {
            owed.reasons.push("unreadable");
        }
        let label = floor.join(seen.label());
        let makes = matches!(word, Word::Result(said) if said.get("task").is_some());
        if self.asks_task(&sent.asked) && (seals || makes) {
            return self.creates(sent, word, (said, seen.blocked), label, owed);
        }
        let task = self.accounts.task(&sent.asked);
        if let Some(task) = task.filter(|_| method != "tasks/result") {
            return self.polls(task, sent, word, (said, seen.blocked), label, owed);
        }
        // Its result is the last of a task.
        let task = task.map(|task| self.accounts.tasks.remove(task));
        let hidden = seen.blocked || task.as_ref().is_some_and(|task| task.hidden);
        if seals {
            // One unread is recorded as withheld, but told as any other.
            let unread = matches!(word, Word::Unread);
            let unread = unread && task.is_none();
            owed.verdict = if unread {
                Verdict::Withheld
            } else {
                Verdict::Sealed
            };
            owed.label = Some(label);
            self.owes(owed);
            let tool = name.unwrap_or_default();
            let outcome = self.keeps(&tool, kept(word, said, hidden), self.room());
            return self.seal(
                &sent.id,
                &sent.asked,
                Sealed {
                    tool,
                    label,
                    outcome,
                },
            );
        }
        let (verdict, mut told) = relays(sent, word, &said, hidden);
        owed.verdict = verdict;
        if let Word::Result(result) = word
            && pages
            && verdict == Verdict::Forwarded
        {
            let mut said = said;
            if let Some(cursor) = self.mints(result, &mut owed) {
                said["nextCursor"] = cursor;
            }
            told = Frame::response(sent.id.clone(), said);
        }
        self.raises(label, owed);
        self.tells(&told);
    }

    /// The bytes the den allows an outcome.
    fn room(&self) -> usize {
        let limits = self.policy.limits();
        (limits.den_bytes / limits.den_entries.max(1)).max(MIN_ENTRY_BYTES)
    }

    /// What is kept of the outcome of `tool` where `room` bytes are allowed for it.
    fn keeps(&self, tool: &str, outcome: Word, room: usize) -> Word {
        let bytes = match &outcome {
            Word::Result(said) => {
                said.to_string().len() + all_text(said).map_or(0, |text| text.len())
            }
            Word::Error(error) => error.to_string().len(),
            Word::Unread | Word::Large => 0,
        };
        let fits = bytes + tool.len() + ENTRY_OVERHEAD <= room;
        if fits { outcome } else { Word::Large }
    }

    /// Records an outcome under the next den serial. The client is handed that reference and nothing
    /// of how the outcome ended.
    fn seal(&mut self, id: &RequestId, asked: &Frame, sealed: Sealed) {
        let tool = &sealed.tool;
        let reference = format!("spoor:{NONCE:016x}:{}", self.accounts.seals.len());
        let declared = self.policy.tool(tool).profile.emits;
        let declared = label_json(declared, self.policy.sources());
        let words = format!(
            "wolfgang-mcp sealed the result of {tool} as {reference} (declared spoor: {declared}). \
             Pass \"{reference}\" as a string argument to another tool to use the content without \
             reading it, or call {UNSEAL_TOOL} with {{\"ref\": \"{reference}\"}} to read it."
        );
        self.tells(&Frame::response(id.clone(), says(asked, &words, false)));
        self.accounts.seals.push(sealed);
    }

    /// The firewall's own cursor for the server's in `page`, if that is short text. Any other ends the
    /// pages, and the receipt says so.
    fn mints(&mut self, page: &Value, owed: &mut Receipt) -> Option<Value> {
        let next = page.get("nextCursor")?;
        let Some(next) = next.as_str().filter(|next| next.len() <= MAX_CURSOR_BYTES) else {
            owed.reasons.push("cursor_dropped");
            return None;
        };
        self.accounts.cursors.push(next.to_owned());
        Some(json!(format!(
            "{CURSOR}{}",
            self.accounts.cursors.len() - 1
        )))
    }

    /// Accounts for the answer to a handshake: rebuilt from what the firewall knows, it carries no word
    /// of the server's, so it has no label.
    fn greets(&mut self, sent: &Sent, said: &Value) {
        let method = sent.asked.method().unwrap_or_default();
        let known = |version: &Value| {
            let version = version.as_str()?;
            KNOWN_VERSIONS.into_iter().find(|known| *known == version)
        };
        let mut owed = receipt(DOWN, Some(method), Verdict::Forwarded);
        let (told, words) = if method == "initialize" {
            let version = said.get("protocolVersion").and_then(known);
            self.accounts.version = version.or(self.accounts.version);
            let us = relayed_as(self.policy.server().as_str());
            let told = version.map(|version| json!({"protocolVersion": version, "serverInfo": us}));
            (
                told,
                "the server chose a protocol version wolfgang-mcp does not relay",
            )
        } else {
            let versions = said.get("supportedVersions").and_then(Value::as_array);
            let versions = versions.into_iter().flatten().filter_map(known);
            let versions: Vec<&str> = versions.collect();
            let some = !versions.is_empty() && result_type(said) == Some("complete");
            let mut told = json!({"resultType": "complete", "supportedVersions": versions});
            hints(said, &mut told);
            let words = "the server supports no protocol version wolfgang-mcp relays";
            (some.then_some(told), words)
        };
        let id = Some(sent.id.clone());
        let Some(mut told) = told else {
            owed.verdict = Verdict::Refused;
            self.owes(because("unsupported_version", owed));
            let known = json!({"supported": KNOWN_VERSIONS});
            return self.tells(&Frame::failure_code(id, UNSUPPORTED, words, Some(known)));
        };
        // No target pins the server's instructions.
        if said.get("instructions").is_some_and(Value::is_string) {
            owed = because("instructions_unpinned", owed);
        }
        self.owes(owed);
        told["capabilities"] = server_offers(said.get("capabilities"), self.policy.tasks());
        assert_eq!(
            *self.told(),
            Frame::response(sent.id.clone(), told),
            "a handshake is answered in the firewall's name, for versions it relays"
        );
    }

    /// Accounts for the answer to a client's own listing: the tools review admits, each as it leaves
    /// it, and with the first page the firewall's own two. Unless a refresh or a change since
    /// overrides it, one whole page is the roster, and any other leaves it stale.
    fn lists(&mut self, sent: &Sent, said: &Value) {
        let mut owed = receipt(DOWN, Some("tools/list"), Verdict::Forwarded);
        let floor = self
            .policy
            .server_profile()
            .emits
            .join(self.accounts.echoed());
        let first = param(&sent.asked, "cursor").is_none();
        let roster = &mut self.accounts.roster;
        let current = roster.refresh.is_none() && sent.changes == roster.changes;
        let review = page(said).map(|(tools, _)| roster.known.review(self.policy, tools));
        let whole = first && page(said).is_some_and(|(_, next)| next.is_none());
        if current {
            roster.fresh = whole;
        }
        let Some(review) = review else {
            owed.verdict = Verdict::Withheld;
            self.raises(floor, owed);
            let (id, words) = (sent.id.clone(), "withheld by wolfgang-mcp");
            return self.tells(&Frame::failure(Some(id), RpcErrorCode::Refused, words));
        };
        if current && whole {
            roster.listed = review.listed.iter().map(|tool| tool.name.clone()).collect();
        }
        let mut label = Spoor::PRISTINE;
        for tool in &review.listed {
            // One pinned says nothing the server could have been told.
            let floor = if tool.vouched { Spoor::PRISTINE } else { floor };
            label = label.join(floor).join(tool.label);
            owed.reasons.extend(&tool.rules);
        }
        let barred = review.quarantined.iter();
        owed.reasons
            .extend(barred.map(|(_, quarantine)| quarantine.as_str()));
        let mut tools: Vec<Value> = review
            .listed
            .into_iter()
            .map(|tool| tool.definition)
            .collect();
        let cursor = self.mints(said, &mut owed);
        if label == Spoor::PRISTINE {
            self.owes(owed);
        } else {
            self.raises(label, owed);
        }
        let frame = self.told();
        if first {
            let shown = frame
                .result()
                .and_then(|told| told.get("tools")?.as_array());
            let own = shown
                .and_then(|shown| shown.get(tools.len()..))
                .unwrap_or_default();
            let names = own
                .iter()
                .map(|tool| tool.get("name").and_then(Value::as_str));
            assert!(
                names.eq([Some(UNSEAL_TOOL), Some(SPOOR_TOOL)]),
                "the first page ends in the firewall's own tools: {frame:?}"
            );
            tools.extend_from_slice(own);
        }
        let mut told = json!({"tools": tools});
        if let Some(cursor) = cursor {
            told["nextCursor"] = cursor;
        }
        hints(said, &mut told);
        assert_eq!(
            *frame,
            Frame::response(sent.id.clone(), told),
            "a listing shows the tools review admits as it leaves them, and pages under the firewall's cursor"
        );
    }
}

/// The roster refresh and the calls held for it.
impl Walk<'_, '_> {
    /// Accounts for a refresh asked for: `again` if calls still wait on the last one or its pages
    /// went stale. It fails instead if that one has no restart left.
    fn refreshes(&mut self, again: bool) {
        let restarts = if again {
            self.accounts.roster.restarts + 1
        } else {
            0
        };
        if restarts > MAX_REFRESH_RESTARTS {
            return self.fails(vec!["tools_refresh_failed"], "tools_refresh_failed");
        }
        let roster = &mut self.accounts.roster;
        roster.restarts = restarts;
        if !again {
            roster.chains += 1;
            roster.asked_in = roster.context.clone();
        }
        let fw = self.asks_page(None);
        self.accounts.roster.refresh = Some(Refresh {
            fw,
            pages: 1,
            dirty: false,
            listed: BTreeSet::new(),
        });
    }

    /// The firewall's own request for a page of tools, from the server's `cursor` on.
    fn asks_page(&mut self, cursor: Option<&str>) -> i64 {
        let owed = receipt(UP, Some("tools/list"), Verdict::Forwarded);
        self.owes(because("roster_refresh", owed));
        let fw = self.mint();
        let mut owed = cursor.map_or_else(|| json!({}), |cursor| json!({"cursor": cursor}));
        if let Some(meta) = &self.accounts.roster.asked_in {
            owed["_meta"] = meta.clone();
        }
        assert_eq!(
            *self.sent(),
            Frame::request(RequestId::Integer(fw), "tools/list", owed),
            "a stale roster is refreshed page by page from the first, in the protocol's terms"
        );
        fw
    }

    /// The tools changed: a refresh underway counts for nothing, and otherwise one starts.
    fn changed(&mut self) {
        let waiting = !self.accounts.deferred.is_empty();
        let roster = &mut self.accounts.roster;
        roster.changes += 1;
        roster.fresh = false;
        match &mut roster.refresh {
            Some(refresh) => refresh.dirty = true,
            None => self.refreshes(waiting),
        }
    }

    /// Accounts for the page a refresh awaited: it starts over, ends, asks for the next, or fails.
    fn turned(&mut self, mut refresh: Refresh, word: &Word) {
        let page = match word {
            Word::Result(said) => page(said),
            _ => None,
        };
        let Some((tools, next)) = page else {
            return self.fails(vec!["tools_refresh_failed"], "tools_refresh_failed");
        };
        let roster = &mut self.accounts.roster;
        let review = roster.known.review(self.policy, tools);
        let mut why = vec!["roster_refresh"];
        let barred = review.quarantined.iter();
        why.extend(barred.map(|(_, quarantine)| quarantine.as_str()));
        let short = |next: &Value| {
            next.as_str()
                .is_some_and(|next| next.len() <= MAX_CURSOR_BYTES)
        };
        let goes_on = match next {
            _ if refresh.dirty => roster.restarts < MAX_REFRESH_RESTARTS,
            None => true,
            Some(next) => short(next) && refresh.pages < MAX_REFRESH_PAGES,
        };
        if !goes_on {
            why.push("tools_refresh_failed");
            return self.fails(why, "tools_refresh_failed");
        }
        self.owes(Receipt {
            reasons: why,
            ..receipt(DOWN, Some("tools/list"), Verdict::Answered)
        });
        if refresh.dirty {
            return self.refreshes(true);
        }
        refresh
            .listed
            .extend(review.listed.into_iter().map(|tool| tool.name));
        if let Some(cursor) = next {
            refresh.fw = self.asks_page(cursor.as_str());
            refresh.pages += 1;
            self.accounts.roster.refresh = Some(refresh);
        } else {
            self.accounts.roster.listed = refresh.listed;
            self.accounts.roster.fresh = true;
        }
    }

    /// Accounts for a refresh that ended for `why`: each call held for it is refused, in order,
    /// and told `told`.
    fn fails(&mut self, why: Vec<&'static str>, told: &'static str) {
        self.owes(Receipt {
            reasons: why,
            ..receipt(DOWN, Some("tools/list"), Verdict::Withheld)
        });
        self.accounts.roster.fresh = false;
        for (id, asked) in core::mem::take(&mut self.accounts.deferred) {
            self.refuses(&id, &asked, Bar::Unseen(told));
            assert!(
                words(self.fx.to_client.get(self.to_client - 1)).contains(told),
                "a call held for a failed refresh is told why"
            );
        }
    }

    /// Accounts for the server's exit: every request held is answered, in order, and nothing is left
    /// in flight.
    fn exits(&mut self) {
        for sent in core::mem::take(&mut self.accounts.forwarded).into_values() {
            self.abandons(sent.id, &sent.asked, tool(&sent.asked).and_then(plain));
        }
        self.accounts.relayed.clear();
        for (id, asked) in core::mem::take(&mut self.accounts.deferred) {
            self.abandons(id, &asked, self.recorded(&asked));
        }
        self.accounts.roster.refresh = None;
        self.accounts.roster.fresh = false;
    }

    fn abandons(&mut self, id: RequestId, asked: &Frame, tool: Option<String>) {
        let owed = receipt(DOWN, asked.method(), Verdict::Answered);
        self.owes(because("server_exited", Receipt { tool, ..owed }));
        let words = "the wrapped MCP server exited";
        self.tells(&match asked.method() {
            Some(CALL) => Frame::response(id, says(asked, "The wrapped MCP server exited.", true)),
            _ => Frame::failure(Some(id), RpcErrorCode::InternalError, words),
        });
    }
}

/// The tasks the client was handed.
impl Walk<'_, '_> {
    /// Whether a call asks to run as a task, where the policy relays any.
    fn asks_task(&self, asked: &Frame) -> bool {
        let calls = asked.method() == Some(CALL) && self.policy.tasks();
        calls && param(asked, "task").is_some()
    }

    /// The tasks not over, and the calls that may each make one.
    fn slots(&self) -> usize {
        let all = &*self.accounts;
        let tasks = all.tasks.iter().enumerate();
        let live = tasks.filter(|(at, task)| !task.known.retired || all.busy(*at));
        let calls = all
            .forwarded
            .values()
            .filter(|sent| self.asks_task(&sent.asked));
        live.count() + calls.count()
    }

    /// Settles the operations the line made on tasks the server does not hold. Such a task ended when
    /// it was made, too soon to cancel, and its result is sealed when asked for.
    fn settles(&mut self) {
        for (id, asked) in core::mem::take(&mut self.local) {
            let method = asked.method().unwrap_or_default();
            let index = self.accounts.task(&asked).expect("queued for its task");
            let owed = Receipt {
                tool: self.recorded(&asked),
                ..receipt(UP, Some(method), Verdict::Sealed)
            };
            let task = &self.accounts.tasks[index];
            match method {
                "tasks/get" => {
                    let told = Frame::response(id.clone(), task.shown("completed"));
                    self.owes(owed);
                    self.tells(&told);
                }
                "tasks/cancel" => {
                    let verdict = Verdict::Refused;
                    self.owes(because("cancel_unconfirmed", Receipt { verdict, ..owed }));
                    self.tells(&unconfirmed(id.clone()));
                }
                _ => {
                    let Task { known, outcome, .. } = self.accounts.tasks.remove(index);
                    let (tool, label) = (known.tool, known.observed);
                    self.owes(Receipt {
                        direction: DOWN,
                        label: Some(label),
                        ..owed
                    });
                    let outcome = self.keeps(&tool, outcome, self.room());
                    self.seal(
                        &id,
                        &asked,
                        Sealed {
                            tool,
                            label,
                            outcome,
                        },
                    );
                }
            }
        }
    }

    /// Accounts for a listing of tasks: each one tracked, but for those over, as it was last shown.
    fn lists_tasks(&mut self, id: RequestId) {
        self.owes(receipt(UP, Some("tasks/list"), Verdict::Answered));
        let live = self
            .accounts
            .tasks
            .iter()
            .filter(|task| !task.known.retired);
        let live = live.map(|task| without(Some(&task.shown(task.view())), &["statusMessage"]));
        let live: Vec<Value> = live.collect();
        self.tells(&Frame::response(id, json!({"tasks": live})));
    }

    /// Accounts for the answer to a call that asked for a task. The client is handed the task the
    /// server named, or, of a sealing tool, one that has ended. `said` is what inspection left and
    /// whether it blocked it.
    fn creates(
        &mut self,
        sent: &Sent,
        word: &Word,
        (said, blocked): (Value, bool),
        label: Spoor,
        mut owed: Receipt,
    ) {
        let name = tool(&sent.asked).unwrap_or_default().to_owned();
        let seals = self.policy.tool(&name).results == ResultMode::Seal;
        let made = match word {
            Word::Result(result) => result.get("task").map(|task| {
                let id = validate_server_task_id(task.get("taskId")?.as_str()?)?;
                let whole = result_type(result) == Some("complete");
                whole.then_some((id.to_owned(), status(task)?))
            }),
            _ => None,
        };
        let taken = |id: &str| {
            let mut tasks = self.accounts.tasks.iter();
            tasks.any(|task| task.known.server_id.as_deref() == Some(id))
        };
        let (made, why, words) = match made {
            // A sealed one that runs as no task has ended.
            None => (None, None, ""),
            Some(None) => (
                None,
                Some("invalid_task_result"),
                "wolfgang-mcp withheld this task result: malformed task payload.",
            ),
            Some(_) if blocked && !seals => (None, None, WITHHELD),
            Some(Some((id, _))) if taken(&id) => (
                None,
                Some("duplicate_task_id"),
                "wolfgang-mcp withheld this task result: task could not be tracked.",
            ),
            Some(made) => (made, None, ""),
        };
        owed.reasons.extend(why);
        if !seals && made.is_none() {
            owed.verdict = Verdict::Withheld;
            self.raises(label, owed);
            let told = says(&sent.asked, words, true);
            return self.tells(&Frame::response(sent.id.clone(), told));
        }
        let limits = self.policy.limits();
        let room = self.room().min(limits.den_bytes / limits.max_tasks.max(1));
        let outcome = self.keeps(&name, kept(word, said.clone(), blocked), room);
        if seals {
            owed.verdict = Verdict::Sealed;
            owed.label = Some(label);
            self.owes(owed);
        } else {
            self.raises(label, owed);
        }
        let frame = self.told();
        let all = &mut *self.accounts;
        // Only exit leaves a task that is over; it makes room for the next.
        if all.tasks.len() >= limits.max_tasks {
            let over =
                (0..all.tasks.len()).find(|&at| all.tasks[at].known.retired && !all.busy(at));
            over.map(|at| all.tasks.remove(at));
        }
        let (server_id, status) = made.unzip();
        let mut task = Task {
            known: Tracked {
                handle: format!("task:{NONCE:016x}:{}", all.made),
                tool: name,
                server_id,
                seals,
                retired: false,
                observed: if seals { label } else { Spoor::PRISTINE },
            },
            context: sent.context,
            status: status.unwrap_or(TaskStatus::Completed),
            stopping: false,
            ttl: param(&sent.asked, "task").and_then(|task| task.get("ttl")?.as_u64()),
            due: None,
            told: Value::Null,
            outcome,
            hidden: blocked,
        };
        all.made += 1;
        if !seals {
            task.takes(
                task.status,
                said.get("task"),
                frame.result().and_then(|told| told.get("task")),
            );
        }
        task.lasts(all.clock);
        assert_eq!(
            *frame,
            Frame::response(sent.id.clone(), json!({"task": task.shown(task.view())})),
            "a call that asked for a task is answered with the task made for it"
        );
        all.tasks.push(task);
    }

    /// Accounts for the answer to a status request or a cancel. Of a sealed task the client learns only
    /// whether it runs, or that its own cancel took effect; an open one is shown as the server puts it.
    fn polls(
        &mut self,
        index: usize,
        sent: &Sent,
        word: &Word,
        (said, blocked): (Value, bool),
        mut label: Spoor,
        mut owed: Receipt,
    ) {
        let id = sent.id.clone();
        let asks = sent.asked.method() == Some("tasks/get");
        let failed = matches!(word, Word::Error(_));
        let status = match word {
            Word::Result(result) => {
                // It may name another task instead, and repeat what the server said of that.
                let named = self.accounts.reported(result);
                if let Some(other) = named.filter(|other| *other != index) {
                    label = label.join(self.accounts.tasks[other].floor(self.policy));
                }
                let task = &self.accounts.tasks[index];
                let status = status(result).filter(|_| result_type(result) == Some("complete"));
                if named != Some(index) {
                    owed.reasons.push("task_id_mismatch");
                    None
                } else {
                    // A sealed one's cancel is not confirmed, whatever else is wrong with it.
                    let names = status.is_none() && (asks || !task.known.seals);
                    owed.reasons.extend(names.then_some("invalid_task_status"));
                    status
                }
            }
            Word::Error(_) if asks => Some(TaskStatus::Failed),
            _ => None,
        };
        let task = &mut self.accounts.tasks[index];
        if !task.known.seals {
            let (verdict, told) = match (word, status) {
                (Word::Result(_), Some(status)) if !blocked => {
                    let shown = self
                        .fx
                        .to_client
                        .get(self.to_client)
                        .and_then(Frame::result);
                    task.takes(status, Some(&said), shown);
                    task.known.retired |= status == TaskStatus::Cancelled;
                    if asks {
                        task.lasts(self.accounts.clock);
                    }
                    (
                        Verdict::Forwarded,
                        Frame::response(id, task.shown(task.view())),
                    )
                }
                (Word::Result(_), _) => relays(sent, word, &said, true),
                _ => relays(sent, word, &said, blocked),
            };
            owed.verdict = verdict;
            if failed {
                owed.tool = None;
            }
            self.raises(label, owed);
            self.tells(&told);
            return self.accounts.reap(index);
        }
        task.known.observed = task.known.observed.join(label);
        task.hidden |= blocked || status.is_none() && !failed;
        let stopped = status == Some(TaskStatus::Cancelled) && task.stopping && !blocked;
        if asks || stopped {
            task.status = status.unwrap_or(task.status);
        }
        task.known.retired |= stopped;
        let told = if asks || stopped {
            owed.verdict = Verdict::Sealed;
            Frame::response(
                id,
                task.shown(if stopped { "cancelled" } else { task.view() }),
            )
        } else {
            owed.verdict = Verdict::Withheld;
            owed.reasons.push("cancel_unconfirmed");
            unconfirmed(id)
        };
        owed.label = Some(label);
        self.owes(owed);
        self.tells(&told);
        self.accounts.reap(index);
    }

    /// The server reports the status of a task: it is relayed under the task's handle, or withheld,
    /// while the task lives, unless its tool seals.
    fn reports(&mut self, frame: &Frame) {
        let mut owed = receipt(DOWN, Some(REPORT), Verdict::Dropped);
        let index = frame.params().and_then(|said| self.accounts.reported(said));
        let live = |at: &usize| !self.accounts.tasks[*at].known.retired || self.accounts.busy(*at);
        let Some(index) = index.filter(live) else {
            return self.owes(owed);
        };
        let (said, seen) = self.inspected(frame.params(), &["_meta"]);
        let word = frame.params().and_then(status);
        owed = found(&seen, owed);
        let echoed = self.accounts.echoed();
        let (clock, task) = (self.accounts.clock, &mut self.accounts.tasks[index]);
        owed.tool = plain(&task.known.tool);
        let label = task.floor(self.policy).join(echoed).join(seen.label());
        if task.known.seals {
            task.known.observed = task.known.observed.join(label);
            task.hidden |= seen.blocked;
            task.status = word.unwrap_or(task.status);
            let stopped = word == Some(TaskStatus::Cancelled) && task.stopping;
            task.known.retired |= stopped && !seen.blocked;
            owed.label = Some(label);
            self.owes(owed);
            return self.accounts.reap(index);
        }
        let mut told = None;
        if !task.known.retired {
            owed.verdict = Verdict::Withheld;
            owed.reasons
                .extend(word.is_none().then_some("invalid_task_status"));
            if let Some(word) = word.filter(|_| !seen.blocked) {
                owed.verdict = Verdict::Forwarded;
                let shown = self
                    .fx
                    .to_client
                    .get(self.to_client)
                    .and_then(Frame::params);
                task.takes(word, Some(&said), shown);
                task.known.retired |= word == TaskStatus::Cancelled;
                task.lasts(clock);
                told = Some(Frame::notification(REPORT, task.shown(task.view())));
            }
        }
        self.raises(label, owed);
        if let Some(told) = told {
            self.tells(&told);
        }
        self.accounts.reap(index);
    }

    /// Accounts for the task clock. A task whose time is up is let go, unless an operation on it is in
    /// flight.
    fn expires(&mut self, now: u64) {
        let clock = self.accounts.clock.max(now);
        self.accounts.clock = clock;
        let mut index = 0;
        while index < self.accounts.tasks.len() {
            let over = self.accounts.tasks[index]
                .due
                .is_some_and(|due| due <= clock);
            if over && !self.accounts.busy(index) {
                let task = self.accounts.tasks.remove(index);
                let owed = because("task_expired", receipt(DOWN, None, Verdict::Dropped));
                self.owes(Receipt {
                    tool: plain(&task.known.tool),
                    ..owed
                });
                continue;
            }
            self.accounts.tasks[index].known.retired |= over;
            index += 1;
        }
    }

    /// Accounts for a request the transport lost: it ends as if the server had answered with an error,
    /// but a task outlives an operation on it that never arrived.
    fn loses(&mut self, fw: i64) {
        let word =
            Word::Error(json!({"code": RpcErrorCode::InternalError.code(), "message": LOST}));
        let refresh = &mut self.accounts.roster.refresh;
        if let Some(refresh) = refresh.take_if(|refresh| refresh.fw == fw) {
            return self.turned(refresh, &word);
        }
        let Some(sent) = self.accounts.forwarded.remove(&fw) else {
            return;
        };
        let Some(task) = self.accounts.task(&sent.asked) else {
            return self.ends(&sent, &word);
        };
        let (_, label, seals) = self.source(&sent);
        let owed = Receipt {
            tool: self.recorded(&sent.asked),
            label: Some(label),
            ..receipt(DOWN, sent.asked.method(), Verdict::Answered)
        };
        let owed = because("transport_failed", owed);
        if seals {
            self.owes(owed);
        } else {
            self.raises(label, owed);
        }
        self.tells(&Frame::failure(
            Some(sent.id),
            RpcErrorCode::InternalError,
            LOST,
        ));
        self.accounts.reap(task);
    }
}

impl Task {
    /// The label of whatever the server says of it, before inspection.
    fn floor(&self, policy: &Policy) -> Spoor {
        let emits = policy.tool(&self.known.tool).profile.emits;
        emits.join(self.context).join(self.known.observed)
    }

    /// Its status, as far as the client may know it: of a sealed one, only whether it still runs.
    fn view(&self) -> &'static str {
        match self.status {
            _ if !self.known.seals => self.status.as_str(),
            TaskStatus::Working | TaskStatus::InputRequired => "working",
            _ => "completed",
        }
    }

    /// What the client is shown of it, as `view`. Of a sealed one, all else is fixed but the ttl its
    /// call asked for.
    fn shown(&self, view: &str) -> Value {
        if !self.known.seals {
            return self.told.clone();
        }
        let (handle, ttl, then) = (&self.known.handle, self.ttl, "1970-01-01T00:00:00Z");
        json!({"taskId": handle, "status": view, "createdAt": then, "lastUpdatedAt": then, "ttl": ttl})
    }

    /// An open task's status, as the server's `said` gives it. The times it is `shown` with are not
    /// covered.
    fn takes(&mut self, status: TaskStatus, said: Option<&Value>, shown: Option<&Value>) {
        self.status = status;
        self.told = json!({"taskId": self.known.handle, "status": status.as_str()});
        for key in ["createdAt", "lastUpdatedAt", "ttl", "pollInterval"] {
            if let Some(time) = shown.and_then(|shown| shown.get(key)) {
                self.told[key] = time.clone();
            }
        }
        let message = said.and_then(|said| said.get("statusMessage"));
        if let Some(message) = message.filter(|message| message.is_string()) {
            self.told["statusMessage"] = message.clone();
        }
    }

    /// It lives for the ttl its call asked for, or the least the client was shown of an open one.
    fn lasts(&mut self, clock: u64) {
        let ttl = if self.known.seals {
            self.ttl
        } else {
            self.told["ttl"].as_u64()
        };
        let due = ttl.map(|ttl| clock.saturating_add(ttl));
        self.due = self.due.into_iter().chain(due).min();
    }
}

fn status(task: &Value) -> Option<TaskStatus> {
    TaskStatus::parse(task.get("status")?.as_str()?)
}

/// The answer to a cancel of a sealed task that did not take effect in time.
fn unconfirmed(id: RequestId) -> Frame {
    let words = "wolfgang-mcp could not confirm task cancellation";
    Frame::failure(Some(id), RpcErrorCode::Refused, words)
}

/// The method as a receipt names it: only one the firewall routes, or that the protocol defines.
fn recorded_method(method: &str) -> &'static str {
    let known = "initialize server/discover ping tools/list tools/call tasks/get tasks/result \
                 tasks/cancel tasks/list resources/list resources/templates/list resources/read \
                 resources/subscribe resources/unsubscribe prompts/list prompts/get \
                 completion/complete logging/setLevel sampling/createMessage elicitation/create \
                 roots/list subscriptions/listen notifications/initialized notifications/cancelled \
                 notifications/progress notifications/message notifications/roots/list_changed \
                 notifications/tools/list_changed notifications/resources/list_changed \
                 notifications/resources/updated notifications/prompts/list_changed \
                 notifications/tasks/status";
    known
        .split(' ')
        .find(|known| *known == method)
        .unwrap_or("other")
}

/// A receipt that says no more than this.
fn receipt(direction: Direction, method: Option<&str>, verdict: Verdict) -> Receipt {
    Receipt {
        direction,
        method: method.map(recorded_method),
        tool: None,
        verdict,
        reasons: Vec::new(),
        label: None,
        rise: None,
        vouches: Vec::new(),
    }
}

fn because(why: &'static str, mut owed: Receipt) -> Receipt {
    owed.reasons.push(why);
    owed
}

/// A receipt of something the server said, with the rules inspection matched in it.
fn found(seen: &Observation, mut owed: Receipt) -> Receipt {
    owed.reasons.extend(&seen.rules);
    owed
}

/// A tool's name as a receipt may hold it: well formed, and nothing masking would remove.
fn plain(name: &str) -> Option<String> {
    let clean = mask_sensitive_text(name, true).redactions.is_empty();
    (is_valid_tool_name(name) && clean).then(|| name.to_owned())
}

fn flow_reason(violation: FlowViolation) -> &'static str {
    match violation {
        FlowViolation::ConfidentialityAboveClearance { .. } => {
            "flow.confidentiality_above_clearance"
        }
        FlowViolation::RestrictedBeyondBoundary => "flow.restricted_beyond_boundary",
        FlowViolation::IntegrityBelowClearance { .. } => "flow.integrity_below_clearance",
        FlowViolation::BarredSources { .. } => "flow.barred_sources",
    }
}

/// Why the grant bars a request.
fn grant_reason(violation: &PolicyViolation) -> &'static str {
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

/// The tools on the page in a `tools/list` result, and its cursor, if it is a page.
fn page(result: &Value) -> Option<(&[Value], Option<&Value>)> {
    let tools = result.get("tools")?.as_array()?;
    let next = result.get("nextCursor").filter(|next| !next.is_null());
    (result_type(result) == Some("complete")).then_some((tools, next))
}

/// What a result says it is, if the firewall can tell.
fn result_type(result: &Value) -> Option<&str> {
    let kind = result
        .get("resultType")
        .map_or(Some("complete"), Value::as_str);
    kind.filter(|kind| ["complete", "input_required"].contains(kind))
}

/// The text of a tool's result that is nothing else, as another call may carry it.
fn all_text(result: &Value) -> Option<String> {
    let blocks = result.get("content")?.as_array()?;
    let failed = result.get("isError") == Some(&Value::Bool(true));
    let text = |block: &Value| {
        let plain = block.get("type")?.as_str() == Some("text");
        Some(block.get("text")?.as_str().filter(|_| plain)?.to_owned())
    };
    let texts: Vec<String> = blocks.iter().map(text).collect::<Option<_>>()?;
    (!texts.is_empty() && !failed).then(|| texts.join("\n"))
}

/// The tool a call names.
fn tool(asked: &Frame) -> Option<&str> {
    let named = param(asked, "name").filter(|_| asked.method() == Some(CALL));
    named?.as_str()
}

/// The references to sealed outcomes a call names, where the firewall reads them.
fn named(asked: &Frame) -> Vec<&str> {
    fn collect<'v>(value: &'v Value, out: &mut Vec<&'v str>) {
        match value {
            Value::String(text) => out.extend(SealRef::parse(text).map(|_| text.as_str())),
            Value::Array(items) => items.iter().for_each(|item| collect(item, out)),
            Value::Object(map) => map.values().for_each(|item| collect(item, out)),
            Value::Null | Value::Bool(_) | Value::Number(_) => {}
        }
    }
    let mut named = Vec::new();
    let arguments = param(asked, "arguments").filter(|_| asked.method() == Some(CALL));
    if tool(asked) == Some(UNSEAL_TOOL) {
        let reference = arguments.and_then(|arguments| arguments.get("ref")?.as_str());
        named.push(reference.unwrap_or_default());
    } else if let Some(arguments) = arguments {
        collect(arguments, &mut named);
    }
    named
}

/// What enforcement reads of a call.
fn parts(asked: &Frame) -> Value {
    let mut parts = json!({"arguments": {}});
    for key in ["arguments", "inputResponses", "requestState"] {
        if let Some(part) = param(asked, key) {
            parts[key] = part.clone();
        }
    }
    parts
}

/// The progress token a request asks under, as the firewall admits one.
fn token(asked: &Frame) -> Option<&Value> {
    let token = param(asked, "_meta")?.get("progressToken")?;
    let short = |text: &str| text.len() <= MAX_PROGRESS_TOKEN_BYTES;
    (token.is_i64() || token.as_str().is_some_and(short)).then_some(token)
}

/// The metadata with which `asked` goes on: what the protocol defines of it, under the firewall's
/// name, and in place of its token `fw`, if it may have one.
fn metadata(asked: &Frame, fw: Option<i64>) -> Option<Value> {
    let said = param(asked, "_meta")?.as_object()?;
    let mut owed = json!({});
    if let Some(version) = said.get(VERSION).filter(|version| version.is_string()) {
        owed[VERSION] = version.clone();
    }
    if let offers @ Some(_) = said.get(CAPABILITIES) {
        owed[CAPABILITIES] = client_offers(offers);
    }
    if said.contains_key(CLIENT) {
        owed[CLIENT] = relayed_as("wolfgang-mcp");
    }
    let asks = token(asked).is_some();
    if let Some(fw) = fw.filter(|_| asks) {
        owed["progressToken"] = json!(fw);
    }
    (asks || owed != json!({})).then_some(owed)
}

/// What one side is told the other can do: each of `lists`, which may change, and `rest`.
fn offers(said: Option<&Value>, lists: &[&str], rest: &str) -> Value {
    let can = |key: &str| said?.get(key).filter(|offered| offered.is_object());
    let mut told = json!({});
    for &list in lists {
        if let Some(offered) = can(list) {
            let changes = offered.get("listChanged") == Some(&json!(true));
            told[list] = if changes {
                json!({"listChanged": true})
            } else {
                json!({})
            };
        }
    }
    if can(rest).is_some() {
        told[rest] = json!({});
    }
    told
}

fn client_offers(said: Option<&Value>) -> Value {
    let mut told = offers(said, &["roots"], "sampling");
    if said.is_some_and(asks_human) {
        told["elicitation"] = json!({"form": {}});
    }
    told
}

fn server_offers(said: Option<&Value>, tasks: bool) -> Value {
    let mut told = offers(said, &["tools", "prompts", "resources"], "completions");
    let can = |at| {
        let offered = said.and_then(|said| said.pointer(at));
        tasks && offered.is_some_and(Value::is_object)
    };
    let mut kept = json!({});
    if can("/tasks/list") {
        kept["list"] = json!({});
    }
    if can("/tasks/cancel") {
        kept["cancel"] = json!({});
    }
    if can("/tasks/requests/tools/call") {
        kept["requests"] = json!({"tools": {"call": {}}});
    }
    if kept != json!({}) {
        told["tasks"] = kept;
    }
    told
}

/// Whether a client with these capabilities can put a prompt to a human.
fn asks_human(capabilities: &Value) -> bool {
    let form = |offered: &Value| offered.get("form").is_some_and(Value::is_object);
    let elicitation = capabilities
        .get("elicitation")
        .filter(|offered| offered.is_object());
    elicitation.is_some_and(|offered| *offered == json!({}) || form(offered))
}

/// Who one side is told the other is.
fn relayed_as(name: &str) -> Value {
    json!({"name": name, "version": RELAYED_VERSION})
}

/// The members the firewall sets to its own values when the server sends any.
fn hints(said: &Value, told: &mut Value) {
    for (key, ours) in [("ttlMs", json!(0)), ("cacheScope", json!("private"))] {
        if said.get(key).is_some() {
            told[key] = ours;
        }
    }
}

fn param<'f>(frame: &'f Frame, key: &str) -> Option<&'f Value> {
    frame.params()?.get(key)
}

/// `said`, or nothing, without the members `dropped`.
fn without(said: Option<&Value>, dropped: &[&str]) -> Value {
    let mut said = said.cloned().unwrap_or_else(|| json!({}));
    if let Value::Object(members) = &mut said {
        members.retain(|key, _| !dropped.contains(&key.as_str()));
    }
    said
}

/// What the den keeps of a `word` that inspection left as `said`: the last word on a call and no task,
/// or nothing.
fn kept(word: &Word, said: Value, hidden: bool) -> Word {
    match word {
        Word::Result(result)
            if !hidden
                && result.get("task").is_none()
                && result_type(result) == Some("complete") =>
        {
            Word::Result(said)
        }
        Word::Error(_) if !hidden => Word::Error(said),
        _ => Word::Unread,
    }
}

/// Whether a request names its protocol version, as later ones do: results then name their type.
fn modern(asked: &Frame) -> bool {
    param(asked, "_meta").is_some_and(|meta| meta.get(VERSION).is_some())
}

/// A tool result in the firewall's own words, in the protocol mode of the request it answers.
fn says(asked: &Frame, words: &str, fails: bool) -> Value {
    let mut told = json!({"content": [{"type": "text", "text": words}], "isError": fails});
    if modern(asked) {
        told["resultType"] = json!("complete");
    }
    told
}

/// What the client is told of a `word` that ended its request and that inspection left as `said`,
/// or in its place if it is `hidden` or no answer to that. Of an error in whose place it is told, only
/// the code shows.
fn relays(sent: &Sent, word: &Word, said: &Value, hidden: bool) -> (Verdict, Frame) {
    let (id, method) = (sent.id.clone(), sent.asked.method().unwrap_or_default());
    let calls = method == CALL;
    let calls = calls || method == "tasks/result";
    // A tool, a resource, and a prompt may ask for more.
    let asks_on = calls || EGRESS[..2].contains(&method);
    let answers = |result: &Value| {
        result.get("task").is_none()
            && result_type(result).is_some_and(|kind| kind == "complete" || asks_on)
    };
    let withheld = "withheld by wolfgang-mcp";
    let code = said["code"].as_i64().unwrap_or_default();
    let told = match word {
        Word::Result(result) if !hidden && answers(result) => {
            return (Verdict::Forwarded, Frame::response(id, said.clone()));
        }
        Word::Error(_) if !hidden => {
            let message = said["message"].as_str().unwrap_or_default();
            let told = Frame::failure_code(Some(id), code, message, None);
            return (Verdict::Forwarded, told);
        }
        Word::Unread if method == CALL => {
            let words = "wolfgang-mcp could not relay the server's answer.";
            Frame::response(id, says(&sent.asked, words, true))
        }
        Word::Unread => {
            let words = "wolfgang-mcp could not relay the server's answer";
            Frame::failure(Some(id), RpcErrorCode::InternalError, words)
        }
        _ if calls => Frame::response(id, says(&sent.asked, WITHHELD, true)),
        Word::Error(_) => Frame::failure_code(Some(id), code, withheld, None),
        _ => Frame::failure(Some(id), RpcErrorCode::Refused, withheld),
    };
    (Verdict::Withheld, told)
}

/// The code of the RPC error that refuses a request for `why`, unless it is refused as a tool's error.
fn refusal(asked: &Frame, why: &str) -> Option<i64> {
    let code = match why {
        "unsupported_version" => return Some(UNSUPPORTED),
        "duplicate_id" => RpcErrorCode::InvalidRequest,
        "method_not_relayed" => RpcErrorCode::MethodNotFound,
        "pending_full" => RpcErrorCode::Refused,
        "invalid_resource_uri" | "invalid_task" | "unknown_cursor" | "unknown_task" => {
            RpcErrorCode::InvalidParams
        }
        "task_operation_pending" | "task_result_pending" => RpcErrorCode::InvalidParams,
        // A call that names no tool.
        _ if tool(asked).is_none() && asked.method() == Some(CALL) => RpcErrorCode::InvalidParams,
        _ if asked.method() == Some(CALL) => return None,
        _ => RpcErrorCode::Refused,
    };
    Some(code.code())
}

/// The words of a refusal, which the accounts do not cover where this reads them.
fn words(told: Option<&Frame>) -> &str {
    let words = told.and_then(|told| match told.error() {
        Some(error) => error.get("message"),
        None => told.result()?.pointer("/content/0/text"),
    });
    words.and_then(Value::as_str).unwrap_or_default()
}

/// What cancels the request under firewall id `fw`, and says nothing else.
fn cancels(fw: i64) -> Frame {
    Frame::notification(CANCEL, json!({"requestId": fw}))
}

/// The request a cancel names.
fn target(frame: &Frame) -> Option<RequestId> {
    match param(frame, "requestId")? {
        Value::Number(number) => number.as_i64().map(RequestId::Integer),
        Value::String(text) => Some(RequestId::Text(text.clone())),
        _ => None,
    }
}
