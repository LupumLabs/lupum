#![cfg_attr(fuzzing, no_main)]

//! Structure-aware differential target for `Policy::from_json`. An `Arbitrary` spec renders a
//! policy document (compact or pretty), optionally broken in one way (a schema defect or a
//! repeated key), and an independent model of the policy contract predicts the outcome. Half the
//! specs have their names, pins, grant, and scan limit repaired first, so that `limits` and
//! breakage alone decide and accepted policies are common.
//!
//! Invariants asserted on every input:
//! * the document is accepted iff the model finds no defect: names match `[a-z0-9_.-]{1,64}`,
//!   at most `MAX_SOURCES` distinct sources, every mentioned source is declared, `tools` keys
//!   match `[A-Za-z0-9._:/-]{1,128}`, the scan limit and every limit lie in range, and
//!   `den_bytes / den_entries >= MIN_ENTRY_BYTES`;
//! * a refusal names a defect the document has: a repeated or reserved key is refused by strict
//!   admission, schema breakage (missing or unknown fields, misspelled enum values, malformed
//!   pins, invalid principals, a `null` or mistyped `server.release` or `server.tasks`) and a
//!   grant defect (wolves validates a grant as it is read) as `Syntax`, and any other defect as
//!   its exact `PolicyError`, so a tool name in an error passes the grammar;
//! * an accepted policy equals the model field by field: source ids are positions in the
//!   sorted, deduplicated `sources`; labels carry exactly the declared sources written; a tool
//!   keeps the server's source, levels, and clearance unless it overrides them; omitted
//!   inspection is the audit preset while fields omitted inside it take their own defaults;
//!   limits are the written values or their defaults; tasks are off unless written `true`;
//!   release is denied unless the server opts in, and a tool keeps the server's mode unless it
//!   writes its own; an unlisted tool takes the server profile and release mode with no pin;
//!   `pinned_tools` lists exactly the pinned entries, sorted by name.

use std::collections::{BTreeMap, BTreeSet};

use arbitrary::{Arbitrary, Unstructured};
use serde_json::{Map, Value, json};
use wolfgang_mcp::{
    den::{DEFAULT_DEN_BYTES, DEFAULT_DEN_ENTRIES, MIN_ENTRY_BYTES},
    frame::{DEFAULT_MAX_FRAME_BYTES, FrameLimits, MAX_FRAME_BYTES},
    policy::{
        DEFAULT_MAX_PENDING, Field, Limits, Pinning, Policy, PolicyError, Profile, ReleaseMode,
        ResultMode, SourceName, ToolProfile,
    },
    strict::{JsonLimits, StrictError},
};
use wolves::{
    BudgetCeiling, Capability, CapabilitySet, Clearance, DEFAULT_MAX_SCAN_BYTES,
    DataClassification, Integrity, MAX_SCAN_BYTES, MAX_SOURCES, MAX_TOOL_ARG_BYTES, MIN_SCAN_BYTES,
    PolicyGrant, PrincipalId, Reach, SecurityAction, SourceId, SourceSet, Spoor, ToolAccessMode,
    ToolPolicy, WolfgangConfig, WolfgangConfigError,
};

/// serde_json's private key namespace, refused by strict admission.
const RESERVED_KEY_PREFIX: &str = "$serde_json::private::";

/// `(field, low, high, default)` of each `limits` entry, in `RawLimits` field order. `max_tasks`
/// is spelled as the README documents it.
const LIMITS: [(&str, u64, u64, u64); 7] = [
    (
        "max_frame_bytes",
        64 * 1024,
        MAX_FRAME_BYTES as u64,
        DEFAULT_MAX_FRAME_BYTES as u64,
    ),
    (
        "max_json_depth",
        8,
        JsonLimits::DEFAULT.max_depth as u64,
        JsonLimits::DEFAULT.max_depth as u64,
    ),
    (
        "max_json_nodes",
        1024,
        1 << 24,
        JsonLimits::DEFAULT.max_nodes as u64,
    ),
    ("max_pending", 1, 1 << 16, DEFAULT_MAX_PENDING as u64),
    ("den_entries", 1, 1 << 16, DEFAULT_DEN_ENTRIES as u64),
    ("den_bytes", 1024, 1 << 30, DEFAULT_DEN_BYTES as u64),
    ("max_tasks", 1, 1024, 64),
];

/// Stands for the first tool's entry where a JSON pointer is expected; tool names hold `/`.
const FIRST_TOOL: &str = "/tools/*";

/// Required fields as `(parent pointer, key)`; omitting one is schema breakage.
const REQUIRED: [(&str, &str); 22] = [
    ("", "server"),
    ("", "sources"),
    ("", "floor"),
    ("", "grant"),
    ("/server", "name"),
    ("/server", "emits"),
    ("/server", "accepts"),
    ("/server/emits", "confidentiality"),
    ("/server/emits", "integrity"),
    ("/server/accepts", "max_confidentiality"),
    ("/server/accepts", "min_integrity"),
    ("/server/accepts", "reach"),
    ("/floor", "confidentiality"),
    ("/floor", "integrity"),
    ("/floor", "sources"),
    ("/grant", "principal"),
    ("/grant", "capabilities"),
    ("/grant", "max_egress_classification"),
    ("/grant", "tool_policy"),
    ("/grant", "budget"),
    ("/grant/tool_policy", "mode"),
    ("/grant/tool_policy", "max_arg_bytes"),
];

/// Objects that deny unknown fields.
const OBJECTS: [&str; 12] = [
    "",
    "/server",
    "/server/emits",
    "/server/accepts",
    "/floor",
    "/grant",
    "/grant/tool_policy",
    "/grant/tool_policy/mode",
    "/grant/budget",
    "/inspection",
    "/limits",
    FIRST_TOOL,
];

/// Enum-valued fields; `"Public"` spells none of their variants.
const ENUMS: [&str; 5] = [
    "/server/emits/confidentiality",
    "/server/accepts/reach",
    "/floor/integrity",
    "/grant/max_egress_classification",
    "/pinning",
];

/// Fields that take one JSON type, as `(parent, key, values no such field takes)`. A `null` reads
/// as absent in an optional field only, so the server's `release` and `tasks` refuse it.
const TYPED: [(&str, &str, &[&str]); 4] = [
    (
        "/server",
        "release",
        &[
            "null",
            r#""Elicit""#,
            r#""DENY""#,
            r#""elicit ""#,
            "true",
            "1",
            "[]",
            "{}",
        ],
    ),
    (
        FIRST_TOOL,
        "release",
        &[
            r#""Elicit""#,
            r#""DENY""#,
            r#""elicit ""#,
            "true",
            "1",
            "[]",
            "{}",
        ],
    ),
    (
        "/server",
        "tasks",
        &["null", r#""true""#, "1", "0", "[]", "[true]", "{}"],
    ),
    (
        "/limits",
        "max_tasks",
        &[
            "-1",
            "64.0",
            "6.4e1",
            "18446744073709551616",
            r#""64""#,
            "true",
            "[64]",
            "{}",
        ],
    ),
];

/// Fields a duplicate repeats, as `(parent, key)`.
const REPEATED: [(&str, &str); 5] = [
    ("", "sources"),
    ("/server", "release"),
    ("/server", "tasks"),
    (FIRST_TOOL, "release"),
    ("/limits", "max_tasks"),
];

/// Holds the place of a repeated key until the document is text; a `Value` keeps keys unique.
const PLACEHOLDER: &str = "zz_repeated";

#[derive(Arbitrary, Debug, Clone, Copy)]
enum Conf {
    Public,
    Internal,
    Confidential,
    Restricted,
}

impl Conf {
    fn spelled(self) -> &'static str {
        match self {
            Self::Public => "public",
            Self::Internal => "internal",
            Self::Confidential => "confidential",
            Self::Restricted => "restricted",
        }
    }

    fn level(self) -> DataClassification {
        match self {
            Self::Public => DataClassification::Public,
            Self::Internal => DataClassification::Internal,
            Self::Confidential => DataClassification::Confidential,
            Self::Restricted => DataClassification::Restricted,
        }
    }
}

#[derive(Arbitrary, Debug, Clone, Copy)]
enum Integ {
    Untrusted,
    Trusted,
}

impl Integ {
    fn spelled(self) -> &'static str {
        match self {
            Self::Untrusted => "untrusted",
            Self::Trusted => "trusted",
        }
    }

    fn level(self) -> Integrity {
        match self {
            Self::Untrusted => Integrity::Untrusted,
            Self::Trusted => Integrity::Trusted,
        }
    }
}

#[derive(Arbitrary, Debug, Clone, Copy)]
enum Sink {
    Local,
    External,
}

impl Sink {
    fn spelled(self) -> &'static str {
        match self {
            Self::Local => "local",
            Self::External => "external",
        }
    }

    fn reach(self) -> Reach {
        match self {
            Self::Local => Reach::Local,
            Self::External => Reach::External,
        }
    }
}

#[derive(Arbitrary, Debug, Clone, Copy)]
enum Action {
    Off,
    Audit,
    Block,
}

impl Action {
    fn spelled(self) -> &'static str {
        match self {
            Self::Off => "off",
            Self::Audit => "audit",
            Self::Block => "block",
        }
    }

    fn level(self) -> SecurityAction {
        match self {
            Self::Off => SecurityAction::Off,
            Self::Audit => SecurityAction::Audit,
            Self::Block => SecurityAction::Block,
        }
    }
}

#[derive(Arbitrary, Debug, Clone, Copy)]
enum Release {
    Deny,
    Elicit,
}

impl Release {
    fn spelled(self) -> &'static str {
        match self {
            Self::Deny => "deny",
            Self::Elicit => "elicit",
        }
    }

    fn mode(self) -> ReleaseMode {
        match self {
            Self::Deny => ReleaseMode::Deny,
            Self::Elicit => ReleaseMode::Elicit,
        }
    }
}

/// A source name: a pool entry (valid or not), a bulk name `gNNN`, or anything.
#[derive(Arbitrary, Debug)]
enum Name {
    Pool(u8),
    Bulk(u8),
    Raw(String),
}

impl Name {
    fn text(&self) -> String {
        match self {
            Self::Pool(index) => source_pool(*index),
            Self::Bulk(index) => format!("g{index:03}"),
            Self::Raw(text) => text.clone(),
        }
    }
}

#[derive(Arbitrary, Debug)]
enum ToolName {
    Pool(u8),
    Raw(String),
}

impl ToolName {
    fn text(&self) -> String {
        match self {
            Self::Pool(index) => tool_pool(*index),
            Self::Raw(text) => text.clone(),
        }
    }
}

#[derive(Arbitrary, Debug, Default)]
enum Pin {
    #[default]
    Absent,
    Null,
    Raw(String),
    Digest([u8; 32]),
}

/// A number near a field's bounds, or any `u64`.
#[derive(Arbitrary, Debug, Clone, Copy)]
enum Count {
    Edge(u8),
    Raw(u64),
}

#[derive(Arbitrary, Debug)]
enum Limit {
    Absent,
    Null,
    Value(Count),
}

#[derive(Arbitrary, Debug)]
enum DenBytes {
    Limit(Limit),
    /// `den_entries * MIN_ENTRY_BYTES + delta`: the per-entry boundary.
    PerEntry(i16),
}

#[derive(Arbitrary, Debug)]
struct Emission {
    confidentiality: Conf,
    integrity: Integ,
}

#[derive(Arbitrary, Debug)]
struct ClearanceSpec {
    max_confidentiality: Conf,
    min_integrity: Integ,
    reach: Sink,
    barred_sources: Option<Vec<Name>>,
}

#[derive(Arbitrary, Debug, Default)]
struct ToolSpec {
    pin: Pin,
    /// `None` omits the field, `Some(None)` writes `null`.
    source: Option<Option<Name>>,
    emits: Option<Emission>,
    accepts: Option<ClearanceSpec>,
    /// `Some(true)` writes `"seal"`, `Some(false)` writes `"reveal"`.
    results: Option<bool>,
    echoes_arguments: Option<bool>,
    /// `None` omits the field, `Some(None)` writes `null`.
    release: Option<Option<Release>>,
}

#[derive(Arbitrary, Debug)]
struct GrantSpec {
    principal: u8,
    capabilities: Vec<u8>,
    max_egress_classification: Conf,
    allow_list: bool,
    tools: Vec<ToolName>,
    max_arg_bytes: Count,
}

#[derive(Arbitrary, Debug)]
struct InspectionSpec {
    mask_sensitive: Option<bool>,
    mask_emails: Option<bool>,
    mask_responses: Option<bool>,
    prompt_injection: Option<Action>,
    exploit_scan: Option<Action>,
    max_scan_bytes: Option<Count>,
}

#[derive(Arbitrary, Debug)]
struct LimitsSpec {
    max_frame_bytes: Limit,
    max_json_depth: Limit,
    max_json_nodes: Limit,
    max_pending: Limit,
    den_entries: Limit,
    den_bytes: DenBytes,
    max_tasks: Limit,
}

#[derive(Arbitrary, Debug)]
enum LimitsDoc {
    Omitted,
    Each(LimitsSpec),
    /// One entry at one of its edges, the rest omitted, so its range alone decides.
    Lone(u8),
}

#[derive(Arbitrary, Debug)]
enum Breakage {
    Intact,
    Omit(u8),
    Unknown(u8),
    Misspell(u8),
    /// Writes a value of the wrong type.
    Mistype {
        field: u8,
        value: u8,
    },
    /// Repeats a written key with its own value, its first byte escaped or not.
    Duplicate {
        field: u8,
        escaped: bool,
    },
}

/// What decides the outcome comes first, then the tools: an input that runs out leaves later
/// fields empty, which a repair completes.
#[derive(Arbitrary, Debug)]
struct Spec {
    repaired: bool,
    breakage: Breakage,
    limits: LimitsDoc,
    pretty: bool,
    /// Up to three more tools that write a pin alone; random entries seldom hold two.
    bulk_pins: u8,
    tools: Vec<(ToolName, ToolSpec)>,
    server_name: Name,
    server_emits: Emission,
    server_accepts: ClearanceSpec,
    instructions_pin: Pin,
    server_release: Option<Release>,
    tasks: Option<bool>,
    sources: Vec<Name>,
    bulk_sources: u8,
    floor: Emission,
    floor_sources: Vec<Name>,
    grant: GrantSpec,
    inspection: Option<InspectionSpec>,
    /// `Some(true)` writes `"observe"`, `Some(false)` writes `"enforce"`.
    pinning: Option<bool>,
}

/// One `limits` entry as rendered.
#[derive(Clone, Copy, Debug)]
enum Written {
    Absent,
    Null,
    Number(u64),
}

fn source_pool(index: u8) -> String {
    match index % 11 {
        0 => "mail".into(),
        1 => "web".into(),
        2 => "ambient".into(),
        3 => "0".into(),
        4 => "x.y-z_9".into(),
        5 => "s".repeat(64),
        6 => "s".repeat(65),
        7 => "Mail".into(),
        8 => String::new(),
        9 => "a b".into(),
        _ => "caf\u{e9}".into(),
    }
}

fn tool_pool(index: u8) -> String {
    match index % 9 {
        0 => "send".into(),
        1 => "fetch_attachment".into(),
        2 => "A.b_c-d:e/f".into(),
        3 => "9".into(),
        4 => "t".repeat(128),
        5 => "t".repeat(129),
        6 => "bad name".into(),
        7 => String::new(),
        _ => format!("{RESERVED_KEY_PREFIX}Number"),
    }
}

fn principal_pool(index: u8) -> String {
    match index % 7 {
        0 => "agent:test".into(),
        1 => "a".into(),
        2 => "x@y/z.w-_:9".into(),
        3 => "P".repeat(128),
        4 => "P".repeat(129),
        5 => String::new(),
        _ => "bad principal".into(),
    }
}

/// `[a-z0-9_.-]{1,64}`, the documented source-name grammar.
fn valid_source_name(name: &str) -> bool {
    (1..=64).contains(&name.len())
        && name
            .bytes()
            .all(|b| matches!(b, b'a'..=b'z' | b'0'..=b'9' | b'_' | b'.' | b'-'))
}

/// `[A-Za-z0-9._:/-]{1,128}`, the documented tool-name grammar.
fn valid_tool_name(name: &str) -> bool {
    (1..=128).contains(&name.len())
        && name.bytes().all(|b| {
            matches!(b, b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'.' | b'_' | b':' | b'/' | b'-')
        })
}

/// `[A-Za-z0-9._:@/-]{1,128}`, wolves' documented principal grammar.
fn valid_principal(id: &str) -> bool {
    (1..=128).contains(&id.len())
        && id.bytes().all(|b| {
            matches!(b, b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'.' | b'_' | b':' | b'@' | b'/' | b'-')
        })
}

/// `sha256:` and 64 lowercase hex digits, the documented pin spelling.
fn parse_digest(text: &str) -> Option<[u8; 32]> {
    let hex = text.strip_prefix("sha256:")?;
    if hex.len() != 64 || !hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        return None;
    }
    let mut bytes = [0u8; 32];
    for (index, byte) in bytes.iter_mut().enumerate() {
        *byte = u8::from_str_radix(&hex[2 * index..2 * index + 2], 16).ok()?;
    }
    Some(bytes)
}

fn hex(bytes: &[u8; 32]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

/// `Some(pin)` for a well-formed pin (`Some(None)` when unpinned), `None` for a malformed one.
fn pin_model(pin: &Pin) -> Option<Option<[u8; 32]>> {
    match pin {
        Pin::Absent | Pin::Null => Some(None),
        Pin::Digest(bytes) => Some(Some(*bytes)),
        Pin::Raw(text) => parse_digest(text).map(Some),
    }
}

fn pin_json(pin: &Pin) -> Option<Value> {
    match pin {
        Pin::Absent => None,
        Pin::Null => Some(Value::Null),
        Pin::Digest(bytes) => Some(Value::String(format!("sha256:{}", hex(bytes)))),
        Pin::Raw(text) => Some(Value::String(text.clone())),
    }
}

fn resolve(count: Count, low: u64, high: u64, default: u64) -> u64 {
    match count {
        Count::Raw(value) => value,
        Count::Edge(index) => {
            let edges = [
                0,
                low.saturating_sub(1),
                low,
                low + 1,
                default,
                high - 1,
                high,
                high + 1,
                u64::MAX,
            ];
            edges[usize::from(index) % edges.len()]
        }
    }
}

fn capabilities(grant: &GrantSpec) -> Vec<Capability> {
    grant
        .capabilities
        .iter()
        .map(|&index| Capability::ALL[usize::from(index) % Capability::ALL.len()])
        .collect()
}

fn arg_bytes(grant: &GrantSpec) -> u64 {
    resolve(grant.max_arg_bytes, 1, MAX_TOOL_ARG_BYTES as u64, 64 * 1024)
}

fn scan_bytes(count: Count) -> u64 {
    resolve(
        count,
        MIN_SCAN_BYTES as u64,
        MAX_SCAN_BYTES as u64,
        DEFAULT_MAX_SCAN_BYTES as u64,
    )
}

fn barred(clearance: &ClearanceSpec) -> &[Name] {
    clearance.barred_sources.as_deref().unwrap_or(&[])
}

fn written_limits(limits: &LimitsDoc) -> [Written; 7] {
    let plain = |limit: &Limit, position: usize| match limit {
        Limit::Absent => Written::Absent,
        Limit::Null => Written::Null,
        Limit::Value(count) => {
            let (_, low, high, default) = LIMITS[position];
            Written::Number(resolve(*count, low, high, default))
        }
    };
    let spec = match limits {
        LimitsDoc::Omitted => return [Written::Absent; 7],
        LimitsDoc::Each(spec) => spec,
        LimitsDoc::Lone(choice) => {
            let position = usize::from(*choice) % LIMITS.len();
            let edge = Count::Edge(*choice / LIMITS.len() as u8);
            let mut written = [Written::Absent; 7];
            written[position] = plain(&Limit::Value(edge), position);
            return written;
        }
    };
    let den_entries = plain(&spec.den_entries, 4);
    let den_bytes = match &spec.den_bytes {
        DenBytes::Limit(limit) => plain(limit, 5),
        DenBytes::PerEntry(delta) => {
            let entries = match den_entries {
                Written::Number(value) => value,
                Written::Absent | Written::Null => LIMITS[4].3,
            };
            let bytes = i128::from(entries) * MIN_ENTRY_BYTES as i128 + i128::from(*delta);
            Written::Number(u64::try_from(bytes.max(0)).unwrap_or(u64::MAX))
        }
    };
    [
        plain(&spec.max_frame_bytes, 0),
        plain(&spec.max_json_depth, 1),
        plain(&spec.max_json_nodes, 2),
        plain(&spec.max_pending, 3),
        den_entries,
        den_bytes,
        plain(&spec.max_tasks, 6),
    ]
}

/// Every declared source name, in document order.
fn declared_names(spec: &Spec) -> Vec<String> {
    spec.sources
        .iter()
        .map(Name::text)
        .chain((0..spec.bulk_sources).map(|index| format!("g{index:03}")))
        .collect()
}

/// Drops or replaces everything the contract refuses outside `limits`.
fn repair(spec: &mut Spec) {
    spec.sources.retain(|name| valid_source_name(&name.text()));
    spec.sources.truncate(MAX_SOURCES / 2);
    spec.bulk_sources %= 32;
    if declared_names(spec).is_empty() {
        spec.sources.push(Name::Pool(0));
    }
    let declared: BTreeSet<String> = declared_names(spec).into_iter().collect();
    let known = |name: &Name| declared.contains(&name.text());
    if !known(&spec.server_name)
        && let Some(name) = declared.first()
    {
        spec.server_name = Name::Raw(name.clone());
    }
    spec.floor_sources.retain(known);
    if let Some(names) = &mut spec.server_accepts.barred_sources {
        names.retain(known);
    }
    if pin_model(&spec.instructions_pin).is_none() {
        spec.instructions_pin = Pin::Absent;
    }
    spec.tools.retain(|(name, tool)| {
        valid_tool_name(&name.text())
            && pin_model(&tool.pin).is_some()
            && tool.source.iter().flatten().all(known)
    });
    for (_, tool) in &mut spec.tools {
        if let Some(names) = tool
            .accepts
            .as_mut()
            .and_then(|clearance| clearance.barred_sources.as_mut())
        {
            names.retain(known);
        }
    }
    let grant = &mut spec.grant;
    // The pool lists its valid principals first.
    grant.principal %= 4;
    grant.capabilities.truncate(Capability::ALL.len());
    grant.tools.retain(|name| valid_tool_name(&name.text()));
    if !(1..=MAX_TOOL_ARG_BYTES as u64).contains(&arg_bytes(grant)) {
        grant.max_arg_bytes = Count::Raw(1);
    }
    if let Some(inspection) = &mut spec.inspection {
        inspection.max_scan_bytes = inspection.max_scan_bytes.filter(|count| {
            (MIN_SCAN_BYTES as u64..=MAX_SCAN_BYTES as u64).contains(&scan_bytes(*count))
        });
    }
}

fn names_json(names: &[Name]) -> Value {
    Value::Array(
        names
            .iter()
            .map(|name| Value::String(name.text()))
            .collect(),
    )
}

fn emission_json(emission: &Emission) -> Value {
    json!({
        "confidentiality": emission.confidentiality.spelled(),
        "integrity": emission.integrity.spelled(),
    })
}

fn clearance_json(clearance: &ClearanceSpec) -> Value {
    let mut map = Map::new();
    map.insert(
        "max_confidentiality".into(),
        Value::from(clearance.max_confidentiality.spelled()),
    );
    map.insert(
        "min_integrity".into(),
        Value::from(clearance.min_integrity.spelled()),
    );
    map.insert("reach".into(), Value::from(clearance.reach.spelled()));
    if let Some(names) = &clearance.barred_sources {
        map.insert("barred_sources".into(), names_json(names));
    }
    Value::Object(map)
}

fn tool_json(tool: &ToolSpec) -> Value {
    let mut entry = Map::new();
    if let Some(pin) = pin_json(&tool.pin) {
        entry.insert("pin".into(), pin);
    }
    match &tool.source {
        None => {}
        Some(None) => {
            entry.insert("source".into(), Value::Null);
        }
        Some(Some(source)) => {
            entry.insert("source".into(), Value::String(source.text()));
        }
    }
    if let Some(emission) = &tool.emits {
        entry.insert("emits".into(), emission_json(emission));
    }
    if let Some(clearance) = &tool.accepts {
        entry.insert("accepts".into(), clearance_json(clearance));
    }
    if let Some(seal) = tool.results {
        entry.insert(
            "results".into(),
            Value::from(if seal { "seal" } else { "reveal" }),
        );
    }
    if let Some(echoes) = tool.echoes_arguments {
        entry.insert("echoes_arguments".into(), Value::Bool(echoes));
    }
    if let Some(release) = tool.release {
        entry.insert(
            "release".into(),
            release.map_or(Value::Null, |release| Value::from(release.spelled())),
        );
    }
    Value::Object(entry)
}

fn grant_json(grant: &GrantSpec) -> Value {
    let capabilities: Vec<&str> = capabilities(grant)
        .into_iter()
        .map(Capability::as_str)
        .collect();
    let tools: Vec<String> = grant.tools.iter().map(ToolName::text).collect();
    let mode = if grant.allow_list {
        "allow_list"
    } else {
        "deny_list"
    };
    json!({
        "principal": principal_pool(grant.principal),
        "capabilities": capabilities,
        "max_egress_classification": grant.max_egress_classification.spelled(),
        "tool_policy": {"mode": {"mode": mode, "tools": tools}, "max_arg_bytes": arg_bytes(grant)},
        "budget": {"max_cost_micro_usd": null, "max_tokens": null, "max_tool_calls": null},
    })
}

fn inspection_json(inspection: &InspectionSpec) -> Value {
    let mut map = Map::new();
    for (key, flag) in [
        ("mask_sensitive", inspection.mask_sensitive),
        ("mask_emails", inspection.mask_emails),
        ("mask_responses", inspection.mask_responses),
    ] {
        if let Some(flag) = flag {
            map.insert(key.into(), Value::Bool(flag));
        }
    }
    for (key, action) in [
        ("prompt_injection", inspection.prompt_injection),
        ("exploit_scan", inspection.exploit_scan),
    ] {
        if let Some(action) = action {
            map.insert(key.into(), Value::from(action.spelled()));
        }
    }
    if let Some(count) = inspection.max_scan_bytes {
        map.insert("max_scan_bytes".into(), Value::from(scan_bytes(count)));
    }
    Value::Object(map)
}

fn render(
    spec: &Spec,
    declared: &[String],
    tools: &BTreeMap<String, &ToolSpec>,
    limits: &[Written; 7],
) -> Value {
    let mut server = Map::new();
    server.insert("name".into(), Value::String(spec.server_name.text()));
    server.insert("emits".into(), emission_json(&spec.server_emits));
    server.insert("accepts".into(), clearance_json(&spec.server_accepts));
    if let Some(pin) = pin_json(&spec.instructions_pin) {
        server.insert("instructions_pin".into(), pin);
    }
    if let Some(release) = spec.server_release {
        server.insert("release".into(), Value::from(release.spelled()));
    }
    if let Some(tasks) = spec.tasks {
        server.insert("tasks".into(), Value::Bool(tasks));
    }
    let mut floor = emission_json(&spec.floor);
    floor["sources"] = names_json(&spec.floor_sources);

    let mut doc = Map::new();
    doc.insert("server".into(), Value::Object(server));
    doc.insert(
        "sources".into(),
        Value::Array(declared.iter().cloned().map(Value::String).collect()),
    );
    doc.insert("floor".into(), floor);
    doc.insert("grant".into(), grant_json(&spec.grant));
    if let Some(inspection) = &spec.inspection {
        doc.insert("inspection".into(), inspection_json(inspection));
    }
    if let Some(observe) = spec.pinning {
        doc.insert(
            "pinning".into(),
            Value::from(if observe { "observe" } else { "enforce" }),
        );
    }
    if !tools.is_empty() {
        let entries = tools
            .iter()
            .map(|(name, tool)| (name.clone(), tool_json(tool)));
        doc.insert("tools".into(), Value::Object(entries.collect()));
    }
    if !matches!(spec.limits, LimitsDoc::Omitted) {
        let mut map = Map::new();
        for (&(key, ..), written) in LIMITS.iter().zip(limits) {
            match written {
                Written::Absent => {}
                Written::Null => {
                    map.insert(key.into(), Value::Null);
                }
                Written::Number(value) => {
                    map.insert(key.into(), Value::from(*value));
                }
            }
        }
        doc.insert("limits".into(), Value::Object(map));
    }
    Value::Object(doc)
}

/// The object at `pointer`, or the first tool's entry.
fn object_mut<'v>(doc: &'v mut Value, pointer: &str) -> Option<&'v mut Map<String, Value>> {
    if pointer == FIRST_TOOL {
        doc.get_mut("tools")
            .and_then(Value::as_object_mut)
            .and_then(|tools| tools.values_mut().next())
            .and_then(Value::as_object_mut)
    } else {
        doc.pointer_mut(pointer).and_then(Value::as_object_mut)
    }
}

/// Applies `breakage`; reports whether the schema is now broken.
fn break_schema(doc: &mut Value, breakage: &Breakage) -> bool {
    match *breakage {
        Breakage::Intact | Breakage::Duplicate { .. } => false,
        Breakage::Omit(index) => {
            let (parent, key) = REQUIRED[usize::from(index) % REQUIRED.len()];
            object_mut(doc, parent)
                .and_then(|map| map.remove(key))
                .is_some()
        }
        Breakage::Unknown(index) => object_mut(doc, OBJECTS[usize::from(index) % OBJECTS.len()])
            .map(|map| map.insert("zz_unknown".into(), Value::Null))
            .is_some(),
        Breakage::Mistype { field, value } => {
            let (parent, key, values) = TYPED[usize::from(field) % TYPED.len()];
            let value = serde_json::from_str(values[usize::from(value) % values.len()])
                .expect("the table holds JSON");
            object_mut(doc, parent)
                .map(|map| map.insert(key.into(), value))
                .is_some()
        }
        Breakage::Misspell(index) => doc
            .pointer_mut(ENUMS[usize::from(index) % ENUMS.len()])
            .map(|value| *value = Value::from("Public"))
            .is_some(),
    }
}

/// Copies a written field under the placeholder; returns its key, `None` when it is not written.
fn repeat_field(doc: &mut Value, field: u8) -> Option<&'static str> {
    let (parent, key) = REPEATED[usize::from(field) % REPEATED.len()];
    let map = object_mut(doc, parent)?;
    let value = map.get(key)?.clone();
    map.insert(PLACEHOLDER.into(), value);
    Some(key)
}

fn expected_grant(grant: &GrantSpec, principal: &str, max_arg_bytes: u64) -> PolicyGrant {
    let tools: BTreeSet<String> = grant.tools.iter().map(ToolName::text).collect();
    PolicyGrant {
        principal: PrincipalId::new(principal).expect("the model admits only valid principals"),
        capabilities: CapabilitySet::from_slice(&capabilities(grant)),
        max_egress_classification: grant.max_egress_classification.level(),
        tool_policy: ToolPolicy {
            mode: if grant.allow_list {
                ToolAccessMode::AllowList(tools)
            } else {
                ToolAccessMode::DenyList(tools)
            },
            max_arg_bytes: usize::try_from(max_arg_bytes).expect("checked to fit usize"),
        },
        budget: BudgetCeiling::default(),
    }
}

fn expected_inspection(inspection: Option<&InspectionSpec>) -> WolfgangConfig {
    let Some(inspection) = inspection else {
        return WolfgangConfig::audit_preset();
    };
    WolfgangConfig {
        mask_sensitive: inspection.mask_sensitive.unwrap_or(false),
        mask_emails: inspection.mask_emails.unwrap_or(false),
        mask_responses: inspection.mask_responses.unwrap_or(false),
        prompt_injection: inspection
            .prompt_injection
            .map_or(SecurityAction::Off, Action::level),
        exploit_scan: inspection
            .exploit_scan
            .map_or(SecurityAction::Off, Action::level),
        max_scan_bytes: inspection
            .max_scan_bytes
            .map_or(DEFAULT_MAX_SCAN_BYTES, |count| {
                usize::try_from(scan_bytes(count)).expect("checked to fit usize")
            }),
    }
}

pub fn oracle(data: &[u8]) {
    let Ok(mut spec) = Spec::arbitrary_take_rest(Unstructured::new(data)) else {
        return;
    };
    if spec.repaired {
        repair(&mut spec);
    }
    for index in 0..spec.bulk_pins % 4 {
        let pinned = ToolSpec {
            pin: Pin::Digest([index; 32]),
            ..ToolSpec::default()
        };
        spec.tools
            .push((ToolName::Raw(format!("p{index}")), pinned));
    }
    let declared = declared_names(&spec);
    // One entry per key, exactly as rendered.
    let tools: BTreeMap<String, &ToolSpec> = spec
        .tools
        .iter()
        .map(|(name, tool)| (name.text(), tool))
        .collect();
    let limits = written_limits(&spec.limits);
    let mut doc = render(&spec, &declared, &tools, &limits);
    let broken = break_schema(&mut doc, &spec.breakage);
    let repeated = match spec.breakage {
        Breakage::Duplicate { field, escaped } => {
            repeat_field(&mut doc, field).map(|key| (key, escaped))
        }
        _ => None,
    };
    let mut text = if spec.pretty {
        serde_json::to_string_pretty(&doc)
    } else {
        serde_json::to_string(&doc)
    }
    .expect("a Value serializes");
    // Every value owns at least its first byte, so the strict node budget stays out of play.
    if text.len() >= JsonLimits::DEFAULT.max_nodes {
        return;
    }
    if let Some((key, escaped)) = repeated {
        let (first, rest) = key.split_at(1);
        let spelled = if escaped {
            format!("\"\\u{:04x}{rest}\"", first.as_bytes()[0])
        } else {
            format!("\"{key}\"")
        };
        // Replacing a name the input chose too leaves the key repeated.
        text = text.replace(&format!("\"{PLACEHOLDER}\""), &spelled);
    }
    let outcome = Policy::from_json(text.as_bytes());

    // Strict admission runs first.
    let mut inadmissible = Vec::new();
    if repeated.is_some() {
        inadmissible.push(StrictError::DuplicateKey);
    }
    if tools
        .keys()
        .any(|name| name.starts_with(RESERVED_KEY_PREFIX))
    {
        inadmissible.push(StrictError::ReservedKey);
    }
    if !inadmissible.is_empty() {
        match &outcome {
            Err(PolicyError::Json(refusal)) => assert!(
                inadmissible.contains(refusal),
                "strict admission refuses for a reason the document has: {refusal:?}"
            ),
            other => panic!("a repeated or reserved key is refused by strict admission: {other:?}"),
        }
        return;
    }

    // Then the schema.
    let principal = principal_pool(spec.grant.principal);
    let max_arg_bytes = arg_bytes(&spec.grant);
    let fits = |value: u64| usize::try_from(value).is_ok();
    let numbers_fit = fits(max_arg_bytes)
        && limits.iter().all(|written| match written {
            Written::Number(value) => fits(*value),
            Written::Absent | Written::Null => true,
        })
        && spec
            .inspection
            .as_ref()
            .and_then(|inspection| inspection.max_scan_bytes)
            .is_none_or(|count| fits(scan_bytes(count)));
    let pins_well_formed = pin_model(&spec.instructions_pin).is_some()
        && tools.values().all(|tool| pin_model(&tool.pin).is_some());
    if broken || !valid_principal(&principal) || !pins_well_formed || !numbers_fit {
        assert!(
            matches!(outcome, Err(PolicyError::Syntax { .. })),
            "schema breakage is refused as Syntax: {outcome:?}"
        );
        return;
    }

    // wolves validates a grant as it is read, so a grant defect is refused before compilation.
    // A capability list holds at most one entry per capability, repeats included.
    let grant_defect = !(1..=MAX_TOOL_ARG_BYTES as u64).contains(&max_arg_bytes)
        || spec.grant.capabilities.len() > Capability::ALL.len()
        || spec
            .grant
            .tools
            .iter()
            .any(|name| !valid_tool_name(&name.text()));
    if grant_defect {
        assert!(
            matches!(outcome, Err(PolicyError::Syntax { .. })),
            "a grant defect is refused as Syntax: {outcome:?}"
        );
        return;
    }

    // Then compile-stage defects.
    let mut defects = Vec::new();
    let server_name = spec.server_name.text();
    if !valid_source_name(&server_name) {
        defects.push(PolicyError::InvalidServerName);
    }
    for (index, name) in declared.iter().enumerate() {
        if !valid_source_name(name) {
            defects.push(PolicyError::InvalidSourceName { index });
        }
    }
    let registry: Vec<&str> = declared
        .iter()
        .map(String::as_str)
        .filter(|name| valid_source_name(name))
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    if declared.iter().all(|name| valid_source_name(name)) && registry.len() > MAX_SOURCES {
        defects.push(PolicyError::TooManySources {
            count: registry.len(),
        });
    }
    let is_declared = |name: &str| registry.binary_search(&name).is_ok();
    let all_declared = |names: &[Name]| names.iter().all(|name| is_declared(&name.text()));
    if !is_declared(&server_name) {
        defects.push(PolicyError::UnknownSource {
            field: Field::ServerName,
        });
    }
    if !all_declared(&spec.floor_sources) {
        defects.push(PolicyError::UnknownSource {
            field: Field::Floor,
        });
    }
    if !all_declared(barred(&spec.server_accepts)) {
        defects.push(PolicyError::UnknownSource {
            field: Field::ServerAccepts,
        });
    }
    if let Some(count) = spec
        .inspection
        .as_ref()
        .and_then(|inspection| inspection.max_scan_bytes)
    {
        let scan = scan_bytes(count);
        if !(MIN_SCAN_BYTES as u64..=MAX_SCAN_BYTES as u64).contains(&scan) {
            defects.push(PolicyError::Inspection(
                WolfgangConfigError::ScanLimitOutOfRange {
                    max_scan_bytes: scan as usize,
                },
            ));
        }
    }
    for (name, tool) in &tools {
        if !valid_tool_name(name) {
            defects.push(PolicyError::InvalidToolName);
            continue;
        }
        if let Some(Some(source)) = &tool.source
            && !is_declared(&source.text())
        {
            defects.push(PolicyError::UnknownSource {
                field: Field::ToolSource(name.clone()),
            });
        }
        if let Some(clearance) = &tool.accepts
            && !all_declared(barred(clearance))
        {
            defects.push(PolicyError::UnknownSource {
                field: Field::ToolAccepts(name.clone()),
            });
        }
    }
    let values: [u64; 7] = core::array::from_fn(|index| match limits[index] {
        Written::Number(value) => value,
        Written::Absent | Written::Null => LIMITS[index].3,
    });
    let mut in_range = true;
    for (index, &(key, low, high, _)) in LIMITS.iter().enumerate() {
        if !(low..=high).contains(&values[index]) {
            defects.push(PolicyError::LimitOutOfRange { limit: key });
            in_range = false;
        }
    }
    if in_range && values[5] / values[4] < MIN_ENTRY_BYTES as u64 {
        defects.push(PolicyError::LimitOutOfRange { limit: "den_bytes" });
    }

    let policy = match outcome {
        Err(error) => {
            assert!(
                defects.contains(&error),
                "a refusal names a defect the document has: {error:?} not in {defects:?}"
            );
            return;
        }
        Ok(policy) => {
            assert!(
                defects.is_empty(),
                "a document with a defect is refused: {defects:?}"
            );
            policy
        }
    };

    let id = |name: &str| -> SourceId {
        let index = registry
            .binary_search(&name)
            .expect("an accepted policy declares every source it names");
        SourceId::new(u8::try_from(index).expect("ids fit u8")).expect("ids lie below MAX_SOURCES")
    };
    let set = |names: &[Name]| {
        names
            .iter()
            .fold(SourceSet::EMPTY, |set, name| set.with(id(&name.text())))
    };
    let clearance = |written: &ClearanceSpec| {
        Clearance::new(
            written.max_confidentiality.level(),
            written.min_integrity.level(),
            set(barred(written)),
            written.reach.reach(),
        )
    };
    let server_id = id(&server_name);
    let server = Profile {
        emits: Spoor::new(
            spec.server_emits.confidentiality.level(),
            spec.server_emits.integrity.level(),
            SourceSet::single(server_id),
        ),
        accepts: clearance(&spec.server_accepts),
    };

    assert_eq!(
        policy.server().as_str(),
        server_name,
        "the server is the name written"
    );
    assert_eq!(
        policy.instructions_pin().map(|pin| *pin.as_bytes()),
        pin_model(&spec.instructions_pin).flatten(),
        "the instructions pin is the digest written"
    );
    assert_eq!(
        policy.sources().len(),
        registry.len(),
        "the registry holds each distinct declared name once"
    );
    for (index, name) in registry.iter().enumerate() {
        let source = SourceId::new(u8::try_from(index).expect("ids fit u8"))
            .expect("ids lie below MAX_SOURCES");
        assert_eq!(
            policy.sources().id(name),
            Some(source),
            "a source's id is its position in the sorted, deduplicated list"
        );
        assert_eq!(
            policy.sources().name(source).map(SourceName::as_str),
            Some(*name),
            "id and name invert each other"
        );
    }
    assert_eq!(
        policy.floor(),
        Spoor::new(
            spec.floor.confidentiality.level(),
            spec.floor.integrity.level(),
            set(&spec.floor_sources),
        ),
        "the floor is the label written"
    );
    assert_eq!(
        policy.server_profile(),
        server,
        "the server emits under its own source and accepts what is written"
    );
    assert_eq!(
        policy.grant(),
        &expected_grant(&spec.grant, &principal, max_arg_bytes),
        "the grant is the one written"
    );
    assert_eq!(
        policy.inspection(),
        &expected_inspection(spec.inspection.as_ref()),
        "inspection is the one written, the audit preset when omitted"
    );
    assert_eq!(
        policy.pinning(),
        if spec.pinning == Some(true) {
            Pinning::Observe
        } else {
            Pinning::Enforce
        },
        "pinning is the one written, enforce when omitted"
    );
    let [
        max_bytes,
        max_depth,
        max_nodes,
        max_pending,
        den_entries,
        den_bytes,
        max_tasks,
    ] = values.map(|value| usize::try_from(value).expect("in-range limits fit usize"));
    assert_eq!(
        policy.limits(),
        Limits {
            frame: FrameLimits {
                max_bytes,
                json: JsonLimits {
                    max_depth,
                    max_nodes,
                },
            },
            max_pending,
            den_entries,
            den_bytes,
            max_tasks,
        },
        "limits are the values written or their defaults"
    );
    assert_eq!(
        policy.tasks(),
        spec.tasks == Some(true),
        "tasks are on exactly when written true"
    );
    let server_release = spec.server_release.map_or(ReleaseMode::Deny, Release::mode);
    for (name, tool) in &tools {
        let source = match &tool.source {
            Some(Some(source)) => id(&source.text()),
            Some(None) | None => server_id,
        };
        let (confidentiality, integrity) = tool.emits.as_ref().map_or(
            (server.emits.confidentiality(), server.emits.integrity()),
            |emission| (emission.confidentiality.level(), emission.integrity.level()),
        );
        let profile = Profile {
            emits: Spoor::new(confidentiality, integrity, SourceSet::single(source)),
            accepts: tool.accepts.as_ref().map_or(server.accepts, clearance),
        };
        let compiled = policy.tool(name);
        assert_eq!(
            compiled.profile, profile,
            "tool {name:?} keeps the server's source, levels, and clearance unless it overrides them"
        );
        assert_eq!(
            compiled.pin.map(|pin| *pin.as_bytes()),
            pin_model(&tool.pin).flatten(),
            "a tool's pin is the digest written"
        );
        assert_eq!(
            compiled.results,
            if tool.results == Some(true) {
                ResultMode::Seal
            } else {
                ResultMode::Reveal
            },
            "results are the mode written, reveal when omitted"
        );
        assert_eq!(
            compiled.echoes_arguments,
            tool.echoes_arguments.unwrap_or(true),
            "echoes_arguments is the flag written, true when omitted"
        );
        assert_eq!(
            compiled.release,
            tool.release.flatten().map_or(server_release, Release::mode),
            "tool {name:?} keeps the server's release mode unless it writes its own"
        );
    }
    assert_eq!(
        policy.tool(""),
        ToolProfile {
            profile: server,
            pin: None,
            results: ResultMode::Reveal,
            echoes_arguments: true,
            release: server_release,
        },
        "an unlisted tool takes the server profile and release mode with no pin"
    );
    let pinned: Vec<(&str, [u8; 32])> = tools
        .iter()
        .filter_map(|(name, tool)| Some((name.as_str(), pin_model(&tool.pin).flatten()?)))
        .collect();
    let listed: Vec<(&str, [u8; 32])> = policy
        .pinned_tools()
        .map(|(name, pin)| (name, *pin.as_bytes()))
        .collect();
    assert_eq!(
        listed, pinned,
        "pinned_tools lists exactly the pinned entries, sorted by name"
    );
}

#[cfg(fuzzing)]
libfuzzer_sys::fuzz_target!(|data: &[u8]| oracle(data));
