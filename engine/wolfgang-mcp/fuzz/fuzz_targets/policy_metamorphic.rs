#![cfg_attr(fuzzing, no_main)]

//! Metamorphic target for `Policy::from_json`: rewrites of an accepted policy whose effect the
//! policy contract fixes. Input: one length byte `n`, then `n` tape bytes read as (op, argument)
//! pairs, then the policy document. Each op rewrites the admitted value of the current policy,
//! recompiles it, and carries the result forward when it is accepted. Ops by `byte % 8`: 0
//! reorders and repeats `sources`, 1 declares a fresh source, 2 undeclares one, 3 adds an empty
//! tool, 4 spells out a tool's inherited fields, 5 spells out omitted defaults, 6 repeats a
//! top-level key, 7 rewrites the server's release mode and tasks flag.
//!
//! Invariants asserted, each against the policy before the rewrite:
//! * reordering and repeating `sources` entries compiles to the same policy, ids included:
//!   ids are positions in the sorted, deduplicated list;
//! * declaring one more unused source keeps every label naming the same sources, and is refused
//!   as `TooManySources { count: MAX_SOURCES + 1 }` exactly when the registry was full;
//! * a field that writes a source (`server.name`, `floor.sources`, a `barred_sources`, a tool's
//!   `source`) names it once compiled;
//! * undeclaring a source is accepted, every label naming the same sources, exactly when no
//!   field writes it; otherwise it is refused as `UnknownSource` naming a field that writes it;
//! * an empty `tools` entry, or one spelling out the server's source, emission, clearance, and
//!   release mode, compiles to what the tool had before: tool profiles only override;
//! * spelling out omitted defaults (audit-preset inspection, enforce pinning, denied release,
//!   tasks off, default limits, under either spelling of `server` and `limits`) compiles to the
//!   same policy;
//! * `server.release` sets the mode of every tool that writes none, unlisted ones included, and
//!   `server.tasks` sets the tasks flag; neither changes anything else;
//! * a rewrite that adds values past the default node budget is refused as `TooManyNodes`;
//! * repeating a top-level key, its first byte written as a `\u` escape, is refused as
//!   `DuplicateKey`;
//! * every source id in a compiled label is registered.
//!
//! A policy whose views would spell out more than `MAX_VIEW_NAMES` source names ends the input,
//! so memory and time stay bounded.

use std::collections::BTreeSet;

use serde_json::{Map, Value, json};
use wolfgang_mcp::{
    canon::{Digest, canonical_bytes},
    den::{DEFAULT_DEN_BYTES, DEFAULT_DEN_ENTRIES},
    frame::DEFAULT_MAX_FRAME_BYTES,
    policy::{
        DEFAULT_MAX_PENDING, Field, Limits, Pinning, Policy, PolicyError, ReleaseMode, ResultMode,
        SourceRegistry,
    },
    strict::{self, JsonLimits, StrictError},
    tasks::DEFAULT_MAX_TASKS,
};
use wolves::{
    Clearance, DataClassification, Integrity, MAX_SOURCES, PolicyGrant, Reach, SourceId, SourceSet,
    Spoor, WolfgangConfig,
};

#[derive(Debug, PartialEq)]
struct NamedSpoor {
    confidentiality: DataClassification,
    integrity: Integrity,
    sources: Vec<String>,
}

#[derive(Debug, PartialEq)]
struct NamedClearance {
    max_confidentiality: DataClassification,
    min_integrity: Integrity,
    barred_sources: Vec<String>,
    reach: Reach,
}

#[derive(Debug, PartialEq)]
struct NamedTool {
    emits: NamedSpoor,
    accepts: NamedClearance,
    pin: Option<Digest>,
    results: ResultMode,
    echoes_arguments: bool,
    release: ReleaseMode,
}

/// What a policy exposes, source sets spelled as names so registries of different sizes compare.
#[derive(Debug, PartialEq)]
struct View {
    server: String,
    instructions_pin: Option<Digest>,
    floor: NamedSpoor,
    server_emits: NamedSpoor,
    server_accepts: NamedClearance,
    grant: PolicyGrant,
    inspection: WolfgangConfig,
    pinning: Pinning,
    tasks: bool,
    limits: Limits,
    tools: Vec<(String, NamedTool)>,
    pinned_tools: Vec<(String, Digest)>,
}

/// Most source names one view may spell out (two labels per tool and the unlisted default), so
/// views stay small whatever the document; no policy within the documented input size nears it.
const MAX_VIEW_NAMES: usize = 1 << 15;

/// A field as an ordered key, so membership tests stay logarithmic.
fn field_key(field: &Field) -> (u8, &str) {
    match field {
        Field::ServerName => (0, ""),
        Field::Floor => (1, ""),
        Field::ServerAccepts => (2, ""),
        Field::ToolSource(tool) => (3, tool),
        Field::ToolAccepts(tool) => (4, tool),
    }
}

/// Names of `set` in id order, which is name order; every id must be registered.
fn named(registry: &SourceRegistry, set: SourceSet) -> Vec<String> {
    let names: Vec<String> = registry
        .names(set)
        .map(|name| name.as_str().to_owned())
        .collect();
    assert_eq!(
        names.len(),
        set.len(),
        "every source id in a compiled label is registered"
    );
    names
}

fn named_spoor(registry: &SourceRegistry, spoor: Spoor) -> NamedSpoor {
    NamedSpoor {
        confidentiality: spoor.confidentiality(),
        integrity: spoor.integrity(),
        sources: named(registry, spoor.sources()),
    }
}

fn named_clearance(registry: &SourceRegistry, clearance: Clearance) -> NamedClearance {
    NamedClearance {
        max_confidentiality: clearance.max_confidentiality(),
        min_integrity: clearance.min_integrity(),
        barred_sources: named(registry, clearance.barred_sources()),
        reach: clearance.reach(),
    }
}

/// Reads `probes` and the unlisted default (the empty name, never a valid key).
fn view(policy: &Policy, probes: &BTreeSet<String>) -> View {
    let registry = policy.sources();
    let tools = probes
        .iter()
        .map(String::as_str)
        .chain([""])
        .map(|name| {
            let tool = policy.tool(name);
            let named_tool = NamedTool {
                emits: named_spoor(registry, tool.profile.emits),
                accepts: named_clearance(registry, tool.profile.accepts),
                pin: tool.pin,
                results: tool.results,
                echoes_arguments: tool.echoes_arguments,
                release: tool.release,
            };
            (name.to_owned(), named_tool)
        })
        .collect();
    View {
        server: policy.server().as_str().to_owned(),
        instructions_pin: policy.instructions_pin(),
        floor: named_spoor(registry, policy.floor()),
        server_emits: named_spoor(registry, policy.server_profile().emits),
        server_accepts: named_clearance(registry, policy.server_profile().accepts),
        grant: policy.grant().clone(),
        inspection: policy.inspection().clone(),
        pinning: policy.pinning(),
        tasks: policy.tasks(),
        limits: policy.limits(),
        tools,
        pinned_tools: policy
            .pinned_tools()
            .map(|(name, pin)| (name.to_owned(), pin))
            .collect(),
    }
}

/// Registered names in id order.
fn registry_names(registry: &SourceRegistry) -> Vec<String> {
    (0..registry.len())
        .map(|index| {
            let id = SourceId::new(u8::try_from(index).expect("ids fit u8"))
                .expect("ids lie below MAX_SOURCES");
            registry
                .name(id)
                .expect("every id below len is registered")
                .as_str()
                .to_owned()
        })
        .collect()
}

/// Fields whose compiled label names `gone`: a superset of those that write it, since a tool
/// inherits the server's source and clearance.
fn labelled_fields(policy: &Policy, probes: &BTreeSet<String>, gone: &str) -> Vec<Field> {
    let registry = policy.sources();
    let names_gone = |set: SourceSet| named(registry, set).iter().any(|name| name == gone);
    let mut fields = Vec::new();
    if policy.server().as_str() == gone {
        fields.push(Field::ServerName);
    }
    if names_gone(policy.floor().sources()) {
        fields.push(Field::Floor);
    }
    if names_gone(policy.server_profile().accepts.barred_sources()) {
        fields.push(Field::ServerAccepts);
    }
    for tool in probes {
        let profile = policy.tool(tool).profile;
        if names_gone(profile.emits.sources()) {
            fields.push(Field::ToolSource(tool.clone()));
        }
        if names_gone(profile.accepts.barred_sources()) {
            fields.push(Field::ToolAccepts(tool.clone()));
        }
    }
    fields
}

/// Field `key` of a struct spelled as an object, or element `position` of one spelled as an
/// array.
fn member<'v>(value: &'v Value, key: &str, position: usize) -> Option<&'v Value> {
    match value {
        Value::Object(map) => map.get(key),
        Value::Array(items) => items.get(position),
        _ => None,
    }
}

/// Fields whose written value names `gone`, read from the document at the schema's positions.
/// These are the fields compile looks up, so undeclaring `gone` breaks exactly these.
fn written_fields(doc: &Value, probes: &BTreeSet<String>, gone: &str) -> Vec<Field> {
    let lists_gone = |list: Option<&Value>| {
        list.and_then(Value::as_array)
            .is_some_and(|items| items.iter().any(|item| item.as_str() == Some(gone)))
    };
    let server = doc.get("server").expect("an accepted policy has a server");
    let mut fields = Vec::new();
    if member(server, "name", 0).and_then(Value::as_str) == Some(gone) {
        fields.push(Field::ServerName);
    }
    if lists_gone(
        doc.get("floor")
            .and_then(|floor| member(floor, "sources", 2)),
    ) {
        fields.push(Field::Floor);
    }
    if lists_gone(
        member(server, "accepts", 2).and_then(|clearance| member(clearance, "barred_sources", 3)),
    ) {
        fields.push(Field::ServerAccepts);
    }
    let tools = doc.get("tools").and_then(Value::as_object);
    for tool in probes {
        let entry = tools
            .and_then(|tools| tools.get(tool))
            .expect("probes are the document's tool keys");
        if member(entry, "source", 1).and_then(Value::as_str) == Some(gone) {
            fields.push(Field::ToolSource(tool.clone()));
        }
        if lists_gone(
            member(entry, "accepts", 3)
                .and_then(|clearance| member(clearance, "barred_sources", 3)),
        ) {
            fields.push(Field::ToolAccepts(tool.clone()));
        }
    }
    fields
}

/// Values in `value`, as strict admission charges them: one per value, keys free.
fn nodes(value: &Value) -> usize {
    1 + match value {
        Value::Array(items) => items.iter().map(nodes).sum(),
        Value::Object(map) => map.values().map(nodes).sum(),
        _ => 0,
    }
}

fn tool_keys(doc: &Value) -> BTreeSet<String> {
    doc.get("tools")
        .and_then(Value::as_object)
        .map(|tools| tools.keys().cloned().collect())
        .unwrap_or_default()
}

fn compile(doc: &Value) -> Result<Policy, PolicyError> {
    Policy::from_json(&serde_json::to_vec(doc).expect("a Value serializes"))
}

/// Recompiles a rewrite that adds values. `None` once it outgrows the default node budget
/// `from_json` applies, after checking the refusal: such a rewrite is out of play.
fn compile_grown(doc: &Value) -> Option<Result<Policy, PolicyError>> {
    let compiled = compile(doc);
    if nodes(doc) <= JsonLimits::DEFAULT.max_nodes {
        return Some(compiled);
    }
    assert_eq!(
        compiled.err(),
        Some(PolicyError::Json(StrictError::TooManyNodes)),
        "a rewrite past the node budget is refused as TooManyNodes"
    );
    None
}

/// Default limits in schema field order, which is also their position in an array spelling.
fn default_limits() -> [(&'static str, Value); 7] {
    [
        ("max_frame_bytes", json!(DEFAULT_MAX_FRAME_BYTES)),
        ("max_json_depth", json!(JsonLimits::DEFAULT.max_depth)),
        ("max_json_nodes", json!(JsonLimits::DEFAULT.max_nodes)),
        ("max_pending", json!(DEFAULT_MAX_PENDING)),
        ("den_entries", json!(DEFAULT_DEN_ENTRIES)),
        ("den_bytes", json!(DEFAULT_DEN_BYTES)),
        ("max_tasks", json!(DEFAULT_MAX_TASKS)),
    ]
}

/// Defaults of the server's optional fields, which follow its three required ones in the schema.
fn default_server() -> [(&'static str, Value); 3] {
    [
        ("instructions_pin", Value::Null),
        ("release", json!("deny")),
        ("tasks", json!(false)),
    ]
}

/// Writes every optional field the server omits.
fn spell_out_server(server: &mut Value) {
    match server {
        Value::Object(server) => {
            for (key, value) in default_server() {
                server.entry(key).or_insert(value);
            }
        }
        // An array spelling may stop after its required fields.
        Value::Array(server) => {
            let written = server.len().saturating_sub(3);
            server.extend(
                default_server()
                    .into_iter()
                    .skip(written)
                    .map(|(_, value)| value),
            );
        }
        _ => {}
    }
}

pub fn oracle(data: &[u8]) {
    let Some((&length, rest)) = data.split_first() else {
        return;
    };
    let (tape, document) = rest.split_at(usize::from(length).min(rest.len()));
    let Ok(mut policy) = Policy::from_json(document) else {
        return;
    };
    let mut doc = strict::parse(document, JsonLimits::DEFAULT)
        .expect("an accepted policy passed strict admission");
    if !doc.is_object() {
        // The rewrites address top-level fields by name.
        return;
    }
    for op in tape.chunks(2) {
        let arg = usize::from(op.get(1).copied().unwrap_or(0));
        let probes = tool_keys(&doc);
        let registered = registry_names(policy.sources());
        if (probes.len() + 2) * 2 * registered.len() > MAX_VIEW_NAMES {
            return;
        }
        let before = view(&policy, &probes);
        let mut next = doc.clone();
        match op[0] % 8 {
            0 => {
                let Some(Value::Array(list)) = next.get_mut("sources") else {
                    continue;
                };
                let len = list.len();
                if len > 0 {
                    list.rotate_left(arg % len);
                    if arg % 2 == 1 {
                        list.reverse();
                    }
                    let repeated = list[arg % len].clone();
                    list.push(repeated);
                }
                let Some(compiled) = compile_grown(&next) else {
                    continue;
                };
                let again =
                    compiled.expect("reordering or repeating sources keeps a policy accepted");
                assert_eq!(
                    again.sources(),
                    policy.sources(),
                    "ids are positions in the sorted, deduplicated sources"
                );
                assert_eq!(
                    view(&again, &probes),
                    before,
                    "reordering or repeating sources changes nothing"
                );
                (doc, policy) = (next, again);
            }
            1 => {
                let fresh = (0..)
                    .map(|i| format!("fz{arg}x{i}"))
                    .find(|name| !registered.contains(name))
                    .expect("an unbounded search finds a free name");
                let Some(Value::Array(list)) = next.get_mut("sources") else {
                    continue;
                };
                list.push(Value::String(fresh.clone()));
                let Some(compiled) = compile_grown(&next) else {
                    continue;
                };
                match compiled {
                    Ok(again) => {
                        assert!(
                            registered.len() < MAX_SOURCES,
                            "a full registry refuses one more source"
                        );
                        let mut grown = registered.clone();
                        grown.push(fresh);
                        grown.sort();
                        assert_eq!(
                            registry_names(again.sources()),
                            grown,
                            "the registry is the sorted, deduplicated sources"
                        );
                        assert_eq!(
                            view(&again, &probes),
                            before,
                            "an unused source changes no label's sources"
                        );
                        (doc, policy) = (next, again);
                    }
                    Err(error) => {
                        assert_eq!(
                            registered.len(),
                            MAX_SOURCES,
                            "only a full registry refuses an unused source"
                        );
                        assert_eq!(
                            error,
                            PolicyError::TooManySources {
                                count: MAX_SOURCES + 1
                            },
                            "one source past a full registry is TooManySources"
                        );
                    }
                }
            }
            2 => {
                if registered.is_empty() {
                    continue;
                }
                let gone = registered[arg % registered.len()].clone();
                let written = written_fields(&doc, &probes, &gone);
                let labelled = labelled_fields(&policy, &probes, &gone);
                let labelled_keys: BTreeSet<(u8, &str)> = labelled.iter().map(field_key).collect();
                for field in &written {
                    assert!(
                        labelled_keys.contains(&field_key(field)),
                        "a field that writes a source names it once compiled: {field:?}"
                    );
                }
                let Some(Value::Array(list)) = next.get_mut("sources") else {
                    continue;
                };
                list.retain(|name| name.as_str() != Some(gone.as_str()));
                match compile(&next) {
                    Ok(again) => {
                        assert!(
                            written.is_empty(),
                            "undeclaring a written source is refused: {written:?}"
                        );
                        let shrunk: Vec<String> = registered
                            .iter()
                            .filter(|name| **name != gone)
                            .cloned()
                            .collect();
                        assert_eq!(
                            registry_names(again.sources()),
                            shrunk,
                            "the registry is the sorted, deduplicated sources"
                        );
                        assert_eq!(
                            view(&again, &probes),
                            before,
                            "an unwritten source changes no label's sources"
                        );
                        (doc, policy) = (next, again);
                    }
                    Err(PolicyError::UnknownSource { field }) => assert!(
                        written.contains(&field),
                        "UnknownSource names a field that writes the undeclared source: {field:?}"
                    ),
                    Err(error) => {
                        panic!("undeclaring a source is refused only as UnknownSource: {error:?}")
                    }
                }
            }
            3 => {
                let fresh = (0..)
                    .map(|i| format!("fz_tool{arg}x{i}"))
                    .find(|name| !probes.contains(name))
                    .expect("an unbounded search finds a free name");
                let Some(top) = next.as_object_mut() else {
                    continue;
                };
                let Value::Object(tools) = top
                    .entry("tools")
                    .or_insert_with(|| Value::Object(Map::new()))
                else {
                    continue;
                };
                tools.insert(fresh.clone(), json!({}));
                let Some(compiled) = compile_grown(&next) else {
                    continue;
                };
                let again = compiled.expect("an empty tools entry keeps a policy accepted");
                let mut wider = probes.clone();
                wider.insert(fresh);
                assert_eq!(
                    again.sources(),
                    policy.sources(),
                    "a tools entry leaves the registry alone"
                );
                assert_eq!(
                    view(&again, &wider),
                    view(&policy, &wider),
                    "an empty tools entry is the unlisted default"
                );
                (doc, policy) = (next, again);
            }
            4 => {
                let Some(name) = probes.iter().nth(arg % probes.len().max(1)).cloned() else {
                    continue;
                };
                let server = doc.get("server").expect("an accepted policy has a server");
                let denied = json!("deny");
                let inherited = [
                    ("source", member(server, "name", 0)),
                    ("emits", member(server, "emits", 1)),
                    ("accepts", member(server, "accepts", 2)),
                    ("release", member(server, "release", 4).or(Some(&denied))),
                ];
                let Some(entry) = next
                    .get_mut("tools")
                    .and_then(|tools| tools.get_mut(name.as_str()))
                    .and_then(Value::as_object_mut)
                else {
                    continue;
                };
                for (key, value) in inherited {
                    if entry.get(key).is_none_or(Value::is_null) {
                        let value = value
                            .expect("an accepted server has a name, an emission, and a clearance");
                        entry.insert(key.to_owned(), value.clone());
                    }
                }
                let Some(compiled) = compile_grown(&next) else {
                    continue;
                };
                let again =
                    compiled.expect("spelling out inherited fields keeps a policy accepted");
                assert_eq!(
                    again.sources(),
                    policy.sources(),
                    "a tools entry leaves the registry alone"
                );
                assert_eq!(
                    view(&again, &probes),
                    before,
                    "a tool profile only overrides: the server's own fields change nothing"
                );
                (doc, policy) = (next, again);
            }
            5 => {
                let Some(top) = next.as_object_mut() else {
                    continue;
                };
                top.entry("inspection").or_insert_with(|| {
                    serde_json::to_value(WolfgangConfig::audit_preset())
                        .expect("a config serializes")
                });
                top.entry("pinning").or_insert_with(|| json!("enforce"));
                if let Some(server) = top.get_mut("server") {
                    spell_out_server(server);
                }
                match top
                    .entry("limits")
                    .or_insert_with(|| Value::Object(Map::new()))
                {
                    Value::Object(limits) => {
                        for (key, value) in default_limits() {
                            if limits.get(key).is_none_or(Value::is_null) {
                                limits.insert(key.to_owned(), value);
                            }
                        }
                    }
                    // An array spelling lists every field in schema order; `null` reads as omitted.
                    Value::Array(limits) => {
                        for (slot, (_, value)) in limits.iter_mut().zip(default_limits()) {
                            if slot.is_null() {
                                *slot = value;
                            }
                        }
                    }
                    _ => {}
                }
                let Some(compiled) = compile_grown(&next) else {
                    continue;
                };
                let again = compiled.expect("spelled-out defaults keep a policy accepted");
                assert_eq!(
                    again.sources(),
                    policy.sources(),
                    "defaults leave the registry alone"
                );
                assert_eq!(
                    view(&again, &probes),
                    before,
                    "omitted inspection, pinning, release, tasks, and limits mean their defaults"
                );
                (doc, policy) = (next, again);
            }
            6 => {
                let top = doc.as_object().expect("the document stays an object");
                let Some(key) = top.keys().nth(arg % top.len().max(1)) else {
                    continue;
                };
                // Accepted top-level keys are the schema's ASCII field names.
                let Some((&first, tail)) = key.as_bytes().split_first() else {
                    continue;
                };
                let canonical = canonical_bytes(&doc);
                let mut spliced = format!("{{\"\\u{first:04x}").into_bytes();
                spliced.extend_from_slice(tail);
                spliced.extend_from_slice(b"\":null,");
                spliced.extend_from_slice(&canonical[1..]);
                assert_eq!(
                    Policy::from_json(&spliced).err(),
                    Some(PolicyError::Json(StrictError::DuplicateKey)),
                    "a key repeated under an escaped spelling is refused"
                );
            }
            _ => {
                let (elicit, tasks) = (arg % 2 == 1, arg / 2 % 2 == 1);
                let release = json!(if elicit { "elicit" } else { "deny" });
                let Some(server) = next.get_mut("server") else {
                    continue;
                };
                spell_out_server(server);
                match server {
                    Value::Object(server) => {
                        server.insert("release".to_owned(), release);
                        server.insert("tasks".to_owned(), json!(tasks));
                    }
                    Value::Array(server) => {
                        server[4] = release;
                        server[5] = json!(tasks);
                    }
                    _ => continue,
                }
                let Some(compiled) = compile_grown(&next) else {
                    continue;
                };
                let again =
                    compiled.expect("a release mode and a tasks flag keep a policy accepted");
                assert_eq!(
                    again.sources(),
                    policy.sources(),
                    "release and tasks leave the registry alone"
                );
                let tools = doc.get("tools").and_then(Value::as_object);
                let mut expected = before;
                expected.tasks = tasks;
                for (name, tool) in &mut expected.tools {
                    let own = tools
                        .and_then(|tools| tools.get(name.as_str()))
                        .and_then(|entry| member(entry, "release", 6))
                        .is_some_and(|release| !release.is_null());
                    if !own {
                        tool.release = if elicit {
                            ReleaseMode::Elicit
                        } else {
                            ReleaseMode::Deny
                        };
                    }
                }
                assert_eq!(
                    view(&again, &probes),
                    expected,
                    "server.release reaches the tools that write none, and nothing else changes"
                );
                (doc, policy) = (next, again);
            }
        }
    }
}

#[cfg(fuzzing)]
libfuzzer_sys::fuzz_target!(|data: &[u8]| oracle(data));
