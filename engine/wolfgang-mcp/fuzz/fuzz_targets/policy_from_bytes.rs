#![cfg_attr(fuzzing, no_main)]

//! Raw-bytes target for `Policy::from_json`, the operator policy parser.
//!
//! Invariants asserted on every input:
//! * strict admission gates the parser exactly: the result is `Json(e)` iff
//!   `strict::parse(bytes, JsonLimits::DEFAULT)` refuses with `e`;
//! * error text is printable ASCII, so no malformed name is echoed;
//! * a compile-stage refusal names a defect the admitted document has, and a tool name it
//!   carries passes the tool grammar and keys the document's `tools`;
//! * an accepted policy agrees with its document: source ids are positions in the sorted,
//!   deduplicated `sources`; every label names exactly the sources written for it; the server
//!   and each tool emit under their one source; pins are the digests as written; limits are
//!   the written values or their defaults, in range, with `den_bytes / den_entries >=
//!   MIN_ENTRY_BYTES`; omitted inspection is the audit preset; tasks are off unless written
//!   `true`; release is denied unless written, a tool without a mode taking the server's; an
//!   unlisted tool takes the server profile and release mode with no pin; `pinned_tools` lists
//!   exactly the entries that write a pin, sorted by name;
//! * an accepted or compile-refused document's canonical bytes and pretty spelling compile to
//!   the same policy or error. (Spelling still matters to serde: `6.4e1` in an integer field
//!   is a `Syntax` refusal where `64` is not, so `Syntax` refusals are not compared.)
//!
//! serde_json reads a struct from an object or from an array in field order, so the document
//! is read through `member`, which takes either.

use std::collections::{BTreeMap, BTreeSet};

use serde::de::DeserializeOwned;
use serde_json::{Map, Value};
use wolfgang_mcp::{
    canon::canonical_bytes,
    den::{DEFAULT_DEN_BYTES, DEFAULT_DEN_ENTRIES, MIN_ENTRY_BYTES},
    frame::{DEFAULT_MAX_FRAME_BYTES, MAX_FRAME_BYTES},
    policy::{
        DEFAULT_MAX_PENDING, Field, Pinning, Policy, PolicyError, ReleaseMode, ResultMode,
        SourceName, SourceRegistry, ToolProfile,
    },
    strict::{self, JsonLimits},
};
use wolves::{
    Clearance, DataClassification, Integrity, MAX_SCAN_BYTES, MAX_SOURCES, MIN_SCAN_BYTES,
    PolicyGrant, Reach, SourceId, SourceSet, WolfgangConfig, WolfgangConfigError,
};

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

pub fn oracle(data: &[u8]) {
    let outcome = Policy::from_json(data);
    if let Err(error) = &outcome {
        let text = error.to_string();
        assert!(
            text.bytes().all(|b| (b' '..=b'~').contains(&b)),
            "error text is printable ASCII: {text:?}"
        );
    }
    let doc = match strict::parse(data, JsonLimits::DEFAULT) {
        Ok(doc) => doc,
        Err(refusal) => {
            assert_eq!(
                outcome.err(),
                Some(PolicyError::Json(refusal)),
                "a strict refusal is the policy's refusal"
            );
            return;
        }
    };
    match &outcome {
        Ok(policy) => check_accepted(&doc, policy),
        Err(PolicyError::Json(error)) => {
            panic!("an admitted document is never refused as inadmissible JSON: {error:?}")
        }
        Err(PolicyError::Syntax { .. }) => return,
        Err(error) => check_refusal(&doc, error),
    }
    let respellings = [
        canonical_bytes(&doc),
        serde_json::to_vec_pretty(&doc).expect("a Value serializes"),
    ];
    for respelled in respellings {
        match (&outcome, Policy::from_json(&respelled)) {
            (Ok(policy), Ok(again)) => assert_same(&doc, policy, &again),
            (Err(error), Err(again)) => assert_eq!(
                error, &again,
                "a compile-stage refusal depends on the JSON value only"
            ),
            (_, again) => {
                panic!("acceptance depends on the JSON value only: {outcome:?} then {again:?}")
            }
        }
    }
}

#[cfg(fuzzing)]
libfuzzer_sys::fuzz_target!(|data: &[u8]| oracle(data));

/// Field `key` of a struct spelled as an object, or element `position` of one spelled as an
/// array.
fn member<'v>(value: &'v Value, key: &str, position: usize) -> Option<&'v Value> {
    match value {
        Value::Object(map) => map.get(key),
        Value::Array(items) => items.get(position),
        _ => None,
    }
}

/// `member`, reading an explicit `null` as absent, as an `Option` field does.
fn present<'v>(value: &'v Value, key: &str, position: usize) -> Option<&'v Value> {
    member(value, key, position).filter(|item| !item.is_null())
}

fn strings(value: Option<&Value>) -> BTreeSet<&str> {
    value
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(Value::as_str)
        .collect()
}

fn server_of(doc: &Value) -> &Value {
    member(doc, "server", 0).expect("a deserialized policy has a server")
}

fn tools_of(doc: &Value) -> Option<&Map<String, Value>> {
    member(doc, "tools", 6).and_then(Value::as_object)
}

/// A field decoded on its own, through the deserializer the parser uses.
fn decode<T: DeserializeOwned>(value: &Value) -> T {
    serde_json::from_str(&value.to_string())
        .expect("a field of an accepted policy decodes on its own")
}

/// The mode a written `release` names, spelled `"mode"` or, as serde also reads an enum,
/// `{"mode": null}`.
fn release_mode(written: &Value) -> ReleaseMode {
    let name = match written {
        Value::Object(map) => map.keys().next().map(String::as_str),
        other => other.as_str(),
    };
    match name {
        Some("deny") => ReleaseMode::Deny,
        Some("elicit") => ReleaseMode::Elicit,
        _ => panic!("an accepted release is deny or elicit: {written}"),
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

/// Names of `set`; every id must be registered.
fn named(registry: &SourceRegistry, set: SourceSet) -> BTreeSet<&str> {
    let names: BTreeSet<&str> = registry.names(set).map(SourceName::as_str).collect();
    assert_eq!(
        names.len(),
        set.len(),
        "every source id in a compiled label is registered"
    );
    names
}

/// The limit at `position` as compiled: the written value, or its default when absent or null.
fn limit_value(doc: &Value, position: usize) -> u64 {
    let (key, _, _, default) = LIMITS[position];
    member(doc, "limits", 7)
        .and_then(|limits| present(limits, key, position))
        .map_or(default, |value| {
            value
                .as_u64()
                .expect("a deserialized limit is an unsigned integer")
        })
}

/// The source names `field` mentions in the document.
fn mentioned<'v>(doc: &'v Value, field: &Field) -> BTreeSet<&'v str> {
    let server = server_of(doc);
    match field {
        Field::ServerName => member(server, "name", 0)
            .and_then(Value::as_str)
            .into_iter()
            .collect(),
        Field::Floor => {
            strings(member(doc, "floor", 2).and_then(|floor| member(floor, "sources", 2)))
        }
        Field::ServerAccepts => strings(
            member(server, "accepts", 2)
                .and_then(|clearance| present(clearance, "barred_sources", 3)),
        ),
        Field::ToolSource(tool) | Field::ToolAccepts(tool) => {
            assert!(
                valid_tool_name(tool),
                "a tool name in an error passes the tool grammar"
            );
            let entry = tools_of(doc)
                .and_then(|tools| tools.get(tool.as_str()))
                .expect("a tool named in an error keys the document's tools");
            if matches!(field, Field::ToolSource(_)) {
                present(entry, "source", 1)
                    .and_then(Value::as_str)
                    .into_iter()
                    .collect()
            } else {
                strings(
                    present(entry, "accepts", 3)
                        .and_then(|clearance| present(clearance, "barred_sources", 3)),
                )
            }
        }
    }
}

/// A compile-stage refusal names a defect the admitted document has.
fn check_refusal(doc: &Value, error: &PolicyError) {
    let declared = strings(member(doc, "sources", 1));
    match error {
        PolicyError::InvalidServerName => {
            let name = member(server_of(doc), "name", 0)
                .and_then(Value::as_str)
                .expect("a deserialized server has a name");
            assert!(
                !valid_source_name(name),
                "InvalidServerName only for a server name outside the source grammar"
            );
        }
        PolicyError::InvalidSourceName { index } => {
            let name = member(doc, "sources", 1)
                .and_then(|sources| sources.get(*index))
                .and_then(Value::as_str)
                .expect("InvalidSourceName points into sources");
            assert!(
                !valid_source_name(name),
                "InvalidSourceName points at a name outside the source grammar"
            );
        }
        PolicyError::TooManySources { count } => {
            assert_eq!(
                *count,
                declared.len(),
                "TooManySources counts the distinct declared names"
            );
            assert!(*count > MAX_SOURCES, "TooManySources only past MAX_SOURCES");
        }
        PolicyError::UnknownSource { field } => assert!(
            mentioned(doc, field)
                .iter()
                .any(|name| !declared.contains(name)),
            "UnknownSource names a field that mentions an undeclared source"
        ),
        PolicyError::InvalidToolName => assert!(
            tools_of(doc).is_some_and(|tools| tools.keys().any(|name| !valid_tool_name(name))),
            "InvalidToolName only when a tools key fails the tool grammar"
        ),
        PolicyError::Grant(error) => {
            panic!(
                "wolves validates a grant as it reads it, so compilation never refuses one: {error}"
            )
        }
        PolicyError::Inspection(WolfgangConfigError::ScanLimitOutOfRange { max_scan_bytes }) => {
            let written = member(doc, "inspection", 4)
                .and_then(|inspection| present(inspection, "max_scan_bytes", 5))
                .and_then(Value::as_u64);
            assert_eq!(
                written,
                u64::try_from(*max_scan_bytes).ok(),
                "a refused scan limit is the one written"
            );
            assert!(
                !(MIN_SCAN_BYTES..=MAX_SCAN_BYTES).contains(max_scan_bytes),
                "only an out-of-range scan limit is refused"
            );
        }
        PolicyError::LimitOutOfRange { limit } => {
            let position = LIMITS
                .iter()
                .position(|(key, ..)| key == limit)
                .expect("LimitOutOfRange names a limits field");
            let values: [u64; 7] = core::array::from_fn(|index| limit_value(doc, index));
            let in_range =
                |index: usize| (LIMITS[index].1..=LIMITS[index].2).contains(&values[index]);
            let starved =
                (0..LIMITS.len()).all(&in_range) && values[5] / values[4] < MIN_ENTRY_BYTES as u64;
            assert!(
                !in_range(position) || (*limit == "den_bytes" && starved),
                "LimitOutOfRange names a limit outside its range, or den_bytes below MIN_ENTRY_BYTES per entry"
            );
        }
        PolicyError::Json(_) | PolicyError::Syntax { .. } => {
            unreachable!("strict and schema refusals are not compile-stage")
        }
    }
}

fn check_levels(confidentiality: DataClassification, integrity: Integrity, written: &Value) {
    let confidentiality_written =
        member(written, "confidentiality", 0).expect("written levels have a confidentiality");
    let integrity_written =
        member(written, "integrity", 1).expect("written levels have an integrity");
    assert_eq!(
        confidentiality,
        decode::<DataClassification>(confidentiality_written),
        "a label's confidentiality is the one written"
    );
    assert_eq!(
        integrity,
        decode::<Integrity>(integrity_written),
        "a label's integrity is the one written"
    );
}

fn check_clearance(registry: &SourceRegistry, clearance: Clearance, written: &Value) {
    let bound = "a written clearance has its three bounds";
    assert_eq!(
        clearance.max_confidentiality(),
        decode::<DataClassification>(member(written, "max_confidentiality", 0).expect(bound)),
        "a clearance's confidentiality bound is the one written"
    );
    assert_eq!(
        clearance.min_integrity(),
        decode::<Integrity>(member(written, "min_integrity", 1).expect(bound)),
        "a clearance's integrity bound is the one written"
    );
    assert_eq!(
        clearance.reach(),
        decode::<Reach>(member(written, "reach", 2).expect(bound)),
        "a clearance's reach is the one written"
    );
    assert_eq!(
        named(registry, clearance.barred_sources()),
        strings(present(written, "barred_sources", 3)),
        "a clearance bars exactly the sources written"
    );
}

/// An accepted policy agrees with the document it compiled from.
fn check_accepted(doc: &Value, policy: &Policy) {
    let registry = policy.sources();
    let declared = strings(member(doc, "sources", 1));
    assert_eq!(
        registry.len(),
        declared.len(),
        "the registry holds each distinct declared name once"
    );
    assert!(
        declared.len() <= MAX_SOURCES,
        "at most MAX_SOURCES sources compile"
    );
    for (index, name) in declared.iter().enumerate() {
        let id = SourceId::new(u8::try_from(index).expect("ids fit u8"))
            .expect("ids lie below MAX_SOURCES");
        assert!(
            valid_source_name(name),
            "every declared name matches the source grammar"
        );
        assert_eq!(
            registry.id(name),
            Some(id),
            "a source's id is its position in the sorted, deduplicated list"
        );
        assert_eq!(
            registry.name(id).map(SourceName::as_str),
            Some(*name),
            "id and name invert each other"
        );
    }

    let server = server_of(doc);
    let server_name = member(server, "name", 0)
        .and_then(Value::as_str)
        .expect("an accepted server has a name");
    assert_eq!(
        policy.server().as_str(),
        server_name,
        "the server is the name written"
    );
    let server_id = registry
        .id(server_name)
        .expect("the server is a declared source");
    let profile = policy.server_profile();
    assert_eq!(
        profile.emits.sources(),
        SourceSet::single(server_id),
        "the server emits under its own source alone"
    );
    check_levels(
        profile.emits.confidentiality(),
        profile.emits.integrity(),
        member(server, "emits", 1).expect("an accepted server has an emission"),
    );
    check_clearance(
        registry,
        profile.accepts,
        member(server, "accepts", 2).expect("an accepted server has a clearance"),
    );
    assert_eq!(
        policy
            .instructions_pin()
            .map(|pin| pin.to_string())
            .as_deref(),
        present(server, "instructions_pin", 3).and_then(Value::as_str),
        "the instructions pin is the digest as written"
    );
    let server_release = member(server, "release", 4).map_or(ReleaseMode::Deny, release_mode);
    assert_eq!(
        policy.tasks(),
        member(server, "tasks", 5)
            .is_some_and(|tasks| tasks.as_bool().expect("a deserialized flag is a bool")),
        "tasks are the flag written, off when omitted"
    );

    let floor = member(doc, "floor", 2).expect("an accepted policy has a floor");
    check_levels(
        policy.floor().confidentiality(),
        policy.floor().integrity(),
        floor,
    );
    assert_eq!(
        named(registry, policy.floor().sources()),
        strings(member(floor, "sources", 2)),
        "the floor names exactly the sources written"
    );

    for (name, entry) in tools_of(doc).into_iter().flatten() {
        assert!(
            valid_tool_name(name),
            "every accepted tools key passes the tool grammar"
        );
        let tool = policy.tool(name);
        let source = present(entry, "source", 1).map_or(server_name, |source| {
            source.as_str().expect("a deserialized source is a string")
        });
        let source_id = registry.id(source).expect("a tool's source is declared");
        assert_eq!(
            tool.profile.emits.sources(),
            SourceSet::single(source_id),
            "a tool emits under its one source, the server's unless overridden"
        );
        match present(entry, "emits", 2) {
            Some(emission) => check_levels(
                tool.profile.emits.confidentiality(),
                tool.profile.emits.integrity(),
                emission,
            ),
            None => assert_eq!(
                (
                    tool.profile.emits.confidentiality(),
                    tool.profile.emits.integrity()
                ),
                (profile.emits.confidentiality(), profile.emits.integrity()),
                "a tool without an emission inherits the server's levels"
            ),
        }
        match present(entry, "accepts", 3) {
            Some(clearance) => check_clearance(registry, tool.profile.accepts, clearance),
            None => assert_eq!(
                tool.profile.accepts, profile.accepts,
                "a tool without a clearance inherits the server's"
            ),
        }
        assert_eq!(
            tool.pin.map(|pin| pin.to_string()).as_deref(),
            present(entry, "pin", 0).and_then(Value::as_str),
            "a pin is the digest as written"
        );
        assert_eq!(
            tool.results,
            present(entry, "results", 4).map_or(ResultMode::Reveal, decode),
            "results are the mode written, reveal when omitted"
        );
        assert_eq!(
            tool.echoes_arguments,
            present(entry, "echoes_arguments", 5)
                .is_none_or(|echoes| { echoes.as_bool().expect("a deserialized flag is a bool") }),
            "echoes_arguments is the flag written, true when omitted"
        );
        assert_eq!(
            tool.release,
            present(entry, "release", 6).map_or(server_release, release_mode),
            "a tool's release is the mode written, the server's when omitted"
        );
    }
    let written_pins: BTreeMap<&str, &str> = tools_of(doc)
        .into_iter()
        .flatten()
        .filter_map(|(name, entry)| Some((name.as_str(), present(entry, "pin", 0)?.as_str()?)))
        .collect();
    let pinned: Vec<(&str, String)> = policy
        .pinned_tools()
        .map(|(name, pin)| (name, pin.to_string()))
        .collect();
    assert!(
        pinned
            .iter()
            .map(|(name, pin)| (*name, pin.as_str()))
            .eq(written_pins),
        "pinned_tools lists exactly the entries that write a pin, sorted by name: {pinned:?}"
    );
    assert_eq!(
        policy.tool(""),
        ToolProfile {
            profile,
            pin: None,
            results: ResultMode::Reveal,
            echoes_arguments: true,
            release: server_release,
        },
        "an unlisted tool takes the server profile and release mode with no pin"
    );

    assert_eq!(
        policy.grant(),
        &decode::<PolicyGrant>(member(doc, "grant", 3).expect("an accepted policy has a grant")),
        "the grant is the one written"
    );
    let inspection = member(doc, "inspection", 4).map_or_else(WolfgangConfig::audit_preset, decode);
    assert_eq!(
        policy.inspection(),
        &inspection,
        "inspection is the one written, the audit preset when omitted"
    );
    assert!(
        policy.inspection().validate().is_ok(),
        "an accepted inspection config validates"
    );
    assert_eq!(
        policy.pinning(),
        member(doc, "pinning", 5).map_or(Pinning::Enforce, decode),
        "pinning is the one written, enforce when omitted"
    );

    let limits = policy.limits();
    let compiled = [
        limits.frame.max_bytes,
        limits.frame.json.max_depth,
        limits.frame.json.max_nodes,
        limits.max_pending,
        limits.den_entries,
        limits.den_bytes,
        limits.max_tasks,
    ];
    for (position, (&(key, low, high, _), value)) in LIMITS.iter().zip(compiled).enumerate() {
        let written = limit_value(doc, position);
        assert_eq!(
            value as u64, written,
            "limits.{key} is the value written or its default"
        );
        assert!(
            (low..=high).contains(&written),
            "limits.{key} lies in its range"
        );
    }
    assert!(
        limits.den_bytes / limits.den_entries >= MIN_ENTRY_BYTES,
        "each den entry is allowed at least MIN_ENTRY_BYTES"
    );
}

/// Two compilations of one JSON value agree on everything a policy exposes.
fn assert_same(doc: &Value, a: &Policy, b: &Policy) {
    let same = "a respelled document compiles to the same policy";
    assert_eq!(a.server(), b.server(), "{same}");
    assert_eq!(a.instructions_pin(), b.instructions_pin(), "{same}");
    assert_eq!(a.sources(), b.sources(), "{same}");
    assert_eq!(a.floor(), b.floor(), "{same}");
    assert_eq!(a.server_profile(), b.server_profile(), "{same}");
    assert_eq!(a.tasks(), b.tasks(), "{same}");
    assert!(a.pinned_tools().eq(b.pinned_tools()), "{same}");
    assert_eq!(a.grant(), b.grant(), "{same}");
    assert_eq!(a.inspection(), b.inspection(), "{same}");
    assert_eq!(a.pinning(), b.pinning(), "{same}");
    assert_eq!(a.limits(), b.limits(), "{same}");
    let listed = tools_of(doc)
        .into_iter()
        .flat_map(|tools| tools.keys().map(String::as_str));
    for name in listed.chain([""]) {
        assert_eq!(a.tool(name), b.tool(name), "{same}: tool {name:?}");
    }
}
