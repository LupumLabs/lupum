#![cfg_attr(fuzzing, no_main)]

//! Fuzz target for writing frames: `Frame::to_line` against `read_line`, over frames admitted
//! from raw lines (and batch elements) and frames built by `Frame::request`, `notification`,
//! `response`, `failure`, and `failure_code` from generated ids, methods, and payloads.
//!
//! Frames are written from the tree the firewall inspected, never from the bytes it received,
//! so a written line must read back as that very frame; anything else would hand a peer a
//! message the firewall never checked.
//!
//! The first byte picks the leg: even reads the rest as a line, odd builds a frame from it.
//!
//! Invariants asserted on every input:
//! * `to_line` ends with its only newline (serialized JSON never holds a raw newline);
//! * `read_line` of the written line is the frame written, kind and body (identity), writing
//!   it again yields the same bytes (idempotence), and an admitted frame's line holds the very
//!   tree admission read;
//! * the written line salvages to the one envelope its kind implies;
//! * a built failure carries the integer `code` and string `message` it was given, and omits
//!   `id` rather than writing `null` when it has none;
//! * a built frame whose payload holds a key in serde_json's private namespace is refused as
//!   `ReservedKey`, never read back as something else;
//! * a written line over the byte budget (writing can grow a frame: `1e2` becomes `1e+2`) is
//!   refused for its size, and only lines within it are held to the laws above.

use arbitrary::{Result, Unstructured};
use serde_json::{Map, Number, Value};
use wolfgang_mcp::frame::{
    Envelope, Frame, FrameError, FrameKind, FrameLimits, IdEvidence, Inbound, RequestId,
    RpcErrorCode, Salvage, Shape, read_line, salvage,
};
use wolfgang_mcp::strict::{self, JsonLimits, MAX_DEPTH, StrictError};

/// Admission's grammar with its budgets opened, so only the grammar decides.
const OPEN: JsonLimits = JsonLimits {
    max_depth: MAX_DEPTH,
    max_nodes: usize::MAX,
};
/// Prefix of the keys serde_json reserves; admission refuses them at any depth.
const RESERVED: &str = "$serde_json::private::";
/// Payload nesting; with the envelope it stays far inside admission's depth limit.
const MAX_NEST: u32 = 4;
const KEYS: &[&str] = &[
    "id",
    "method",
    "result",
    "error",
    "jsonrpc",
    "params",
    "text",
    "$serde_json::private::Number",
    "$serde_json::private::RawValue",
];
const CODES: &[RpcErrorCode] = &[
    RpcErrorCode::ParseError,
    RpcErrorCode::InvalidRequest,
    RpcErrorCode::MethodNotFound,
    RpcErrorCode::InvalidParams,
    RpcErrorCode::InternalError,
    RpcErrorCode::Refused,
];

pub fn oracle(data: &[u8]) {
    let Some((&leg, rest)) = data.split_first() else {
        return;
    };
    if leg % 2 == 0 {
        admitted(rest);
    } else {
        let _ = built(&mut Unstructured::new(rest));
    }
}

#[cfg(fuzzing)]
libfuzzer_sys::fuzz_target!(|data: &[u8]| oracle(data));

/// Writes back every frame admission reads from `line`.
fn admitted(line: &[u8]) {
    match read_line(line, FrameLimits::DEFAULT) {
        Ok(Inbound::Frame(frame)) => {
            let tree = strict::parse(line, OPEN).expect("read_line admits only what strict admits");
            assert_eq!(
                written(&frame),
                tree,
                "a frame is written from the tree admission read"
            );
        }
        Ok(Inbound::Batch(elements)) => {
            for element in elements {
                if let Ok(frame) = Frame::from_value(element.clone()) {
                    assert_eq!(
                        written(&frame),
                        element,
                        "a batch element is written from the tree admission read"
                    );
                }
            }
        }
        Err(_) => {}
    }
}

/// Builds a frame from generated parts and writes it back.
fn built(u: &mut Unstructured<'_>) -> Result<()> {
    let id = request_id(u)?;
    let method: String = u.arbitrary()?;
    let message: String = u.arbitrary()?;
    // The frame, whether a payload holds a reserved key, and a failure's id and code.
    let (frame, reserved_key, failure) = match u.int_in_range(0..=4u8)? {
        0 => {
            let params = payload(u, 0)?;
            let reserved_key = reserved(&params);
            (Frame::request(id, &method, params), reserved_key, None)
        }
        1 => {
            let params = payload(u, 0)?;
            let reserved_key = reserved(&params);
            (Frame::notification(&method, params), reserved_key, None)
        }
        2 => {
            let result = payload(u, 0)?;
            let reserved_key = reserved(&result);
            (Frame::response(id, result), reserved_key, None)
        }
        3 => {
            let id = if u.arbitrary()? { Some(id) } else { None };
            let code = *u.choose(CODES)?;
            let frame = Frame::failure(id.clone(), code, &message);
            (frame, false, Some((id, code.code())))
        }
        _ => {
            let id = if u.arbitrary()? { Some(id) } else { None };
            let code: i64 = u.arbitrary()?;
            let data = if u.arbitrary()? {
                Some(payload(u, 0)?)
            } else {
                None
            };
            let reserved_key = data.as_ref().is_some_and(reserved);
            let frame = Frame::failure_code(id.clone(), code, &message, data);
            (frame, reserved_key, Some((id, code)))
        }
    };
    if reserved_key {
        let line = frame.to_line();
        let text = &line[..line.len() - 1];
        if !oversized(text) {
            assert_eq!(
                read_line(text, FrameLimits::DEFAULT),
                Err(FrameError::Json(StrictError::ReservedKey)),
                "a key in serde_json's private namespace is refused at any depth"
            );
        }
        return Ok(());
    }
    let tree = written(&frame);
    if let Some((id, code)) = failure {
        let error = frame
            .error()
            .and_then(Value::as_object)
            .expect("a failure carries an error object");
        assert_eq!(
            error.get("code").and_then(Value::as_i64),
            Some(code),
            "a failure carries its integer code"
        );
        assert_eq!(
            error.get("message").and_then(Value::as_str),
            Some(message.as_str()),
            "a failure carries its string message"
        );
        assert_eq!(
            tree.get("id").is_some(),
            id.is_some(),
            "a failure without an id omits the member rather than writing null"
        );
    }
    Ok(())
}

/// Whether a written line is over the byte budget, checking that it is then refused for its size.
fn oversized(text: &[u8]) -> bool {
    let max = FrameLimits::DEFAULT.max_bytes;
    if text.len() <= max {
        return false;
    }
    assert_eq!(
        read_line(text, FrameLimits::DEFAULT),
        Err(FrameError::TooLarge {
            len: text.len(),
            max
        }),
        "a written line over the byte budget is refused for its size"
    );
    true
}

/// Writes `frame`, checks it reads back as itself, and returns the written tree.
fn written(frame: &Frame) -> Value {
    let line = frame.to_line();
    assert_eq!(
        line.last(),
        Some(&b'\n'),
        "a written frame ends with its newline"
    );
    assert_eq!(
        line.iter().filter(|&&b| b == b'\n').count(),
        1,
        "serialized JSON never holds a raw newline"
    );
    let text = &line[..line.len() - 1];
    if oversized(text) {
        return strict::parse(text, OPEN).expect("a written frame is admissible JSON");
    }
    let read = match read_line(text, FrameLimits::DEFAULT) {
        Ok(Inbound::Frame(read)) => read,
        other => panic!("a written frame reads back as a frame, not {other:?}"),
    };
    assert_eq!(
        &read, frame,
        "read_line of to_line is the identity on frames"
    );
    assert_eq!(
        read.to_line(),
        line,
        "writing a frame read back yields the same bytes"
    );
    let tree = strict::parse(text, OPEN).expect("a frame read back is admissible");
    assert_eq!(
        salvage(text),
        Salvage {
            envelopes: vec![of_kind(frame.kind(), &tree)],
            unseen: false,
        },
        "a written frame salvages to the envelope its kind implies"
    );
    tree
}

/// The envelope a classified frame implies; `tree` is its admitted value.
fn of_kind(kind: &FrameKind, tree: &Value) -> Envelope {
    let (id, shape) = match kind {
        FrameKind::Request { id, .. } => (IdEvidence::Known(id.clone()), Shape::Request),
        FrameKind::Notification { .. } => (IdEvidence::Absent, Shape::Request),
        FrameKind::Response { id } | FrameKind::Failure { id: Some(id) } => {
            (IdEvidence::Known(id.clone()), Shape::Answer)
        }
        // An idless failure omits `id` or carries `null`, which names no request.
        FrameKind::Failure { id: None } if tree.get("id").is_some() => {
            (IdEvidence::Unusable, Shape::Answer)
        }
        FrameKind::Failure { id: None } => (IdEvidence::Absent, Shape::Answer),
    };
    Envelope {
        id,
        shape,
        complete: true,
    }
}

fn request_id(u: &mut Unstructured<'_>) -> Result<RequestId> {
    Ok(if u.arbitrary()? {
        RequestId::Integer(u.arbitrary()?)
    } else {
        RequestId::Text(u.arbitrary()?)
    })
}

/// A payload whose numbers admission reads back with the same text.
fn payload(u: &mut Unstructured<'_>, depth: u32) -> Result<Value> {
    let last = if depth >= MAX_NEST { 5u8 } else { 7 };
    Ok(match u.int_in_range(0..=last)? {
        0 => Value::Null,
        1 => Value::Bool(u.arbitrary()?),
        2 => Value::from(u.arbitrary::<i64>()?),
        3 => Value::from(u.arbitrary::<u64>()?),
        4 => {
            // Spelled with a fraction and an exponent; admission keeps the exact text.
            let text = format!(
                "{}.{}e{}",
                u.arbitrary::<i32>()?,
                u.arbitrary::<u16>()?,
                u.arbitrary::<i16>()?
            );
            Value::Number(text.parse::<Number>().expect("a well-formed JSON number"))
        }
        5 => Value::String(u.arbitrary()?),
        6 => {
            let mut items = Vec::new();
            for _ in 0..u.int_in_range(0..=4u8)? {
                items.push(payload(u, depth + 1)?);
            }
            Value::Array(items)
        }
        _ => {
            let mut map = Map::new();
            for _ in 0..u.int_in_range(0..=4u8)? {
                let key = if u.ratio(1u8, 2)? {
                    (*u.choose(KEYS)?).to_owned()
                } else {
                    u.arbitrary()?
                };
                map.insert(key, payload(u, depth + 1)?);
            }
            Value::Object(map)
        }
    })
}

/// Whether any key in `value` lies in serde_json's private namespace.
fn reserved(value: &Value) -> bool {
    match value {
        Value::Array(items) => items.iter().any(reserved),
        Value::Object(map) => map
            .iter()
            .any(|(key, value)| key.starts_with(RESERVED) || reserved(value)),
        _ => false,
    }
}
