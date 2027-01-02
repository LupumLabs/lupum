//! Node-API bindings for `polisd` (`polis.local.v2` wire codecs and private Unix-socket client).

use std::io::ErrorKind;
use std::num::NonZeroU64;
use std::time::{Duration, Instant};

#[cfg(any(target_os = "linux", target_os = "macos"))]
use std::path::PathBuf;
#[cfg(any(target_os = "linux", target_os = "macos"))]
use std::sync::{Arc, Mutex};

use napi::{
    Env, Error, Result, Status, Task,
    bindgen_prelude::{AsyncTask, Buffer},
};
use napi_derive::napi;
#[cfg(any(target_os = "linux", target_os = "macos"))]
use polisd::client::{Client as CoreClient, Frame, UnixDoor as CoreUnixDoor};
use polisd::{
    client::{DeliveryError as CoreDeliveryError, Error as CoreClientError, Fault},
    wire::{
        self, Announcement, Audience as CoreAudience, Capabilities as CoreCapabilities,
        Capability as CoreCapability, Coordinate, Cursor as CoreCursor, Delivery, Effect,
        Envelope as CoreEnvelope, Extension as CoreExtension, Filter,
        Idempotency as CoreIdempotency, Inbox, Message, MessageBody, MessageKind, Nice as CoreNice,
        Origin, Payload, Principal as CorePrincipal, ProtocolError as CoreProtocolError,
        Query as CoreQuery, Receipt as CoreReceipt, Recipients, Refusal as CoreRefusal,
        Reply as CoreReply, Retry as CoreRetry, Selection, Selector, Signal,
        ThreadRef as CoreThreadRef, Topic as CoreTopic, Verb, Write as CoreWrite,
    },
};
use serde_json::{Value, json};

const MAX_TIMEOUT_MS: f64 = 86_400_000.0 * 365.0;
const ERR_PREFIX: &str = "POLISD_ERR:";

fn protocol_code(err: CoreProtocolError) -> &'static str {
    match err {
        CoreProtocolError::Limit => "limit",
        CoreProtocolError::Encoding => "encoding",
        CoreProtocolError::Version => "version",
        CoreProtocolError::Principal => "principal",
        CoreProtocolError::Envelope => "envelope",
        CoreProtocolError::Operation => "operation",
        CoreProtocolError::Effect => "effect",
        CoreProtocolError::Identity => "identity",
        CoreProtocolError::Capabilities => "capabilities",
        CoreProtocolError::Unsupported => "unsupported",
        CoreProtocolError::Payload => "payload",
        CoreProtocolError::Answer => "answer",
        _ => "unknown",
    }
}

fn fault_name(fault: Fault) -> &'static str {
    match fault {
        Fault::Timeout => "timeout",
        Fault::Offline => "offline",
        Fault::Identity => "identity",
        Fault::Busy => "busy",
        Fault::Protocol(_) => "protocol",
        Fault::Io(_) => "io",
        _ => "unknown",
    }
}

fn io_kind_name(kind: ErrorKind) -> &'static str {
    match kind {
        ErrorKind::NotFound => "not_found",
        ErrorKind::PermissionDenied => "permission_denied",
        ErrorKind::ConnectionRefused => "connection_refused",
        ErrorKind::ConnectionReset => "connection_reset",
        ErrorKind::ConnectionAborted => "connection_aborted",
        ErrorKind::NotConnected => "not_connected",
        ErrorKind::BrokenPipe => "broken_pipe",
        ErrorKind::WouldBlock => "would_block",
        ErrorKind::TimedOut => "timed_out",
        ErrorKind::Interrupted => "interrupted",
        ErrorKind::WriteZero => "write_zero",
        ErrorKind::UnexpectedEof => "unexpected_eof",
        ErrorKind::InvalidInput => "invalid_input",
        ErrorKind::InvalidData => "invalid_data",
        _ => "other",
    }
}

fn structured_err(payload: Value) -> Error {
    let encoded = serde_json::to_string(&payload).unwrap_or_else(|_| "{}".to_owned());
    Error::new(Status::GenericFailure, format!("{ERR_PREFIX}{encoded}"))
}

fn proto_err(err: CoreProtocolError) -> Error {
    structured_err(json!({
        "kind": "protocol",
        "code": protocol_code(err),
        "message": err.to_string(),
    }))
}

fn delivery_err(err: CoreDeliveryError) -> Error {
    let (kind, fault) = match err {
        CoreDeliveryError::NotTaken(f) => ("not_taken", f),
        CoreDeliveryError::Unanswered(f) => ("unanswered", f),
    };
    let proto_code = match fault {
        Fault::Protocol(why) => Some(protocol_code(why)),
        _ => None,
    };
    let io_kind = match fault {
        Fault::Io(k) => Some(io_kind_name(k)),
        _ => None,
    };
    structured_err(json!({
        "kind": kind,
        "fault": fault_name(fault),
        "protocolCode": proto_code,
        "ioKind": io_kind,
        "message": err.to_string(),
    }))
}

fn not_taken_fault(fault: Fault) -> Error {
    delivery_err(CoreDeliveryError::NotTaken(fault))
}

fn refusal_to_json(refusal: &CoreRefusal) -> Value {
    let first = refusal.first().map(coord_to_json);
    let state = refusal
        .state()
        .map(|body| serde_json::from_slice::<Value>(&body.encode()).unwrap_or(Value::Null));
    json!({
        "code": refusal.code(),
        "text": refusal.text(),
        "first": first,
        "state": state,
    })
}

fn client_err(err: CoreClientError) -> Error {
    match err {
        CoreClientError::Invalid(why) => proto_err(why),
        CoreClientError::Delivery(why) => delivery_err(why),
        CoreClientError::Refused(refusal) => structured_err(json!({
            "kind": "refused",
            "refusal": refusal_to_json(&refusal),
            "message": format!("{}: {}", refusal.code(), refusal.text()),
        })),
        _ => structured_err(json!({
            "kind": "error",
            "message": err.to_string(),
        })),
    }
}

fn deadline_from_ms(timeout_ms: Option<f64>) -> Result<Instant> {
    let ms = timeout_ms.unwrap_or(5_000.0);
    if !ms.is_finite() || ms < 0.0 || ms > MAX_TIMEOUT_MS {
        return Err(Error::new(
            Status::InvalidArg,
            "timeoutMs must be finite and between 0 and 31536000000",
        ));
    }
    Ok(Instant::now() + Duration::from_secs_f64(ms / 1_000.0))
}

fn parse_effect(raw: &str) -> Result<Effect> {
    match raw {
        "read" => Ok(Effect::Read),
        "write" => Ok(Effect::Write),
        "stream" => Ok(Effect::Stream),
        _ => Err(proto_err(CoreProtocolError::Effect)),
    }
}

fn parse_signal(raw: &str) -> Result<Signal> {
    match raw {
        "ack" => Ok(Signal::Ack),
        "fyi" => Ok(Signal::Fyi),
        "ask" => Ok(Signal::Ask),
        "urgent" => Ok(Signal::Urgent),
        _ => Err(proto_err(CoreProtocolError::Payload)),
    }
}

fn parse_nice_value(val: &Value) -> Result<CoreNice> {
    let raw = val
        .as_i64()
        .ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
    let small = i8::try_from(raw).map_err(|_| proto_err(CoreProtocolError::Payload))?;
    CoreNice::try_from(small).map_err(|_| proto_err(CoreProtocolError::Payload))
}

fn parse_recipients_value(val: &Value) -> Result<Recipients> {
    let arr = val
        .as_array()
        .ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
    let mut names = Vec::with_capacity(arr.len());
    for entry in arr {
        let s = entry
            .as_str()
            .ok_or_else(|| proto_err(CoreProtocolError::Principal))?;
        let p = CorePrincipal::new(s).map_err(|_| proto_err(CoreProtocolError::Principal))?;
        names.push(p);
    }
    Recipients::new(names).map_err(|err| match err {
        wire::RecipientError::TooMany => proto_err(CoreProtocolError::Limit),
        wire::RecipientError::Name(_) => proto_err(CoreProtocolError::Principal),
        _ => proto_err(CoreProtocolError::Payload),
    })
}

fn parse_retry_value(val: &Value) -> Result<CoreRetry> {
    let obj = val
        .as_object()
        .ok_or_else(|| proto_err(CoreProtocolError::Identity))?;
    match obj.get("kind").and_then(Value::as_str) {
        Some("key") => {
            let s = obj
                .get("value")
                .and_then(Value::as_str)
                .ok_or_else(|| proto_err(CoreProtocolError::Identity))?;
            let id = CoreIdempotency::new(s).map_err(|_| proto_err(CoreProtocolError::Identity))?;
            Ok(CoreRetry::Key(id))
        }
        Some("request") => {
            let hex = obj
                .get("hex")
                .and_then(Value::as_str)
                .ok_or_else(|| proto_err(CoreProtocolError::Identity))?;
            if hex.len() != 32
                || !hex
                    .bytes()
                    .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
            {
                return Err(proto_err(CoreProtocolError::Identity));
            }
            let num = u128::from_str_radix(hex, 16)
                .map_err(|_| proto_err(CoreProtocolError::Identity))?;
            Ok(CoreRetry::Request(num.to_be_bytes()))
        }
        _ => Err(proto_err(CoreProtocolError::Identity)),
    }
}

fn parse_extension_value(val: &Value) -> Result<CoreExtension> {
    let obj = val
        .as_object()
        .ok_or_else(|| proto_err(CoreProtocolError::Operation))?;
    let name = obj
        .get("name")
        .and_then(Value::as_str)
        .ok_or_else(|| proto_err(CoreProtocolError::Operation))?;
    let effect = obj
        .get("effect")
        .and_then(Value::as_str)
        .ok_or_else(|| proto_err(CoreProtocolError::Effect))?;
    let cap = CoreCapability::new(name).map_err(proto_err)?;
    let eff = parse_effect(effect)?;
    let mut ext = match obj.get("verb").and_then(Value::as_str) {
        Some(v) if v != name => CoreExtension::for_verb(v, cap, eff).map_err(proto_err)?,
        _ => CoreExtension::new(cap, eff).map_err(proto_err)?,
    };
    if let Some(extras) = obj.get("extraRequires").and_then(Value::as_array) {
        for item in extras {
            let raw = item
                .as_str()
                .ok_or_else(|| proto_err(CoreProtocolError::Capabilities))?;
            let extra_cap = CoreCapability::new(raw).map_err(proto_err)?;
            ext = ext.with_requirement(extra_cap).map_err(proto_err)?;
        }
    }
    Ok(ext)
}

fn parse_slots_json(slots_json: &str) -> Result<Vec<CoreExtension>> {
    let val: Value =
        serde_json::from_str(slots_json).map_err(|_| proto_err(CoreProtocolError::Encoding))?;
    let arr = val
        .as_array()
        .ok_or_else(|| proto_err(CoreProtocolError::Operation))?;
    let mut slots = Vec::with_capacity(arr.len());
    for item in arr {
        slots.push(parse_extension_value(item)?);
    }
    Ok(slots)
}

fn parse_selection(val: Option<&Value>) -> Result<Selection> {
    let Some(val) = val else {
        return Ok(Selection::default());
    };
    if val.is_null() {
        return Ok(Selection::default());
    }
    let arr = val
        .as_array()
        .ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
    let mut items = Vec::with_capacity(arr.len());
    for entry in arr {
        if let Some(s) = entry.as_str() {
            let t = CoreThreadRef::new(s).map_err(|_| proto_err(CoreProtocolError::Payload))?;
            items.push(Selector::Thread(t));
        } else if let Some(obj) = entry.as_object() {
            if obj.len() != 1 {
                return Err(proto_err(CoreProtocolError::Payload));
            }
            if let Some(agent) = obj.get("agent").and_then(Value::as_str) {
                let p = CorePrincipal::new(agent)
                    .map_err(|_| proto_err(CoreProtocolError::Principal))?;
                items.push(Selector::Agent(p));
            } else if let Some(thread) = obj.get("thread").and_then(Value::as_str) {
                let t = CoreThreadRef::new(thread)
                    .map_err(|_| proto_err(CoreProtocolError::Payload))?;
                items.push(Selector::Thread(t));
            } else {
                return Err(proto_err(CoreProtocolError::Payload));
            }
        } else {
            return Err(proto_err(CoreProtocolError::Payload));
        }
    }
    Selection::new(items).map_err(proto_err)
}

fn parse_origin(obj: &serde_json::Map<String, Value>, cont_key: &str) -> Result<Origin> {
    let start = obj.get("start").filter(|v| !v.is_null());
    let cont = obj.get(cont_key).filter(|v| !v.is_null());
    match (start, cont) {
        (None, None) => Ok(Origin::Beginning),
        (Some(s), None) => {
            let text = s
                .as_str()
                .ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
            Ok(Origin::Start(
                CoreCursor::new(text).map_err(|_| proto_err(CoreProtocolError::Payload))?,
            ))
        }
        (None, Some(c)) => {
            let text = c
                .as_str()
                .ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
            Ok(Origin::Continue(
                CoreCursor::new(text).map_err(|_| proto_err(CoreProtocolError::Payload))?,
            ))
        }
        (Some(_), Some(_)) => Err(proto_err(CoreProtocolError::Payload)),
    }
}

fn parse_view(obj: &serde_json::Map<String, Value>) -> Result<Option<wire::View>> {
    let focus = obj.get("focus").and_then(Value::as_bool).unwrap_or(false);
    let only = obj.get("only").filter(|v| !v.is_null());
    let mute = obj.get("mute").filter(|v| !v.is_null());
    let min = obj.get("min").filter(|v| !v.is_null());
    let has_filter = only.is_some() || mute.is_some() || min.is_some();
    if focus && has_filter {
        return Err(proto_err(CoreProtocolError::Payload));
    }
    if focus {
        return Ok(Some(wire::View::Focus));
    }
    if !has_filter {
        return Ok(None);
    }
    let min_signal = match min {
        None => None,
        Some(v) => {
            let s = v
                .as_str()
                .ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
            Some(parse_signal(s)?)
        }
    };
    Ok(Some(wire::View::Filter(Filter {
        only: parse_selection(only)?,
        mute: parse_selection(mute)?,
        min: min_signal,
    })))
}

fn parse_write_spec(spec_json: &str) -> Result<CoreWrite> {
    let val: Value =
        serde_json::from_str(spec_json).map_err(|_| proto_err(CoreProtocolError::Encoding))?;
    let obj = val
        .as_object()
        .ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
    let kind = obj
        .get("kind")
        .and_then(Value::as_str)
        .ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
    match kind {
        "note" => {
            let to = obj
                .get("to")
                .and_then(Value::as_str)
                .ok_or_else(|| proto_err(CoreProtocolError::Principal))?;
            let topic = obj
                .get("topic")
                .and_then(Value::as_str)
                .ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
            let body = obj
                .get("body")
                .and_then(Value::as_str)
                .ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
            let nice = match obj.get("nice").filter(|v| !v.is_null()) {
                Some(v) => parse_nice_value(v)?,
                None => CoreNice::default(),
            };
            let decision = obj
                .get("decision")
                .and_then(Value::as_bool)
                .unwrap_or(false);
            let reuse = obj.get("reuse").and_then(Value::as_bool).unwrap_or(false);
            let dest = wire::Destination::Note {
                to: CorePrincipal::new(to).map_err(|_| proto_err(CoreProtocolError::Principal))?,
                topic: CoreTopic::new(topic).map_err(|_| proto_err(CoreProtocolError::Payload))?,
                reuse,
            };
            let msg = Message::new(
                dest,
                MessageKind::Post { nice, decision },
                MessageBody::new(body).map_err(proto_err)?,
            )
            .map_err(proto_err)?;
            Ok(CoreWrite::Message(msg))
        }
        "post" => {
            let thread = obj
                .get("thread")
                .and_then(Value::as_str)
                .ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
            let body = obj
                .get("body")
                .and_then(Value::as_str)
                .ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
            let nice = match obj.get("nice").filter(|v| !v.is_null()) {
                Some(v) => parse_nice_value(v)?,
                None => CoreNice::default(),
            };
            let decision = obj
                .get("decision")
                .and_then(Value::as_bool)
                .unwrap_or(false);
            let reply = match obj.get("reply").filter(|v| !v.is_null()) {
                Some(v) => Some(
                    v.as_u64()
                        .ok_or_else(|| proto_err(CoreProtocolError::Payload))?,
                ),
                None => None,
            };
            let to = match obj.get("to").filter(|v| !v.is_null()) {
                Some(v) => Some(parse_recipients_value(v)?),
                None => None,
            };
            let dest = wire::Destination::Thread {
                thread: CoreThreadRef::new(thread)
                    .map_err(|_| proto_err(CoreProtocolError::Payload))?,
                reply,
                to,
            };
            let msg = Message::new(
                dest,
                MessageKind::Post { nice, decision },
                MessageBody::new(body).map_err(proto_err)?,
            )
            .map_err(proto_err)?;
            Ok(CoreWrite::Message(msg))
        }
        "ack" => {
            let thread = obj
                .get("thread")
                .and_then(Value::as_str)
                .ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
            let reply = obj
                .get("reply")
                .and_then(Value::as_u64)
                .ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
            let body = obj
                .get("body")
                .and_then(Value::as_str)
                .ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
            let to = match obj.get("to").filter(|v| !v.is_null()) {
                Some(v) => Some(parse_recipients_value(v)?),
                None => None,
            };
            let dest = wire::Destination::Thread {
                thread: CoreThreadRef::new(thread)
                    .map_err(|_| proto_err(CoreProtocolError::Payload))?,
                reply: Some(reply),
                to,
            };
            let msg = Message::new(
                dest,
                MessageKind::Ack,
                MessageBody::new(body).map_err(proto_err)?,
            )
            .map_err(proto_err)?;
            Ok(CoreWrite::Message(msg))
        }
        "heartbeat" => {
            let body = obj
                .get("body")
                .and_then(Value::as_str)
                .ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
            let thread = obj.get("thread").filter(|v| !v.is_null());
            let note_to = obj.get("noteTo").filter(|v| !v.is_null());
            let topic = obj.get("topic").filter(|v| !v.is_null());
            let reuse = obj.get("reuse").and_then(Value::as_bool).unwrap_or(false);
            let dest = match (thread, note_to, topic) {
                (Some(t), None, None) => {
                    if reuse {
                        return Err(proto_err(CoreProtocolError::Payload));
                    }
                    let t_str = t
                        .as_str()
                        .ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
                    let reply = match obj.get("reply").filter(|v| !v.is_null()) {
                        Some(v) => Some(
                            v.as_u64()
                                .ok_or_else(|| proto_err(CoreProtocolError::Payload))?,
                        ),
                        None => None,
                    };
                    let to = match obj.get("to").filter(|v| !v.is_null()) {
                        Some(v) => Some(parse_recipients_value(v)?),
                        None => None,
                    };
                    wire::Destination::Thread {
                        thread: CoreThreadRef::new(t_str)
                            .map_err(|_| proto_err(CoreProtocolError::Payload))?,
                        reply,
                        to,
                    }
                }
                (None, Some(r), Some(subj)) => {
                    let r_str = r
                        .as_str()
                        .ok_or_else(|| proto_err(CoreProtocolError::Principal))?;
                    let subj_str = subj
                        .as_str()
                        .ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
                    wire::Destination::Note {
                        to: CorePrincipal::new(r_str)
                            .map_err(|_| proto_err(CoreProtocolError::Principal))?,
                        topic: CoreTopic::new(subj_str)
                            .map_err(|_| proto_err(CoreProtocolError::Payload))?,
                        reuse,
                    }
                }
                _ => return Err(proto_err(CoreProtocolError::Payload)),
            };
            let msg = Message::new(
                dest,
                MessageKind::Heartbeat,
                MessageBody::new(body).map_err(proto_err)?,
            )
            .map_err(proto_err)?;
            Ok(CoreWrite::Message(msg))
        }
        "read" => {
            let inbox = obj
                .get("inbox")
                .and_then(Value::as_u64)
                .ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
            Ok(CoreWrite::Read { inbox })
        }
        "announce" => {
            let topic = obj
                .get("topic")
                .and_then(Value::as_str)
                .ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
            let body = obj
                .get("body")
                .and_then(Value::as_str)
                .ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
            let nice = match obj.get("nice").filter(|v| !v.is_null()) {
                Some(v) => parse_nice_value(v)?,
                None => CoreNice::default(),
            };
            let for_seconds = match obj.get("forSeconds").filter(|v| !v.is_null()) {
                None => None,
                Some(v) => {
                    let raw = v
                        .as_u64()
                        .ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
                    let nz = NonZeroU64::new(raw)
                        .ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
                    if nz.get() > u64::MAX / 1_000_000_000 {
                        return Err(proto_err(CoreProtocolError::Limit));
                    }
                    Some(nz)
                }
            };
            let audience = match obj.get("audience") {
                Some(Value::String(s)) if s == "all" => CoreAudience::All,
                Some(other) => CoreAudience::Scoped(parse_recipients_value(other)?),
                None => return Err(proto_err(CoreProtocolError::Payload)),
            };
            Ok(CoreWrite::Announce(Announcement {
                topic: CoreTopic::new(topic).map_err(|_| proto_err(CoreProtocolError::Payload))?,
                audience,
                nice,
                for_seconds,
                body: MessageBody::new(body).map_err(proto_err)?,
            }))
        }
        "clear" => {
            let topic = obj
                .get("topic")
                .and_then(Value::as_str)
                .ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
            let thread = obj
                .get("thread")
                .and_then(Value::as_str)
                .ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
            let source_raw = obj
                .get("source")
                .and_then(Value::as_u64)
                .ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
            let source =
                NonZeroU64::new(source_raw).ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
            Ok(CoreWrite::Clear {
                topic: CoreTopic::new(topic).map_err(|_| proto_err(CoreProtocolError::Payload))?,
                thread: CoreThreadRef::new(thread)
                    .map_err(|_| proto_err(CoreProtocolError::Payload))?,
                source,
            })
        }
        _ => Err(proto_err(CoreProtocolError::Operation)),
    }
}

fn write_to_json(write: &CoreWrite) -> Value {
    match write {
        CoreWrite::Message(msg) => {
            let (kind, nice, decision) = match msg.kind() {
                MessageKind::Post { nice, decision } => ("post", Some(nice.get()), Some(decision)),
                MessageKind::Ack => ("ack", None, None),
                MessageKind::Heartbeat => ("heartbeat", None, None),
                _ => ("message", None, None),
            };
            let mut out = json!({
                "kind": kind,
                "body": msg.body().as_str(),
            });
            if let Some(n) = nice {
                out["nice"] = json!(n);
            }
            if let Some(d) = decision {
                out["decision"] = json!(d);
            }
            match msg.destination() {
                wire::Destination::Note { to, topic, reuse } => {
                    out["destination"] = json!("note");
                    out["to"] = json!(to.as_str());
                    out["topic"] = json!(topic.as_str());
                    out["reuse"] = json!(reuse);
                }
                wire::Destination::Thread { thread, reply, to } => {
                    out["destination"] = json!("thread");
                    out["thread"] = json!(thread.as_str());
                    out["reply"] = json!(reply);
                    out["to"] = match to {
                        Some(r) => json!(
                            r.as_slice()
                                .iter()
                                .map(CorePrincipal::as_str)
                                .collect::<Vec<_>>()
                        ),
                        None => Value::Null,
                    };
                }
                _ => {}
            }
            out
        }
        CoreWrite::Read { inbox } => json!({ "kind": "read", "inbox": inbox }),
        CoreWrite::Announce(ann) => {
            let aud = match &ann.audience {
                CoreAudience::All => json!("all"),
                CoreAudience::Scoped(r) => json!(
                    r.as_slice()
                        .iter()
                        .map(CorePrincipal::as_str)
                        .collect::<Vec<_>>()
                ),
            };
            json!({
                "kind": "announce",
                "topic": ann.topic.as_str(),
                "audience": aud,
                "nice": ann.nice.get(),
                "forSeconds": ann.for_seconds.map(NonZeroU64::get),
                "body": ann.body.as_str(),
            })
        }
        CoreWrite::Clear {
            topic,
            thread,
            source,
        } => json!({
            "kind": "clear",
            "topic": topic.as_str(),
            "thread": thread.as_str(),
            "source": source.get(),
        }),
        _ => json!({ "kind": "unknown" }),
    }
}

fn parse_query_spec(spec_json: &str) -> Result<CoreQuery> {
    let val: Value =
        serde_json::from_str(spec_json).map_err(|_| proto_err(CoreProtocolError::Encoding))?;
    let obj = val
        .as_object()
        .ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
    let kind = obj
        .get("kind")
        .and_then(Value::as_str)
        .ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
    match kind {
        "capabilities" => Ok(CoreQuery::Capabilities),
        "resolve_clear" => {
            let key = obj
                .get("key")
                .and_then(Value::as_str)
                .ok_or_else(|| proto_err(CoreProtocolError::Identity))?;
            let topic = obj
                .get("topic")
                .and_then(Value::as_str)
                .ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
            Ok(CoreQuery::ResolveClear {
                key: CoreIdempotency::new(key)
                    .map_err(|_| proto_err(CoreProtocolError::Identity))?,
                topic: CoreTopic::new(topic).map_err(|_| proto_err(CoreProtocolError::Payload))?,
            })
        }
        "board" => {
            let topic = match obj.get("topic").filter(|v| !v.is_null()) {
                Some(v) => Some(
                    CoreTopic::new(
                        v.as_str()
                            .ok_or_else(|| proto_err(CoreProtocolError::Payload))?,
                    )
                    .map_err(|_| proto_err(CoreProtocolError::Payload))?,
                ),
                None => None,
            };
            let before = match obj.get("before").filter(|v| !v.is_null()) {
                Some(v) => Some(
                    CoreCursor::new(
                        v.as_str()
                            .ok_or_else(|| proto_err(CoreProtocolError::Payload))?,
                    )
                    .map_err(|_| proto_err(CoreProtocolError::Payload))?,
                ),
                None => None,
            };
            Ok(CoreQuery::Board {
                topic,
                expired: obj.get("expired").and_then(Value::as_bool).unwrap_or(false),
                seals: obj.get("seals").and_then(Value::as_bool).unwrap_or(false),
                before,
            })
        }
        "inspect" => {
            let thread = obj
                .get("thread")
                .and_then(Value::as_str)
                .ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
            let origin = parse_origin(obj, "from")?;
            let tail = match obj.get("tail").filter(|v| !v.is_null()) {
                Some(v) => Some(
                    v.as_u64()
                        .ok_or_else(|| proto_err(CoreProtocolError::Payload))?,
                ),
                None => None,
            };
            if tail.is_some() && matches!(origin, Origin::Continue(_)) {
                return Err(proto_err(CoreProtocolError::Payload));
            }
            Ok(CoreQuery::Inspect {
                thread: CoreThreadRef::new(thread)
                    .map_err(|_| proto_err(CoreProtocolError::Payload))?,
                origin,
                tail,
                seals: obj.get("seals").and_then(Value::as_bool).unwrap_or(false),
            })
        }
        "inbox" => {
            let origin = parse_origin(obj, "since")?;
            let skip = match obj.get("skip").filter(|v| !v.is_null()) {
                Some(v) => {
                    let raw = v
                        .as_u64()
                        .ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
                    Some(
                        NonZeroU64::new(raw)
                            .ok_or_else(|| proto_err(CoreProtocolError::Payload))?,
                    )
                }
                None => None,
            };
            let view = parse_view(obj)?;
            let urgent = obj.get("urgent").and_then(Value::as_bool).unwrap_or(false);
            let all = obj.get("all").and_then(Value::as_bool).unwrap_or(false);
            let notices = obj.get("notices").and_then(Value::as_bool).unwrap_or(false);
            let seals = obj.get("seals").and_then(Value::as_bool).unwrap_or(false);
            let receipt = obj.get("receipt").and_then(Value::as_bool).unwrap_or(false);
            let delivery = match obj
                .get("delivery")
                .and_then(Value::as_str)
                .unwrap_or("mail")
            {
                "mail" => Delivery::Mail {
                    all,
                    notices,
                    seals,
                    receipt,
                },
                "active" => {
                    if all || notices || receipt {
                        return Err(proto_err(CoreProtocolError::Payload));
                    }
                    Delivery::Active
                }
                "pending" => {
                    if all || notices {
                        return Err(proto_err(CoreProtocolError::Payload));
                    }
                    Delivery::Pending { receipt }
                }
                _ => return Err(proto_err(CoreProtocolError::Payload)),
            };
            Ok(CoreQuery::Inbox(Inbox {
                origin,
                skip,
                view,
                urgent,
                delivery,
            }))
        }
        "watch" => Ok(CoreQuery::Watch {
            origin: parse_origin(obj, "since")?,
            view: parse_view(obj)?,
            urgent: obj.get("urgent").and_then(Value::as_bool).unwrap_or(false),
        }),
        "resume" => {
            let max_raw = obj
                .get("maxBytes")
                .and_then(Value::as_u64)
                .ok_or_else(|| proto_err(CoreProtocolError::Payload))?;
            if !(256..=65536).contains(&max_raw) {
                return Err(proto_err(CoreProtocolError::Limit));
            }
            let thread = match obj.get("thread").filter(|v| !v.is_null()) {
                Some(v) => Some(
                    CoreThreadRef::new(
                        v.as_str()
                            .ok_or_else(|| proto_err(CoreProtocolError::Payload))?,
                    )
                    .map_err(|_| proto_err(CoreProtocolError::Payload))?,
                ),
                None => None,
            };
            let since = match obj.get("since").filter(|v| !v.is_null()) {
                Some(v) => Some(
                    CoreCursor::new(
                        v.as_str()
                            .ok_or_else(|| proto_err(CoreProtocolError::Payload))?,
                    )
                    .map_err(|_| proto_err(CoreProtocolError::Payload))?,
                ),
                None => None,
            };
            let at = match obj.get("at").filter(|v| !v.is_null()) {
                Some(v) => Some(
                    CoreCursor::new(
                        v.as_str()
                            .ok_or_else(|| proto_err(CoreProtocolError::Payload))?,
                    )
                    .map_err(|_| proto_err(CoreProtocolError::Payload))?,
                ),
                None => None,
            };
            Ok(CoreQuery::Resume {
                thread,
                since,
                at,
                max_bytes: u32::try_from(max_raw)
                    .map_err(|_| proto_err(CoreProtocolError::Limit))?,
            })
        }
        _ => Err(proto_err(CoreProtocolError::Operation)),
    }
}

fn query_to_json(query: &CoreQuery) -> Result<Value> {
    let dummy = CorePrincipal::new("reader").expect("static principal");
    let env = query.prepare(dummy).map_err(proto_err)?;
    let payload: Value = serde_json::from_slice(&env.payload().encode())
        .map_err(|_| proto_err(CoreProtocolError::Encoding))?;
    let kind = match query {
        CoreQuery::Capabilities => "capabilities",
        CoreQuery::ResolveClear { .. } => "resolve_clear",
        CoreQuery::Board { .. } => "board",
        CoreQuery::Inspect { .. } => "inspect",
        CoreQuery::Inbox(_) => "inbox",
        CoreQuery::Watch { .. } => "watch",
        CoreQuery::Resume { .. } => "resume",
        _ => "query",
    };
    Ok(json!({ "kind": kind, "payload": payload }))
}

fn coord_to_json(coord: &Coordinate) -> Value {
    json!({
        "thread": coord.thread.as_str(),
        "entry": coord.entry,
    })
}

fn receipt_to_json(receipt: &CoreReceipt) -> Value {
    let state: Value = serde_json::from_slice(&receipt.state.encode()).unwrap_or(Value::Null);
    json!({
        "thread": receipt.at.thread.as_str(),
        "entry": receipt.at.entry,
        "duplicate": receipt.duplicate,
        "reused": receipt.reused,
        "sealed": receipt.sealed,
        "state": state,
        "faults": receipt.faults(),
    })
}

fn reply_to_json(reply: &CoreReply) -> Value {
    match reply {
        CoreReply::Capabilities(caps) => json!({
            "kind": "capabilities",
            "capabilities": caps.as_slice().iter().map(|c| c.as_str()).collect::<Vec<_>>(),
        }),
        CoreReply::Done(receipt) => json!({
            "kind": "done",
            "receipt": receipt_to_json(receipt),
        }),
        CoreReply::Read => json!({ "kind": "read" }),
        CoreReply::ClearTarget(coord) => json!({
            "kind": "clear_target",
            "clearTarget": coord_to_json(coord),
        }),
        CoreReply::Data(body) => {
            let data: Value = serde_json::from_slice(&body.encode()).unwrap_or(Value::Null);
            json!({
                "kind": "data",
                "data": data,
            })
        }
        CoreReply::Refused(refusal) => json!({
            "kind": "refused",
            "refusal": refusal_to_json(refusal),
        }),
        _ => json!({ "kind": "unknown" }),
    }
}

fn envelope_to_json(env: &CoreEnvelope) -> Value {
    let identity = match env.identity() {
        None => Value::Null,
        Some(CoreRetry::Key(id)) => json!({ "kind": "key", "value": id.as_str() }),
        Some(CoreRetry::Request(bytes)) => json!({
            "kind": "request",
            "hex": format!("{:032x}", u128::from_be_bytes(*bytes)),
        }),
    };
    let payload: Value = serde_json::from_slice(&env.payload().encode()).unwrap_or(Value::Null);
    json!({
        "caller": env.caller().as_str(),
        "verb": env.verb().as_str(),
        "effect": env.verb().effect().as_str(),
        "identity": identity,
        "requires": env.required().as_slice().iter().map(|c| c.as_str()).collect::<Vec<_>>(),
        "payload": payload,
    })
}

/// Validate a participant name (`[a-z0-9._:-]`, 1 to 64 bytes).
#[napi]
pub fn validate_principal(name: String) -> Result<String> {
    let p = CorePrincipal::new(&name).map_err(|_| proto_err(CoreProtocolError::Principal))?;
    Ok(p.as_str().to_owned())
}

/// Validate a topic name (`[a-z0-9._:-]`, 1 to 59 bytes).
#[napi]
pub fn validate_topic(topic: String) -> Result<String> {
    let t = CoreTopic::new(&topic).map_err(|_| proto_err(CoreProtocolError::Payload))?;
    Ok(t.as_str().to_owned())
}

/// Validate a caller idempotency key (`[a-z0-9._:-]`, 1 to 128 bytes).
#[napi]
pub fn validate_idempotency(key: String) -> Result<String> {
    let k = CoreIdempotency::new(&key).map_err(|_| proto_err(CoreProtocolError::Identity))?;
    Ok(k.as_str().to_owned())
}

/// Validate an opaque thread handle (`[A-Za-z0-9._:-]`, 1 to 128 bytes).
#[napi]
pub fn validate_thread_ref(value: String) -> Result<String> {
    let t = CoreThreadRef::new(&value).map_err(|_| proto_err(CoreProtocolError::Payload))?;
    Ok(t.as_str().to_owned())
}

/// Validate an opaque cursor handle (`[A-Za-z0-9._:-]`, 1 to 128 bytes).
#[napi]
pub fn validate_cursor(value: String) -> Result<String> {
    let c = CoreCursor::new(&value).map_err(|_| proto_err(CoreProtocolError::Payload))?;
    Ok(c.as_str().to_owned())
}

/// Validate a numeric nice priority in `-20..=19`.
#[napi]
pub fn validate_nice(value: f64) -> Result<i32> {
    if !value.is_finite() || value.fract() != 0.0 || value < -128.0 || value > 127.0 {
        return Err(proto_err(CoreProtocolError::Payload));
    }
    let n = CoreNice::try_from(value as i8).map_err(|_| proto_err(CoreProtocolError::Payload))?;
    Ok(i32::from(n.get()))
}

/// Parse a decimal nice priority string in `-20..=19`.
#[napi]
pub fn parse_nice(text: String) -> Result<i32> {
    let n: CoreNice = text
        .parse()
        .map_err(|_| proto_err(CoreProtocolError::Payload))?;
    Ok(i32::from(n.get()))
}

/// Canonicalize a nonempty recipient list into sorted byte order.
#[napi]
pub fn normalize_recipients(names: Vec<String>) -> Result<Vec<String>> {
    let mut parsed = Vec::with_capacity(names.len());
    for name in &names {
        parsed.push(CorePrincipal::new(name).map_err(|_| proto_err(CoreProtocolError::Principal))?);
    }
    let recipients = Recipients::new(parsed).map_err(|err| match err {
        wire::RecipientError::TooMany => proto_err(CoreProtocolError::Limit),
        wire::RecipientError::Name(_) => proto_err(CoreProtocolError::Principal),
        _ => proto_err(CoreProtocolError::Payload),
    })?;
    Ok(recipients
        .as_slice()
        .iter()
        .map(|p| p.as_str().to_owned())
        .collect())
}

/// Parse a comma-separated recipient string into canonical sorted byte order.
#[napi]
pub fn parse_recipients_csv(text: String) -> Result<Vec<String>> {
    let recipients: Recipients = text.parse().map_err(|err| match err {
        wire::RecipientError::TooMany => proto_err(CoreProtocolError::Limit),
        wire::RecipientError::Name(_) => proto_err(CoreProtocolError::Principal),
        _ => proto_err(CoreProtocolError::Payload),
    })?;
    Ok(recipients
        .as_slice()
        .iter()
        .map(|p| p.as_str().to_owned())
        .collect())
}

/// Validate a strictly increasing list of up to 64 dotted capability identifiers.
#[napi]
pub fn validate_capabilities(names: Vec<String>) -> Result<Vec<String>> {
    let mut caps = Vec::with_capacity(names.len());
    for name in &names {
        caps.push(CoreCapability::new(name).map_err(proto_err)?);
    }
    let set = CoreCapabilities::new(caps).map_err(proto_err)?;
    Ok(set
        .as_slice()
        .iter()
        .map(|c| c.as_str().to_owned())
        .collect())
}

/// Decode a canonical `capabilities` response frame.
#[napi]
pub fn discover_capabilities(answer: Buffer) -> Result<Vec<String>> {
    let caps = CoreCapabilities::discover(answer.as_ref()).map_err(proto_err)?;
    Ok(caps
        .as_slice()
        .iter()
        .map(|c| c.as_str().to_owned())
        .collect())
}

/// Validate an extension slot descriptor JSON and return its canonical JSON summary.
#[napi]
pub fn validate_extension(spec_json: String) -> Result<String> {
    let val: Value =
        serde_json::from_str(&spec_json).map_err(|_| proto_err(CoreProtocolError::Encoding))?;
    let ext = parse_extension_value(&val)?;
    let out = json!({
        "verb": ext.verb(),
        "name": ext.name().as_str(),
        "requires": ext.requires().as_slice().iter().map(|c| c.as_str()).collect::<Vec<_>>(),
        "effect": ext.effect().as_str(),
    });
    serde_json::to_string(&out).map_err(|_| proto_err(CoreProtocolError::Encoding))
}

/// Validate a retry identity descriptor JSON and return its normalized JSON.
#[napi]
pub fn validate_retry(spec_json: String) -> Result<String> {
    let val: Value =
        serde_json::from_str(&spec_json).map_err(|_| proto_err(CoreProtocolError::Encoding))?;
    let retry = parse_retry_value(&val)?;
    let out = match retry {
        CoreRetry::Key(id) => json!({ "kind": "key", "value": id.as_str() }),
        CoreRetry::Request(bytes) => json!({
            "kind": "request",
            "hex": format!("{:032x}", u128::from_be_bytes(bytes)),
        }),
    };
    serde_json::to_string(&out).map_err(|_| proto_err(CoreProtocolError::Encoding))
}

/// Validate a write specification JSON and return its canonical summary JSON.
#[napi]
pub fn validate_write(spec_json: String) -> Result<String> {
    let write = parse_write_spec(&spec_json)?;
    serde_json::to_string(&write_to_json(&write))
        .map_err(|_| proto_err(CoreProtocolError::Encoding))
}

/// Prepare a write specification into canonical `polis.local.v2` envelope bytes.
#[napi]
pub fn prepare_write(spec_json: String, caller: String, retry_json: String) -> Result<Buffer> {
    let write = parse_write_spec(&spec_json)?;
    let principal =
        CorePrincipal::new(&caller).map_err(|_| proto_err(CoreProtocolError::Principal))?;
    let retry_val: Value =
        serde_json::from_str(&retry_json).map_err(|_| proto_err(CoreProtocolError::Identity))?;
    let retry = parse_retry_value(&retry_val)?;
    let env = write.prepare(principal, retry).map_err(proto_err)?;
    Ok(env.encode().into())
}

/// Decode and validate a write from canonical envelope bytes.
#[napi]
pub fn decode_write(envelope_bytes: Buffer) -> Result<String> {
    let env = CoreEnvelope::decode(envelope_bytes.as_ref(), &[]).map_err(proto_err)?;
    let write = CoreWrite::decode(&env).map_err(proto_err)?;
    serde_json::to_string(&write_to_json(&write))
        .map_err(|_| proto_err(CoreProtocolError::Encoding))
}

/// Validate a query specification JSON and return its canonical summary JSON.
#[napi]
pub fn validate_query(spec_json: String) -> Result<String> {
    let query = parse_query_spec(&spec_json)?;
    let summary = query_to_json(&query)?;
    serde_json::to_string(&summary).map_err(|_| proto_err(CoreProtocolError::Encoding))
}

/// Prepare a query specification into canonical `polis.local.v2` envelope bytes.
#[napi]
pub fn prepare_query(spec_json: String, caller: String) -> Result<Buffer> {
    let query = parse_query_spec(&spec_json)?;
    let principal =
        CorePrincipal::new(&caller).map_err(|_| proto_err(CoreProtocolError::Principal))?;
    let env = query.prepare(principal).map_err(proto_err)?;
    Ok(env.encode().into())
}

/// Decode and validate a query from canonical envelope bytes.
#[napi]
pub fn decode_query(envelope_bytes: Buffer) -> Result<String> {
    let env = CoreEnvelope::decode(envelope_bytes.as_ref(), &[]).map_err(proto_err)?;
    let query = CoreQuery::decode(&env).map_err(proto_err)?;
    let summary = query_to_json(&query)?;
    serde_json::to_string(&summary).map_err(|_| proto_err(CoreProtocolError::Encoding))
}

/// Prepare an extension envelope into canonical `polis.local.v2` bytes.
#[napi]
pub fn prepare_extension_envelope(
    caller: String,
    ext_json: String,
    payload_json: String,
    retry_json: Option<String>,
) -> Result<Buffer> {
    let principal =
        CorePrincipal::new(&caller).map_err(|_| proto_err(CoreProtocolError::Principal))?;
    let ext_val: Value =
        serde_json::from_str(&ext_json).map_err(|_| proto_err(CoreProtocolError::Operation))?;
    let ext = parse_extension_value(&ext_val)?;
    let mut payload_val: Value =
        serde_json::from_str(&payload_json).map_err(|_| proto_err(CoreProtocolError::Encoding))?;
    if !payload_val.is_object() {
        return Err(proto_err(CoreProtocolError::Payload));
    }
    payload_val.sort_all_objects();
    let payload_bytes =
        serde_json::to_vec(&payload_val).map_err(|_| proto_err(CoreProtocolError::Encoding))?;
    let payload = Payload::parse(&payload_bytes).map_err(proto_err)?;
    let identity = match retry_json {
        None => None,
        Some(raw) => {
            let val: Value =
                serde_json::from_str(&raw).map_err(|_| proto_err(CoreProtocolError::Identity))?;
            Some(parse_retry_value(&val)?)
        }
    };
    let env =
        CoreEnvelope::new(principal, Verb::Extension(ext), identity, payload).map_err(proto_err)?;
    Ok(env.encode().into())
}

/// Decode canonical `polis.local.v2` envelope bytes and return its parsed metadata JSON.
#[napi]
pub fn decode_envelope(bytes: Buffer, slots_json: String) -> Result<String> {
    let slots = parse_slots_json(&slots_json)?;
    let env = CoreEnvelope::decode(bytes.as_ref(), &slots).map_err(proto_err)?;
    serde_json::to_string(&envelope_to_json(&env))
        .map_err(|_| proto_err(CoreProtocolError::Encoding))
}

/// Decode and correlate a reply frame (without trailing newline) against a request envelope.
#[napi]
pub fn decode_reply(
    request_bytes: Buffer,
    reply_bytes: Buffer,
    slots_json: String,
) -> Result<String> {
    let slots = parse_slots_json(&slots_json)?;
    let env = CoreEnvelope::decode(request_bytes.as_ref(), &slots).map_err(proto_err)?;
    let reply = CoreReply::decode(&env, reply_bytes.as_ref()).map_err(proto_err)?;
    serde_json::to_string(&reply_to_json(&reply))
        .map_err(|_| proto_err(CoreProtocolError::Encoding))
}

/// Validate and encode a structured `Refusal` into canonical `polis.local.v2` bytes.
#[napi]
pub fn encode_refusal(code: String, text: String) -> Result<Buffer> {
    let refusal = CoreRefusal::new(&code, &text).map_err(proto_err)?;
    Ok(refusal.encode().into())
}

/// Async task checking daemon reachability on a `UnixDoor`.
pub struct ListensTask {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    inner: Arc<Mutex<Option<CoreUnixDoor>>>,
    until: Instant,
}

impl Task for ListensTask {
    type Output = ();
    type JsValue = ();

    fn compute(&mut self) -> Result<Self::Output> {
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            let guard = self
                .inner
                .try_lock()
                .map_err(|_| not_taken_fault(Fault::Busy))?;
            let door = guard
                .as_ref()
                .ok_or_else(|| not_taken_fault(Fault::Offline))?;
            door.listens(self.until).map_err(not_taken_fault)
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        {
            let _ = self.until;
            Err(not_taken_fault(Fault::Offline))
        }
    }

    fn resolve(&mut self, _env: Env, output: Self::Output) -> Result<Self::JsValue> {
        Ok(output)
    }
}

/// Async task exchanging one single-line frame on a `UnixDoor`.
pub struct ExchangeTask {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    inner: Arc<Mutex<Option<CoreUnixDoor>>>,
    bytes: Vec<u8>,
    until: Instant,
}

impl Task for ExchangeTask {
    type Output = Vec<u8>;
    type JsValue = Buffer;

    fn compute(&mut self) -> Result<Self::Output> {
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            let frame = Frame::new(&self.bytes).map_err(proto_err)?;
            let guard = self
                .inner
                .try_lock()
                .map_err(|_| not_taken_fault(Fault::Busy))?;
            let door = guard
                .as_ref()
                .ok_or_else(|| not_taken_fault(Fault::Offline))?;
            door.exchange(frame, self.until).map_err(delivery_err)
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        {
            let _ = (&self.bytes, self.until);
            Err(not_taken_fault(Fault::Offline))
        }
    }

    fn resolve(&mut self, _env: Env, output: Self::Output) -> Result<Self::JsValue> {
        Ok(output.into())
    }
}

/// Native handle for a pinned `0o700` Polis state directory.
#[napi]
pub struct NativeUnixDoor {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    inner: Arc<Mutex<Option<CoreUnixDoor>>>,
}

#[napi]
impl NativeUnixDoor {
    /// Open and verify a private `0o700` state directory without creating it.
    #[napi(factory)]
    pub fn open(state_dir: String) -> Result<Self> {
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            let door = CoreUnixDoor::open(&PathBuf::from(state_dir)).map_err(not_taken_fault)?;
            Ok(Self {
                inner: Arc::new(Mutex::new(Some(door))),
            })
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        {
            let _ = state_dir;
            Err(not_taken_fault(Fault::Offline))
        }
    }

    /// Check daemon reachability within `timeout_ms` without delivering an application request.
    #[napi]
    pub fn listens(&self, timeout_ms: Option<f64>) -> Result<AsyncTask<ListensTask>> {
        let until = deadline_from_ms(timeout_ms)?;
        Ok(AsyncTask::new(ListensTask {
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            inner: Arc::clone(&self.inner),
            until,
        }))
    }

    /// Exchange one validated single-line frame and resolve to reply bytes without newline.
    #[napi]
    pub fn exchange(
        &self,
        frame: Buffer,
        timeout_ms: Option<f64>,
    ) -> Result<AsyncTask<ExchangeTask>> {
        let until = deadline_from_ms(timeout_ms)?;
        let bytes = frame.as_ref().to_vec();
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            let _ = Frame::new(&bytes).map_err(proto_err)?;
        }
        Ok(AsyncTask::new(ExchangeTask {
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            inner: Arc::clone(&self.inner),
            bytes,
            until,
        }))
    }

    /// Release the pinned directory file descriptor.
    #[napi]
    pub fn close(&self) -> Result<()> {
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            let mut guard = self
                .inner
                .try_lock()
                .map_err(|_| not_taken_fault(Fault::Busy))?;
            guard.take();
            Ok(())
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        {
            Ok(())
        }
    }
}

/// Async task performing initial capability discovery on a `UnixDoor`.
pub struct ConnectTask {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    door: Option<CoreUnixDoor>,
    caller: CorePrincipal,
    until: Instant,
}

impl Task for ConnectTask {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    type Output = CoreClient<CoreUnixDoor>;
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    type Output = ();
    type JsValue = NativeClient;

    fn compute(&mut self) -> Result<Self::Output> {
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            let door = self
                .door
                .take()
                .ok_or_else(|| not_taken_fault(Fault::Offline))?;
            CoreClient::connect(door, self.caller.clone(), self.until).map_err(client_err)
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        {
            let _ = (&self.caller, self.until, client_err);
            Err(not_taken_fault(Fault::Offline))
        }
    }

    fn resolve(&mut self, _env: Env, output: Self::Output) -> Result<Self::JsValue> {
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            Ok(NativeClient {
                caller: self.caller.as_str().to_owned(),
                inner: Arc::new(Mutex::new(Some(output))),
            })
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        {
            let _ = output;
            Err(not_taken_fault(Fault::Offline))
        }
    }
}

/// Async task submitting one validated `Envelope` on a `NativeClient`.
pub struct SubmitTask {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    inner: Arc<Mutex<Option<CoreClient<CoreUnixDoor>>>>,
    envelope: CoreEnvelope,
    until: Instant,
}

impl Task for SubmitTask {
    type Output = String;
    type JsValue = String;

    fn compute(&mut self) -> Result<Self::Output> {
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            let mut guard = self
                .inner
                .try_lock()
                .map_err(|_| not_taken_fault(Fault::Busy))?;
            let client = guard
                .as_mut()
                .ok_or_else(|| not_taken_fault(Fault::Offline))?;
            let reply = client
                .submit(&self.envelope, self.until)
                .map_err(client_err)?;
            serde_json::to_string(&reply_to_json(&reply))
                .map_err(|_| proto_err(CoreProtocolError::Encoding))
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        {
            let _ = (&self.envelope, self.until);
            Err(not_taken_fault(Fault::Offline))
        }
    }

    fn resolve(&mut self, _env: Env, output: Self::Output) -> Result<Self::JsValue> {
        Ok(output)
    }
}

/// Native handle for a negotiated Polis client session.
#[napi]
pub struct NativeClient {
    caller: String,
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    inner: Arc<Mutex<Option<CoreClient<CoreUnixDoor>>>>,
}

#[napi]
impl NativeClient {
    /// Connect by taking ownership of an opened `NativeUnixDoor`.
    #[napi]
    pub fn connect_door(
        door: &NativeUnixDoor,
        caller: String,
        timeout_ms: Option<f64>,
    ) -> Result<AsyncTask<ConnectTask>> {
        let principal =
            CorePrincipal::new(&caller).map_err(|_| proto_err(CoreProtocolError::Principal))?;
        let until = deadline_from_ms(timeout_ms)?;
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        let core_door = {
            let mut guard = door
                .inner
                .try_lock()
                .map_err(|_| not_taken_fault(Fault::Busy))?;
            guard
                .take()
                .ok_or_else(|| not_taken_fault(Fault::Offline))?
        };
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        let _ = door;
        Ok(AsyncTask::new(ConnectTask {
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            door: Some(core_door),
            caller: principal,
            until,
        }))
    }

    /// Open a state directory path and connect a client in one call.
    #[napi]
    pub fn connect_path(
        state_dir: String,
        caller: String,
        timeout_ms: Option<f64>,
    ) -> Result<AsyncTask<ConnectTask>> {
        let principal =
            CorePrincipal::new(&caller).map_err(|_| proto_err(CoreProtocolError::Principal))?;
        let until = deadline_from_ms(timeout_ms)?;
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        let core_door = CoreUnixDoor::open(&PathBuf::from(state_dir)).map_err(not_taken_fault)?;
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        let _ = state_dir;
        Ok(AsyncTask::new(ConnectTask {
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            door: Some(core_door),
            caller: principal,
            until,
        }))
    }

    /// Caller principal bound to this session.
    #[napi(getter)]
    pub fn caller(&self) -> String {
        self.caller.clone()
    }

    /// Latest discovered capability identifiers.
    #[napi]
    pub fn capabilities(&self) -> Result<Vec<String>> {
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            let guard = self
                .inner
                .try_lock()
                .map_err(|_| not_taken_fault(Fault::Busy))?;
            let client = guard
                .as_ref()
                .ok_or_else(|| not_taken_fault(Fault::Offline))?;
            Ok(client
                .capabilities()
                .as_slice()
                .iter()
                .map(|c| c.as_str().to_owned())
                .collect())
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        {
            Err(not_taken_fault(Fault::Offline))
        }
    }

    /// Submit canonical envelope bytes with optional registered extension slots.
    #[napi]
    pub fn submit(
        &self,
        envelope_bytes: Buffer,
        slots_json: String,
        timeout_ms: Option<f64>,
    ) -> Result<AsyncTask<SubmitTask>> {
        let until = deadline_from_ms(timeout_ms)?;
        let slots = parse_slots_json(&slots_json)?;
        let envelope = CoreEnvelope::decode(envelope_bytes.as_ref(), &slots).map_err(proto_err)?;
        Ok(AsyncTask::new(SubmitTask {
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            inner: Arc::clone(&self.inner),
            envelope,
            until,
        }))
    }

    /// Close the client and release its underlying `UnixDoor`.
    #[napi]
    pub fn close(&self) -> Result<()> {
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            let mut guard = self
                .inner
                .try_lock()
                .map_err(|_| not_taken_fault(Fault::Busy))?;
            guard.take();
            Ok(())
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        {
            Ok(())
        }
    }
}
