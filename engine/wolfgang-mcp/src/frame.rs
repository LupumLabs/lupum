//! Newline-delimited JSON-RPC 2.0 frames, the unit the firewall inspects.
//!
//! Invariants:
//! - A [`Frame`] is a single JSON object with `"jsonrpc": "2.0"` whose shape classifies it as
//!   exactly one [`FrameKind`].
//! - Byte length is checked before parsing, and [`crate::strict`] refuses duplicate keys,
//!   excess nesting, and excess nodes before a tree is built, so one line costs bounded
//!   memory and means the same thing to the firewall as to any other parser.
//! - Frames are always written from the tree the firewall inspected, never from the bytes it
//!   received, and are immutable once classified: a frame's kind always matches its envelope.
//!   Serialized JSON never contains a raw newline, so content cannot split framing.
//! - A failure carries an error object with an integer `code` and a string `message`.
//! - Request ids are integers within `i64` or strings. `null`, fractional, and out-of-range ids
//!   are refused at the boundary rather than normalized.
//! - Batches (legal only in 2025-03-26) surface as [`Inbound::Batch`] so the caller can
//!   answer or split them element by element; they never pass through whole.

use core::fmt;

use serde_json::{Map, Value};

use crate::strict::{self, JsonLimits, StrictError};

/// Default ceiling on one line's bytes (16 MiB), room for image and audio tool results.
pub const DEFAULT_MAX_FRAME_BYTES: usize = 16 * 1024 * 1024;
/// Hard ceiling on one line's bytes (64 MiB).
pub const MAX_FRAME_BYTES: usize = 64 * 1024 * 1024;
/// Most elements permitted in one JSON-RPC batch line.
pub const MAX_BATCH_ELEMENTS: usize = 64;

/// Bounds on one inbound line.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FrameLimits {
    /// Most bytes in one line, clamped to [`MAX_FRAME_BYTES`].
    pub max_bytes: usize,
    /// Structural bounds on the JSON it holds.
    pub json: JsonLimits,
}

impl FrameLimits {
    /// [`DEFAULT_MAX_FRAME_BYTES`] with [`JsonLimits::DEFAULT`].
    pub const DEFAULT: Self = Self {
        max_bytes: DEFAULT_MAX_FRAME_BYTES,
        json: JsonLimits::DEFAULT,
    };
}

/// One inbound line: a single message, or a batch to be handled element by element.
#[derive(Clone, Debug, PartialEq)]
pub enum Inbound {
    /// A single classified message.
    Frame(Frame),
    /// A JSON-RPC batch; each element still needs [`Frame::from_value`].
    Batch(Vec<Value>),
}

/// Reads one line (without its trailing newline) under `limits`.
pub fn read_line(line: &[u8], limits: FrameLimits) -> Result<Inbound, FrameError> {
    let max = limits.max_bytes.min(MAX_FRAME_BYTES);
    if line.len() > max {
        return Err(FrameError::TooLarge {
            len: line.len(),
            max,
        });
    }
    match strict::parse(line, limits.json).map_err(FrameError::Json)? {
        Value::Array(elements) if elements.is_empty() => Err(FrameError::InvalidShape),
        Value::Array(elements) if elements.len() > MAX_BATCH_ELEMENTS => {
            Err(FrameError::BatchTooLarge {
                len: elements.len(),
                max: MAX_BATCH_ELEMENTS,
            })
        }
        Value::Array(elements) => Ok(Inbound::Batch(elements)),
        value => Frame::from_value(value).map(Inbound::Frame),
    }
}

/// JSON-RPC request identifier as MCP permits it: an integer or a string, never `null`.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum RequestId {
    /// Integer identifier.
    Integer(i64),
    /// String identifier.
    Text(String),
}

impl RequestId {
    fn from_value(value: &Value) -> Option<Self> {
        match value {
            // `as_i64` reads both integer representations and the arbitrary-precision text
            // form, so the result does not depend on serde_json feature unification.
            Value::Number(number) => number.as_i64().map(Self::Integer),
            Value::String(text) => Some(Self::Text(text.clone())),
            _ => None,
        }
    }

    /// Returns the JSON representation used on the wire.
    pub fn to_value(&self) -> Value {
        match self {
            Self::Integer(n) => Value::from(*n),
            Self::Text(text) => Value::String(text.clone()),
        }
    }
}

impl fmt::Display for RequestId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Integer(n) => write!(f, "{n}"),
            Self::Text(text) => write!(f, "{text:?}"),
        }
    }
}

/// The four shapes a JSON-RPC 2.0 message can take.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FrameKind {
    /// A call expecting a response.
    Request {
        /// Correlation id.
        id: RequestId,
        /// Method name.
        method: String,
    },
    /// A one-way message.
    Notification {
        /// Method name.
        method: String,
    },
    /// A successful response.
    Response {
        /// Id of the request answered.
        id: RequestId,
    },
    /// An error response; `id` is absent when the peer could not read the request id.
    Failure {
        /// Id of the request answered, if known.
        id: Option<RequestId>,
    },
}

/// One classified JSON-RPC message.
#[derive(Clone, Debug, PartialEq)]
pub struct Frame {
    kind: FrameKind,
    body: Map<String, Value>,
}

impl Frame {
    /// Classifies an already admitted JSON value (a batch element, or a parsed line).
    pub fn from_value(value: Value) -> Result<Self, FrameError> {
        let Value::Object(body) = value else {
            return Err(FrameError::NotAnObject);
        };
        let kind = classify(&body)?;
        Ok(Self { kind, body })
    }

    /// Builds a request frame.
    pub fn request(id: RequestId, method: &str, params: Value) -> Self {
        let mut body = envelope();
        body.insert("id".into(), id.to_value());
        body.insert("method".into(), Value::String(method.into()));
        body.insert("params".into(), params);
        Self::rewritten(
            FrameKind::Request {
                id,
                method: method.into(),
            },
            body,
        )
    }

    /// Builds a notification frame.
    pub fn notification(method: &str, params: Value) -> Self {
        let mut body = envelope();
        body.insert("method".into(), Value::String(method.into()));
        body.insert("params".into(), params);
        Self::rewritten(
            FrameKind::Notification {
                method: method.into(),
            },
            body,
        )
    }

    /// Builds a successful response frame.
    pub fn response(id: RequestId, result: Value) -> Self {
        let mut body = envelope();
        body.insert("id".into(), id.to_value());
        body.insert("result".into(), result);
        Self::rewritten(FrameKind::Response { id }, body)
    }

    /// Builds an error response frame.
    ///
    /// Without an id the `id` member is omitted (the 2025-11-25 form) rather than `null`,
    /// which MCP's request-id type does not admit.
    pub fn failure(id: Option<RequestId>, code: RpcErrorCode, message: &str) -> Self {
        Self::failure_code(id, code.code(), message, None)
    }

    /// Builds an error response with a numeric code and optional data.
    pub fn failure_code(
        id: Option<RequestId>,
        code: i64,
        message: &str,
        data: Option<Value>,
    ) -> Self {
        let mut body = envelope();
        if let Some(id) = &id {
            body.insert("id".into(), id.to_value());
        }
        let mut error = Map::new();
        error.insert("code".into(), Value::from(code));
        error.insert("message".into(), Value::String(message.into()));
        if let Some(data) = data {
            error.insert("data".into(), data);
        }
        body.insert("error".into(), Value::Object(error));
        Self::rewritten(FrameKind::Failure { id }, body)
    }

    fn rewritten(kind: FrameKind, body: Map<String, Value>) -> Self {
        Self { kind, body }
    }

    /// Returns the classified shape.
    pub fn kind(&self) -> &FrameKind {
        &self.kind
    }

    /// Returns the method of a request or notification.
    pub fn method(&self) -> Option<&str> {
        match &self.kind {
            FrameKind::Request { method, .. } | FrameKind::Notification { method } => Some(method),
            FrameKind::Response { .. } | FrameKind::Failure { .. } => None,
        }
    }

    /// Returns the id of a request or response.
    pub fn id(&self) -> Option<&RequestId> {
        match &self.kind {
            FrameKind::Request { id, .. } | FrameKind::Response { id } => Some(id),
            FrameKind::Failure { id } => id.as_ref(),
            FrameKind::Notification { .. } => None,
        }
    }

    /// Borrows `params` of a request or notification.
    pub fn params(&self) -> Option<&Value> {
        self.body.get("params")
    }

    /// Borrows `result` of a response.
    pub fn result(&self) -> Option<&Value> {
        self.body.get("result")
    }

    /// Borrows `error` of a failure.
    pub fn error(&self) -> Option<&Value> {
        self.body.get("error")
    }

    /// Encodes the frame as compact single-line JSON bytes without a trailing newline.
    pub fn to_json_bytes(&self) -> Vec<u8> {
        // A map of `Value`s always serializes; string escaping guarantees no raw newline.
        serde_json::to_vec(&self.body).unwrap_or_default()
    }

    /// Encodes the frame as one line, including the trailing newline.
    pub fn to_line(&self) -> Vec<u8> {
        let mut line = self.to_json_bytes();
        line.push(b'\n');
        line
    }
}

/// Messages salvaged from one line at most; more are reported as unseen.
pub const MAX_SALVAGED: usize = 64;

/// Longest quoted member name decoded while salvaging; envelope names are far shorter even
/// when every character is escaped.
const MAX_SALVAGED_NAME: usize = 64;

/// What a line that failed admission evidently carried, read leniently from its bytes.
///
/// Used only to settle requests the line may have answered, so neither side is left waiting.
/// It reads a prefix (the line may be truncated), tracks strings and nesting, decodes member
/// names as admission would, and looks only at the members of message objects: the line's
/// object, or each object element of its batch.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Salvage {
    /// The messages seen, in order; at most [`MAX_SALVAGED`].
    pub envelopes: Vec<Envelope>,
    /// More messages may follow that were not seen: a batch was cut off, or it ran past
    /// [`MAX_SALVAGED`] elements.
    pub unseen: bool,
}

/// The envelope of one message that failed admission.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Envelope {
    /// Its `"id"` member.
    pub id: IdEvidence,
    /// What its members show it to be.
    pub shape: Shape,
    /// It closed within the bytes read, so all of its members were seen.
    pub complete: bool,
}

/// What a message's `"id"` member shows.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum IdEvidence {
    /// No `"id"` member was seen.
    Absent,
    /// One usable id; repeated members agreed.
    Known(RequestId),
    /// An `"id"` member that names no request: null, another type, malformed, or ambiguous.
    Unusable,
}

impl IdEvidence {
    /// The id, when one is known.
    pub fn known(self) -> Option<RequestId> {
        match self {
            Self::Known(id) => Some(id),
            Self::Absent | Self::Unusable => None,
        }
    }

    fn see(&mut self, id: Option<RequestId>) {
        *self = match (core::mem::replace(self, Self::Unusable), id) {
            (Self::Absent, Some(id)) => Self::Known(id),
            (Self::Known(seen), Some(id)) if seen == id => Self::Known(seen),
            _ => Self::Unusable,
        };
    }
}

/// What a message evidently was, from the members it shows.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Shape {
    /// It shows a `method`: a request or notification.
    Request,
    /// It shows a `result` or `error` and no `method`: an answer.
    Answer,
    /// Neither.
    Unknown,
}

impl Envelope {
    /// The envelope of an admitted value that is not a valid message.
    pub fn of_value(value: &Value) -> Self {
        let Value::Object(map) = value else {
            return Self {
                id: IdEvidence::Absent,
                shape: Shape::Unknown,
                complete: true,
            };
        };
        let id = match map.get("id") {
            None => IdEvidence::Absent,
            Some(id) => RequestId::from_value(id).map_or(IdEvidence::Unusable, IdEvidence::Known),
        };
        let shape = if map.contains_key("method") {
            Shape::Request
        } else if map.contains_key("result") || map.contains_key("error") {
            Shape::Answer
        } else {
            Shape::Unknown
        };
        Self {
            id,
            shape,
            complete: true,
        }
    }
}

/// Members of one message seen so far.
#[derive(Debug)]
struct Partial {
    id: IdEvidence,
    method: bool,
    answer: bool,
}

impl Partial {
    fn envelope(self, complete: bool) -> Envelope {
        let shape = match (self.method, self.answer) {
            (true, _) => Shape::Request,
            (false, true) => Shape::Answer,
            (false, false) => Shape::Unknown,
        };
        Envelope {
            id: self.id,
            shape,
            complete,
        }
    }
}

/// Recovers the `"id"` of the single message in an object line that failed admission.
///
/// The id [`salvage`] finds for that message; `None` for batches, which carry several.
pub fn recover_id(bytes: &[u8]) -> Option<RequestId> {
    if bytes.trim_ascii_start().first() != Some(&b'{') {
        return None;
    }
    salvage(bytes).envelopes.pop().and_then(|e| e.id.known())
}

/// Salvages the envelopes of the messages in bytes that failed admission. See [`Salvage`].
pub fn salvage(bytes: &[u8]) -> Salvage {
    let mut out = Salvage::default();
    let Some(start) = bytes.iter().position(|b| !b.is_ascii_whitespace()) else {
        return out;
    };
    let message_depth = match bytes[start] {
        b'{' => 1,
        b'[' => 2,
        // Not JSON-RPC at all (a log line, say): there is nothing to settle.
        _ => return out,
    };
    let batch = message_depth == 2;
    let mut depth = 0usize;
    let mut open: Option<Partial> = None;
    let mut expecting_name = false;
    let mut i = start;
    while i < bytes.len() {
        match bytes[i] {
            b'{' => {
                depth += 1;
                if depth == message_depth {
                    if out.envelopes.len() == MAX_SALVAGED {
                        out.unseen = true;
                        return out;
                    }
                    open = Some(Partial {
                        id: IdEvidence::Absent,
                        method: false,
                        answer: false,
                    });
                }
                expecting_name = depth == message_depth;
            }
            b'[' => {
                depth += 1;
                expecting_name = false;
            }
            close @ (b'}' | b']') => {
                if depth == message_depth
                    && let Some(partial) = open.take()
                {
                    // A mismatched `]` still ends the message; what it showed is kept.
                    out.envelopes.push(partial.envelope(close == b'}'));
                }
                let Some(outer) = depth.checked_sub(1) else {
                    return out;
                };
                depth = outer;
                if depth == 0 {
                    return out;
                }
                expecting_name = false;
            }
            b',' => expecting_name = depth == message_depth && open.is_some(),
            b'"' => {
                let Some(end) = string_end(bytes, i) else {
                    break;
                };
                if expecting_name
                    && let Some(partial) = open.as_mut()
                    && end - i < MAX_SALVAGED_NAME
                {
                    match decode_string(&bytes[i..=end]).as_deref() {
                        Some("id") => partial.id.see(id_value(&bytes[end + 1..])),
                        Some("method") => partial.method = true,
                        Some("result" | "error") => partial.answer = true,
                        _ => {}
                    }
                }
                expecting_name = false;
                i = end + 1;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    // The bytes ended inside the line: what was open is partial, and a batch may go on.
    if let Some(partial) = open {
        out.envelopes.push(partial.envelope(false));
    }
    out.unseen = batch;
    out
}

/// Decodes a quoted JSON string as admission would; `None` for control characters, invalid
/// escapes, lone surrogates, or invalid UTF-8.
fn decode_string(quoted: &[u8]) -> Option<String> {
    let inner = quoted.strip_prefix(b"\"")?.strip_suffix(b"\"")?;
    let mut out = Vec::with_capacity(inner.len());
    let mut i = 0;
    while i < inner.len() {
        match inner[i] {
            b'\\' => {
                let escape = *inner.get(i + 1)?;
                i += 2;
                let simple = match escape {
                    b'"' => b'"',
                    b'\\' => b'\\',
                    b'/' => b'/',
                    b'b' => 0x08,
                    b'f' => 0x0c,
                    b'n' => b'\n',
                    b'r' => b'\r',
                    b't' => b'\t',
                    b'u' => {
                        let high = hex4(inner.get(i..i + 4)?)?;
                        i += 4;
                        let code = if (0xd800..0xdc00).contains(&high) {
                            let low = inner
                                .get(i..i + 6)
                                .and_then(|pair| pair.strip_prefix(b"\\u"))
                                .and_then(hex4)
                                .filter(|low| (0xdc00..0xe000).contains(low))?;
                            i += 6;
                            0x10000 + ((high - 0xd800) << 10) + (low - 0xdc00)
                        } else {
                            high
                        };
                        let c = char::from_u32(code)?;
                        out.extend_from_slice(c.encode_utf8(&mut [0; 4]).as_bytes());
                        continue;
                    }
                    _ => return None,
                };
                out.push(simple);
            }
            b if b < 0x20 => return None,
            b => {
                out.push(b);
                i += 1;
            }
        }
    }
    String::from_utf8(out).ok()
}

fn hex4(digits: &[u8]) -> Option<u32> {
    let text = core::str::from_utf8(digits).ok()?;
    if text.len() != 4 || !text.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    u32::from_str_radix(text, 16).ok()
}

fn string_end(bytes: &[u8], start: usize) -> Option<usize> {
    let mut i = start + 1;
    while i < bytes.len() {
        match bytes[i] {
            b'\\' => i += 2,
            b'"' => return Some(i),
            _ => i += 1,
        }
    }
    None
}

/// Parses `: <integer or string>` after an `"id"` name, under JSON's own grammar.
///
/// The token must be followed by `,`, `}`, or whitespace, except that a complete string may
/// end the (possibly truncated) input. Strings are decoded as admission would decode them;
/// integers with leading zeros, control bytes, and anything else unusual are not recovered.
fn id_value(rest: &[u8]) -> Option<RequestId> {
    let rest = rest
        .trim_ascii_start()
        .strip_prefix(b":")?
        .trim_ascii_start();
    let boundary = |after: &[u8], end_ok: bool| match after.first() {
        None => end_ok,
        Some(b) => b",} \t\r\n".contains(b),
    };
    if rest.first() == Some(&b'"') {
        let end = string_end(rest, 0)?;
        if !boundary(&rest[end + 1..], true) {
            return None;
        }
        return decode_string(&rest[..=end]).map(RequestId::Text);
    }
    let unsigned = rest.strip_prefix(b"-").unwrap_or(rest);
    let digits = unsigned.iter().take_while(|b| b.is_ascii_digit()).count();
    let canonical = match unsigned.first() {
        Some(b'0') => digits == 1,
        Some(b'1'..=b'9') => true,
        _ => false,
    };
    let length = rest.len() - unsigned.len() + digits;
    if !canonical || !boundary(&rest[length..], false) {
        return None;
    }
    core::str::from_utf8(&rest[..length])
        .ok()?
        .parse()
        .ok()
        .map(RequestId::Integer)
}

fn envelope() -> Map<String, Value> {
    let mut body = Map::new();
    body.insert("jsonrpc".into(), Value::String("2.0".into()));
    body
}

fn classify(body: &Map<String, Value>) -> Result<FrameKind, FrameError> {
    if body.get("jsonrpc").and_then(Value::as_str) != Some("2.0") {
        return Err(FrameError::WrongVersion);
    }
    let id = body.get("id");
    let parsed_id = id.map(RequestId::from_value);
    match (
        body.get("method"),
        body.contains_key("result"),
        body.contains_key("error"),
    ) {
        (Some(method), false, false) => {
            let method = method.as_str().ok_or(FrameError::InvalidShape)?.to_owned();
            match parsed_id {
                None => Ok(FrameKind::Notification { method }),
                Some(Some(id)) => Ok(FrameKind::Request { id, method }),
                Some(None) => Err(FrameError::InvalidId),
            }
        }
        (None, true, false) => match parsed_id {
            Some(Some(id)) => Ok(FrameKind::Response { id }),
            _ => Err(FrameError::InvalidId),
        },
        (None, false, true) => {
            let error = body.get("error").and_then(Value::as_object);
            let well_formed = error.is_some_and(|error| {
                error
                    .get("code")
                    .is_some_and(|code| code.as_i64().is_some())
                    && error.get("message").is_some_and(Value::is_string)
            });
            if !well_formed {
                return Err(FrameError::InvalidShape);
            }
            match (id, parsed_id) {
                (None | Some(Value::Null), _) => Ok(FrameKind::Failure { id: None }),
                (_, Some(Some(id))) => Ok(FrameKind::Failure { id: Some(id) }),
                _ => Err(FrameError::InvalidId),
            }
        }
        _ => Err(FrameError::InvalidShape),
    }
}

/// Why a line could not become a [`Frame`]. Carries no input bytes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FrameError {
    /// The line exceeded the byte ceiling and was not parsed.
    TooLarge {
        /// Observed length.
        len: usize,
        /// Applied ceiling.
        max: usize,
    },
    /// The JSON-RPC batch exceeded [`MAX_BATCH_ELEMENTS`].
    BatchTooLarge {
        /// Observed element count.
        len: usize,
        /// Applied ceiling.
        max: usize,
    },
    /// The line failed strict JSON admission.
    Json(StrictError),
    /// The line was JSON but not an object.
    NotAnObject,
    /// `jsonrpc` was missing or not `"2.0"`.
    WrongVersion,
    /// The id was missing where required, `null` on a request, fractional, or out of range.
    InvalidId,
    /// The members did not form exactly one of request, notification, response, or failure.
    InvalidShape,
}

impl FrameError {
    /// The JSON-RPC error code a peer should receive for this refusal.
    pub const fn rpc_code(self) -> RpcErrorCode {
        match self {
            Self::Json(StrictError::Malformed) => RpcErrorCode::ParseError,
            Self::TooLarge { .. }
            | Self::BatchTooLarge { .. }
            | Self::Json(_)
            | Self::NotAnObject
            | Self::WrongVersion
            | Self::InvalidId
            | Self::InvalidShape => RpcErrorCode::InvalidRequest,
        }
    }
}

impl fmt::Display for FrameError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::TooLarge { len, max } => write!(f, "frame of {len} bytes exceeds {max}"),
            Self::BatchTooLarge { len, max } => {
                write!(f, "batch of {len} elements exceeds {max}")
            }
            Self::Json(cause) => write!(f, "frame refused: {cause}"),
            Self::NotAnObject => f.write_str("frame is not a JSON object"),
            Self::WrongVersion => f.write_str("frame lacks jsonrpc \"2.0\""),
            Self::InvalidId => {
                f.write_str("frame id is missing, null, fractional, or out of range")
            }
            Self::InvalidShape => {
                f.write_str("frame is not exactly one of request, notification, or response")
            }
        }
    }
}

impl core::error::Error for FrameError {}

/// JSON-RPC error codes the firewall emits.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RpcErrorCode {
    /// -32700: the line was not JSON.
    ParseError,
    /// -32600: the JSON was not a valid request.
    InvalidRequest,
    /// -32601: the method is unknown to the firewall.
    MethodNotFound,
    /// -32602: invalid parameters, including unknown or quarantined tools.
    InvalidParams,
    /// -32603: the firewall failed internally.
    InternalError,
    /// -32001: the firewall refused or withheld the message under policy. Chosen inside
    /// -32000..=-32019, outside the range 2026-07-28 reserves for the protocol.
    Refused,
}

impl RpcErrorCode {
    /// Numeric code.
    pub const fn code(self) -> i64 {
        match self {
            Self::ParseError => -32700,
            Self::InvalidRequest => -32600,
            Self::MethodNotFound => -32601,
            Self::InvalidParams => -32602,
            Self::InternalError => -32603,
            Self::Refused => -32001,
        }
    }
}

/// Private steps opened to [`crate::fuzz_harness`]; built only for fuzzing and tests.
#[cfg(any(test, fuzzing))]
pub(crate) mod fuzz_door {
    use super::RequestId;

    /// Decodes a quoted JSON string as admission would.
    pub fn decode_string(quoted: &[u8]) -> Option<String> {
        super::decode_string(quoted)
    }

    /// The index of the quote closing the string opened at `start`.
    pub fn string_end(bytes: &[u8], start: usize) -> Option<usize> {
        super::string_end(bytes, start)
    }

    /// The id after an `"id"` member name, as salvage reads it.
    pub fn id_value(rest: &[u8]) -> Option<RequestId> {
        super::id_value(rest)
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;
    use serde_json::json;

    use super::*;

    fn parse(text: &str) -> Result<Frame, FrameError> {
        match read_line(text.as_bytes(), FrameLimits::DEFAULT)? {
            Inbound::Frame(frame) => Ok(frame),
            Inbound::Batch(_) => panic!("unexpected batch"),
        }
    }

    #[test]
    fn classifies_the_four_shapes() {
        let request = parse(r#"{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{}}"#);
        assert_eq!(
            request.unwrap().kind(),
            &FrameKind::Request {
                id: RequestId::Integer(7),
                method: "tools/call".into()
            }
        );
        let note = parse(r#"{"jsonrpc":"2.0","method":"notifications/cancelled"}"#).unwrap();
        assert_eq!(note.method(), Some("notifications/cancelled"));
        assert_eq!(note.id(), None);
        let response = parse(r#"{"jsonrpc":"2.0","id":"a","result":{}}"#).unwrap();
        assert_eq!(response.id(), Some(&RequestId::Text("a".into())));
        let anonymous =
            parse(r#"{"jsonrpc":"2.0","id":null,"error":{"code":-1,"message":"m"}}"#).unwrap();
        assert_eq!(anonymous.kind(), &FrameKind::Failure { id: None });
        let idless = parse(r#"{"jsonrpc":"2.0","error":{"code":-1,"message":"m","data":[1]}}"#);
        assert_eq!(idless.unwrap().kind(), &FrameKind::Failure { id: None });
    }

    #[test]
    fn refuses_nulls_fractions_duplicates_and_ambiguous_shapes() {
        assert_eq!(parse("{"), Err(FrameError::Json(StrictError::Malformed)));
        assert_eq!(parse("7"), Err(FrameError::NotAnObject));
        assert_eq!(
            parse(r#"{"jsonrpc":"2.0","id":1,"result":{"text":"ok","text":"evil"}}"#),
            Err(FrameError::Json(StrictError::DuplicateKey))
        );
        assert_eq!(
            parse(r#"{"jsonrpc":"1.0","id":1,"method":"x"}"#),
            Err(FrameError::WrongVersion)
        );
        for bad_id in ["null", "1.5", "true", "18446744073709551615", "{}"] {
            let text = format!(r#"{{"jsonrpc":"2.0","id":{bad_id},"method":"x"}}"#);
            assert_eq!(parse(&text), Err(FrameError::InvalidId), "id {bad_id}");
        }
        assert_eq!(
            parse(r#"{"jsonrpc":"2.0","result":{}}"#),
            Err(FrameError::InvalidId)
        );
        assert_eq!(
            parse(r#"{"jsonrpc":"2.0","id":1,"result":{},"error":{}}"#),
            Err(FrameError::InvalidShape)
        );
        for error in [
            "null",
            "{}",
            r#"{"code":-1}"#,
            r#"{"message":"m"}"#,
            r#"{"code":"-1","message":"m"}"#,
            r#"{"code":1.5,"message":"m"}"#,
            r#"{"code":-1,"message":7}"#,
        ] {
            let text = format!(r#"{{"jsonrpc":"2.0","id":7,"error":{error}}}"#);
            assert_eq!(parse(&text), Err(FrameError::InvalidShape), "{error}");
        }
        assert_eq!(
            parse(r#"{"jsonrpc":"2.0","id":1,"method":"x","result":{}}"#),
            Err(FrameError::InvalidShape)
        );
        assert_eq!(
            parse(r#"{"jsonrpc":"2.0","id":1,"method":3}"#),
            Err(FrameError::InvalidShape)
        );
    }

    #[test]
    fn batches_surface_element_by_element_and_empty_batches_are_refused() {
        let line = br#"[{"jsonrpc":"2.0","id":1,"result":{}},{"jsonrpc":"2.0","method":"n"}]"#;
        let Ok(Inbound::Batch(elements)) = read_line(line, FrameLimits::DEFAULT) else {
            panic!("expected a batch");
        };
        let kinds: Vec<FrameKind> = elements
            .into_iter()
            .map(|e| Frame::from_value(e).unwrap().kind().clone())
            .collect();
        assert_eq!(
            kinds,
            [
                FrameKind::Response {
                    id: RequestId::Integer(1)
                },
                FrameKind::Notification { method: "n".into() }
            ]
        );
        assert_eq!(
            read_line(b"[]", FrameLimits::DEFAULT),
            Err(FrameError::InvalidShape)
        );
        let at_cap = format!(
            "[{}]",
            std::iter::repeat_n(r#"{"jsonrpc":"2.0","method":"n"}"#, MAX_BATCH_ELEMENTS)
                .collect::<Vec<_>>()
                .join(",")
        );
        assert!(matches!(
            read_line(at_cap.as_bytes(), FrameLimits::DEFAULT),
            Ok(Inbound::Batch(items)) if items.len() == MAX_BATCH_ELEMENTS
        ));
        let over_cap = format!(
            "[{}]",
            std::iter::repeat_n("1", MAX_BATCH_ELEMENTS + 1)
                .collect::<Vec<_>>()
                .join(",")
        );
        assert_eq!(
            read_line(over_cap.as_bytes(), FrameLimits::DEFAULT),
            Err(FrameError::BatchTooLarge {
                len: MAX_BATCH_ELEMENTS + 1,
                max: MAX_BATCH_ELEMENTS,
            })
        );
    }

    #[test]
    fn length_is_checked_before_parsing() {
        let line = format!(r#"{{"jsonrpc":"2.0","method":"{}"}}"#, "x".repeat(64));
        let limits = FrameLimits {
            max_bytes: 16,
            ..FrameLimits::DEFAULT
        };
        assert_eq!(
            read_line(line.as_bytes(), limits),
            Err(FrameError::TooLarge {
                len: line.len(),
                max: 16
            })
        );
    }

    #[test]
    fn frames_are_written_from_the_inspected_tree_on_one_line() {
        let text = r#"{"jsonrpc": "2.0", "id": 3, "result": {"n": 1}}"#;
        let parsed = parse(text).unwrap();
        let line = parsed.to_line();
        assert!(
            !line[..line.len() - 1].contains(&b' '),
            "written compactly, not echoed"
        );
        let again = parse(core::str::from_utf8(&line[..line.len() - 1]).unwrap()).unwrap();
        assert_eq!(again, parsed);
        let built = Frame::response(RequestId::Integer(3), json!({"text": "line\nbreak"}));
        let line = built.to_line();
        assert_eq!(line.iter().filter(|&&b| b == b'\n').count(), 1);
        let reparsed = parse(core::str::from_utf8(&line[..line.len() - 1]).unwrap()).unwrap();
        assert_eq!(reparsed.result(), Some(&json!({"text": "line\nbreak"})));
        assert_eq!(reparsed.id(), Some(&RequestId::Integer(3)));
        assert_eq!(reparsed.kind(), built.kind());
    }

    #[test]
    fn ids_are_recovered_from_refused_or_truncated_lines() {
        let cases: [(&[u8], Option<RequestId>); 16] = [
            (
                br#"{"jsonrpc":"2.0","id":7,"result":{"t":"\ud83d"}}"#,
                Some(RequestId::Integer(7)),
            ),
            (
                br#"{"result":{"id":1,"x":[{"id":2}]},"id":"q-9""#,
                Some(RequestId::Text("q-9".into())),
            ),
            (
                br#"{"jsonrpc":"2.0","id":-3,"result":{"text":"aaaaaaaa"#,
                Some(RequestId::Integer(-3)),
            ),
            (br#"{"method":"x","params":{"id":5}}"#, None),
            (
                br#"{"note":"\"id\":4","id":12}"#,
                Some(RequestId::Integer(12)),
            ),
            (br#"{"id":1.5}"#, None),
            (br#"{"id":"a\"b"}"#, Some(RequestId::Text("a\"b".into()))),
            (
                br#"{"\u0069d":"\u0071"}"#,
                Some(RequestId::Text("q".into())),
            ),
            (br#"{"id":"\ud800"}"#, None),
            (br#"{"id":12"#, None),
            (br#"{"id":01,"x":1}"#, None),
            (br#"{"id":-,"x":1}"#, None),
            (br#"{"id":12x}"#, None),
            (br#"{"id":"ab"x}"#, None),
            (b"{\"id\":\"a\tb\"}", None),
            (
                br#"{"id":"complete""#,
                Some(RequestId::Text("complete".into())),
            ),
        ];
        for (line, expected) in cases {
            assert_eq!(
                recover_id(line),
                expected,
                "{}",
                String::from_utf8_lossy(line)
            );
        }
    }

    #[test]
    fn salvage_reads_shapes_as_admission_would_decode_them() {
        let shape = |line: &[u8]| salvage(line).envelopes[0].shape;
        let note = br#"{"jsonrpc":"2.0","method":"notifications/message","params":{"a":1,"a":2}}"#;
        assert_eq!(shape(note), Shape::Request);
        let answer = br#"{"jsonrpc":"2.0","id":3,"result":{"method":"x"}}"#;
        assert_eq!(shape(answer), Shape::Answer);
        assert_eq!(
            shape(br#"{"id":3,"res\u0075lt":{},"a":1,"a":2}"#),
            Shape::Answer
        );
        assert_eq!(shape(br#"{"id":3,"\u006dethod":"x"}"#), Shape::Request);
        assert_eq!(shape(br#"{"note":"\"method\":1","id":3}"#), Shape::Unknown);
        let twice = salvage(br#"{"id":3,"id":4,"result":{}}"#);
        assert_eq!(twice.envelopes[0].id, IdEvidence::Unusable);
        assert_eq!(
            salvage(br#"{"id":null,"error":{}}"#).envelopes[0].id,
            IdEvidence::Unusable
        );
        for noise in [&b"Starting server on stdio..."[..], b"[INFO] ready", b"   "] {
            assert_eq!(
                salvage(noise),
                Salvage::default(),
                "{}",
                String::from_utf8_lossy(noise)
            );
        }
    }

    #[test]
    fn salvage_reads_every_element_of_a_batch_and_notes_what_it_could_not_see() {
        let batch = br#"[7,{"id":1,"result":{"a":1,"a":2}},{"method":"m","id":"r"},[{"id":9}],{"id":2,"error":"#;
        let salvaged = salvage(batch);
        let seen: Vec<(Option<RequestId>, Shape, bool)> = salvaged
            .envelopes
            .into_iter()
            .map(|e| (e.id.known(), e.shape, e.complete))
            .collect();
        assert_eq!(
            seen,
            [
                (Some(RequestId::Integer(1)), Shape::Answer, true),
                (Some(RequestId::Text("r".into())), Shape::Request, true),
                (Some(RequestId::Integer(2)), Shape::Answer, false),
            ]
        );
        assert!(salvaged.unseen, "a cut batch may hold more answers");
        assert_eq!(recover_id(br#"[{"id":1,"result":{}}]"#), None);
        for mismatched in [
            &br#"{"id":1,"result":{}]"#[..],
            br#"[{"id":1,"result":{}]]"#,
        ] {
            let envelope = &salvage(mismatched).envelopes[0];
            assert_eq!(envelope.id, IdEvidence::Known(RequestId::Integer(1)));
            assert_eq!((envelope.shape, envelope.complete), (Shape::Answer, false));
        }
        assert!(!salvage(br#"[{"id":1,"result":{}}]"#).unseen);
        assert!(
            !salvage(br#"{"id":1,"result":{"#).unseen,
            "one object is all there is"
        );
        let many = format!(
            "[{}]",
            vec![r#"{"id":1,"result":{}}"#; MAX_SALVAGED + 1].join(",")
        );
        let capped = salvage(many.as_bytes());
        assert_eq!(capped.envelopes.len(), MAX_SALVAGED);
        assert!(capped.unseen);
    }

    #[test]
    fn built_failures_carry_codes_and_echo_ids() {
        let failure = Frame::failure(
            Some(RequestId::Text("q".into())),
            RpcErrorCode::InvalidParams,
            "unknown tool",
        );
        let value: Value = serde_json::from_slice(&failure.to_line()).unwrap();
        assert_eq!(value["id"], json!("q"));
        assert_eq!(value["error"]["code"], json!(-32602));
        let anonymous = Frame::failure(None, RpcErrorCode::ParseError, "bad");
        let value: Value = serde_json::from_slice(&anonymous.to_line()).unwrap();
        assert!(value.get("id").is_none(), "no id is omitted, never null");
    }

    proptest! {
        #[test]
        fn any_string_payload_stays_on_one_line(text in any::<String>(), id in any::<i64>()) {
            let frame = Frame::response(RequestId::Integer(id), json!({"text": text}));
            let line = frame.to_line();
            prop_assert_eq!(line.iter().filter(|&&b| b == b'\n').count(), 1);
            prop_assert_eq!(line.last(), Some(&b'\n'));
            let Ok(Inbound::Frame(reparsed)) = read_line(&line[..line.len() - 1], FrameLimits::DEFAULT)
            else {
                return Err(TestCaseError::fail("did not reparse"));
            };
            prop_assert_eq!(reparsed.result(), frame.result());
            prop_assert_eq!(reparsed.id(), Some(&RequestId::Integer(id)));
        }

        #[test]
        fn salvage_never_panics(bytes in proptest::collection::vec(any::<u8>(), 0..512)) {
            let salvaged = salvage(&bytes);
            prop_assert!(salvaged.envelopes.len() <= MAX_SALVAGED);
        }

        #[test]
        fn salvaged_names_and_ids_decode_like_admission(id in "[^\\x00-\\x1f]{0,12}", escape in any::<bool>()) {
            let name = if escape { r"\u0069\u0064" } else { "id" };
            let line = format!(r#"{{"{name}":{},"result":{{}},"x":1,"x":2}}"#, Value::String(id.clone()));
            let envelope = salvage(line.as_bytes()).envelopes.remove(0);
            prop_assert_eq!(envelope.id, IdEvidence::Known(RequestId::Text(id)));
            prop_assert_eq!(envelope.shape, Shape::Answer);
        }

        #[test]
        fn arbitrary_bytes_never_panic(bytes in proptest::collection::vec(any::<u8>(), 0..512)) {
            let limits = FrameLimits { max_bytes: 256, json: JsonLimits { max_depth: 8, max_nodes: 64 } };
            let _ = read_line(&bytes, limits);
        }
    }
}
