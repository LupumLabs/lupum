//! Match an answer to its operation before exposing it to the caller.
//! Application-specific rows and extension bodies belong to their decoders.

use alloc::{boxed::Box, string::String, vec::Vec};
use core::fmt;
use serde_json::{Value, json};

use super::{
    Capabilities, Cursor, Delivery, Envelope, Inbox, MAX_PRINCIPALS, Origin, ProtocolError, Query,
    SCHEMA, ThreadRef, Verb, Write,
    envelope::{answer_object, canonical},
    fields::Fields,
};
use ProtocolError::Answer as Invalid;

mod receipt;
pub use receipt::Receipt;

#[cfg(test)]
mod tests;

/// Coordinates returned by the host. Only the host resolves the address.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Coordinate {
    /// The published thread.
    pub thread: ThreadRef,
    /// A position within the issuing log.
    pub entry: u64,
}

impl Coordinate {
    fn take(fields: &mut Fields, entry: &str) -> Result<Self, ProtocolError> {
        let address = fields.take("thread")?;
        let thread = ThreadRef::new(address.as_str().ok_or(Invalid)?).map_err(|_| Invalid)?;
        let entry = fields.number(entry)?.ok_or(Invalid)?;
        Ok(Self { thread, entry })
    }
}

/// A diagnostic from a peer. The message is untrusted, even on an authenticated channel.
#[derive(Clone, PartialEq, Eq)]
pub struct Refusal {
    code: Box<str>,
    text: Box<str>,
    first: Option<Coordinate>,
    state: Option<ReplyBody>,
}

impl Refusal {
    /// Construct a bounded diagnostic without retry or policy side effects.
    ///
    /// # Errors
    ///
    /// Rejects malformed codes, empty diagnostics and excessive text.
    pub fn new(code: &str, text: &str) -> Result<Self, ProtocolError> {
        if !(1..=64).contains(&code.len())
            || !code
                .bytes()
                .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == b'_')
            || text.is_empty()
            || text.len() > 16 * 1024
        {
            return Err(Invalid);
        }
        Ok(Self {
            code: code.into(),
            text: text.into(),
            first: None,
            state: None,
        })
    }

    /// Machine-readable code. Preserve unknown codes and never infer retry safety.
    #[must_use]
    pub fn code(&self) -> &str {
        &self.code
    }

    /// Full diagnostic as sent. Escape it before displaying it on a terminal.
    #[must_use]
    pub fn text(&self) -> &str {
        &self.text
    }

    /// Where an earlier act under the requested key landed.
    #[must_use]
    pub fn first(&self) -> Option<&Coordinate> {
        self.first.as_ref()
    }

    /// Application-specific state, if supplied.
    #[must_use]
    pub fn state(&self) -> Option<&ReplyBody> {
        self.state.as_ref()
    }

    fn decode(value: Value) -> Result<Self, ProtocolError> {
        let mut fields = unpack(value)?;
        let code = fields.take("code")?;
        let text = fields.take("text")?;
        let mut failure = Self::new(code.as_str().ok_or(Invalid)?, text.as_str().ok_or(Invalid)?)?;
        if let Some(value) = fields.map.remove("first") {
            let mut first = unpack(value)?;
            failure.first = Some(Coordinate::take(&mut first, "entry")?);
            first.end()?;
        }
        if let Some(value) = fields.map.remove("state") {
            if !value.is_string() && !value.is_object() {
                return Err(Invalid);
            }
            failure.state = Some(ReplyBody::new(value));
        }
        fields.end()?;
        Ok(failure)
    }

    /// Encode the same refusal in the v2 envelope.
    #[must_use]
    pub fn encode(&self) -> Vec<u8> {
        let mut error = json!({"code":&*self.code,"text":&*self.text});
        if let Some(first) = &self.first {
            error["first"] = json!({"thread":first.thread.as_str(),"entry":first.entry});
        }
        if let Some(state) = &self.state {
            error["state"] = state.0.clone();
        }
        canonical(json!({"schema":SCHEMA,"error":error}))
    }
}

impl fmt::Debug for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Refusal")
            .field("text_bytes", &self.text.len())
            .finish_non_exhaustive()
    }
}

/// Canonical JSON to pass to an application or extension decoder.
#[derive(Clone, PartialEq, Eq)]
pub struct ReplyBody(Value);

impl ReplyBody {
    fn new(mut value: Value) -> Self {
        value.sort_all_objects();
        Self(value)
    }

    /// Preserve the fields without interpreting or logging their text.
    #[must_use]
    pub fn encode(&self) -> Vec<u8> {
        serde_json::to_vec(&self.0).expect("decoded JSON")
    }
}

impl fmt::Debug for ReplyBody {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("ReplyBody(..)")
    }
}

/// A single correlated response. Parsing a page does not validate the
/// application's records or establish the sender's authority.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Reply {
    /// Versioned feature advertisement.
    Capabilities(Capabilities),
    /// Positive publication receipt.
    Done(Receipt),
    /// A receipt was acknowledged.
    Read,
    /// A precise target to quote in the clear.
    ClearTarget(Coordinate),
    /// Rows or extension data. Decode according to the requested operation.
    Data(ReplyBody),
    /// An explicit negative or uncertain response.
    Refused(Refusal),
}

fn unpack(value: Value) -> Result<Fields, ProtocolError> {
    let Value::Object(items) = value else {
        return Err(Invalid);
    };
    Ok(Fields::answer(items))
}

const MAX_BOARD_PAGE: usize = 64;
const MAX_TRANSCRIPT_PAGE: usize = 64;
const MAX_INBOX_ITEMS: usize = 1024;
const MAX_INBOX_NOTICES: usize = 8;
const MAX_PAIR_NOTES: usize = 16;
const MAX_ALERTS: usize = MAX_PRINCIPALS * MAX_PAIR_NOTES;

const EARLY_REFUSALS: [(&[u8], &str); 4] = [
    (
        br#"{"error":{"code":"busy","text":"the daemon has too much to do; try again"},"schema":"polis.local.v1"}"#,
        "the daemon has too much to do; try again",
    ),
    (
        br#"{"error":{"code":"busy","text":"the daemon is stopping; start it again"},"schema":"polis.local.v1"}"#,
        "the daemon is stopping; start it again",
    ),
    (
        br#"{"error":{"code":"busy","text":"the request did not arrive in time; try again"},"schema":"polis.local.v1"}"#,
        "the request did not arrive in time; try again",
    ),
    (
        br#"{"error":{"code":"busy","text":"this reached the daemon of another state directory, which did nothing; try again"},"schema":"polis.local.v1"}"#,
        "this reached the daemon of another state directory, which did nothing; try again",
    ),
];

fn early_refusal(bytes: &[u8]) -> Option<Refusal> {
    EARLY_REFUSALS
        .iter()
        .find(|&&(frame, _)| bytes == frame)
        .map(|&(_, text)| Refusal::new("busy", text).expect("fixed pre-admission refusal"))
}

fn optional_nonzero_u64(
    object: &serde_json::Map<String, Value>,
    key: &str,
) -> Result<Option<u64>, ProtocolError> {
    match object.get(key) {
        None => Ok(None),
        Some(value) => value.as_u64().filter(|&n| n > 0).map(Some).ok_or(Invalid),
    }
}

fn optional_cursor<'a>(
    object: &'a serde_json::Map<String, Value>,
    key: &str,
) -> Result<Option<&'a str>, ProtocolError> {
    match object.get(key) {
        None => Ok(None),
        Some(value) => {
            let text = value.as_str().ok_or(Invalid)?;
            Cursor::new(text).map_err(|_| Invalid)?;
            Ok(Some(text))
        }
    }
}

fn validate_query_reply(query: &Query, bytes: &[u8], value: &Value) -> Result<(), ProtocolError> {
    let fields = value.as_object().ok_or(Invalid)?;
    match query {
        Query::Inbox(Inbox {
            origin, delivery, ..
        }) => {
            let Some(wake) = fields.get("wake").and_then(Value::as_bool) else {
                return Err(Invalid);
            };
            if !fields.get("list").is_some_and(Value::is_u64) {
                return Err(Invalid);
            }
            let receipt_allowed = matches!(
                delivery,
                Delivery::Mail { receipt: true, .. } | Delivery::Pending { receipt: true }
            );
            if let Some(handle) = fields.get("inbox")
                && (!receipt_allowed || !handle.is_u64())
            {
                return Err(Invalid);
            }
            let more_notices = optional_nonzero_u64(fields, "more_notices")?;
            let mut has_alerts = false;
            match delivery {
                Delivery::Mail { notices: false, .. } => {
                    if fields.contains_key("notices") || more_notices.is_some() {
                        return Err(Invalid);
                    }
                }
                Delivery::Mail { notices: true, .. } => {
                    let Some(rows) = fields.get("notices").and_then(Value::as_array) else {
                        return Err(Invalid);
                    };
                    if rows.len() > MAX_INBOX_NOTICES
                        || (more_notices.is_some() && rows.len() != MAX_INBOX_NOTICES)
                    {
                        return Err(Invalid);
                    }
                }
                Delivery::Active | Delivery::Pending { .. } => {
                    if more_notices.is_some() {
                        return Err(Invalid);
                    }
                    if let Some(alerts) = fields.get("notices") {
                        let Some(rows) = alerts.as_array() else {
                            return Err(Invalid);
                        };
                        if rows.is_empty() || rows.len() > MAX_ALERTS || !wake {
                            return Err(Invalid);
                        }
                        has_alerts = true;
                    }
                }
            }
            let items_len = match fields.get("items") {
                None => 0,
                Some(Value::Array(items)) => items.len(),
                Some(_) => return Err(Invalid),
            };
            if items_len > MAX_INBOX_ITEMS {
                return Err(Invalid);
            }
            let has_hidden = match fields.get("background") {
                None => false,
                Some(Value::Object(_)) => true,
                Some(_) => return Err(Invalid),
            };
            let more = optional_nonzero_u64(fields, "more")?;
            let through = optional_cursor(fields, "through")?;
            let cursor = optional_cursor(fields, "cursor")?;
            if more.is_some() {
                if through.is_none() || cursor.is_some() || items_len == 0 {
                    return Err(Invalid);
                }
            } else {
                let Some(complete_cursor) = cursor else {
                    return Err(Invalid);
                };
                if through.is_some() {
                    return Err(Invalid);
                }
                if let Origin::Continue(incoming) = origin
                    && complete_cursor == incoming.as_str()
                    && (items_len > 0 || has_hidden || has_alerts)
                {
                    return Err(Invalid);
                }
            }
            Ok(())
        }
        Query::Inspect {
            thread,
            origin,
            tail,
            ..
        } => {
            if value.pointer("/head/thread").and_then(Value::as_str) != Some(thread.as_str()) {
                return Err(Invalid);
            }
            let posts_len = match fields.get("posts") {
                None => 0,
                Some(Value::Array(posts)) => posts.len(),
                Some(_) => return Err(Invalid),
            };
            if posts_len > MAX_TRANSCRIPT_PAGE {
                return Err(Invalid);
            }
            let more = optional_nonzero_u64(fields, "more")?;
            let next = optional_cursor(fields, "next")?;
            if more.is_some() != next.is_some() {
                return Err(Invalid);
            }
            if more.is_some() && posts_len == 0 {
                return Err(Invalid);
            }
            if let (Origin::Continue(incoming), Some(next_cursor)) = (origin, next)
                && next_cursor == incoming.as_str()
            {
                return Err(Invalid);
            }
            if let Some(limit) = *tail {
                let returned = u64::try_from(posts_len).map_err(|_| Invalid)?;
                let left = more.unwrap_or(0);
                if limit.checked_sub(returned).is_none_or(|after| left > after) {
                    return Err(Invalid);
                }
            }
            Ok(())
        }
        Query::Board { before, .. } => {
            if !fields.get("time").is_some_and(Value::is_u64) {
                return Err(Invalid);
            }
            let rows_len = match fields.get("notices") {
                None => 0,
                Some(Value::Array(rows)) => rows.len(),
                Some(_) => return Err(Invalid),
            };
            let more = optional_nonzero_u64(fields, "more")?;
            let next = optional_cursor(fields, "next")?;
            if rows_len > MAX_BOARD_PAGE
                || more.is_some() != next.is_some()
                || (more.is_some() && rows_len != MAX_BOARD_PAGE)
            {
                return Err(Invalid);
            }
            if let (Some(incoming), Some(next_cursor)) = (before, next)
                && next_cursor == incoming.as_str()
            {
                return Err(Invalid);
            }
            Ok(())
        }
        Query::Resume { max_bytes, .. } => {
            let limit = usize::try_from(*max_bytes).unwrap_or(usize::MAX);
            if bytes.len() > limit {
                return Err(ProtocolError::Limit);
            }
            Ok(())
        }
        Query::Watch { .. } => Ok(()),
        Query::Capabilities | Query::ResolveClear { .. } => Err(Invalid),
    }
}

impl Reply {
    /// Decode exactly one canonical reply, without its framing newline.
    ///
    /// Recognizes the four exact pre-admission endpoint refusals before
    /// enforcing the v2 schema, and validates core delivery, pagination, and
    /// resume size invariants before returning [`Reply::Data`].
    ///
    /// # Errors
    ///
    /// Rejects wrong versions, unrelated operations, conflicting success
    /// and failure, inconsistent delivery/pagination metadata, resume replies
    /// exceeding `max_bytes`, and receipts inconsistent with the original write.
    pub fn decode(request: &Envelope, bytes: &[u8]) -> Result<Self, ProtocolError> {
        if let Some(refused) = early_refusal(bytes) {
            return Ok(Self::Refused(refused));
        }
        let mut answer = unpack(answer_object(bytes)?)?;
        if answer.take("schema")? != SCHEMA {
            return Err(ProtocolError::Version);
        }
        if let Some(error) = answer.map.remove("error") {
            answer.end()?;
            return Refusal::decode(error).map(Self::Refused);
        }
        let mut ok = unpack(answer.take("ok")?)?;
        // Per polis.local.v2, top-level `replayed` is emitted only alongside `ok.done`
        // when `done.duplicate` is true for a `Retry::Request` write. All other verbs
        // (including `Verb::Read` and `Verb::Extension`) reject extra top-level fields.
        let result = match request.verb() {
            Verb::Capabilities => return Capabilities::discover(bytes).map(Self::Capabilities),
            Verb::Post | Verb::Announce | Verb::Clear | Verb::Ack => {
                let write = Write::decode(request)?;
                let done = unpack(ok.take("done")?)?;
                Self::Done(Receipt::decode(request, &write, done, &mut answer)?)
            }
            Verb::Read => {
                Write::decode(request)?;
                unpack(ok.take("read")?)?.end()?;
                Self::Read
            }
            Verb::ResolveClear => {
                let Query::ResolveClear { topic, .. } = Query::decode(request)? else {
                    return Err(Invalid);
                };
                let mut target = unpack(ok.take("clear_target")?)?;
                let position = Coordinate::take(&mut target, "source")?;
                let name = target.take("topic")?;
                if position.entry == 0 || name.as_str() != Some(topic.as_str()) {
                    return Err(Invalid);
                }
                target.end()?;
                Self::ClearTarget(position)
            }
            verb => {
                let query = if matches!(verb, Verb::Extension(_)) {
                    None
                } else {
                    Some(Query::decode(request)?)
                };
                let field = match verb {
                    Verb::Inspect => "show",
                    Verb::Watch => "event",
                    _ => verb.as_str(),
                };
                let value = ok.take(field)?;
                if !value.is_object() {
                    return Err(Invalid);
                }
                if let Some(ref query) = query {
                    validate_query_reply(query, bytes, &value)?;
                }
                Self::Data(ReplyBody::new(value))
            }
        };
        ok.end()?;
        answer.end()?;
        Ok(result)
    }
}
