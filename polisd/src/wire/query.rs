//! Core read and stream selections. Cursors are interpreted by their issuer.

use alloc::vec::Vec;
use core::num::NonZeroU64;
use serde_json::{Value, json};

use super::{
    Cursor, Envelope, Idempotency, Payload, Principal, ProtocolError, ThreadRef, Topic, Verb,
    fields::Fields,
};
use ProtocolError::Payload as Invalid;

#[cfg(test)]
mod tests;

/// Starting position for a forward scan.
#[derive(Clone, Default, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Origin {
    /// Leave the starting point to the operation.
    #[default]
    Beginning,
    /// Seek to an explicit coordinate.
    Start(Cursor),
    /// Continue the same selection with an issued cursor.
    Continue(Cursor),
}

impl Origin {
    fn put(&self, out: &mut Value, key: &str) {
        match self {
            Self::Beginning => {}
            Self::Start(at) => out["start"] = at.as_str().into(),
            Self::Continue(cursor) => out[key] = cursor.as_str().into(),
        }
    }

    fn take(fields: &mut Fields, key: &str) -> Result<Self, ProtocolError> {
        match (fields.map.remove("start"), fields.map.remove(key)) {
            (None, None) => Ok(Self::Beginning),
            (Some(start), None) => cursor(start).map(Self::Start),
            (None, Some(value)) => cursor(value).map(Self::Continue),
            _ => Err(Invalid),
        }
    }
}

/// Semantic lower bound for selecting inbox items. A legacy signal has no exact
/// numeric priority.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Signal {
    /// Include acknowledgements (only surfaced when `all` is also `true`).
    Ack,
    /// Include quiet information.
    Fyi,
    /// Include requests.
    Ask,
    /// Only urgent messages.
    Urgent,
}

impl Signal {
    fn word(self) -> &'static str {
        match self {
            Self::Ack => "ack",
            Self::Fyi => "fyi",
            Self::Ask => "ask",
            Self::Urgent => "urgent",
        }
    }

    fn decode(value: Value) -> Result<Self, ProtocolError> {
        match value.as_str() {
            Some("ack") => Ok(Self::Ack),
            Some("fyi") => Ok(Self::Fyi),
            Some("ask") => Ok(Self::Ask),
            Some("urgent") => Ok(Self::Urgent),
            _ => Err(Invalid),
        }
    }
}

/// A name and a thread handle never share a wire spelling.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Selector {
    /// Principal selector. In `Filter::only`, matches items authored by this
    /// principal as well as threads where the principal is a note party or holds
    /// a governed seat. In `Filter::mute`, matches only items authored by this
    /// principal.
    Agent(Principal),
    /// Thread selector matching inbox items belonging to this thread.
    Thread(ThreadRef),
}

impl Selector {
    fn encode(&self) -> Value {
        match self {
            Self::Agent(principal) => json!({"agent":principal.as_str()}),
            Self::Thread(id) => id.as_str().into(),
        }
    }

    fn decode(value: Value) -> Result<Self, ProtocolError> {
        match value {
            Value::Object(mut fields) if fields.len() == 1 => {
                let value = fields.remove("agent").ok_or(Invalid)?;
                let principal =
                    Principal::new(value.as_str().ok_or(Invalid)?).map_err(|_| Invalid)?;
                Ok(Self::Agent(principal))
            }
            value => thread(value).map(Self::Thread),
        }
    }
}

/// A bounded list of explicit selectors. Order is retained for signing.
#[derive(Clone, Default, Debug, PartialEq, Eq)]
pub struct Selection(Vec<Selector>);

impl Selection {
    /// Maximum length before resolution or deduplication.
    pub const LIMIT: usize = 16;

    /// Bound even an untrusted iterator.
    ///
    /// # Errors
    ///
    /// Refuses more than 16 selectors.
    pub fn new(items: impl IntoIterator<Item = Selector>) -> Result<Self, ProtocolError> {
        let mut selection = Vec::new();
        for item in items {
            if selection.len() == Self::LIMIT {
                return Err(ProtocolError::Limit);
            }
            selection.push(item);
        }
        Ok(Self(selection))
    }

    /// Original selectors in wire order.
    #[must_use]
    pub fn as_slice(&self) -> &[Selector] {
        &self.0
    }

    fn put(&self, out: &mut Value, key: &str) {
        if !self.0.is_empty() {
            out[key] = Value::Array(self.0.iter().map(Selector::encode).collect());
        }
    }

    fn take(fields: &mut Fields, key: &str) -> Result<Self, ProtocolError> {
        let Some(value) = fields.map.remove(key) else {
            return Ok(Self::default());
        };
        let Value::Array(items) = value else {
            return Err(Invalid);
        };
        if items.len() > Self::LIMIT {
            return Err(ProtocolError::Limit);
        }
        items
            .into_iter()
            .map(Selector::decode)
            .collect::<Result<Vec<_>, _>>()
            .map(Self)
    }
}

/// An explicit view independent of stored focus.
///
/// Filters select inbox items rather than redacting individual posts inside a
/// returned thread. Urgent items bypass `only` (and `min`) unless excluded by
/// `mute`.
#[derive(Clone, Default, Debug, PartialEq, Eq)]
pub struct Filter {
    /// Allow matching items (author, thread, or for `Selector::Agent` any note
    /// where the principal is a party or governed thread where it holds a seat),
    /// or everything if empty. Urgent items bypass `only` unless muted.
    pub only: Selection,
    /// Exclude matching authors or threads. Applied even to urgent items;
    /// `Selector::Agent` matches only the item's author, not thread participation.
    pub mute: Selection,
    /// Optional semantic lower bound (`Signal::Ack` requires `all = true` to
    /// surface acknowledgements; urgent items satisfy every lower bound).
    pub min: Option<Signal>,
}

/// A request can name a saved focus or specify its own view.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum View {
    /// Resolve the reader's current focus on the host.
    Focus,
    /// Resolve these filters on the host.
    Filter(Filter),
}

impl View {
    fn encode(&self) -> Value {
        match self {
            Self::Focus => "focus".into(),
            Self::Filter(filter) => {
                let mut out = json!({});
                filter.only.put(&mut out, "only");
                filter.mute.put(&mut out, "mute");
                if let Some(min) = filter.min {
                    out["min"] = min.word().into();
                }
                out
            }
        }
    }

    fn decode(value: Value) -> Result<Self, ProtocolError> {
        if value == "focus" {
            return Ok(Self::Focus);
        }
        let Value::Object(fields) = value else {
            return Err(Invalid);
        };
        let mut fields = Fields::payload(fields);
        let filter = Filter {
            only: Selection::take(&mut fields, "only")?,
            mute: Selection::take(&mut fields, "mute")?,
            min: fields.map.remove("min").map(Signal::decode).transpose()?,
        };
        fields.end()?;
        Ok(Self::Filter(filter))
    }
}

/// Announcement and read-receipt semantics of one page.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Delivery {
    /// Ordinary mail and optional board previews.
    Mail {
        /// Include previously read mail.
        all: bool,
        /// Include scoped board previews.
        notices: bool,
        /// Request signature information.
        seals: bool,
        /// Also issue a receipt that may later be acknowledged.
        receipt: bool,
    },
    /// Unread mail and current urgent notices, always read-only.
    Active,
    /// Unread mail and unacknowledged urgent notices.
    Pending {
        /// Request one acknowledgement for exactly the returned items.
        receipt: bool,
    },
}

impl Default for Delivery {
    fn default() -> Self {
        Self::Mail {
            all: false,
            notices: false,
            seals: false,
            receipt: false,
        }
    }
}

impl Delivery {
    fn put(&self, out: &mut Value) {
        let (all, notices, seals, receipt) = match *self {
            Self::Mail {
                all,
                notices,
                seals,
                receipt,
            } => (all, notices, seals, receipt),
            Self::Active => {
                out["delivery"] = "active".into();
                (false, false, true, false)
            }
            Self::Pending { receipt } => {
                out["delivery"] = "pending".into();
                (false, false, true, receipt)
            }
        };
        flag(out, "all", all);
        flag(out, "notices", notices);
        flag(out, "seals", seals);
        flag(out, "peek", !receipt);
    }

    fn take(fields: &mut Fields) -> Result<Self, ProtocolError> {
        let all = fields.flag("all")?;
        let notices = fields.flag("notices")?;
        let seals = fields.flag("seals")?;
        let receipt = !fields.flag("peek")?;
        let Some(mode) = fields.map.remove("delivery") else {
            return Ok(Self::Mail {
                all,
                notices,
                seals,
                receipt,
            });
        };
        if all || notices || !seals {
            return Err(Invalid);
        }
        match mode.as_str() {
            Some("active") if !receipt => Ok(Self::Active),
            Some("pending") => Ok(Self::Pending { receipt }),
            _ => Err(Invalid),
        }
    }
}

/// One bounded page of mail. The default never requests a read handle.
#[derive(Clone, Default, Debug, PartialEq, Eq)]
pub struct Inbox {
    /// Point at which to begin.
    pub origin: Origin,
    /// Advance past items already returned in this selection.
    pub skip: Option<NonZeroU64>,
    /// Optional scope to resolve.
    pub view: Option<View>,
    /// Raise the effective minimum to urgent.
    pub urgent: bool,
    /// What to deliver.
    pub delivery: Delivery,
}

mod operation;
use operation::{cursor, flag, thread};

/// Reads, including explicitly negotiated streaming, never mark anything read.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Query {
    /// Discover supported operations.
    Capabilities,
    /// Find the current or previously cleared publication for this key.
    ResolveClear {
        /// Identity of the intended clear.
        key: Idempotency,
        /// Exact topic.
        topic: Topic,
    },
    /// List announcements in descending order.
    Board {
        /// Optional topic filter.
        topic: Option<Topic>,
        /// Include expired items.
        expired: bool,
        /// Include signature information.
        seals: bool,
        /// Exclusive pagination boundary.
        before: Option<Cursor>,
    },
    /// Look up a thread.
    Inspect {
        /// Address as issued by the kernel.
        thread: ThreadRef,
        /// Where to start or resume.
        origin: Origin,
        /// Select at most this many final entries on the first page.
        tail: Option<u64>,
        /// Request signature information.
        seals: bool,
    },
    /// Request one page of mail.
    Inbox(Inbox),
    /// Observe matching publications without obtaining read receipts.
    Watch {
        /// Starting point.
        origin: Origin,
        /// Optional filters.
        view: Option<View>,
        /// Raise the effective minimum to urgent.
        urgent: bool,
    },
    /// Request a bounded startup packet.
    Resume {
        /// Optional thread filter.
        thread: Option<ThreadRef>,
        /// Include changes since this position.
        since: Option<Cursor>,
        /// Pin a prior snapshot.
        at: Option<Cursor>,
        /// Limit the entire packet, 256 through 65536 bytes.
        max_bytes: u32,
    },
}
