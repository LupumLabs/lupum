//! Check the wire projection without interpreting application state.

use alloc::{format, string::String};

use super::*;
use crate::wire::{Destination, MessageKind, Nice, Retry};

/// Where a publication landed. A fault in a secondary effect does not
/// retract the write. A seal bit alone never proves the author's role.
#[derive(Clone, PartialEq, Eq)]
pub struct Receipt {
    /// Publication coordinates.
    pub at: Coordinate,
    /// The retry found the original act.
    pub duplicate: bool,
    /// The publication reused a thread.
    pub reused: bool,
    /// The host retained evidence.
    pub sealed: bool,
    /// The kernel's current state for the thread.
    pub state: ReplyBody,
    faults: Vec<String>,
}

impl fmt::Debug for Receipt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Receipt")
            .field("duplicate", &self.duplicate)
            .field("reused", &self.reused)
            .field("faults", &self.faults.len())
            .finish_non_exhaustive()
    }
}

impl Receipt {
    /// Untrusted diagnostic text. An empty list means no reported partial failure.
    #[must_use]
    pub fn faults(&self) -> &[String] {
        &self.faults
    }

    pub(super) fn decode(
        request: &Envelope,
        write: &Write,
        mut done: Fields,
        answer: &mut Fields,
    ) -> Result<Self, ProtocolError> {
        let at = Coordinate::take(&mut done, "entry")?;
        let state = done.take("state")?;
        let duplicate = done.boolean("duplicate")?;
        let reused = done.boolean("reused")?;
        let bits = done.number("kairos")?.ok_or(Invalid)?;
        if let Some(missed) = done.map.remove("missed")
            && missed.as_array().is_none_or(|items| !items.is_empty())
        {
            return Err(Invalid);
        }
        let faults = match done.map.remove("faults") {
            None => Vec::new(),
            Some(Value::Array(items)) => items
                .into_iter()
                .map(|item| {
                    let Value::String(text) = item else {
                        return Err(Invalid);
                    };
                    Ok(text)
                })
                .collect::<Result<_, _>>()?,
            _ => return Err(Invalid),
        };
        done.end()?;

        let replayed = match (duplicate, request.identity()) {
            (true, Some(Retry::Request(id))) => {
                Some(Value::from(format!("{:032x}", u128::from_be_bytes(*id))))
            }
            _ => None,
        };
        if answer.map.remove("replayed") != replayed {
            return Err(Invalid);
        }
        let (priority, expected) = projection(write)?;
        if answer.take("priority")? != priority || bits & !1 != expected {
            return Err(Invalid);
        }
        let receipt = Self {
            at,
            duplicate,
            reused,
            sealed: bits & 1 == 1,
            state: ReplyBody::new(state),
            faults,
        };
        receipt.correlate(write)?;
        Ok(receipt)
    }

    fn correlate(&self, write: &Write) -> Result<(), ProtocolError> {
        let on = |thread: &ThreadRef| self.at.thread == *thread;
        let state = &self.state.0;
        let note = state == "note";
        let closed = state == "closed";
        let application = state
            .as_object()
            .is_some_and(|fields| fields.len() == 1 && fields.values().all(Value::is_object));
        let valid = match write {
            Write::Read { .. } => false,
            Write::Clear { thread, source, .. } => {
                on(thread) && self.at.entry > source.get() && closed && !self.reused
            }
            Write::Announce(_) => note || self.duplicate && closed,
            Write::Message(message) => match message.destination() {
                Destination::Note { reuse, .. } => {
                    (*reuse || !self.reused) && (note || self.duplicate && (closed || application))
                }
                Destination::Thread { thread, reply, .. } => {
                    !self.reused
                        && on(thread)
                        && reply.is_none_or(|entry| self.at.entry > entry)
                        && (note || application || self.duplicate && closed)
                }
            },
        };
        if valid { Ok(()) } else { Err(Invalid) }
    }
}

/// Only the wire bits are compared. An application determines the wake policy.
fn projection(write: &Write) -> Result<(Value, u64), ProtocolError> {
    let plain = |nice: Nice, decision: bool| {
        let signal = match nice.get().cmp(&0) {
            core::cmp::Ordering::Less => 6,
            core::cmp::Ordering::Equal => 0,
            core::cmp::Ordering::Greater => 4,
        };
        (
            Value::from(nice.get()),
            signal | if decision { 8 } else { 0 },
        )
    };
    Ok(match write {
        Write::Read { .. } => return Err(Invalid),
        Write::Announce(item) => plain(item.nice, false),
        Write::Clear { .. } => ("ack".into(), 2),
        Write::Message(message) => match message.kind() {
            MessageKind::Post { nice, decision } => plain(nice, decision),
            MessageKind::Ack => ("ack".into(), 2),
            MessageKind::Heartbeat => ("heartbeat".into(), 18),
        },
    })
}
