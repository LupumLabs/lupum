//! Application-independent message and announcement operations.
//! Retain the original envelope for signature verification and retries.

use alloc::{boxed::Box, vec::Vec};
use core::{fmt, num::NonZeroU64};
use serde_json::{Value, json};

use super::fields::Fields;
use super::{
    Audience, Envelope, Nice, Payload, Principal, ProtocolError, Recipients, Retry, ThreadRef,
    Topic, Verb,
};
use ProtocolError::Payload as Invalid;

#[cfg(test)]
mod tests;

/// Literal text of a message or announcement. No embedded command grammar.
#[derive(Clone, PartialEq, Eq)]
pub struct MessageBody(Box<str>);

impl MessageBody {
    /// Maximum UTF-8 bytes in one message.
    pub const LIMIT: usize = 16 * 1024;

    /// Preserve whitespace and Unicode. Only tabs and newlines may be controls.
    ///
    /// # Errors
    ///
    /// Rejects blank, oversized or control-bearing text without quoting it.
    pub fn new(text: &str) -> Result<Self, ProtocolError> {
        if text.len() > Self::LIMIT {
            return Err(ProtocolError::Limit);
        }
        if text.trim().is_empty()
            || text
                .chars()
                .any(|c| c.is_control() && !matches!(c, '\n' | '\t'))
        {
            return Err(Invalid);
        }
        Ok(Self(text.into()))
    }

    /// Exact bytes covered by the publication.
    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Debug for MessageBody {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "MessageBody({} bytes)", self.0.len())
    }
}

/// Where a publication is addressed. The service resolves the thread and names.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Destination {
    /// Open a two-party note.
    Note {
        /// The sole recipient.
        to: Principal,
        /// The note's subject.
        topic: Topic,
        /// A keyed request can reuse the existing note.
        reuse: bool,
    },
    /// Publish on an existing thread.
    Thread {
        /// Opaque address from the kernel.
        thread: ThreadRef,
        /// Original entry if this is an answer.
        reply: Option<u64>,
        /// Additional recipients. Omission never implies a broadcast.
        to: Option<Recipients>,
    },
}

/// Exact intent. Neither an acknowledgement nor a heartbeat has a numeric nice.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum MessageKind {
    /// An ordinary post, optionally recording a decision.
    Post {
        /// The requested priority.
        nice: Nice,
        /// Whether this is a decision.
        decision: bool,
    },
    /// Acknowledge a named post.
    Ack,
    /// A semantic heartbeat.
    Heartbeat,
}

/// A message after cross-field validation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Message {
    destination: Destination,
    kind: MessageKind,
    body: MessageBody,
}

impl Message {
    /// Validate the combinations shared by clients and kernels.
    ///
    /// # Errors
    ///
    /// Rejects an unaddressed ack, positive-nice decision or more than
    /// eight additional thread recipients.
    pub fn new(
        destination: Destination,
        kind: MessageKind,
        body: MessageBody,
    ) -> Result<Self, ProtocolError> {
        if let Destination::Thread { to: Some(to), .. } = &destination
            && to.as_slice().len() > 8
        {
            return Err(ProtocolError::Limit);
        }
        match kind {
            MessageKind::Post {
                nice,
                decision: true,
            } if nice.get() > 0 => return Err(Invalid),
            MessageKind::Ack
                if !matches!(destination, Destination::Thread { reply: Some(_), .. }) =>
            {
                return Err(Invalid);
            }
            _ => {}
        }
        Ok(Self {
            destination,
            kind,
            body,
        })
    }

    /// The selected address.
    #[must_use]
    pub const fn destination(&self) -> &Destination {
        &self.destination
    }

    /// The semantic kind, independent of body text.
    #[must_use]
    pub const fn kind(&self) -> MessageKind {
        self.kind
    }

    /// The literal content.
    #[must_use]
    pub const fn body(&self) -> &MessageBody {
        &self.body
    }

    fn encode(&self) -> (Verb, Value) {
        let mut value = json!({"body":self.body.as_str()});
        match &self.destination {
            Destination::Note { to, topic, reuse } => {
                value["to"] = json!([to.as_str()]);
                value["topic"] = topic.as_str().into();
                if *reuse {
                    value["reuse"] = true.into();
                }
            }
            Destination::Thread { thread, reply, to } => {
                value["thread"] = thread.as_str().into();
                if let Some(entry) = reply {
                    value["reply"] = (*entry).into();
                }
                if let Some(names) = to {
                    value["to"] = recipients(names);
                }
            }
        }
        let verb = match self.kind {
            MessageKind::Post { nice, decision } => {
                value["nice"] = nice.get().into();
                if decision {
                    value["decision"] = true.into();
                }
                Verb::Post
            }
            MessageKind::Ack => Verb::Ack,
            MessageKind::Heartbeat => {
                value["heartbeat"] = true.into();
                Verb::Ack
            }
        };
        (verb, value)
    }
}

fn recipients(names: &Recipients) -> Value {
    Value::Array(
        names
            .as_slice()
            .iter()
            .map(|name| name.as_str().into())
            .collect(),
    )
}

/// One immutable publication. Expiry is relative to admission, never the retry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Announcement {
    /// Topic within the poster's namespace.
    pub topic: Topic,
    /// Recipients, resolved against the kernel's current membership.
    pub audience: Audience,
    /// The exact priority, independent of authorization.
    pub nice: Nice,
    /// Optional lifetime in whole seconds.
    pub for_seconds: Option<NonZeroU64>,
    /// The message, without metadata trailers.
    pub body: MessageBody,
}

impl Announcement {
    fn validate(&self) -> Result<(), ProtocolError> {
        // Check even the earliest possible admission. The kernel checks
        // the addition using its own actual admission time.
        if self
            .for_seconds
            .is_some_and(|n| n.get() > u64::MAX / 1_000_000_000)
        {
            return Err(ProtocolError::Limit);
        }
        Ok(())
    }

    fn encode(&self) -> Result<Value, ProtocolError> {
        self.validate()?;
        let audience = match &self.audience {
            Audience::All => Value::from("all"),
            Audience::Scoped(names) => recipients(names),
        };
        let mut value = json!({
            "topic": self.topic.as_str(), "nice": self.nice.get(),
            "audience":audience, "body":self.body.as_str()
        });
        if let Some(seconds) = self.for_seconds {
            value["for_seconds"] = seconds.get().into();
        }
        Ok(value)
    }
}

/// Public message writes. The kernel authenticates, resolves and deduplicates them.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Write {
    /// Post, reply or acknowledge.
    Message(Message),
    /// Acknowledge only the items bound to the reader's outstanding receipt.
    Read {
        /// Ephemeral identifier issued by the inbox operation.
        inbox: u64,
    },
    /// A new value for a topic.
    Announce(Announcement),
    /// Clear exactly one publication, even if the response is lost.
    Clear {
        /// The topic to clear.
        topic: Topic,
        /// The dedicated thread.
        thread: ThreadRef,
        /// The entry being superseded.
        source: NonZeroU64,
    },
}

impl Write {
    /// Construct a new canonical envelope. Resend the original envelope
    /// unchanged when retrying an already serialized request.
    ///
    /// # Errors
    ///
    /// Refuses a retry identity the operation cannot use or a duration
    /// that cannot fit in the local admission clock.
    pub fn prepare(&self, caller: Principal, identity: Retry) -> Result<Envelope, ProtocolError> {
        self.check_identity(&identity)?;
        let (verb, value) = match self {
            Self::Message(message) => message.encode(),
            Self::Read { inbox } => (Verb::Read, json!({"inbox":inbox})),
            Self::Announce(announcement) => (Verb::Announce, announcement.encode()?),
            Self::Clear {
                topic,
                thread,
                source,
            } => (
                Verb::Clear,
                json!({
                    "topic":topic.as_str(), "thread":thread.as_str(), "source":source.get()
                }),
            ),
        };
        Envelope::new(caller, verb, Some(identity), Payload::from_value(value)?)
    }

    fn check_identity(&self, identity: &Retry) -> Result<(), ProtocolError> {
        if matches!(self, Self::Read { .. }) {
            return match identity {
                Retry::Request(_) => Ok(()),
                Retry::Key(_) => Err(ProtocolError::Identity),
            };
        }
        if matches!(identity, Retry::Request(_))
            && !matches!(
                self,
                Self::Message(Message {
                    destination: Destination::Thread { .. }
                        | Destination::Note { reuse: false, .. },
                    ..
                })
            )
        {
            return Err(ProtocolError::Identity);
        }
        Ok(())
    }

    /// Validate a received message or announcement without invoking policy.
    ///
    /// # Errors
    ///
    /// Rejects malformed, contradictory or unexpected payload fields.
    pub fn decode(envelope: &Envelope) -> Result<Self, ProtocolError> {
        let identity = envelope.identity().ok_or(ProtocolError::Identity)?;
        let mut fields = Fields::payload(envelope.payload().0.clone());
        let write = match envelope.verb() {
            Verb::Read => Self::Read {
                inbox: fields.number("inbox")?.ok_or(Invalid)?,
            },
            Verb::Post | Verb::Ack => {
                let destination = fields.destination()?;
                let body = fields.body()?;
                let kind = if matches!(envelope.verb(), Verb::Post) {
                    MessageKind::Post {
                        // The v2 message profile defaults an omitted `nice` on `post` to 0
                        // while `prepare` always serializes `nice` explicitly.
                        nice: fields.nice()?.unwrap_or_default(),
                        decision: fields.flag("decision")?,
                    }
                } else if fields.flag("heartbeat")? {
                    MessageKind::Heartbeat
                } else {
                    MessageKind::Ack
                };
                Self::Message(Message::new(destination, kind, body)?)
            }
            Verb::Announce => {
                let audience = match fields.take("audience")? {
                    Value::String(all) if all == "all" => Audience::All,
                    other => Audience::Scoped(names(other)?),
                };
                let item = Announcement {
                    topic: fields.topic()?,
                    nice: fields.nice()?.ok_or(Invalid)?,
                    for_seconds: fields.number("for_seconds")?.map(nonzero).transpose()?,
                    audience,
                    body: fields.body()?,
                };
                item.validate()?;
                Self::Announce(item)
            }
            Verb::Clear => Self::Clear {
                topic: fields.topic()?,
                thread: thread(fields.take("thread")?)?,
                source: nonzero(fields.number("source")?.ok_or(Invalid)?)?,
            },
            _ => return Err(ProtocolError::Operation),
        };
        fields.end()?;
        write.check_identity(identity)?;
        Ok(write)
    }
}

fn nonzero(value: u64) -> Result<NonZeroU64, ProtocolError> {
    NonZeroU64::new(value).ok_or(Invalid)
}

fn thread(value: Value) -> Result<ThreadRef, ProtocolError> {
    ThreadRef::new(value.as_str().ok_or(Invalid)?).map_err(|_| Invalid)
}

fn names(value: Value) -> Result<Recipients, ProtocolError> {
    let array = value.as_array().ok_or(Invalid)?;
    if array.len() > super::MAX_PRINCIPALS {
        return Err(ProtocolError::Limit);
    }
    let names = array
        .iter()
        .map(|value| Principal::new(value.as_str().ok_or(Invalid)?).map_err(|_| Invalid))
        .collect::<Result<Vec<_>, _>>()?;
    if !names.windows(2).all(|pair| pair[0] < pair[1]) {
        return Err(Invalid);
    }
    Recipients::new(names).map_err(|_| Invalid)
}

impl Fields {
    fn nice(&mut self) -> Result<Option<Nice>, ProtocolError> {
        self.map
            .remove("nice")
            .map(|v| {
                let n = i8::try_from(v.as_i64().ok_or(Invalid)?).map_err(|_| Invalid)?;
                Nice::try_from(n).map_err(|_| Invalid)
            })
            .transpose()
    }

    fn topic(&mut self) -> Result<Topic, ProtocolError> {
        Topic::new(self.take("topic")?.as_str().ok_or(Invalid)?).map_err(|_| Invalid)
    }

    fn body(&mut self) -> Result<MessageBody, ProtocolError> {
        MessageBody::new(self.take("body")?.as_str().ok_or(Invalid)?)
    }

    fn destination(&mut self) -> Result<Destination, ProtocolError> {
        let to = self.map.remove("to").map(names).transpose()?;
        if let Some(address) = self.map.remove("thread") {
            return Ok(Destination::Thread {
                thread: thread(address)?,
                reply: self.number("reply")?,
                to,
            });
        }
        let Some([recipient]) = to.as_ref().map(Recipients::as_slice) else {
            return Err(Invalid);
        };
        Ok(Destination::Note {
            to: recipient.clone(),
            topic: self.topic()?,
            reuse: self.flag("reuse")?,
        })
    }
}
