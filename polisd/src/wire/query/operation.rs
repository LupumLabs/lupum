//! Encoding and checking core request fields.

use super::*;

fn put(out: &mut Value, key: &str, word: Option<&str>) {
    if let Some(word) = word {
        out[key] = word.into();
    }
}

pub(super) fn flag(out: &mut Value, key: &str, enabled: bool) {
    if enabled {
        out[key] = true.into()
    }
}

pub(super) fn cursor(value: Value) -> Result<Cursor, ProtocolError> {
    Cursor::new(value.as_str().ok_or(Invalid)?).map_err(|_| Invalid)
}

pub(super) fn thread(value: Value) -> Result<ThreadRef, ProtocolError> {
    ThreadRef::new(value.as_str().ok_or(Invalid)?).map_err(|_| Invalid)
}

fn topic(value: Value) -> Result<Topic, ProtocolError> {
    Topic::new(value.as_str().ok_or(Invalid)?).map_err(|_| Invalid)
}

fn packet_size(value: u64) -> Result<u32, ProtocolError> {
    if !(256..=65536).contains(&value) {
        return Err(ProtocolError::Limit);
    }
    u32::try_from(value).map_err(|_| ProtocolError::Limit)
}

impl Query {
    /// Bind the selection to the reader. No query can carry a write identity.
    ///
    /// # Errors
    ///
    /// Refuses incompatible range options or a packet outside the size budget.
    pub fn prepare(&self, caller: Principal) -> Result<Envelope, ProtocolError> {
        let mut out = json!({});
        let verb = match self {
            Self::Capabilities => Verb::Capabilities,
            Self::ResolveClear { key, topic } => {
                out["key"] = key.as_str().into();
                out["topic"] = topic.as_str().into();
                Verb::ResolveClear
            }
            Self::Board {
                topic,
                expired,
                seals,
                before,
            } => {
                flag(&mut out, "expired", *expired);
                flag(&mut out, "seals", *seals);
                put(&mut out, "topic", topic.as_ref().map(Topic::as_str));
                put(&mut out, "before", before.as_ref().map(Cursor::as_str));
                Verb::Board
            }
            Self::Inspect {
                thread,
                origin,
                tail,
                seals,
            } => {
                out["thread"] = thread.as_str().into();
                origin.put(&mut out, "from");
                flag(&mut out, "seals", *seals);
                if let Some(tail) = tail {
                    if matches!(origin, Origin::Continue(_)) {
                        return Err(Invalid);
                    }
                    out["tail"] = (*tail).into();
                }
                Verb::Inspect
            }
            Self::Inbox(Inbox {
                origin,
                skip,
                view,
                urgent,
                delivery,
            }) => {
                origin.put(&mut out, "since");
                if let Some(n) = skip {
                    out["skip"] = n.get().into()
                }
                if let Some(view) = view {
                    out["view"] = view.encode()
                }
                flag(&mut out, "urgent", *urgent);
                delivery.put(&mut out);
                Verb::Inbox
            }
            Self::Watch {
                origin,
                view,
                urgent,
            } => {
                origin.put(&mut out, "since");
                if let Some(view) = view {
                    out["view"] = view.encode()
                }
                flag(&mut out, "urgent", *urgent);
                Verb::Watch
            }
            Self::Resume {
                thread,
                since,
                at,
                max_bytes,
            } => {
                put(&mut out, "thread", thread.as_ref().map(ThreadRef::as_str));
                put(&mut out, "since", since.as_ref().map(Cursor::as_str));
                put(&mut out, "at", at.as_ref().map(Cursor::as_str));
                out["max_bytes"] = packet_size(u64::from(*max_bytes))?.into();
                Verb::Resume
            }
        };
        Envelope::new(caller, verb, None, Payload::from_value(out)?)
    }

    /// Decode one read or stream, leaving opaque coordinates to the kernel.
    ///
    /// # Errors
    ///
    /// Refuses unknown fields, ambiguous origins, contradictory delivery
    /// modes, invalid selectors and requests outside the resource bounds.
    pub fn decode(envelope: &Envelope) -> Result<Self, ProtocolError> {
        let mut fields = Fields::payload(envelope.payload().0.clone());
        let query = match envelope.verb() {
            Verb::Capabilities => Self::Capabilities,
            Verb::ResolveClear => Self::ResolveClear {
                key: Idempotency::new(fields.take("key")?.as_str().ok_or(Invalid)?)
                    .map_err(|_| Invalid)?,
                topic: topic(fields.take("topic")?)?,
            },
            Verb::Board => Self::Board {
                before: fields.map.remove("before").map(cursor).transpose()?,
                topic: fields.map.remove("topic").map(topic).transpose()?,
                expired: fields.flag("expired")?,
                seals: fields.flag("seals")?,
            },
            Verb::Inspect => {
                let origin = Origin::take(&mut fields, "from")?;
                let tail = fields.number("tail")?;
                if tail.is_some() && matches!(origin, Origin::Continue(_)) {
                    return Err(Invalid);
                }
                Self::Inspect {
                    thread: thread(fields.take("thread")?)?,
                    origin,
                    tail,
                    seals: fields.flag("seals")?,
                }
            }
            Verb::Inbox => Self::Inbox(Inbox {
                origin: Origin::take(&mut fields, "since")?,
                skip: fields
                    .number("skip")?
                    .map(|n| NonZeroU64::new(n).ok_or(Invalid))
                    .transpose()?,
                view: fields.map.remove("view").map(View::decode).transpose()?,
                urgent: fields.flag("urgent")?,
                delivery: Delivery::take(&mut fields)?,
            }),
            Verb::Watch => Self::Watch {
                origin: Origin::take(&mut fields, "since")?,
                view: fields.map.remove("view").map(View::decode).transpose()?,
                urgent: fields.flag("urgent")?,
            },
            Verb::Resume => Self::Resume {
                thread: fields.map.remove("thread").map(thread).transpose()?,
                since: fields.map.remove("since").map(cursor).transpose()?,
                at: fields.map.remove("at").map(cursor).transpose()?,
                max_bytes: packet_size(fields.number("max_bytes")?.ok_or(Invalid)?)?,
            },
            _ => return Err(ProtocolError::Operation),
        };
        fields.end()?;
        Ok(query)
    }
}
