//! Checked values for a client or a kernel. No ambient identity or I/O.
//!
//! A name is a claim, not proof of custody. The application resolves
//! opaque coordinates and authorizes the requested effect.

mod envelope;
mod fields;
mod names;
mod query;
mod reply;
mod scope;
mod write;

pub use envelope::{
    Capabilities, Capability, Effect, Envelope, Extension, MAX_ANSWER_BYTES, MAX_REQUEST_BYTES,
    Payload, ProtocolError, Retry, SCHEMA, Verb,
};
pub use names::{
    Idempotency, KeyError, MAX_KEY_BYTES, MAX_PRINCIPAL_BYTES, MAX_TOPIC_BYTES, Principal,
    PrincipalError, Topic, TopicError,
};
pub use query::{Delivery, Filter, Inbox, Origin, Query, Selection, Selector, Signal, View};
pub use reply::{Coordinate, Receipt, Refusal, Reply, ReplyBody};
pub use scope::{
    Audience, Cursor, HandleError, MAX_HANDLE_BYTES, MAX_PRINCIPALS, Nice, NiceError,
    RecipientError, Recipients, ThreadRef,
};
pub use write::{Announcement, Destination, Message, MessageBody, MessageKind, Write};
