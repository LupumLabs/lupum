//! What a dot can carry.

use alloc::boxed::Box;
use alloc::vec::Vec;

use minerva::kairos::Kairos;
use minerva::metis::Dot;

use crate::id::{MessageId, ThreadId};
use crate::name::{Address, Label, Topic};
use crate::runs::Runs;
use crate::wire;

/// Where a reply attaches.
///
/// It carries the thread as well as the parent, so a reply files correctly when its parent is
/// late or already retired. Take it from [`Entry::reply`](crate::Entry::reply).
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Reply {
    /// The thread both messages belong to.
    pub thread: ThreadId,
    /// The message answered.
    pub parent: MessageId,
}

/// A message to send.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Draft {
    /// Recipient mailbox.
    pub to: Address,
    /// Sender.
    pub from: Address,
    /// What to file it under. A title goes in the body.
    pub topic: Topic,
    /// `None` opens a thread.
    pub reply: Option<Reply>,
    /// Opaque body.
    pub body: Vec<u8>,
}

/// A sent message. Immutable once minted.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
#[non_exhaustive]
pub struct Message {
    /// Hybrid logical time at the sender, past everything the sender had seen.
    pub stamp: Kairos,
    /// Recipient mailbox.
    pub to: Address,
    /// Sender, as claimed. Hosts that need proof authenticate frames.
    pub from: Address,
    /// What it is filed under.
    pub topic: Topic,
    /// `None` when this message opened its thread.
    pub reply: Option<Reply>,
    /// Opaque body. It holds anything the sender chose, so clean it before it reaches a terminal.
    pub body: Box<[u8]>,
}

/// What a label is attached to.
///
/// A label on a thread or topic covers every message filed there, including later ones.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[non_exhaustive]
pub enum Subject {
    /// One message. The label is dropped when the message is retired.
    Message(MessageId),
    /// Every message of a thread.
    Thread(ThreadId),
    /// Every message on a topic.
    Topic(Topic),
}

/// One owner's label on one subject.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct Tag {
    pub(crate) owner: Address,
    pub(crate) subject: Subject,
    pub(crate) label: Label,
}

/// Everything `reader` has read in `mailbox`.
///
/// `read` claims all the writer had seen except the unread messages of that mailbox, so its size
/// follows what is unread. A later mark contains every mark it replaces.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct ReadMark {
    pub(crate) reader: Address,
    pub(crate) mailbox: Address,
    pub(crate) read: Runs,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Record {
    Message(Message),
    Tag(Tag),
    Read(ReadMark),
}

impl Record {
    /// The latest of `station`'s writes this record refers to.
    pub(crate) fn latest_named(&self, station: u32) -> Option<Dot> {
        let own = |id: MessageId| Some(id.dot()).filter(|dot| dot.station() == station);
        match self {
            Self::Message(message) => {
                let reply = message.reply?;
                own(reply.thread.root()).max(own(reply.parent))
            }
            Self::Tag(tag) => match &tag.subject {
                Subject::Message(id) => own(*id),
                Subject::Thread(id) => own(id.root()),
                Subject::Topic(_) => None,
            },
            Self::Read(mark) => mark.read.latest_of(station),
        }
    }
}

/// A fingerprint of canonical bytes, of a record, a beacon, or a snapshot.
///
/// It exposes accidental divergence, such as one identity minted twice. It is not a commitment.
/// Peers compare it, so the function is part of the wire format.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct Print(pub(crate) u64);

impl Print {
    /// Folds little-endian words, the last padded with zeros, into the length.
    pub(crate) fn of(bytes: &[u8]) -> Self {
        let fold = |hash: u64, word: u64| {
            let mixed = (hash ^ word).wrapping_mul(0x9e37_79b9_7f4a_7c15);
            mixed ^ (mixed >> 32)
        };
        let (words, tail) = bytes.as_chunks::<8>();
        let mut last = [0; 8];
        last[..tail.len()].copy_from_slice(tail);
        let hash = words
            .iter()
            .chain([&last])
            .fold(bytes.len() as u64, |hash, word| {
                fold(hash, u64::from_le_bytes(*word))
            });
        Self(hash)
    }
}

/// A record with the fingerprint and length of its canonical bytes.
#[derive(Debug, Eq, PartialEq)]
pub(crate) struct Sealed {
    record: Record,
    print: Print,
    len: usize,
}

impl Sealed {
    pub(crate) fn new(record: Record) -> Self {
        let mut bytes = Vec::new();
        wire::put_record(&mut bytes, &record);
        Self::from_canonical(record, &bytes)
    }

    /// Seals a record just decoded from `bytes`, its canonical encoding.
    pub(crate) fn from_canonical(record: Record, bytes: &[u8]) -> Self {
        Self {
            record,
            print: Print::of(bytes),
            len: bytes.len(),
        }
    }

    pub(crate) const fn record(&self) -> &Record {
        &self.record
    }

    pub(crate) const fn message(&self) -> Option<&Message> {
        match &self.record {
            Record::Message(message) => Some(message),
            Record::Tag(_) | Record::Read(_) => None,
        }
    }

    pub(crate) const fn print(&self) -> Print {
        self.print
    }

    pub(crate) const fn encoded_len(&self) -> usize {
        self.len
    }
}
