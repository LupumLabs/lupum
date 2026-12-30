//! What a dot can carry.

use alloc::boxed::Box;
use alloc::sync::Arc;
use alloc::vec::Vec;

use minerva::kairos::Kairos;
use minerva::metis::Dot;
use rhapsody::domain::{self, DotRuns, Fingerprint, Run};

use crate::id::{MessageId, ThreadId};
use crate::name::{Address, Label, Topic};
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
    /// Domain-agnostic message kind tag (default `0`). Immutable once minted.
    pub kind: u16,
    /// `None` opens a thread.
    pub reply: Option<Reply>,
    /// Opaque body.
    pub body: Vec<u8>,
}

impl Draft {
    /// Creates a new draft with `kind: 0` and `reply: None`.
    #[must_use]
    pub fn new(to: Address, from: Address, topic: Topic, body: impl Into<Vec<u8>>) -> Self {
        Self {
            to,
            from,
            topic,
            kind: 0,
            reply: None,
            body: body.into(),
        }
    }

    /// Sets the immutable [`kind`](Self::kind) tag.
    #[must_use]
    pub const fn with_kind(mut self, kind: u16) -> Self {
        self.kind = kind;
        self
    }

    /// Attaches this draft as a reply.
    #[must_use]
    pub const fn with_reply(mut self, reply: Reply) -> Self {
        self.reply = Some(reply);
        self
    }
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
    /// Domain-agnostic message kind tag (default `0`).
    pub kind: u16,
    /// `None` when this message opened its thread.
    pub reply: Option<Reply>,
    /// Opaque body. It holds anything the sender chose, so clean it before it reaches a terminal.
    pub body: Box<[u8]>,
}

impl Message {
    /// The parent message this message replies to, if any.
    #[must_use]
    pub const fn in_reply_to(&self) -> Option<MessageId> {
        match self.reply {
            Some(reply) => Some(reply.parent),
            None => None,
        }
    }
}

/// A [`Message`] whose body is still in its frame.
#[derive(Clone, Debug)]
pub(crate) struct Lent<'a> {
    pub(crate) stamp: Kairos,
    pub(crate) to: Address,
    pub(crate) from: Address,
    pub(crate) topic: Topic,
    pub(crate) kind: u16,
    pub(crate) reply: Option<Reply>,
    pub(crate) body: &'a [u8],
}

impl From<Lent<'_>> for Message {
    fn from(lent: Lent<'_>) -> Self {
        Self {
            stamp: lent.stamp,
            to: lent.to,
            from: lent.from,
            topic: lent.topic,
            kind: lent.kind,
            reply: lent.reply,
            body: lent.body.into(),
        }
    }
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

/// Dots in ascending runs that never touch, for a set that is made once. A tree of them takes some 60
/// bytes a run and 368 for the first, where a peer spends as few as three.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct Runs(Box<[Run]>);
// So for each byte of a mark's runs that a peer sends, a board holds eleven at most.
const _: () = assert!(size_of::<Run>() <= 32);

impl Runs {
    /// None if they descend, or touch.
    pub(crate) fn try_new(runs: Vec<Run>) -> Option<Self> {
        let is_apart = |pair: &[Run]| {
            let (last, first) = (pair[0].last(), pair[1].first());
            // The two are a run of their own if of one station, and of just two dots if they touch.
            last < first && Run::new(last, first).is_none_or(|both| both.width() > 2)
        };
        runs.windows(2).all(is_apart).then(|| Self(runs.into()))
    }

    pub(crate) const fn len(&self) -> usize {
        self.0.len()
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = Run> {
        self.0.iter().copied()
    }

    pub(crate) fn contains(&self, dot: Dot) -> bool {
        let up_to = self.0.partition_point(|run| run.first() <= dot);
        up_to > 0 && dot <= self.0[up_to - 1].last()
    }

    /// The latest dot of `station`.
    fn latest(&self, station: u32) -> Option<Dot> {
        let up_to = self.0.partition_point(|run| run.station() <= station);
        let last = self.0[..up_to].last()?.last();
        (last.station() == station).then_some(last)
    }
}

impl From<&DotRuns> for Runs {
    fn from(runs: &DotRuns) -> Self {
        Self(runs.runs().collect())
    }
}

/// What `reader` has read in `mailbox`.
///
/// `read` names messages of that mailbox and nothing else, and at least one. A later mark names all
/// that those it replaces did, less whole runs that are gone, and the news of it tells their end. That
/// is safe for mail alone: the end of another mark would need the mark that took its place.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct ReadMark {
    pub(crate) reader: Address,
    pub(crate) mailbox: Address,
    pub(crate) read: Runs,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Record<M = Message> {
    Message(M),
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
            Self::Read(mark) => mark.read.latest(station),
        }
    }
}

/// A record just decoded, and its canonical bytes.
#[derive(Clone, Debug)]
pub(crate) struct Spelled<'a> {
    pub(crate) record: Record<Lent<'a>>,
    pub(crate) bytes: &'a [u8],
}

/// A record with the fingerprint and length of its canonical bytes.
///
/// Peers compare fingerprints, so [`Fingerprint::of`] is part of the wire format.
#[derive(Debug, Eq, PartialEq)]
pub(crate) struct Sealed {
    record: Record,
    print: Fingerprint,
    len: usize,
}

impl Sealed {
    pub(crate) fn new(record: Record) -> Self {
        let mut bytes = Vec::new();
        wire::put_record(&mut bytes, &record);
        Self::from_canonical(record, &bytes)
    }

    /// Copies a record out of its frame.
    pub(crate) fn kept(Spelled { record, bytes }: Spelled<'_>) -> Arc<Self> {
        let record = match record {
            Record::Message(lent) => Record::Message(lent.into()),
            Record::Tag(tag) => Record::Tag(tag),
            Record::Read(mark) => Record::Read(mark),
        };
        Arc::new(Self::from_canonical(record, bytes))
    }

    /// Seals a record just decoded from `bytes`, its canonical encoding.
    fn from_canonical(record: Record, bytes: &[u8]) -> Self {
        Self {
            record,
            print: Fingerprint::of(bytes),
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

    pub(crate) const fn encoded_len(&self) -> usize {
        self.len
    }
}

impl domain::Record for Sealed {
    fn fingerprint(&self) -> Fingerprint {
        self.print
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    /// Runs mostly in order, with many that touch or overlap the one before, at either end of what a
    /// counter can be.
    fn runs() -> impl Strategy<Value = Vec<Run>> {
        let step = (prop::bool::weighted(0.1), 0u64..5, 0u64..3);
        let start = (1u32..3, prop_oneof![Just(1), Just(u64::MAX - 20)]);
        (start, prop::collection::vec(step, 0..12)).prop_map(|((mut station, mut at), steps)| {
            let mut runs = Vec::new();
            for (is_next_station, apart, more) in steps {
                (station, at) = match is_next_station {
                    true => (station + 1, 1),
                    false => (station, at.saturating_add(apart)),
                };
                let first = Dot::from_parts(station, at).unwrap();
                at = at.saturating_add(more);
                runs.push(Run::new(first, Dot::from_parts(station, at).unwrap()).unwrap());
            }
            runs
        })
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(2_000))]

        #[test]
        fn a_slice_of_runs_says_what_the_tree_does(raw in runs(), swap: prop::sample::Index) {
            let mut raw = raw;
            if raw.len() > 1 && swap.index(8) == 0 {
                raw.swap(0, 1);
            }
            let mut tree = DotRuns::new();
            let is_canonical = raw.iter().all(|run| tree.push(*run));
            prop_assert_eq!(Runs::try_new(raw.clone()).is_some(), is_canonical);

            // Of any runs, the tree makes canonical ones.
            let tree: DotRuns = raw.iter().copied().collect();
            let slice = Runs::from(&tree);
            prop_assert_eq!(Runs::try_new(slice.iter().collect()), Some(slice.clone()));
            prop_assert_eq!(slice.len(), tree.run_count());
            for station in 0..5 {
                prop_assert_eq!(slice.latest(station), tree.latest(station));
            }
            for run in raw {
                let (first, last) = (run.first().counter(), run.last().counter());
                for at in [first.saturating_sub(1).max(1), first, last, last.saturating_add(1)] {
                    for station in [run.station(), run.station() + 1] {
                        let dot = Dot::from_parts(station, at).unwrap();
                        prop_assert_eq!(slice.contains(dot), tree.contains(dot), "{:?}", dot);
                    }
                }
            }
        }
    }
}
