//! Reproducible retrieval.

use alloc::vec::Vec;

use rhapsody::domain::DotRuns;

use crate::id::{Cursor, MessageId, Position, ThreadId};
use crate::index::thread_of;
use crate::name::{Address, Label, Topic};
use crate::record::{Draft, Message, Reply};

/// Direction of a listing along the canonical order.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) enum Order {
    /// Oldest first; a reply follows its parent.
    #[default]
    Ascending,
    /// Newest first.
    Descending,
}

#[derive(Clone, Debug)]
pub(crate) struct LabelFilter {
    pub(crate) owner: Address,
    pub(crate) label: Label,
    pub(crate) borne: bool,
}

/// A conjunction of filters over live messages. [`Board::query`](crate::Board::query) lists what matches,
/// and [`Board::page`](crate::Board::page) a part of it.
///
/// Calling a filter method again replaces its previous value, and [`read_by`](Self::read_by) and
/// [`unread_by`](Self::unread_by) share one slot. Only [`labeled`](Self::labeled) and
/// [`unlabeled`](Self::unlabeled) accumulate.
///
/// Any two replicas holding the same board list the same messages in the same order, whatever the order
/// in which deltas arrived.
///
/// To tail a mailbox reliably, use [`unseen_by`](Self::unseen_by), which also catches late-arriving
/// messages with older timestamps. Messages that arrive behind a [cursor](Self::after) are not listed.
#[derive(Clone, Debug)]
#[must_use]
pub struct Query {
    pub(crate) to: Option<Address>,
    pub(crate) from: Option<Address>,
    pub(crate) topic: Option<Topic>,
    pub(crate) thread: Option<ThreadId>,
    pub(crate) parent: Option<MessageId>,
    pub(crate) labels: Vec<LabelFilter>,
    pub(crate) reader: Option<(Address, bool)>,
    pub(crate) since: Option<u64>,
    pub(crate) until: Option<u64>,
    pub(crate) unseen_by: Option<DotRuns>,
    pub(crate) after: Option<Cursor>,
    pub(crate) order: Order,
}

impl Default for Query {
    fn default() -> Self {
        Self::all()
    }
}

impl Query {
    /// Every live message, oldest first.
    pub const fn all() -> Self {
        Self {
            to: None,
            from: None,
            topic: None,
            thread: None,
            parent: None,
            labels: Vec::new(),
            reader: None,
            since: None,
            until: None,
            unseen_by: None,
            after: None,
            order: Order::Ascending,
        }
    }

    /// Messages in one mailbox.
    pub fn mailbox(to: &Address) -> Self {
        Self::all().to(to)
    }

    /// Keeps messages addressed to `to`.
    pub fn to(mut self, to: &Address) -> Self {
        self.to = Some(to.clone());
        self
    }

    /// Keeps messages sent by `from`.
    pub fn from(mut self, from: &Address) -> Self {
        self.from = Some(from.clone());
        self
    }

    /// Keeps messages on `topic`.
    pub fn topic(mut self, topic: &Topic) -> Self {
        self.topic = Some(topic.clone());
        self
    }

    /// Keeps messages of `thread`, its opening message included.
    pub const fn thread(mut self, thread: ThreadId) -> Self {
        self.thread = Some(thread);
        self
    }

    /// Keeps direct replies to `parent`.
    pub const fn replies_to(mut self, parent: MessageId) -> Self {
        self.parent = Some(parent);
        self
    }

    /// Keeps messages `owner` labeled, directly or via their thread or topic.
    pub fn labeled(mut self, owner: &Address, label: &Label) -> Self {
        self.labels.push(LabelFilter {
            owner: owner.clone(),
            label: label.clone(),
            borne: true,
        });
        self
    }

    /// Drops the messages [`labeled`](Self::labeled) would keep.
    pub fn unlabeled(mut self, owner: &Address, label: &Label) -> Self {
        self.labels.push(LabelFilter {
            owner: owner.clone(),
            label: label.clone(),
            borne: false,
        });
        self
    }

    /// Keeps messages `reader` has not read.
    pub fn unread_by(mut self, reader: &Address) -> Self {
        self.reader = Some((reader.clone(), false));
        self
    }

    /// Keeps messages `reader` has read.
    pub fn read_by(mut self, reader: &Address) -> Self {
        self.reader = Some((reader.clone(), true));
        self
    }

    /// Keeps messages stamped at `time` or later.
    ///
    /// This is a time as [`Station::send`](crate::Station::send) takes it, and is held against the
    /// [`physical`](crate::Kairos::physical) part of a stamp. That is never before the time given to
    /// `send`, and can be after it.
    pub const fn since(mut self, time: u64) -> Self {
        self.since = Some(time);
        self
    }

    /// Keeps messages stamped before `time`, as for [`since`](Self::since).
    pub const fn until(mut self, time: u64) -> Self {
        self.until = Some(time);
        self
    }

    /// Keeps messages absent from an earlier [`Board::seen`](crate::Board::seen).
    ///
    /// Clone `seen` again before this listing, for the next one. A clone taken after it hides what came
    /// in between.
    pub fn unseen_by(mut self, seen: DotRuns) -> Self {
        self.unseen_by = Some(seen);
        self
    }

    /// Resumes past the end of an earlier page, in this query's order.
    ///
    /// The board may have changed since. To page through a fixed view, keep a clone of the
    /// [`Board`](crate::Board).
    pub const fn after(mut self, cursor: Cursor) -> Self {
        self.after = Some(cursor);
        self
    }

    /// Lists newest first.
    pub const fn newest_first(mut self) -> Self {
        self.order = Order::Descending;
        self
    }
}

/// One live message and its identity.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub struct Entry<'a> {
    /// The message's identity.
    pub id: MessageId,
    /// The message.
    pub message: &'a Message,
}

impl Entry<'_> {
    /// The thread this message belongs to.
    #[must_use]
    pub fn thread(&self) -> ThreadId {
        thread_of(self.id, self.message)
    }

    /// How to answer this message. Stays valid after the message is retired.
    #[must_use]
    pub fn reply(&self) -> Reply {
        Reply {
            thread: self.thread(),
            parent: self.id,
        }
    }

    /// An answer from `from`: to the sender of this message, on its topic, and in its thread.
    ///
    /// Where all who read a mailbox should see it, send it there instead:
    ///
    /// ```
    /// # use fora::{Address, Draft, Entry};
    /// fn answer_all(entry: &Entry<'_>, me: &Address) -> Draft {
    ///     Draft {
    ///         to: entry.message.to.clone(),
    ///         ..entry.answer(me, "agreed")
    ///     }
    /// }
    /// ```
    #[must_use]
    pub fn answer(&self, from: &Address, body: impl Into<Vec<u8>>) -> Draft {
        Draft {
            to: self.message.from.clone(),
            from: from.clone(),
            topic: self.message.topic.clone(),
            kind: 0,
            reply: Some(self.reply()),
            body: body.into(),
        }
    }

    pub(crate) const fn position(&self) -> Position {
        Position {
            stamp: self.message.stamp,
            id: self.id,
        }
    }
}

/// One page of a listing, as [`Board::page`](crate::Board::page) cuts it.
#[derive(Clone, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub struct Page<'a> {
    /// Matches, in the query's order.
    pub entries: Vec<Entry<'a>>,
    /// Where to resume; `None` once nothing more matches.
    pub next: Option<Cursor>,
}
