//! Bounded, reproducible retrieval.

use alloc::vec::Vec;
use core::num::NonZeroUsize;

use minerva::kairos::Kairos;
use minerva::metis::DotSet;

use crate::id::{Cursor, MessageId, Position, ThreadId};
use crate::index::thread_of;
use crate::name::{Address, Label, Topic};
use crate::record::{Message, Reply};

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

/// A conjunction of filters over live messages.
///
/// Calling a filter method again replaces its previous value, and [`read_by`](Self::read_by) and
/// [`unread_by`](Self::unread_by) share one slot. Only [`labelled`](Self::labelled) and
/// [`unlabelled`](Self::unlabelled) accumulate.
///
/// Any two replicas holding the same board return identical pages and cursors regardless of the
/// order in which deltas arrived.
///
/// To tail a mailbox reliably, use [`unseen_by`](Self::unseen_by), which also catches late-arriving
/// messages with older timestamps. [`after`](Self::after) resumes from a position in the current
/// [`Board`](crate::Board) without snapshot isolation (retain an unchanged `Board` to paginate a
/// fixed view); the final page returns `next: None`, and messages arriving behind a cursor are not
/// listed.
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
    pub(crate) since: Option<Kairos>,
    pub(crate) until: Option<Kairos>,
    pub(crate) unseen_by: Option<DotSet>,
    pub(crate) after: Option<Cursor>,
    pub(crate) order: Order,
    pub(crate) limit: NonZeroUsize,
}

impl Default for Query {
    fn default() -> Self {
        Self::all()
    }
}

impl Query {
    /// Page size when none is given.
    pub const DEFAULT_LIMIT: NonZeroUsize = NonZeroUsize::new(64).unwrap();

    /// Every live message, oldest first, in pages of [`DEFAULT_LIMIT`](Self::DEFAULT_LIMIT).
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
            limit: Self::DEFAULT_LIMIT,
        }
    }

    /// Messages in one mailbox.
    pub fn mailbox(to: Address) -> Self {
        Self::all().to(to)
    }

    /// Keeps messages addressed to `to`.
    pub fn to(mut self, to: Address) -> Self {
        self.to = Some(to);
        self
    }

    /// Keeps messages sent by `from`.
    pub fn from(mut self, from: Address) -> Self {
        self.from = Some(from);
        self
    }

    /// Keeps messages on `topic`.
    pub fn topic(mut self, topic: Topic) -> Self {
        self.topic = Some(topic);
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
    pub fn labelled(mut self, owner: Address, label: Label) -> Self {
        self.labels.push(LabelFilter {
            owner,
            label,
            borne: true,
        });
        self
    }

    /// Drops the messages [`labelled`](Self::labelled) would keep.
    pub fn unlabelled(mut self, owner: Address, label: Label) -> Self {
        self.labels.push(LabelFilter {
            owner,
            label,
            borne: false,
        });
        self
    }

    /// Keeps messages `reader` has not read.
    pub fn unread_by(mut self, reader: Address) -> Self {
        self.reader = Some((reader, false));
        self
    }

    /// Keeps messages `reader` has read.
    pub fn read_by(mut self, reader: Address) -> Self {
        self.reader = Some((reader, true));
        self
    }

    /// Keeps messages stamped at or after `stamp`.
    pub const fn since(mut self, stamp: Kairos) -> Self {
        self.since = Some(stamp);
        self
    }

    /// Keeps messages stamped before `stamp`.
    pub const fn until(mut self, stamp: Kairos) -> Self {
        self.until = Some(stamp);
        self
    }

    /// Keeps messages absent from an earlier [`Board::seen`](crate::Board::seen).
    ///
    /// Clone `seen` again before the first page, for the next listing. A clone taken later hides
    /// what was on another page or came in between.
    pub fn unseen_by(mut self, seen: DotSet) -> Self {
        self.unseen_by = Some(seen);
        self
    }

    /// Resumes past the end of an earlier page, in this query's order.
    pub const fn after(mut self, cursor: Cursor) -> Self {
        self.after = Some(cursor);
        self
    }

    /// Lists newest first.
    pub const fn newest_first(mut self) -> Self {
        self.order = Order::Descending;
        self
    }

    /// Caps the page at `limit` messages.
    pub const fn limit(mut self, limit: NonZeroUsize) -> Self {
        self.limit = limit;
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

    pub(crate) const fn position(&self) -> Position {
        Position {
            stamp: self.message.stamp,
            id: self.id,
        }
    }
}

/// One page of a listing.
#[derive(Clone, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub struct Page<'a> {
    /// Matches, in the query's order.
    pub entries: Vec<Entry<'a>>,
    /// Where to resume; `None` once nothing more matches.
    pub next: Option<Cursor>,
}
