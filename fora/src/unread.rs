//! Lightweight unread inspection for short-lived processes without restoring a full board.

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;

use minerva::kairos::Kairos;
use minerva::metis::Dot;

use crate::causal;
use crate::delta::Claim;
use crate::id::{MessageId, Position};
use crate::name::{Address, Topic};
use crate::record::{Message, Record};
use crate::runs::Runs;
use crate::wire::{self, DecodeError};

/// What a reader has left to read in one mailbox.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
#[non_exhaustive]
pub struct Unread {
    /// Unread messages.
    pub count: usize,
    /// Their topics.
    pub topics: BTreeSet<Topic>,
}

/// The start of an unread message.
#[derive(Clone, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub struct Preview {
    /// The message.
    pub id: MessageId,
    /// When it was sent.
    pub stamp: Kairos,
    /// Who sent it.
    pub from: Address,
    /// Its topic.
    pub topic: Topic,
    /// Leading raw bytes of the message body, unmodified. May end mid-UTF-8 codepoint and contain
    /// arbitrary sender-controlled bytes; sanitize before printing to a terminal.
    ///
    /// When `head.len() == max_head_bytes`, an exact-length body is indistinguishable from a
    /// truncated prefix; to detect truncation, request `max_head_bytes + 1` bytes.
    pub head: Box<[u8]>,
}

impl Unread {
    /// Computes the same unread summary as [`Board::unread`](crate::Board::unread) directly from a
    /// snapshot without building secondary indexes.
    ///
    /// Takes no [`Limits`](crate::Limits): CPU and memory are bounded by `snapshot.len()`, so the
    /// reader does not need to know the writer's configured ceilings.
    ///
    /// This skips limit, conflict, and semantic restoration checks (such as rejecting labels on
    /// retired messages); [`Board::restore`](crate::Board::restore) may still refuse a snapshot
    /// that `peek` accepts. If a [`Journal`] exists alongside the snapshot, `peek` misses journaled
    /// updates; use [`Glance`] instead.
    ///
    /// # Errors
    ///
    /// Returns [`DecodeError`] on snapshot framing, fingerprint, or wire-format decoding failures.
    ///
    /// [`Journal`]: crate::Journal
    pub fn peek(snapshot: &[u8], reader: &Address, mailbox: &Address) -> Result<Self, DecodeError> {
        Ok(Glance::over(snapshot)?.unread(reader, mailbox))
    }

    /// Like [`peek`](Self::peek), also returning previews of up to `max_items` newest unread
    /// messages in newest-first order.
    ///
    /// Previews match the leading entries of [`Board::query`](crate::Board::query) with
    /// [`Query::newest_first`](crate::Query::newest_first). Each preview copies at most
    /// `max_head_bytes` from its message body.
    ///
    /// # Errors
    ///
    /// Same as [`peek`](Self::peek).
    pub fn peek_recent(
        snapshot: &[u8],
        reader: &Address,
        mailbox: &Address,
        max_items: usize,
        max_head_bytes: usize,
    ) -> Result<(Self, Vec<Preview>), DecodeError> {
        Ok(Glance::over(snapshot)?.recent(reader, mailbox, max_items, max_head_bytes))
    }

    fn add(&mut self, message: &Message) {
        self.count += 1;
        if !self.topics.contains(&message.topic) {
            let _ = self.topics.insert(message.topic.clone());
        }
    }
}

/// Read-only unread inspector over a snapshot and its journal without constructing a full board.
///
/// Matches the unread state of the board produced by [`Station::recover`](crate::Station::recover)
/// on the same bytes while skipping index construction and requiring no [`Limits`](crate::Limits).
///
/// `Glance` does not enforce ceilings or conflict checks: [`Station::recover`](crate::Station::recover)
/// may still refuse inputs accepted here, and if two distinct writes collide under the same dot,
/// the first one observed is shown.
#[derive(Clone, Debug)]
pub struct Glance {
    /// Everything live, though labels may be there that the board has dropped.
    claims: BTreeMap<Dot, Claim>,
}

impl Glance {
    /// Reads a snapshot and its companion journal into a reusable [`Glance`]. Pass
    /// `&Journal::default()` when no journal is present.
    ///
    /// If the station may compact concurrently, read the journal bytes *before* the snapshot bytes.
    /// If compaction runs in between (replacing the snapshot and emptying the journal), combining
    /// older journal entries with the newer snapshot is harmless. Reading in the opposite order can
    /// silently miss everything written between the old snapshot and the newly emptied journal.
    ///
    /// # Errors
    ///
    /// Returns [`DecodeError`] if the snapshot or any journal entry is malformed.
    pub fn new(
        snapshot: &[u8],
        journal: impl IntoIterator<Item: AsRef<[u8]>>,
    ) -> Result<Self, DecodeError> {
        let mut parts = Vec::from([wire::decode_snapshot(snapshot)?]);
        for entry in journal {
            parts.push(wire::decode_entry(entry.as_ref())?);
        }
        let claims = causal::fold(parts);
        Ok(Self { claims })
    }

    /// Reads a snapshot alone.
    fn over(snapshot: &[u8]) -> Result<Self, DecodeError> {
        let claims = wire::decode_snapshot(snapshot)?.claims;
        Ok(Self { claims })
    }

    /// What `reader` has left to read in `mailbox`, as [`Board::unread`](crate::Board::unread)
    /// counts it.
    #[must_use]
    pub fn unread(&self, reader: &Address, mailbox: &Address) -> Unread {
        let mut unread = Unread::default();
        for (_, message) in self.unread_in(reader, mailbox) {
            unread.add(message);
        }
        unread
    }

    /// Like [`unread`](Self::unread), also returning previews of up to `max_items` newest unread
    /// messages in newest-first order.
    ///
    /// Previews match the leading entries of [`Board::query`](crate::Board::query) with
    /// [`Query::newest_first`](crate::Query::newest_first). Each preview copies at most
    /// `max_head_bytes` from its message body.
    #[must_use]
    pub fn recent(
        &self,
        reader: &Address,
        mailbox: &Address,
        max_items: usize,
        max_head_bytes: usize,
    ) -> (Unread, Vec<Preview>) {
        let mut unread = Unread::default();
        let mut newest = BTreeMap::new();
        for (id, message) in self.unread_in(reader, mailbox) {
            unread.add(message);
            let stamp = message.stamp;
            let _ = newest.insert(Position { stamp, id }, message);
            if newest.len() > max_items {
                let _ = newest.pop_first();
            }
        }
        let preview = |(at, message): (Position, &Message)| Preview {
            id: at.id,
            stamp: at.stamp,
            from: message.from.clone(),
            topic: message.topic.clone(),
            head: message.body[..message.body.len().min(max_head_bytes)].into(),
        };
        (unread, newest.into_iter().rev().map(preview).collect())
    }

    /// What `reader` has not read in `mailbox`, in order of identity.
    fn unread_in(
        &self,
        reader: &Address,
        mailbox: &Address,
    ) -> impl Iterator<Item = (MessageId, &Message)> {
        let records = || {
            self.claims.iter().filter_map(|(&dot, claim)| match claim {
                Claim::Live(sealed) => Some((dot, sealed.record())),
                Claim::Withheld(_) => None,
            })
        };
        let read = Runs::join(records().filter_map(|(_, record)| match record {
            Record::Read(mark) if mark.reader == *reader && mark.mailbox == *mailbox => {
                Some(&mark.read)
            }
            _ => None,
        }));
        records().filter_map(move |(dot, record)| match record {
            Record::Message(message) if message.to == *mailbox && !read.contains(dot) => {
                Some((MessageId(dot), message))
            }
            _ => None,
        })
    }
}
