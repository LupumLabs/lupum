//! Lightweight unread inspection for short-lived processes without restoring a full board.

use alloc::collections::{BTreeMap, BinaryHeap};
use alloc::vec::Vec;
use core::cmp::Reverse;
use core::num::NonZeroUsize;

use minerva::kairos::Kairos;
use minerva::metis::Dot;

use crate::causal;
use crate::id::{BoardId, MessageId, Position, ThreadId};
use crate::journal::Journal;
use crate::name::{Address, Topic};
use crate::record::Reply;
use crate::wire::{self, DecodeError};

/// A message inspected through a [`Glance`] without restoring a full [`Board`](crate::Board).
#[derive(Clone, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub struct Unread<'a> {
    /// The message.
    pub id: MessageId,
    /// When it was sent.
    pub stamp: Kairos,
    /// Recipient mailbox.
    pub to: Address,
    /// Who sent it.
    pub from: Address,
    /// Its topic.
    pub topic: Topic,
    /// Domain-agnostic message kind tag (default `0`).
    pub kind: u16,
    /// `None` when this message opened its thread.
    pub reply: Option<Reply>,
    /// The whole body, still in the bytes that the glance was made from. It holds anything the sender
    /// chose, so clean it before it reaches a terminal, and cut it with care: that can split a character.
    pub body: &'a [u8],
}

impl Unread<'_> {
    /// The parent message this message replies to, if any.
    #[must_use]
    pub const fn in_reply_to(&self) -> Option<MessageId> {
        match self.reply {
            Some(reply) => Some(reply.parent),
            None => None,
        }
    }
}

/// Read-only unread inspector over a snapshot and its journal without constructing a full board.
///
/// Matches the unread state of the board produced by [`Station::recover`](crate::Station::recover)
/// on the same bytes while skipping index construction and requiring no [`Limits`](crate::Limits).
///
/// It borrows the bytes it was made from, and copies no message body.
///
/// ```
/// # use fora::{Address, BoardId, DecodeError, Glance, Journal};
/// /// A line for a prompt. Read the journal first, and then the snapshot.
/// fn badge(
///     board: BoardId,
///     snapshot: &[u8],
///     journal: &[u8],
///     me: &Address,
/// ) -> Result<String, DecodeError> {
///     let glance = Glance::new(board, snapshot, &Journal::read(journal)?)?;
///     let unread = glance.unread(me, me);
///     Ok(match &unread[..] {
///         [] => String::new(),
///         [newest, ..] => format!("{} unread, the last on {}", unread.len(), newest.topic),
///     })
/// }
/// ```
///
/// It can see an entry before the station has synced it, and a crash can still take that back. So show
/// what it finds, and make nothing depend on it.
///
/// `Glance` does not enforce ceilings or conflict checks: [`Station::recover`](crate::Station::recover)
/// may still refuse inputs accepted here, and if two distinct writes collide under the same dot,
/// the first one observed is shown.
#[derive(Clone, Debug)]
pub struct Glance<'a> {
    board_id: BoardId,
    state: State<'a>,
}

#[derive(Clone, Debug)]
enum State<'a> {
    /// Validated inner delta bytes of a snapshot with no journal entries.
    Snapshot(&'a [u8]),
    /// Validated snapshot inner slice overlaid with compact journal additions and retirements.
    Overlay(causal::RawOverlay<'a>),
}

struct Probe<'a> {
    matching: usize,
    marks: Vec<wire::ReadRunCursor<'a>>,
    newest: Option<(Position, Dot, &'a [u8])>,
}

#[derive(Clone, Copy)]
enum Scope<'b> {
    All,
    Topic(&'b Topic),
    Thread(ThreadId),
}

impl Scope<'_> {
    fn matches(self, dot: Dot, bytes: &[u8], mailbox: &Address) -> bool {
        match self {
            Self::All => wire::message_matches(dot, bytes, mailbox, None, None),
            Self::Topic(topic) => wire::message_matches(dot, bytes, mailbox, Some(topic), None),
            Self::Thread(thread) => wire::message_matches(dot, bytes, mailbox, None, Some(thread)),
        }
    }
}

impl<'a> Glance<'a> {
    /// Reads a snapshot and its companion journal into a reusable [`Glance`]. Pass
    /// `&Journal::default()` where the station keeps none.
    ///
    /// If the station may compact concurrently, read the journal bytes *before* the snapshot bytes.
    /// If compaction runs in between (replacing the snapshot and emptying the journal), combining
    /// older journal entries with the newer snapshot is harmless. Reading in the opposite order can
    /// silently miss everything written between the old snapshot and the newly emptied journal.
    ///
    /// CPU and memory are bounded by the bytes passed, so cap both files as you read them. A file
    /// past the cap is an error, not one to cut: a journal cut there would pass for a torn one, and
    /// hide the newest mail.
    ///
    /// # Errors
    ///
    /// Returns [`DecodeError`] if the snapshot or any journal entry is malformed or belongs to a
    /// different board than `board_id`.
    pub fn new(
        board_id: BoardId,
        snapshot: &'a [u8],
        journal: &Journal<'a>,
    ) -> Result<Self, DecodeError> {
        let state = if journal.into_iter().next().is_none() {
            State::Snapshot(wire::validate_snapshot(board_id, snapshot)?)
        } else {
            State::Overlay(causal::fold_overlay(board_id, snapshot, journal)?)
        };
        Ok(Self { board_id, state })
    }

    /// Reuses `self`'s already-validated base snapshot slice with a new `journal`, skipping
    /// snapshot fingerprint verification and snapshot span validation.
    ///
    /// Replaces any prior journal overlay on `self` (it does not stack on top of a previous
    /// journal), so callers polling an append-only journal over an unchanged snapshot can pass the
    /// latest [`Journal::read`] on each tick without double-applying earlier entries. Passing an
    /// empty journal returns a snapshot-only [`Glance`] with zero heap allocation.
    ///
    /// # Errors
    ///
    /// Returns [`DecodeError`] if any entry in `journal` is malformed or belongs to a different
    /// board than `self`.
    pub fn with_journal<'b>(&self, journal: &Journal<'b>) -> Result<Glance<'b>, DecodeError>
    where
        'a: 'b,
    {
        let spans: &'b [u8] = match &self.state {
            State::Snapshot(spans) => spans,
            State::Overlay(overlay) => overlay.spans,
        };
        let state = if journal.into_iter().next().is_none() {
            State::Snapshot(spans)
        } else {
            State::Overlay(causal::fold_overlay_validated(
                self.board_id,
                spans,
                journal,
            )?)
        };
        Ok(Glance {
            board_id: self.board_id,
            state,
        })
    }

    /// What `reader` has not read in `mailbox`, newest first.
    ///
    /// A [`Board`](crate::Board) lists the same by [`Query::unread_by`](crate::Query::unread_by) and
    /// [`newest_first`](crate::Query::newest_first), and
    /// [`unread_count`](crate::Board::unread_count) counts it.
    #[must_use]
    pub fn unread(&self, reader: &Address, mailbox: &Address) -> Vec<Unread<'a>> {
        self.unread_scoped(reader, mailbox, Scope::All)
    }

    /// What `reader` has not read in `mailbox`: the unread count and the newest message, or `None`
    /// when none wait.
    ///
    /// Returns the same count and first element as [`unread`](Self::unread), without decoding or
    /// allocating a full list of unread messages.
    ///
    /// ```
    /// # use fora::{Address, BoardId, DecodeError, Glance, Journal};
    /// fn badge(
    ///     board: BoardId,
    ///     snapshot: &[u8],
    ///     journal: &[u8],
    ///     me: &Address,
    /// ) -> Result<String, DecodeError> {
    ///     let glance = Glance::new(board, snapshot, &Journal::read(journal)?)?;
    ///     Ok(match glance.unread_newest(me, me) {
    ///         None => String::new(),
    ///         Some((count, newest)) => format!("{count} unread, the last on {}", newest.topic),
    ///     })
    /// }
    /// ```
    #[must_use]
    pub fn unread_newest(
        &self,
        reader: &Address,
        mailbox: &Address,
    ) -> Option<(NonZeroUsize, Unread<'a>)> {
        self.unread_newest_scoped(reader, mailbox, Scope::All)
    }

    /// Unread message counts per mailbox for `reader`, omitting empty mailboxes.
    ///
    /// Matches [`Board::unread_count`](crate::Board::unread_count) across every mailbox with at
    /// least one unread message for `reader`.
    #[must_use]
    pub fn unread_counts(&self, reader: &Address) -> BTreeMap<Address, NonZeroUsize> {
        let mut counts: BTreeMap<&'a str, usize> = BTreeMap::new();
        let mut marks: BTreeMap<&'a str, Vec<wire::ReadRunCursor<'a>>> = BTreeMap::new();
        self.visit(|_, bytes| {
            if let Some(mailbox) = wire::message_mailbox(bytes) {
                *counts.entry(mailbox).or_insert(0) += 1;
            } else if let Some(mailbox) = wire::read_mark_mailbox_for(bytes, reader)
                && let Some(cursor) = wire::ReadRunCursor::from_record(bytes)
            {
                marks.entry(mailbox).or_default().push(cursor);
            }
        });
        if counts.is_empty() {
            return BTreeMap::new();
        }

        // Prune marks for mailboxes that have no live messages, then subtract read messages in one
        // lockstep ascending pass (O(messages + runs), zero candidate Vec or bitset allocation).
        marks.retain(|mailbox, _| counts.contains_key(mailbox));
        if !marks.is_empty() {
            self.visit(|dot, bytes| {
                if let Some(mailbox) = wire::message_mailbox(bytes)
                    && let Some(cursors) = marks.get_mut(mailbox)
                    && cursors.iter_mut().any(|cursor| cursor.contains(dot))
                    && let Some(count) = counts.get_mut(mailbox)
                {
                    *count = count.saturating_sub(1);
                }
            });
        }

        let mut out = BTreeMap::new();
        for (mailbox, count) in counts {
            if let Some(nz) = NonZeroUsize::new(count)
                && let Ok(addr) = Address::new(mailbox)
            {
                let _ = out.insert(addr, nz);
            }
        }
        out
    }

    /// Unread messages in `mailbox` under `topic` for `reader`, newest first.
    ///
    /// Matches [`Query::mailbox`](crate::Query::mailbox) combined with
    /// [`Query::unread_by`](crate::Query::unread_by), [`Query::topic`](crate::Query::topic), and
    /// [`Query::newest_first`](crate::Query::newest_first).
    #[must_use]
    pub fn unread_in_topic(
        &self,
        reader: &Address,
        mailbox: &Address,
        topic: &Topic,
    ) -> Vec<Unread<'a>> {
        self.unread_scoped(reader, mailbox, Scope::Topic(topic))
    }

    /// Unread count and newest unread message in `mailbox` under `topic` for `reader`, or `None`
    /// when none wait.
    #[must_use]
    pub fn unread_newest_in_topic(
        &self,
        reader: &Address,
        mailbox: &Address,
        topic: &Topic,
    ) -> Option<(NonZeroUsize, Unread<'a>)> {
        self.unread_newest_scoped(reader, mailbox, Scope::Topic(topic))
    }

    /// Unread messages in `mailbox` belonging to `thread` for `reader`, newest first.
    ///
    /// Matches [`Query::mailbox`](crate::Query::mailbox) combined with
    /// [`Query::unread_by`](crate::Query::unread_by), [`Query::thread`](crate::Query::thread), and
    /// [`Query::newest_first`](crate::Query::newest_first).
    #[must_use]
    pub fn unread_in_thread(
        &self,
        reader: &Address,
        mailbox: &Address,
        thread: ThreadId,
    ) -> Vec<Unread<'a>> {
        self.unread_scoped(reader, mailbox, Scope::Thread(thread))
    }

    /// Unread count and newest unread message in `mailbox` belonging to `thread` for `reader`, or
    /// `None` when none wait.
    #[must_use]
    pub fn unread_newest_in_thread(
        &self,
        reader: &Address,
        mailbox: &Address,
        thread: ThreadId,
    ) -> Option<(NonZeroUsize, Unread<'a>)> {
        self.unread_newest_scoped(reader, mailbox, Scope::Thread(thread))
    }

    /// Up to `limit` newest live messages on `topic` across all mailboxes (regardless of read
    /// state), newest first.
    ///
    /// Matches `board.query(Query::all().topic(topic).newest_first()).take(limit)` without
    /// restoring a full [`Board`](crate::Board) or decoding older messages. Allocates zero heap
    /// memory when `limit == 0`, and otherwise keeps at most `limit` candidate wire slices in a
    /// bounded min-heap.
    #[must_use]
    pub fn topic_tail(&self, topic: &Topic, limit: usize) -> Vec<Unread<'a>> {
        if limit == 0 {
            return Vec::new();
        }
        let mut top: BinaryHeap<Reverse<(Position, Dot, &'a [u8])>> = BinaryHeap::new();
        self.visit(|dot, bytes| {
            if let Some(stamp) = wire::message_topic_stamp(bytes, topic) {
                let pos = Position {
                    stamp,
                    id: MessageId(dot),
                };
                if top.len() < limit {
                    top.push(Reverse((pos, dot, bytes)));
                } else if let Some(mut smallest) = top.peek_mut()
                    && pos > smallest.0.0
                {
                    *smallest = Reverse((pos, dot, bytes));
                }
            }
        });
        let mut items = Vec::with_capacity(top.len());
        for Reverse((_, dot, bytes)) in top.into_sorted_vec() {
            if let Some(item) = wire::decode_unread(dot, bytes) {
                items.push(item);
            }
        }
        items
    }

    fn unread_scoped(
        &self,
        reader: &Address,
        mailbox: &Address,
        scope: Scope<'_>,
    ) -> Vec<Unread<'a>> {
        let mut marks: Vec<wire::ReadRunCursor<'a>> = Vec::new();
        let mut matching = 0usize;
        self.visit(|dot, bytes| {
            if scope.matches(dot, bytes, mailbox) {
                matching += 1;
            } else if wire::is_read_mark_for(bytes, reader, mailbox)
                && let Some(cursor) = wire::ReadRunCursor::from_record(bytes)
            {
                marks.push(cursor);
            }
        });
        if matching == 0 {
            return Vec::new();
        }
        let mut unread = Vec::new();
        self.visit(|dot, bytes| {
            if scope.matches(dot, bytes, mailbox)
                && !marks.iter_mut().any(|cursor| cursor.contains(dot))
                && let Some(item) = wire::decode_unread(dot, bytes)
            {
                unread.push(item);
            }
        });
        unread.sort_unstable_by_key(|unread| {
            Reverse(Position {
                stamp: unread.stamp,
                id: unread.id,
            })
        });
        unread
    }

    fn unread_newest_scoped(
        &self,
        reader: &Address,
        mailbox: &Address,
        scope: Scope<'_>,
    ) -> Option<(NonZeroUsize, Unread<'a>)> {
        let mut probe = self.probe(reader, mailbox, scope);
        let count = NonZeroUsize::new(probe.matching)?;
        if probe.marks.is_empty() {
            let (_, dot, bytes) = probe.newest?;
            return Some((count, wire::decode_unread(dot, bytes)?));
        }

        // Single lockstep pass against the collected read-mark cursors (zero candidate Vec or
        // bitset allocation, O(messages + runs)).
        let mut unread_count = 0usize;
        let mut best: Option<(Position, Dot, &'a [u8])> = None;
        self.visit(|dot, bytes| {
            if !scope.matches(dot, bytes, mailbox) {
                return;
            }
            if probe.marks.iter_mut().any(|cursor| cursor.contains(dot)) {
                return;
            }
            if let Some(stamp) = wire::message_stamp(bytes) {
                unread_count += 1;
                let pos = Position {
                    stamp,
                    id: MessageId(dot),
                };
                if best.is_none_or(|(best_pos, _, _)| pos > best_pos) {
                    best = Some((pos, dot, bytes));
                }
            }
        });

        let count = NonZeroUsize::new(unread_count)?;
        let (_, dot, bytes) = best?;
        Some((count, wire::decode_unread(dot, bytes)?))
    }

    fn visit(&self, mut f: impl FnMut(Dot, &'a [u8])) {
        match &self.state {
            State::Snapshot(spans) => wire::scan_validated_snapshot(spans, f),
            State::Overlay(overlay) => {
                let mut added = overlay.live.iter().peekable();
                wire::scan_validated_snapshot(overlay.spans, |dot, bytes| {
                    while let Some((&jdot, &jbytes)) = added.next_if(|&(&jdot, _)| jdot < dot) {
                        f(jdot, jbytes);
                    }
                    if !overlay.retired.contains(dot) {
                        f(dot, bytes);
                    }
                });
                for (&jdot, &jbytes) in added {
                    f(jdot, jbytes);
                }
            }
        }
    }

    fn probe(&self, reader: &Address, mailbox: &Address, scope: Scope<'_>) -> Probe<'a> {
        let mut matching = 0usize;
        let mut marks = Vec::new();
        let mut newest: Option<(Position, Dot, &'a [u8])> = None;
        self.visit(|dot, bytes| {
            if scope.matches(dot, bytes, mailbox) {
                matching += 1;
                if let Some(stamp) = wire::message_stamp(bytes) {
                    let pos = Position {
                        stamp,
                        id: MessageId(dot),
                    };
                    if newest.is_none_or(|(best, _, _)| pos > best) {
                        newest = Some((pos, dot, bytes));
                    }
                }
            } else if wire::is_read_mark_for(bytes, reader, mailbox)
                && let Some(cursor) = wire::ReadRunCursor::from_record(bytes)
            {
                marks.push(cursor);
            }
        });
        Probe {
            matching,
            marks,
            newest,
        }
    }
}
