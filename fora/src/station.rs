//! The one writer of one station identity.

use alloc::collections::BTreeSet;
use alloc::sync::Arc;
use alloc::vec::Vec;
use core::iter;
use core::num::NonZeroU32;

use minerva::kairos::{Kairos, LocalClock, TimeSource};
use minerva::metis::Dot;

use crate::board::{Board, RestoreError};
use crate::delta::Delta;
use crate::id::{MessageId, ThreadId};
use crate::index::thread_of;
use crate::limits::{Limit, Limits, LimitsError, Refusal};
use crate::name::{Address, Label};
use crate::record::{Draft, Message, ReadMark, Record, Reply, Sealed, Subject, Tag};
use crate::runs::Runs;
use crate::wire;

/// A receipt for a sent message.
#[derive(Clone, Debug, Eq, PartialEq)]
#[must_use = "save this delta, then ship it"]
#[non_exhaustive]
pub struct Sent {
    /// The message's identity.
    pub id: MessageId,
    /// The message's stamp.
    pub stamp: Kairos,
    /// The change to persist, then ship.
    pub delta: Delta,
}

/// The messages added or retired by absorbing a delta.
///
/// Labels and read marks may also have changed and are not listed here, so recompute unread counts
/// and persist the delta even when both lists are empty.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
#[non_exhaustive]
pub struct Absorbed {
    /// Messages that became live here.
    pub arrived: Vec<MessageId>,
    /// Messages that were live here and are now retired.
    pub retired: Vec<MessageId>,
}

/// A board paired with exclusive write authority for one station ID.
///
/// Every method is a pure function of the current state and its arguments: timestamps are passed in
/// explicitly, and nothing is sent, persisted, or logged. Local writes and remote deltas pass
/// through the same merge path, and any refused operation leaves the board unchanged.
///
/// Causal identities remain unique only while a single `Station` writes under each ID, so this type
/// is intentionally not `Clone`. Persist every returned delta before publishing it, either by
/// appending to a [`Journal`] for [`recover`](Self::recover) or by saving [`Board::snapshot`]. If
/// local state is lost, enroll under a *fresh* station ID; the old ID becomes a peer whose prior
/// messages still converge normally.
///
/// [`Journal`]: crate::Journal
#[derive(Debug, Eq, PartialEq)]
pub struct Station {
    id: NonZeroU32,
    board: Board,
}

impl Station {
    /// Opens an empty board for station `id`, which must never have published writes before.
    ///
    /// Persist its initial snapshot immediately so a missing file later indicates lost state rather
    /// than a first run.
    ///
    /// # Errors
    ///
    /// Returns [`LimitsError`] if `limits` are internally inconsistent.
    pub fn new(id: NonZeroU32, limits: Limits) -> Result<Self, LimitsError> {
        Ok(Self {
            id,
            board: Board::new(limits)?,
        })
    }

    /// Restores station `id` from a snapshot alone.
    ///
    /// If a [`Journal`](crate::Journal) exists alongside the snapshot, use [`recover`](Self::recover) instead;
    /// restoring from the snapshot alone drops journaled writes and risks minting colliding IDs.
    ///
    /// # Errors
    ///
    /// Returns [`RestoreError`] if `snapshot` is truncated, corrupted, or exceeds `limits`, or
    /// [`RestoreError::Refused`] with [`Refusal::Unminted`] if the snapshot references a write of
    /// `id` past its own high-water mark.
    pub fn restore(id: NonZeroU32, limits: Limits, snapshot: &[u8]) -> Result<Self, RestoreError> {
        Self::recover(id, limits, snapshot, iter::empty::<&[u8]>())
    }

    /// Restores station `id` from a snapshot and a journal of subsequent deltas.
    ///
    /// Replays every delta created or absorbed since the snapshot in order. Entries already present
    /// in the snapshot are no-ops, so the journal may begin before the snapshot without tracking a
    /// sequence boundary between the two files.
    ///
    /// Each journal item is one delta frame of arbitrary length. Use [`Journal::read`](crate::Journal::read) to split a
    /// journal file, or pass individually stored frames directly.
    ///
    /// Previously absorbed entries are not re-checked against [`Limits::max_lead`].
    ///
    /// # Errors
    ///
    /// Returns [`RestoreError`] on any invalid snapshot or journal entry, limit violation, conflict,
    /// or surviving reference to `id` past the recovered high-water mark ([`Refusal::Unminted`]).
    /// No entry is skipped. Successful recovery does not guarantee journal completeness: if
    /// complete trailing entries were lost and no surviving record references past the recovered
    /// high-water mark, recovery still succeeds.
    ///
    /// [`Journal`]: crate::Journal
    pub fn recover(
        id: NonZeroU32,
        limits: Limits,
        snapshot: &[u8],
        journal: impl IntoIterator<Item: AsRef<[u8]>>,
    ) -> Result<Self, RestoreError> {
        let mut board = Board::restore(limits, snapshot)?;
        // What names a lost write may be dropped by a later entry, so look before each is applied.
        let mut named = board.latest_named(id.get());
        for entry in journal {
            let delta = wire::decode_entry(entry.as_ref())?;
            named = named.max(delta.latest_named(id.get()));
            let _ = board.settle(&delta.told())?;
        }
        let station = Self { id, board };
        station.unless_unminted(named)?;
        Ok(station)
    }

    /// This station's id.
    #[must_use]
    pub const fn id(&self) -> NonZeroU32 {
        self.id
    }

    /// The board, for every read.
    #[must_use]
    pub const fn board(&self) -> &Board {
        &self.board
    }

    /// Sends `draft`, stamped strictly past everything previously observed with physical time at
    /// least `now`.
    ///
    /// `now` is the host's clock reading; all stations must share the same time unit and epoch so
    /// peers can enforce [`Limits::max_lead`]. A caller without a clock may pass `0` here (see
    /// [`absorb`](Self::absorb) for the corresponding receive-side convention).
    ///
    /// Hybrid timestamps never move backward, so a single reading far in the future advances the
    /// persisted horizon for all later messages, causing peers to refuse them until their clocks
    /// catch up without returning an error locally.
    ///
    /// # Errors
    ///
    /// Returns [`Refusal::Unknown`] or [`Refusal::ThreadMismatch`] if a reply does not attach to a
    /// known message/thread, [`Refusal::Exhausted`] if IDs or timestamps are exhausted, or
    /// [`Refusal::Limit`] if a ceiling would be exceeded. If the parent message is already retired,
    /// its thread cannot be checked locally and the draft's thread ID is accepted unless the thread
    /// root names a counter beyond this station's own high-water mark (which still returns
    /// [`Refusal::Unknown`]).
    pub fn send(&mut self, now: u64, draft: Draft) -> Result<Sent, Refusal> {
        // Before anything is copied or scanned.
        let max = self.board.limits().max_payload_bytes;
        Refusal::unless(Limit::PayloadBytes, draft.body.len(), max)?;
        if let Some(Reply { thread, parent }) = draft.reply {
            match self.board.message(parent) {
                Some(message) if thread_of(parent, message) != thread => {
                    return Err(Refusal::ThreadMismatch(parent));
                }
                Some(_) => {}
                None if !self.is_retired(parent) => return Err(Refusal::Unknown(parent)),
                None if self.is_unminted(thread.root().dot()) => {
                    return Err(Refusal::Unknown(thread.root()));
                }
                None => {}
            }
        }
        let stamp = self.tick(now)?;
        let message = Message {
            stamp,
            to: draft.to,
            from: draft.from,
            topic: draft.topic,
            reply: draft.reply,
            body: draft.body.into_boxed_slice(),
        };
        let dot = self.next_dot()?;
        let delta = self.write(dot, Record::Message(message), [])?;
        Ok(Sent {
            id: MessageId(dot),
            stamp,
            delta,
        })
    }

    /// Permanently retires messages across all replicas.
    ///
    /// Operates on messages in any mailbox, including messages addressed to other readers who have
    /// not yet read them. Already-retired IDs are ignored, making retries idempotent. Labels
    /// attached directly to retired messages are removed automatically.
    ///
    /// # Errors
    ///
    /// Returns [`Refusal::Unknown`] for any ID this board has never observed, preventing blind
    /// retirement of in-flight messages.
    pub fn retire(&mut self, ids: impl IntoIterator<Item = MessageId>) -> Result<Delta, Refusal> {
        let mut gone = BTreeSet::new();
        for id in ids {
            if self.board.message(id).is_some() {
                let _ = gone.insert(id.dot());
            } else if !self.is_retired(id) {
                return Err(Refusal::Unknown(id));
            }
        }
        self.commit(Delta::of(None, gone))
    }

    /// Attaches `label` to `subject` for `owner`. Repeating an existing label is a no-op.
    ///
    /// A label survives a concurrent [`unlabel`](Self::unlabel) that had not yet observed it.
    ///
    /// # Errors
    ///
    /// Returns [`Refusal::Unknown`] if `subject` is a non-live message or an unseen thread with no
    /// live messages, [`Refusal::Exhausted`], or [`Refusal::Limit`].
    pub fn label(
        &mut self,
        owner: &Address,
        subject: &Subject,
        label: &Label,
    ) -> Result<Delta, Refusal> {
        match subject {
            Subject::Message(id) if self.board.message(*id).is_none() => {
                return Err(Refusal::Unknown(*id));
            }
            Subject::Thread(id) if !self.knows_thread(*id) => {
                return Err(Refusal::Unknown(id.root()));
            }
            Subject::Message(_) | Subject::Thread(_) | Subject::Topic(_) => {}
        }
        if self.board.supports(owner, subject, label).is_some() {
            return Ok(Delta::default());
        }
        let tag = Tag {
            owner: owner.clone(),
            subject: subject.clone(),
            label: label.clone(),
        };
        let dot = self.next_dot()?;
        self.write(dot, Record::Tag(tag), [])
    }

    /// Removes `label` from `subject` for `owner`. Removing an absent label is a no-op.
    ///
    /// # Errors
    ///
    /// None in practice: removal does not increase any resource count.
    pub fn unlabel(
        &mut self,
        owner: &Address,
        subject: &Subject,
        label: &Label,
    ) -> Result<Delta, Refusal> {
        let supports = self.board.supports(owner, subject, label);
        let gone: Vec<Dot> = supports.into_iter().flatten().copied().collect();
        self.commit(Delta::of(None, gone))
    }

    /// Marks messages in `mailbox` read by `reader`. The messages stay live.
    ///
    /// Retired messages are skipped.
    ///
    /// # Errors
    ///
    /// [`Refusal::Unknown`] for an id not seen in `mailbox`, [`Refusal::Exhausted`], or a
    /// ceiling.
    pub fn mark_read(
        &mut self,
        reader: &Address,
        mailbox: &Address,
        ids: impl IntoIterator<Item = MessageId>,
    ) -> Result<Delta, Refusal> {
        let mut read = BTreeSet::new();
        for id in ids {
            match self.board.message(id) {
                Some(message) if message.to == *mailbox => {
                    let _ = read.insert(id.dot());
                }
                None if self.is_retired(id) => {}
                Some(_) | None => return Err(Refusal::Unknown(id)),
            }
        }
        self.advance(reader, mailbox, |dot| read.contains(dot))
    }

    /// Marks everything now in `mailbox` read by `reader`. Costs one record at any size.
    ///
    /// # Errors
    ///
    /// [`Refusal::Exhausted`] or a ceiling.
    pub fn mark_all_read(&mut self, reader: &Address, mailbox: &Address) -> Result<Delta, Refusal> {
        self.advance(reader, mailbox, |_| true)
    }

    /// Forgets what `reader` has read in `mailbox`, freeing its read mark.
    ///
    /// # Errors
    ///
    /// None in practice: removal crosses no ceiling.
    pub fn forget_read(&mut self, reader: &Address, mailbox: &Address) -> Result<Delta, Refusal> {
        let gone: Vec<Dot> = self.board.read_marks(reader, mailbox).collect();
        self.commit(Delta::of(None, gone))
    }

    /// Absorbs a peer's delta into this station. Admitted deltas converge regardless of delivery
    /// order or duplication; missing frames or deltas refused under [`Limits`] are not queued
    /// internally and are recovered through subsequent beacon anti-entropy once space is available.
    ///
    /// Incoming timestamps may lead `now` by at most [`Limits::max_lead`]. Callers without a clock
    /// can pass `0` (admitting stamps up to `max_lead`) or `u64::MAX` to disable the lead check
    /// (warning: absorbing a timestamp near `u64::MAX` can permanently exhaust this station's clock
    /// space with [`Refusal::Exhausted`]).
    ///
    /// # Errors
    ///
    /// Returns [`Refusal::Ahead`] if the delta's horizon exceeds `now + max_lead`,
    /// [`Refusal::Unminted`] if a peer references a write under this station's ID beyond its local
    /// high-water mark (indicating rollback), [`Refusal::Conflict`], or [`Refusal::Limit`].
    /// Refusal is atomic; use [`Delta::atoms`] to salvage admissible parts of a refused delta
    /// (except after [`Refusal::Unminted`]).
    pub fn absorb(&mut self, now: u64, delta: &Delta) -> Result<Absorbed, Refusal> {
        self.unless_unminted(delta.latest_named(self.id.get()))?;
        Refusal::unless_lead(delta.horizon, now, self.board.limits().max_lead)?;
        let settled = self.board.settle(delta)?;
        Ok(Absorbed {
            arrived: settled.added,
            retired: settled.dropped,
        })
    }

    /// Refuses when a peer names a write of this station that it never made.
    fn unless_unminted(&self, named: Option<Dot>) -> Result<(), Refusal> {
        match named.filter(|&dot| self.is_unminted(dot)) {
            Some(dot) => Err(Refusal::Unminted(dot)),
            None => Ok(()),
        }
    }

    /// Whether `dot` is one this station has yet to mint.
    fn is_unminted(&self, dot: Dot) -> bool {
        let id = self.id.get();
        dot.station() == id && dot.counter() > self.board.seen().high_water_of(id)
    }

    /// Replaces the reader's marks with one that also covers the unread dots `newly` picks.
    fn advance(
        &mut self,
        reader: &Address,
        mailbox: &Address,
        newly: impl Fn(&Dot) -> bool,
    ) -> Result<Delta, Refusal> {
        let unread: BTreeSet<Dot> = self.board.unread_dots(reader, mailbox).collect();
        let still: BTreeSet<Dot> = unread.iter().copied().filter(|dot| !newly(dot)).collect();
        if still.len() == unread.len() {
            return Ok(Delta::default());
        }
        // Everything seen but these few: other mailboxes and retired dots never count as
        // unread, so claiming them is harmless and keeps the set to a handful of runs. A
        // replaced mark may cover dots not yet seen here, so it is joined in, never dropped.
        let seen = Runs::of(self.board.seen()).without(still);
        let marks = self.board.read_sets(reader, mailbox);
        let read = Runs::join(marks.into_iter().chain([&seen]));
        let replaced: Vec<Dot> = self.board.read_marks(reader, mailbox).collect();
        let mark = ReadMark {
            reader: reader.clone(),
            mailbox: mailbox.clone(),
            read,
        };
        let dot = self.next_dot()?;
        self.write(dot, Record::Read(mark), replaced)
    }

    fn write(
        &mut self,
        dot: Dot,
        record: Record,
        replaced: impl IntoIterator<Item = Dot>,
    ) -> Result<Delta, Refusal> {
        let sealed = Arc::new(Sealed::new(record));
        self.commit(Delta::of(Some((dot, sealed)), replaced))
    }

    fn commit(&mut self, mut delta: Delta) -> Result<Delta, Refusal> {
        let settled = self.board.settle(&delta)?;
        // A label goes with its message. Naming it leaves no gap at a peer that never had it.
        delta.spans = delta.spans.union(&Runs::from_ascending(settled.removed));
        Ok(delta.under(settled.newest_dropped))
    }

    /// Seen, and carrying nothing now.
    fn is_retired(&self, id: MessageId) -> bool {
        self.board.seen().contains(id.dot()) && !self.board.is_live(id.dot())
    }

    fn knows_thread(&self, thread: ThreadId) -> bool {
        self.board.seen().contains(thread.root().dot()) || self.board.has_thread(thread)
    }

    fn next_dot(&self) -> Result<Dot, Refusal> {
        let next = self.board.seen().next_dot(self.id.get());
        if self.board.seen().contains(next) {
            return Err(Refusal::Exhausted);
        }
        Ok(next)
    }

    /// The hybrid-clock send step, past `now` and the horizon.
    fn tick(&self, now: u64) -> Result<Kairos, Refusal> {
        struct At(u64);
        impl TimeSource for At {
            fn now(&self) -> u64 {
                self.0
            }
        }
        let clock = LocalClock::new(At(now), self.id.get()).map_err(|_| Refusal::Exhausted)?;
        let stamp = clock.after(self.board.horizon(), 0u16);
        // At the ceiling the clock pins, and order would stop following causality.
        if stamp.physical() == u64::MAX {
            return Err(Refusal::Exhausted);
        }
        Ok(stamp)
    }
}
