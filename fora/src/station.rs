//! The one writer of one station identity.

use alloc::collections::BTreeSet;
use alloc::vec::Vec;
use core::num::NonZeroU32;

use minerva::kairos::{Kairos, LocalClock, TimeSource};
use minerva::metis::Dot;
use rhapsody::domain::DotRuns;

use crate::batch::Batch;
use crate::beacon::Beacon;
use crate::board::{Board, RestoreError};
use crate::causal::Preview;
use crate::delta::Delta;
use crate::id::{BoardId, MessageId, ThreadId};
use crate::index::thread_of;
use crate::journal::Journal;
use crate::limits::{Limit, Limits, LimitsError, Refusal};
use crate::name::{Address, Label, Topic};
use crate::record::{Draft, Message, ReadMark, Record, Reply, Runs, Sealed, Subject, Tag};
use crate::save::{Save, Saved, Saving, Unsaved};
use crate::wire;

/// A receipt for a sent message.
///
/// Until the message is saved, a crash can give its identity to another. Show the receipt to nobody
/// before that.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub struct Sent {
    /// The message's identity.
    pub id: MessageId,
    /// The message's stamp.
    pub stamp: Kairos,
}

/// What absorbing a delta changed on this board.
///
/// `mailboxes`, `topics`, and `readers` are sorted and deduplicated in canonical order. Changes to
/// [`Subject::Message`] or [`Subject::Thread`] labels are not listed here.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
#[non_exhaustive]
pub struct Absorbed {
    /// Messages that became live here, in ascending identity order.
    pub arrived: Vec<MessageId>,
    /// Messages that were live here and are now retired, in ascending identity order.
    pub retired: Vec<MessageId>,
    /// Mailboxes whose live messages or read marks changed.
    pub mailboxes: Vec<Address>,
    /// Topics of arrived or retired messages, or of added or retired topic labels.
    pub topics: Vec<Topic>,
    /// Readers whose read marks were added or retired.
    pub readers: Vec<Address>,
}

/// A board paired with exclusive write authority for one station ID.
///
/// Every method is a pure function of the current state and its arguments: timestamps are passed in
/// explicitly, and nothing is sent, persisted, or logged. Local writes and remote deltas pass
/// through the same merge path, and any refused operation leaves the station unchanged.
///
/// Causal identities remain unique only while a single `Station` writes under each ID, so this type
/// is intentionally not `Clone`. If local state is lost, enroll under a *fresh* station ID; the old ID
/// becomes a peer whose prior messages still converge normally.
///
/// Writes that belong together go into a [`batch`](Self::batch).
///
/// # Saving
///
/// A station gives out nothing to ship before it is saved. A write returns no frames. Call
/// [`save`](Self::save), make the bytes that it lends durable, and [`Saving::done`] returns what to ship.
/// Beacons and answers come from [`saved`](Self::saved) alone. Save after every write, or after several,
/// whose changes then make one entry and one delta.
///
/// To give up what no save would take, drop the station and [`recover`](Self::recover) it. No peer can
/// have heard of it.
#[derive(Debug, Eq, PartialEq)]
pub struct Station {
    id: NonZeroU32,
    board: Board,
    unsaved: Unsaved,
}

impl Station {
    /// Opens an empty board on `board_id` for station `id`, which must never have published writes
    /// before.
    ///
    /// It says nothing until its first [`snapshot`](Self::snapshot) is saved, so a missing file later
    /// means lost state and never a first run.
    ///
    /// # Errors
    ///
    /// Returns [`LimitsError`] if `limits` are internally inconsistent.
    pub fn new(board_id: BoardId, id: NonZeroU32, limits: &Limits) -> Result<Self, LimitsError> {
        Ok(Self {
            id,
            board: Board::new(board_id, limits)?,
            unsaved: Unsaved::new(),
        })
    }

    /// Restores station `id` on `board_id` from a snapshot and the journal of what was saved after
    /// it.
    ///
    /// A host that keeps no journal passes `&Journal::default()`. Where there is one, never leave it out.
    /// Its writes would be lost, and their identities minted again.
    ///
    /// Replays every entry in order. Entries already present in the snapshot are no-ops, so the
    /// journal may begin before the snapshot without tracking a sequence boundary between the two
    /// files.
    ///
    /// The process before may have left either file unsynced, and syncing it now would not tell. So
    /// this station says nothing until a fresh [`snapshot`](Self::snapshot) is saved.
    ///
    /// Previously absorbed entries are not re-checked against [`Limits::max_lead`].
    ///
    /// # Errors
    ///
    /// Returns [`RestoreError`] on any invalid snapshot or journal entry, board ID mismatch, limit
    /// violation, conflict, or surviving reference to `id` past the recovered high-water mark
    /// ([`Refusal::Unminted`]). No entry is skipped. Successful recovery does not guarantee journal
    /// completeness: if complete trailing entries were lost and no surviving record references past
    /// the recovered high-water mark, recovery still succeeds.
    pub fn recover(
        board_id: BoardId,
        id: NonZeroU32,
        snapshot: &[u8],
        journal: &Journal<'_>,
        limits: &Limits,
    ) -> Result<Self, RestoreError> {
        let mut board = Board::restore(board_id, snapshot, limits)?;
        // What names a lost write may be dropped by a later entry, so look before each is applied.
        let mut named = board.latest_named(id.get());
        for entry in journal {
            board.preflight_entry(entry)?;
            let (change, horizon) = wire::decode_entry(board_id, entry, Sealed::kept)?;
            let delta = Delta {
                board_id,
                change,
                horizon,
            };
            named = named.max(delta.latest_named(id.get()));
            let _ = board.absorb(&delta.told(), |_| {})?;
        }
        let station = Self {
            id,
            board,
            unsaved: Unsaved::new(),
        };
        station.unless_unminted(named)?;
        Ok(station)
    }

    pub(crate) fn from_reseeded(id: NonZeroU32, board: Board) -> Self {
        Self {
            id,
            board,
            unsaved: Unsaved::new(),
        }
    }

    /// This station's id.
    #[must_use]
    pub const fn id(&self) -> NonZeroU32 {
        self.id
    }

    /// The board identifier this station belongs to.
    #[must_use]
    pub const fn board_id(&self) -> BoardId {
        self.board.board_id()
    }

    /// The board, for every read.
    #[must_use]
    pub const fn board(&self) -> &Board {
        &self.board
    }

    // Saves.

    /// What the disk lacks, written or heard, and how to put it there.
    ///
    /// Mostly that is an [`Entry`](Save::Entry). Its cost follows what changed, and a message sent and
    /// retired since the last save costs no more than one that was only retired. It is a
    /// [`Snapshot`](Save::Snapshot) for the first save after [`new`](Self::new) or
    /// [`recover`](Self::recover), and after any save that was taken and not [`done`](Saving::done). The
    /// journal may then end in part of an entry, and one that followed it would be lost with it.
    ///
    /// So take one for each save that you make. To ask only whether anything is unsaved, see whether
    /// [`saved`](Self::saved) is `None`.
    pub fn save(&mut self) -> Save<'_> {
        self.unsaved.save(&self.board)
    }

    /// The whole board, whatever the disk lacks. Write it as a [`Save::Snapshot`].
    pub fn snapshot(&mut self) -> Saving<'_> {
        self.unsaved.snapshot(&self.board)
    }

    /// The source of every beacon and every answer, or `None` until [`save`](Self::save) is
    /// [`Nothing`](Save::Nothing): while anything is unsaved, and after a restart.
    ///
    /// A peer's delta that teaches nothing leaves nothing unsaved, even where it raises
    /// [`Board::horizon`]. The next entry takes that along. A crash before it forgets only the time of
    /// messages that are not known here.
    #[must_use]
    pub fn saved(&self) -> Option<Saved<'_>> {
        self.unsaved.saved(self.id, &self.board)
    }

    /// Returns a cached reference to this station's [`Beacon`], or `None` while anything is
    /// unsaved.
    ///
    /// Computes the beacon lazily on first call after a mutation and reuses it in O(1) with zero
    /// allocation across quiet anti-entropy ticks until the board changes.
    #[must_use]
    pub fn beacon(&mut self) -> Option<&Beacon> {
        self.unsaved.beacon(&self.board)
    }

    // Writes.

    /// Begins several writes that stand together or not at all.
    ///
    /// It copies the board, but shares every record with the copy. So it costs more than a single write,
    /// and less than a [`snapshot`](Self::snapshot).
    pub fn batch(&mut self) -> Batch<'_> {
        Batch::new(self)
    }

    /// Another writer under this identity. Only [`Batch`] may make one, since it lets just one of the two
    /// live on.
    pub(crate) fn copy(&self) -> Self {
        Self {
            id: self.id,
            board: self.board.clone(),
            unsaved: self.unsaved.clone(),
        }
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
        let message = self.prepare_message(now, draft)?;
        let stamp = message.stamp;
        let id = MessageId(self.write(Record::Message(message), [])?);
        Ok(Sent { id, stamp })
    }

    /// Atomically retires `prior` and sends `replacement` in a single causal write.
    ///
    /// Intended for single-slot status records (heartbeats, build progress, presence) where the
    /// latest value replaces the previous one without growing live mailbox counts or cloning the
    /// board. Ceilings are evaluated on the post-retirement counts, so superseding inside a full
    /// mailbox succeeds. Any [`Subject::Message`] labels on `prior` are retired automatically.
    ///
    /// If `prior` is already retired, this behaves like [`send`](Self::send) so retries stay
    /// idempotent. On any refusal, `prior` remains live and nothing changes.
    ///
    /// # Errors
    ///
    /// Returns [`Refusal::Unknown`] if `prior` has never been observed as a message (or names a
    /// live non-message record), or any refusal from [`send`](Self::send) for `replacement`.
    pub fn supersede(
        &mut self,
        now: u64,
        prior: MessageId,
        replacement: Draft,
    ) -> Result<Sent, Refusal> {
        let gone = if self.board.message(prior).is_some() {
            Some(prior.dot())
        } else if self.is_retired(prior) {
            None
        } else {
            return Err(Refusal::Unknown(prior));
        };
        let message = self.prepare_message(now, replacement)?;
        let stamp = message.stamp;
        let id = MessageId(self.write(Record::Message(message), gone)?);
        Ok(Sent { id, stamp })
    }

    fn prepare_message(&self, now: u64, draft: Draft) -> Result<Message, Refusal> {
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
        Ok(Message {
            stamp,
            to: draft.to,
            from: draft.from,
            topic: draft.topic,
            kind: draft.kind,
            reply: draft.reply,
            body: draft.body.into_boxed_slice(),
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
    pub fn retire(&mut self, ids: impl IntoIterator<Item = MessageId>) -> Result<(), Refusal> {
        let mut gone = BTreeSet::new();
        for id in ids {
            if self.board.message(id).is_some() {
                let _ = gone.insert(id.dot());
            } else if !self.is_retired(id) {
                return Err(Refusal::Unknown(id));
            }
        }
        self.remove(gone)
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
    ) -> Result<(), Refusal> {
        match subject {
            Subject::Message(id) if self.board.message(*id).is_none() => {
                return Err(Refusal::Unknown(*id));
            }
            Subject::Thread(id) if !self.knows_thread(*id) => {
                return Err(Refusal::Unknown(id.root()));
            }
            Subject::Message(_) | Subject::Thread(_) | Subject::Topic(_) => {}
        }
        if self.board.supports(owner, subject, label).next().is_some() {
            return Ok(());
        }
        let tag = Tag {
            owner: owner.clone(),
            subject: subject.clone(),
            label: label.clone(),
        };
        self.write(Record::Tag(tag), []).map(drop)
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
    ) -> Result<(), Refusal> {
        let gone: Vec<Dot> = self.board.supports(owner, subject, label).collect();
        self.remove(gone)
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
    ) -> Result<(), Refusal> {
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

    /// Marks everything now in `mailbox` read by `reader`. Costs one record, whose size follows the mail
    /// there.
    ///
    /// # Errors
    ///
    /// [`Refusal::Exhausted`] or a ceiling.
    pub fn mark_all_read(&mut self, reader: &Address, mailbox: &Address) -> Result<(), Refusal> {
        self.advance(reader, mailbox, |_| true)
    }

    /// Forgets what `reader` has read in `mailbox`, freeing its read mark.
    ///
    /// # Errors
    ///
    /// None in practice: removal crosses no ceiling.
    pub fn forget_read(&mut self, reader: &Address, mailbox: &Address) -> Result<(), Refusal> {
        let gone: Vec<Dot> = self.board.read_marks(reader, mailbox).collect();
        self.remove(gone)
    }

    /// Retires every active label matching `retire_label` and every read mark matching
    /// `retire_read` in a single atomic change, returning the number of distinct causal records
    /// retired.
    ///
    /// Both predicates receive a read-only [`Board`] reference so reclamation policies can inspect
    /// live counts or queries without pre-collecting names or fighting the borrow checker.
    ///
    /// Returns `0` and leaves [`saved`](Self::saved) unchanged when nothing matches. Unlike
    /// looping [`unlabel`](Self::unlabel) and [`forget_read`](Self::forget_read) inside a
    /// [`Batch`], this avoids cloning the board or collecting owned names.
    ///
    /// # Errors
    ///
    /// None in practice: removal crosses no ceiling.
    pub fn sweep(
        &mut self,
        retire_label: impl FnMut(&Board, &Address, &Subject, &Label) -> bool,
        retire_read: impl FnMut(&Board, &Address, &Address) -> bool,
    ) -> Result<usize, Refusal> {
        let gone = self.board.sweep_dots(retire_label, retire_read);
        if gone.is_empty() {
            return Ok(0);
        }
        let count = gone.len();
        self.remove(gone)?;
        Ok(count)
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
    /// Returns [`Refusal::WrongBoard`] if `delta` belongs to a different board, [`Refusal::Ahead`]
    /// if the delta's horizon exceeds `now + max_lead`, [`Refusal::Unminted`] if a peer names a
    /// write under this station's ID that it never made, past its last one or in place of one
    /// (indicating rollback, and told before any other refusal other than `WrongBoard`),
    /// [`Refusal::Conflict`], or [`Refusal::Limit`]. Refusal is atomic; use [`Delta::atoms`] to
    /// salvage admissible parts of a refused delta (except after [`Refusal::Unminted`] or
    /// [`Refusal::WrongBoard`]).
    pub fn absorb(&mut self, now: u64, delta: &Delta) -> Result<Absorbed, Refusal> {
        if delta.board_id != self.board.board_id() {
            return Err(Refusal::WrongBoard {
                expected: self.board.board_id(),
                actual: delta.board_id,
            });
        }
        // Before all else, so that no other refusal hides it.
        self.unless_unminted(delta.latest_named(self.id.get()))?;
        if let Some(dot) = self.board.disputed(delta, self.id.get()) {
            return Err(Refusal::Unminted(dot));
        }
        Refusal::unless_lead(delta.horizon, now, self.board.limits().max_lead)?;
        self.board
            .absorb(delta, |change| self.unsaved.heard(change))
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
        dot.station() == id && Some(dot) > self.board.seen().latest(id)
    }

    /// Replaces the reader's marks with one that also names the unread dots `newly` picks.
    fn advance(
        &mut self,
        reader: &Address,
        mailbox: &Address,
        newly: impl Fn(&Dot) -> bool,
    ) -> Result<(), Refusal> {
        let unread = self.board.unread_dots(reader, mailbox);
        let newly: DotRuns = unread.filter(newly).collect();
        if newly.is_empty() {
            return Ok(());
        }
        // The old marks may name mail that has yet to come here, and it stays read.
        let old = self.board.read_sets(reader, mailbox);
        let mut read: DotRuns = old.into_iter().flat_map(Runs::iter).collect();
        read.extend(&newly);
        // Mail that is gone here needs no mark. But a peer may still hold it, and is about to hear that
        // its mark is gone, so the same news tells it that the mail is gone too.
        let gone = self.board.gone_runs(&read);
        let mark = ReadMark {
            reader: reader.clone(),
            mailbox: mailbox.clone(),
            read: Runs::from(&read.difference(&gone)),
        };
        let replaced: Vec<Dot> = self.board.read_marks(reader, mailbox).collect();
        let _ = self.write(Record::Read(mark), replaced)?;
        self.unsaved.tell(&gone);
        Ok(())
    }

    fn write(
        &mut self,
        record: Record,
        replaced: impl IntoIterator<Item = Dot>,
    ) -> Result<Dot, Refusal> {
        let id = self.id.get();
        let note = |change: &Preview<'_>| self.unsaved.wrote(change);
        self.board.write(id, record, replaced, note)
    }

    fn remove(&mut self, gone: impl IntoIterator<Item = Dot>) -> Result<(), Refusal> {
        let note = |change: &Preview<'_>| self.unsaved.wrote(change);
        self.board.retire(gone, note)
    }

    /// Seen, and carrying nothing now.
    fn is_retired(&self, id: MessageId) -> bool {
        self.board.seen().contains(id.dot()) && self.board.record(id.dot()).is_none()
    }

    fn knows_thread(&self, thread: ThreadId) -> bool {
        self.board.seen().contains(thread.root().dot()) || self.board.has_thread(thread)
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
