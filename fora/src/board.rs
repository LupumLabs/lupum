//! The replicated state and every read over it.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::sync::Arc;
use alloc::vec::Vec;
use core::iter;
use core::num::{NonZeroU32, NonZeroU64, NonZeroUsize};
use core::ops::Bound;

use minerva::kairos::{Kairos, LocalClock, TimeSource};
use minerva::metis::Dot;
use rhapsody::domain::{DotRuns, Fingerprint, Record as _, Run, Standing, Told};
use thiserror::Error;

use crate::beacon::Beacon;
use crate::causal::{self, Causal, Preview, Settled, Staged};
use crate::delta::{Delta, dawn};
use crate::id::{BoardId, Cursor, MessageId, Position, ThreadId};
use crate::index::{Bearers, Index, Posting, Set, thread_of};
use crate::limits::{Limit, Limits, LimitsError, Refusal};
use crate::name::{Address, Label, Topic};
use crate::query::{Entry, Order, Page, Query};
use crate::record::{Message, ReadMark, Record, Reply, Runs, Sealed, Subject, Tag};
use crate::station::{Absorbed, Station};
use crate::wire::{self, DecodeError, RawClaim, RawEvent};

/// A snapshot, or a journal over it, that cannot become a board.
#[derive(Clone, Copy, Debug, Eq, Error, PartialEq)]
#[non_exhaustive]
pub enum RestoreError {
    /// The bytes are not a whole snapshot, or an entry is not a canonical delta.
    #[error(transparent)]
    Decode(#[from] DecodeError),
    /// The state crosses a ceiling, or holds a conflict. [`Refusal::Unminted`] here means that
    /// writes are missing: restore under a fresh id.
    #[error(transparent)]
    Refused(#[from] Refusal),
    /// The limits contradict each other.
    #[error(transparent)]
    Limits(#[from] LimitsError),
}

impl RestoreError {
    /// Whether bytes break the format as this build knows it, as [`DecodeError::is_damage`] has it. To
    /// learn whether the snapshot or an entry does, restore the snapshot alone. Before 1.0 a sound file of
    /// another 0.x version can do so too: after a change of version, keep every file that is refused.
    ///
    /// Otherwise leave the files where they are. A [`Version`](DecodeError::Version) asks for the
    /// build that wrote them, a [`Refusal::Limit`] for higher limits, and a [`Refusal::Unminted`] for a fresh id.
    #[must_use]
    pub const fn is_damage(&self) -> bool {
        match self {
            Self::Decode(error) => error.is_damage(),
            Self::Refused(_) | Self::Limits(_) => false,
        }
    }
}

/// Read-only view of all live messages, labels, read marks, and causal history.
///
/// Only a [`Station`](crate::Station) can mutate a board. A read-only tool can restore a snapshot
/// directly into a `Board` without writer authority, though if a [`Journal`](crate::Journal) exists
/// alongside the snapshot, [`Board::restore`] will miss journaled updates. Use
/// [`Glance`](crate::Glance) to inspect a snapshot and journal together.
///
/// `PartialEq` compares `limits` and [`horizon`](Self::horizon) in addition to state, so two
/// converged boards can still compare unequal under `==`. Two boards agree when neither
/// [owes](crate::Saved::owed) the other anything.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Board {
    board_id: BoardId,
    limits: Limits,
    causal: Causal,
    index: Index,
    /// No message seen was stamped later; every later local stamp is.
    horizon: Kairos,
}

impl Board {
    pub(crate) fn new(board_id: BoardId, limits: &Limits) -> Result<Self, LimitsError> {
        limits.check()?;
        Ok(Self {
            board_id,
            causal: Causal::new(limits),
            limits: *limits,
            index: Index::default(),
            horizon: dawn(),
        })
    }

    /// Restores a board written by [`snapshot`](Self::snapshot) for `board_id`.
    ///
    /// # Errors
    ///
    /// [`RestoreError`] when the bytes are not a whole snapshot for `board_id` or do not fit
    /// `limits`.
    pub fn restore(
        board_id: BoardId,
        snapshot: &[u8],
        limits: &Limits,
    ) -> Result<Self, RestoreError> {
        let mut board = Self::new(board_id, limits)?;
        let spans = wire::snapshot_body(board_id, snapshot)?;
        preflight_snapshot_spans(spans, limits)?;
        let (change, horizon) = wire::decode_snapshot_spans(spans, Sealed::kept)?;
        let whole = Delta {
            board_id,
            change,
            horizon,
        };
        let _ = board.absorb(&whole, |_| {})?;
        if board.causal.live_len() != whole.change.told().len() {
            return Err(DecodeError::NotCanonical("snapshot labels a retired message").into());
        }
        Ok(board)
    }

    /// The board's domain-separation identifier.
    #[must_use]
    pub const fn board_id(&self) -> BoardId {
        self.board_id
    }

    /// Reseeds every live message, active label, and live read state onto a fresh [`BoardId`]
    /// under `station`, discarding all retired [`DotRuns`] history and departed station slots.
    ///
    /// Live records are re-minted under contiguous dots starting at `(station, 1)` so the new
    /// board starts with zero retired residue (`seen().run_count() <= 1`,
    /// `seen().station_count() <= 1`). [`horizon`](Self::horizon) is preserved so subsequent
    /// writes remain monotonically ordered past the old epoch. Because `next_board` must differ
    /// from [`board_id`](Self::board_id), old-epoch deltas and beacons fail closed with
    /// [`Refusal::WrongBoard`].
    ///
    /// - Live messages preserve their `to`, `from`, `topic`, `kind`, `body`, physical timestamp
    ///   order, and canonical timeline order, re-stamped monotonically under `station` so every
    ///   reseeded wire frame remains canonical.
    /// - Surviving replies remap `parent` and `thread` to the new epoch's IDs. If a thread's
    ///   original root was retired, the earliest surviving message in that thread becomes the new
    ///   thread root (with `reply = None`), and any reply whose parent was retired attaches to
    ///   that root.
    /// - Active `Subject::Message` and surviving `Subject::Thread` labels remap to the new IDs
    ///   (thread labels with no surviving messages are dropped); `Subject::Topic` labels are
    ///   preserved verbatim. Concurrent duplicate labels collapse to one record.
    /// - Live read marks collapse per `(reader, mailbox)` onto the remapped live message dots
    ///   (empty marks covering only retired messages are omitted).
    ///
    /// Persist the returned [`Station`]'s initial [`snapshot`](Station::snapshot) and call
    /// [`Saving::done`](crate::Saving::done) before publishing its state or beacons to peers.
    ///
    /// # Errors
    ///
    /// Returns [`RestoreError::Limits`] if `limits` are invalid, [`RestoreError::Refused`] with
    /// [`Refusal::SameBoard`] if `next_board == self.board_id()`, or [`Refusal::Limit`] /
    /// [`Refusal::Exhausted`] if the live state does not fit `limits`.
    pub fn reseed(
        &self,
        next_board: BoardId,
        station: NonZeroU32,
        limits: &Limits,
    ) -> Result<Station, RestoreError> {
        struct At(u64);
        impl TimeSource for At {
            fn now(&self) -> u64 {
                self.0
            }
        }

        let mut fresh = Self::new(next_board, limits)?;
        if next_board == self.board_id {
            return Err(Refusal::SameBoard(next_board).into());
        }
        let mut next_counter = 1u64;
        let mut mint = || -> Result<Dot, Refusal> {
            let counter = NonZeroU64::new(next_counter).ok_or(Refusal::Exhausted)?;
            next_counter = next_counter.checked_add(1).ok_or(Refusal::Exhausted)?;
            Ok(Dot::new(station.get(), counter))
        };

        // Pass 1: assign contiguous dots to live messages in canonical timeline order. The
        // earliest surviving message in each thread is strictly earlier than every later message
        // in that thread, guaranteeing canonical reply links (`parent < message`).
        let mut ordered: Vec<(MessageId, MessageId, &Message)> =
            Vec::with_capacity(self.index.timeline.len());
        let mut id_map: BTreeMap<MessageId, MessageId> = BTreeMap::new();
        let mut thread_map: BTreeMap<ThreadId, ThreadId> = BTreeMap::new();
        for pos in self.index.timeline.iter() {
            let Some(msg) = self.message(pos.id) else {
                continue;
            };
            let new_id = MessageId(mint()?);
            let old_thread = thread_of(pos.id, msg);
            let _ = id_map.insert(pos.id, new_id);
            let _ = thread_map.entry(old_thread).or_insert(ThreadId(new_id));
            ordered.push((pos.id, new_id, msg));
        }

        // Pass 2: materialize remapped messages (stamped monotonically under `station`), active
        // labels, and collapsed live read marks.
        let mut told: BTreeMap<Dot, Told<Arc<Sealed>>> = BTreeMap::new();
        let mut stamp_horizon = dawn();
        for (_, new_id, msg) in ordered {
            let clock = LocalClock::new(At(msg.stamp.physical()), station.get())
                .map_err(|_| Refusal::Exhausted)?;
            let stamp = clock.after(stamp_horizon, 0u16);
            if stamp.physical() == u64::MAX {
                return Err(Refusal::Exhausted.into());
            }
            stamp_horizon = stamp;
            let reply = msg.reply.and_then(|old_reply| {
                let new_thread = thread_map[&old_reply.thread];
                if new_id == new_thread.root() {
                    None
                } else {
                    let parent = id_map
                        .get(&old_reply.parent)
                        .copied()
                        .filter(|&p| p.dot() < new_id.dot())
                        .unwrap_or_else(|| new_thread.root());
                    Some(Reply {
                        thread: new_thread,
                        parent,
                    })
                }
            });
            let remapped = Message {
                stamp,
                to: msg.to.clone(),
                from: msg.from.clone(),
                topic: msg.topic.clone(),
                kind: msg.kind,
                reply,
                body: msg.body.clone(),
            };
            let _ = told.insert(
                new_id.dot(),
                Told::Live(Arc::new(Sealed::new(Record::Message(remapped)))),
            );
        }

        for (owner, subject, label) in self.tagged_subjects() {
            let remapped_subject = match subject {
                Subject::Message(old_id) => id_map.get(old_id).copied().map(Subject::Message),
                Subject::Thread(old_thread) => {
                    thread_map.get(old_thread).copied().map(Subject::Thread)
                }
                Subject::Topic(topic) => Some(Subject::Topic(topic.clone())),
            };
            if let Some(subject) = remapped_subject {
                let dot = mint()?;
                let tag = Tag {
                    owner: owner.clone(),
                    subject,
                    label: label.clone(),
                };
                let _ = told.insert(dot, Told::Live(Arc::new(Sealed::new(Record::Tag(tag)))));
            }
        }

        for (reader, mailbox) in self.readers() {
            let Some(posting) = self.index.mailboxes.get(mailbox) else {
                continue;
            };
            let read_sets = self.read_sets(reader, mailbox);
            let mut remapped_dots = DotRuns::new();
            for pos in posting.iter() {
                if read_sets.iter().any(|runs| runs.contains(pos.id.dot()))
                    && let Some(&new_id) = id_map.get(&pos.id)
                {
                    remapped_dots.insert(new_id.dot().into());
                }
            }
            if !remapped_dots.is_empty() {
                let dot = mint()?;
                let mark = ReadMark {
                    reader: reader.clone(),
                    mailbox: mailbox.clone(),
                    read: Runs::from(&remapped_dots),
                };
                let _ = told.insert(dot, Told::Live(Arc::new(Sealed::new(Record::Read(mark)))));
            }
        }

        let mut spans = DotRuns::new();
        if let Some(last_counter) = next_counter.checked_sub(1).and_then(NonZeroU64::new) {
            let first = Dot::new(station.get(), NonZeroU64::MIN);
            let last = Dot::new(station.get(), last_counter);
            if let Some(run) = Run::new(first, last) {
                spans.insert(run);
            }
        }
        let delta =
            Delta::from_parts(next_board, spans, told).under(self.horizon.max(stamp_horizon));
        let _ = fresh.absorb(&delta, |_| {})?;
        Ok(Station::from_reseeded(station, fresh))
    }

    /// Serializes the entire board into one canonical byte buffer terminated by a zero sentinel and
    /// a 64-bit integrity fingerprint.
    ///
    /// Any truncation or single-word modification is caught deterministically on decode, and
    /// multi-word accidental corruption is caught with high probability (a 64-bit fingerprint, not
    /// cryptographic authentication).
    ///
    /// These bytes also hold what a [`Station`](crate::Station) has not saved, which a crash can still take
    /// back, or what a [`Batch`](crate::Batch) has not committed. Taking them is no save. To store a board,
    /// or to start another station from it, use [`Station::snapshot`](crate::Station::snapshot) and
    /// [`Saving::done`](crate::Saving::done).
    ///
    /// Total snapshot size is not bounded by [`Limits::max_frame_bytes`], though each encoded
    /// record plus framing overhead must still fit within `max_frame_bytes` when restored.
    #[must_use]
    pub fn snapshot(&self) -> Vec<u8> {
        wire::encode_snapshot(
            self.board_id,
            self.causal.seen(),
            || self.causal.live(),
            self.horizon,
        )
    }

    /// The ceilings in force.
    #[must_use]
    pub const fn limits(&self) -> &Limits {
        &self.limits
    }

    /// Every identity seen, live or retired. Keep a clone for [`Query::unseen_by`].
    #[must_use]
    pub const fn seen(&self) -> &DotRuns {
        self.causal.seen()
    }

    /// The latest stamp known here, from retired messages too. No message seen was stamped later.
    ///
    /// It can be the newest message's own stamp.
    #[must_use]
    pub const fn horizon(&self) -> Kairos {
        self.horizon
    }

    // Reads.

    /// The live message named `id`.
    #[must_use]
    pub fn message(&self, id: MessageId) -> Option<&Message> {
        self.causal.get(id.dot())?.message()
    }

    /// Builds a [`Reply`] targeting live message `parent`, resolving its thread root automatically.
    ///
    /// Returns `None` if `parent` is not currently live on this board.
    #[must_use]
    pub fn reply_to(&self, parent: MessageId) -> Option<Reply> {
        let message = self.message(parent)?;
        Some(Reply {
            thread: thread_of(parent, message),
            parent,
        })
    }

    /// Live messages in all.
    #[must_use]
    pub fn len(&self) -> usize {
        self.index.timeline.len()
    }

    /// Whether no message is live.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.index.timeline.is_empty()
    }

    /// Live messages in `mailbox`.
    #[must_use]
    pub fn mailbox_len(&self, mailbox: &Address) -> usize {
        self.index.mailboxes.get(mailbox).map_or(0, Set::len)
    }

    /// Mailboxes holding a live message, with their sizes.
    pub fn mailboxes(&self) -> impl Iterator<Item = (&Address, usize)> {
        self.index
            .mailboxes
            .iter()
            .map(|(to, held)| (to, held.len()))
    }

    /// Live messages under `topic`.
    #[must_use]
    pub fn topic_len(&self, topic: &Topic) -> usize {
        self.index.topics.get(topic).map_or(0, Set::len)
    }

    /// Topics with a live message, with their sizes.
    pub fn topics(&self) -> impl Iterator<Item = (&Topic, usize)> {
        self.index
            .topics
            .iter()
            .map(|(topic, held)| (topic, held.len()))
    }

    /// Labels `owner` put on exactly this subject.
    pub fn labels<'a>(
        &'a self,
        owner: &'a Address,
        subject: &'a Subject,
    ) -> impl Iterator<Item = &'a Label> {
        self.index
            .labels
            .get(owner)
            .into_iter()
            .flat_map(BTreeMap::iter)
            .filter(move |(_, bearers)| bearers.has(subject))
            .map(|(label, _)| label)
    }

    /// Enumerates every active label as `(owner, subject, label)`, matching the arguments of
    /// [`Station::unlabel`](crate::Station::unlabel).
    ///
    /// Thread and topic labels outlive the messages they cover. A label matching no live messages
    /// locally may simply have arrived before its messages, and removing it removes it on all
    /// replicas.
    pub fn tagged_subjects(&self) -> impl Iterator<Item = (&Address, &Subject, &Label)> {
        self.index.labels.iter().flat_map(|(owner, by_label)| {
            by_label.iter().flat_map(move |(label, bearers)| {
                bearers
                    .subjects()
                    .map(move |subject| (owner, subject, label))
            })
        })
    }

    /// Total live label count as measured against [`Limits::max_total_labels`]. Concurrent
    /// identical labels from two stations count separately until removed.
    #[must_use]
    pub const fn label_count(&self) -> usize {
        self.index.label_count
    }

    /// Enumerates every `(reader, mailbox)` pair holding a read mark, matching the arguments of
    /// [`Station::forget_read`](crate::Station::forget_read).
    pub fn readers(&self) -> impl Iterator<Item = (&Address, &Address)> {
        self.index
            .reads
            .iter()
            .flat_map(|(reader, by_box)| by_box.keys().map(move |mailbox| (reader, mailbox)))
    }

    /// Total live read-mark count as measured against [`Limits::max_read_marks`]. Concurrent marks
    /// from two stations count separately until replaced by the reader's next mark.
    #[must_use]
    pub const fn read_mark_count(&self) -> usize {
        self.index.read_count
    }

    /// How many messages of `mailbox` `reader` has not read. [`Query::unread_by`] lists them. A process
    /// that has only the files can do without a board: see [`Glance`](crate::Glance).
    #[must_use]
    pub fn unread_count(&self, reader: &Address, mailbox: &Address) -> usize {
        self.unread_dots(reader, mailbox).count()
    }

    /// Whether `reader` has read the message named `id`, as [`Query::read_by`] would list it. Of one that is
    /// not live here nobody has.
    ///
    /// ```
    /// # use fora::{Board, Query, ThreadId};
    /// /// Whether all in `thread` was read by those it was sent to, so that ending it hides nothing.
    /// fn is_read(board: &Board, thread: ThreadId) -> bool {
    ///     let mut all = board.query(Query::all().thread(thread));
    ///     all.all(|entry| board.has_read(&entry.message.to, entry.id))
    /// }
    /// ```
    #[must_use]
    pub fn has_read(&self, reader: &Address, id: MessageId) -> bool {
        self.message(id).is_some_and(|message| {
            self.read_marks(reader, &message.to).any(|dot| {
                matches!(
                    self.causal.get(dot).map(|sealed| sealed.record()),
                    Some(Record::Read(mark)) if mark.read.contains(id.dot())
                )
            })
        })
    }

    pub(crate) fn unread_dots(
        &self,
        reader: &Address,
        mailbox: &Address,
    ) -> impl Iterator<Item = Dot> {
        let read = self.read_sets(reader, mailbox);
        self.index
            .mailboxes
            .get(mailbox)
            .into_iter()
            .flat_map(Set::iter)
            .map(|at| at.id.dot())
            .filter(move |&dot| !read.iter().any(|runs| runs.contains(dot)))
    }

    /// The runs of `dots` that are gone here from end to end: all seen, and nothing live.
    pub(crate) fn gone_runs(&self, dots: &DotRuns) -> DotRuns {
        let unseen = dots.difference(self.seen());
        // Both ascend, so one walk finds what is live in each run.
        let mut live = self.causal.live_in(dots).peekable();
        let is_gone = |run: &Run| {
            let mut holds_live = false;
            while live.next_if(|dot| *dot <= run.last()).is_some() {
                holds_live = true;
            }
            !holds_live && !unseen.intersects(*run)
        };
        dots.runs().filter(is_gone).collect()
    }

    /// The read marks in force. Their union is what has been read.
    pub(crate) fn read_sets(&self, reader: &Address, mailbox: &Address) -> Vec<&Runs> {
        self.read_marks(reader, mailbox)
            .filter_map(|dot| match self.causal.get(dot)?.record() {
                Record::Read(mark) => Some(&mark.read),
                Record::Message(_) | Record::Tag(_) => None,
            })
            .collect()
    }

    pub(crate) fn read_marks(
        &self,
        reader: &Address,
        mailbox: &Address,
    ) -> impl Iterator<Item = Dot> {
        let marks = self.index.reads.get(reader).and_then(|by| by.get(mailbox));
        marks.into_iter().flat_map(Set::iter).copied()
    }

    /// Supporting dots for every label and read mark selected by the predicates, without cloning
    /// any names or subjects.
    pub(crate) fn sweep_dots(
        &self,
        mut retire_label: impl FnMut(&Self, &Address, &Subject, &Label) -> bool,
        mut retire_read: impl FnMut(&Self, &Address, &Address) -> bool,
    ) -> Vec<Dot> {
        let mut gone = Vec::new();
        for (owner, by_label) in &self.index.labels {
            for (label, bearers) in by_label {
                for subject in bearers.subjects() {
                    if retire_label(self, owner, subject, label) {
                        gone.extend(bearers.on(subject));
                    }
                }
            }
        }
        for (reader, by_box) in &self.index.reads {
            for (mailbox, dots) in by_box {
                if retire_read(self, reader, mailbox) {
                    gone.extend(dots.iter().copied());
                }
            }
        }
        gone
    }

    /// The dots supporting one label on one subject.
    pub(crate) fn supports(
        &self,
        owner: &Address,
        subject: &Subject,
        label: &Label,
    ) -> impl Iterator<Item = Dot> {
        let bearers = self.bearers(owner, label).into_iter();
        bearers.flat_map(|bearers| bearers.on(subject))
    }

    fn bearers(&self, owner: &Address, label: &Label) -> Option<&Bearers> {
        self.index.labels.get(owner)?.get(label)
    }

    /// Every message that matches `query`, in its order. Each is looked for when it is asked for.
    ///
    /// Scans the shortest applicable posting, so work is bounded by the smallest of the named
    /// mailbox, sender, topic, or thread. Where a [`labeled`](Query::labeled) filter keeps few of these, it
    /// looks at what bears the label instead.
    ///
    /// ```
    /// # use fora::{Address, Board, MessageId, Query};
    /// fn newest(board: &Board, me: &Address) -> Option<MessageId> {
    ///     let unread = Query::mailbox(me).unread_by(me).newest_first();
    ///     board.query(unread).next().map(|entry| entry.id)
    /// }
    /// ```
    pub fn query(&self, query: Query) -> impl Iterator<Item = Entry<'_>> {
        let labels: Vec<_> = query
            .labels
            .iter()
            .map(|filter| (self.bearers(&filter.owner, &filter.label), filter.borne))
            .collect();
        let reader = query.reader.clone();
        let mut read_sets = BTreeMap::new();
        self.scan(&query, &labels)
            .filter_map(|at| {
                let message = self.message(at.id)?;
                Some(Entry { id: at.id, message })
            })
            .filter(move |entry| Self::admits(&query, *entry))
            .filter(move |entry| {
                let borne = |bearers: &Bearers| {
                    bearers.has(&Subject::Message(entry.id))
                        || bearers.has(&Subject::Thread(entry.thread()))
                        || bearers.has_topic(&entry.message.topic)
                };
                labels
                    .iter()
                    .all(|(bearers, wanted)| bearers.is_some_and(borne) == *wanted)
            })
            .filter(move |entry| {
                reader.as_ref().is_none_or(|(reader, wanted)| {
                    let mailbox = &entry.message.to;
                    let sets = read_sets
                        .entry(mailbox)
                        .or_insert_with(|| self.read_sets(reader, mailbox));
                    sets.iter().any(|runs| runs.contains(entry.id.dot())) == *wanted
                })
            })
    }

    /// The first `most` messages that match `query`, and where to go on [`after`](Query::after) them.
    ///
    /// For a listing that leaves the process in parts. Within it, [`query`](Self::query) lists all.
    #[must_use]
    pub fn page(&self, query: Query, most: NonZeroUsize) -> Page<'_> {
        let mut matches = self.query(query);
        let entries: Vec<_> = matches.by_ref().take(most.get()).collect();
        let next = matches
            .next()
            .and(entries.last())
            .map(|last| Cursor(last.position()));
        Page { entries, next }
    }

    /// The filters that read only the message itself.
    fn admits(query: &Query, entry: Entry<'_>) -> bool {
        fn is<T: PartialEq>(wanted: Option<&T>, actual: &T) -> bool {
            wanted.is_none_or(|wanted| wanted == actual)
        }
        let Entry { id, message } = entry;
        is(query.to.as_ref(), &message.to)
            && is(query.from.as_ref(), &message.from)
            && is(query.topic.as_ref(), &message.topic)
            && is(query.thread.as_ref(), &thread_of(id, message))
            && query
                .parent
                .is_none_or(|parent| message.reply.is_some_and(|reply| reply.parent == parent))
            && query
                .unseen_by
                .as_ref()
                .is_none_or(|seen| !seen.contains(id.dot()))
    }

    /// The messages that bear a label, by themselves or by their thread or topic, in canonical order. None
    /// where they may be more than `few`, or where inspecting subjects would outgrow `few`.
    fn bearing(&self, bearers: &Bearers, few: usize) -> Option<Vec<Position>> {
        let mut found = Vec::new();
        let mut visited = 0usize;
        for subject in bearers.subjects() {
            visited += 1;
            if visited > few {
                return None;
            }
            let (one, many) = match subject {
                Subject::Message(id) => (self.message(*id).map(|message| (*id, message)), None),
                Subject::Thread(id) => (None, self.index.threads.get(id)),
                Subject::Topic(topic) => (None, self.index.topics.get(topic)),
            };
            found.extend(one.map(|(id, message)| Entry { id, message }.position()));
            found.extend(many.into_iter().flat_map(Set::iter).take(few + 1));
            if found.len() > few {
                return None;
            }
        }
        found.sort_unstable();
        // A message can bear it more than one way.
        found.dedup();
        Some(found)
    }

    /// Positions in the query's window and order: from the shortest applicable posting, or if fewer
    /// messages bear one of the wanted labels, from these. `labels` has who bears each, if any do, and
    /// whether it is wanted.
    fn scan<'a>(
        &'a self,
        query: &Query,
        labels: &[(Option<&'a Bearers>, bool)],
    ) -> impl Iterator<Item = Position> + use<'a> {
        let index = &self.index;
        let named = [
            query.to.as_ref().map(|key| index.mailboxes.get(key)),
            query.from.as_ref().map(|key| index.senders.get(key)),
            query.topic.as_ref().map(|key| index.topics.get(key)),
            query.thread.as_ref().map(|key| index.threads.get(key)),
            query.parent.as_ref().map(|key| index.replies.get(key)),
        ];
        // A named key without a posting matches nothing.
        let shortest = named
            .into_iter()
            .flatten()
            .chain(iter::once(Some(&index.timeline)))
            .min_by_key(|posting| posting.map_or(0, Posting::len))
            .flatten();
        // These are found before the first is asked for. So they have to be a small part of a posting, whose
        // first match may come at once.
        let (mut listed, mut few) = (None, shortest.map_or(0, Posting::len) / 8);
        for (bearers, _) in labels.iter().filter(|(_, is_wanted)| *is_wanted) {
            let found = bearers.map_or_else(|| Some(Vec::new()), |held| self.bearing(held, few));
            if let Some(found) = found {
                few = found.len();
                listed = Some(found);
            }
        }

        // No message sits at a floor, so every bound can be exclusive.
        let floor = |time: Option<u64>| time.map(Position::floor_of);
        let after = |order| query.after.filter(|_| query.order == order).map(|at| at.0);
        let low = floor(query.since).max(after(Order::Ascending));
        let high = [floor(query.until), after(Order::Descending)];
        let high = high.into_iter().flatten().min();
        if let Some(listed) = &mut listed {
            listed
                .retain(|at| low.is_none_or(|low| low < *at) && high.is_none_or(|high| *at < high));
        }
        // `BTreeSet::range` panics on a reversed window.
        let window = shortest.filter(|_| low.zip(high).is_none_or(|(low, high)| low < high));
        let window = window.filter(|_| listed.is_none());
        let bound = |at: Option<Position>| at.map_or(Bound::Unbounded, Bound::Excluded);
        let range = window.map(|posting| posting.range((bound(low), bound(high))));
        // One of the two is empty.
        let listed = listed.into_iter().flatten();
        let mut found = listed.chain(range.into_iter().flatten().copied());
        let order = query.order;
        iter::from_fn(move || match order {
            Order::Ascending => found.next(),
            Order::Descending => found.next_back(),
        })
    }

    // Anti-entropy.

    /// See [`Saved::beacon`](crate::Saved::beacon).
    pub(crate) fn beacon(&self) -> Beacon {
        self.causal
            .beacon(self.board_id, self.limits.max_frame_bytes)
    }

    /// See [`Saved::owed`](crate::Saved::owed).
    pub(crate) fn owed(&self, peer: &Beacon) -> Result<Delta, Refusal> {
        let owed = self.causal.owed(self.board_id, peer)?;
        if owed.is_empty() {
            return Ok(owed);
        }
        Ok(owed.under(self.horizon))
    }

    /// See [`Saved::owed_authored`](crate::Saved::owed_authored).
    pub(crate) fn owed_authored(
        &self,
        station: NonZeroU32,
        peer: &Beacon,
    ) -> Result<Delta, Refusal> {
        let owed = self.causal.owed_station(self.board_id, peer, station)?;
        if owed.is_empty() {
            return Ok(owed);
        }
        Ok(owed.under(self.horizon))
    }

    /// Reports whether the beacon's sender may hold state that this board lacks.
    ///
    /// When `Ok(true)`, send this board's own beacon back after transmitting any owed frames. Hosts
    /// should pace beacon replies: a beacon does not always tell which board is behind. So while one
    /// refuses part of the other, both can lag, and would otherwise exchange beacons continuously.
    ///
    /// # Errors
    ///
    /// Returns [`Refusal::WrongBoard`] if `peer` belongs to a different board.
    pub fn is_behind(&self, peer: &Beacon) -> Result<bool, Refusal> {
        self.causal.is_behind(self.board_id, peer)
    }

    // Writes. Each previews a change, commits it through `settle`, and shows it to `note` in between,
    // when nothing can refuse it any more.

    /// Joins `delta` into the board, or refuses and changes nothing.
    ///
    /// Whether a record is admitted never depends on what else is held, ceilings and conflicts
    /// aside; otherwise delivery order would show.
    pub(crate) fn absorb(
        &mut self,
        delta: &Delta,
        note: impl FnOnce(&Preview<'_>),
    ) -> Result<Absorbed, Refusal> {
        if delta.board_id != self.board_id {
            return Err(Refusal::WrongBoard {
                expected: self.board_id,
                actual: delta.board_id,
            });
        }
        let preview = self.causal.weigh(delta, &self.limits)?;
        let settled = settle(&mut self.index, &self.limits, preview)?;
        let absorbed = absorbed(&settled);
        note(&settled);
        let _ = settled.commit();
        self.horizon = self.horizon.max(delta.horizon);
        Ok(absorbed)
    }

    /// Makes the next write of `station`, which replaces others.
    pub(crate) fn write(
        &mut self,
        station: u32,
        record: Record,
        replaced: impl IntoIterator<Item = Dot>,
        note: impl FnOnce(&Preview<'_>),
    ) -> Result<Dot, Refusal> {
        let written = self.causal.write(station, record, replaced, &self.limits);
        let (dot, preview) = written?;
        let settled = settle(&mut self.index, &self.limits, preview)?;
        let stamp = latest_stamp(settled.added());
        note(&settled);
        let _ = settled.commit();
        self.horizon = self.horizon.max(stamp);
        Ok(dot)
    }

    /// Removes what was seen here.
    pub(crate) fn retire(
        &mut self,
        gone: impl IntoIterator<Item = Dot>,
        note: impl FnOnce(&Preview<'_>),
    ) -> Result<(), Refusal> {
        let preview = self.causal.retire(gone)?;
        let settled = settle(&mut self.index, &self.limits, preview)?;
        note(&settled);
        let _ = settled.commit();
        Ok(())
    }

    /// The latest of `station`'s writes any record here refers to.
    pub(crate) fn latest_named(&self, station: u32) -> Option<Dot> {
        let records = self.causal.live();
        records
            .filter_map(|(_, sealed)| sealed.record().latest_named(station))
            .max()
    }

    /// The first write of `station` that is live here and that `delta` tells of otherwise.
    pub(crate) fn disputed(&self, delta: &Delta, station: u32) -> Option<Dot> {
        self.causal.disputed(delta, station)
    }

    /// What a live dot carries.
    pub(crate) fn record(&self, dot: Dot) -> Option<&Arc<Sealed>> {
        self.causal.get(dot)
    }

    pub(crate) fn has_thread(&self, thread: ThreadId) -> bool {
        self.index.threads.contains_key(&thread)
    }

    /// Validates a journal entry and rejects unconditional conflicts or ceiling violations before
    /// allocating records, preserving full `DecodeError > Conflict > Stations > admit > Gaps > Index`
    /// precedence.
    pub(crate) fn preflight_entry(&self, entry: &[u8]) -> Result<(), RestoreError> {
        let limits = &self.limits;
        let seen = self.seen();
        let mut prev_station = 0u32;
        let mut new_stations = 0usize;
        let mut unseen_gaps = 0usize;
        let mut first_conflict = None::<Dot>;
        let mut first_admit = None::<Refusal>;
        let mut new_messages = 0usize;
        let mut new_non_msg_labels = 0usize;
        let mut new_msg_labels = 0usize;
        let mut new_reads = 0usize;
        let mut first_msg_dot = None::<Dot>;
        let mut first_msg_box = None::<&str>;
        let mut first_msg_box_count = 0usize;
        let mut first_label_dot = None::<Dot>;
        let mut first_read_dot = None::<Dot>;

        let _ = wire::stream_entry(self.board_id, entry, |event| match event {
            RawEvent::Span(run) => {
                if run.station() != prev_station {
                    prev_station = run.station();
                    if seen.latest(prev_station).is_none() {
                        new_stations += 1;
                    }
                }
                if run.first().counter() > 1
                    && !seen.intersects(run)
                    && Dot::from_parts(run.station(), run.first().counter() - 1)
                        .is_ok_and(|before| !seen.contains(before))
                {
                    unseen_gaps += 1;
                }
            }
            RawEvent::Claim(dot, claim) => {
                let bytes = match &claim {
                    RawClaim::Withheld => return,
                    RawClaim::Message { bytes, .. }
                    | RawClaim::Tag { bytes, .. }
                    | RawClaim::Read { bytes, .. } => *bytes,
                };
                if let Some(existing) = self.record(dot) {
                    if first_conflict.is_none() && existing.fingerprint() != Fingerprint::of(bytes)
                    {
                        first_conflict = Some(dot);
                    }
                    return;
                }
                if seen.contains(dot) {
                    return;
                }
                if first_admit.is_none()
                    && let Err(refusal) = admit_raw(&claim, limits)
                {
                    first_admit = Some(refusal);
                }
                match claim {
                    RawClaim::Message { to, .. } => {
                        new_messages += 1;
                        if first_msg_dot.is_none() {
                            first_msg_dot = Some(dot);
                            first_msg_box = Some(to);
                        }
                        if first_msg_box == Some(to) {
                            first_msg_box_count += 1;
                        }
                    }
                    RawClaim::Tag { target: None, .. } => {
                        new_non_msg_labels += 1;
                        let _ = first_label_dot.get_or_insert(dot);
                    }
                    RawClaim::Tag {
                        target: Some(_), ..
                    } => {
                        new_msg_labels += 1;
                    }
                    RawClaim::Read { .. } => {
                        new_reads += 1;
                        let _ = first_read_dot.get_or_insert(dot);
                    }
                    RawClaim::Withheld => {}
                }
            }
            RawEvent::SpanEnd => {}
        })?;

        if let Some(dot) = first_conflict {
            return Err(Refusal::Conflict(dot).into());
        }
        Refusal::unless(
            Limit::Stations,
            seen.station_count().saturating_add(new_stations),
            limits.max_stations,
        )?;
        if let Some(refusal) = first_admit {
            return Err(refusal.into());
        }
        // Each existing run can be merged by at most one new span closing its leading gap.
        if unseen_gaps > limits.max_gaps.saturating_add(seen.run_count()) {
            return Err(Refusal::Limit {
                limit: Limit::Gaps,
                max: limits.max_gaps,
            }
            .into());
        }
        // If many message-targeted labels arrive in one entry, count how many survive closure.
        let mut surviving_labels = new_non_msg_labels;
        let mut first_surviving_msg_label_target = None::<Dot>;
        let mut first_surviving_msg_label_count = 0usize;
        if new_non_msg_labels.saturating_add(new_msg_labels) > limits.max_total_labels
            && new_msg_labels > 0
        {
            let mut entry_spans = DotRuns::new();
            let mut entry_not_retired = BTreeSet::new();
            let _ = wire::stream_entry(self.board_id, entry, |event| match event {
                RawEvent::Span(run) => {
                    let _ = entry_spans.push(run);
                }
                RawEvent::Claim(dot, RawClaim::Message { .. } | RawClaim::Withheld) => {
                    let _ = entry_not_retired.insert(dot);
                }
                _ => {}
            })?;
            let is_dead = |target: Dot| {
                if let Some(existing) = self.record(target) {
                    existing.message().is_none()
                        || entry_spans.contains(target) && !entry_not_retired.contains(&target)
                } else if seen.contains(target) {
                    true
                } else {
                    entry_spans.contains(target) && !entry_not_retired.contains(&target)
                }
            };
            let _ = wire::stream_entry(self.board_id, entry, |event| {
                if let RawEvent::Claim(
                    dot,
                    RawClaim::Tag {
                        target: Some(target),
                        ..
                    },
                ) = event
                    && !seen.contains(dot)
                    && !is_dead(target)
                {
                    surviving_labels += 1;
                    if first_label_dot.is_none_or(|prev| dot < prev) {
                        first_label_dot = Some(dot);
                        first_surviving_msg_label_target = Some(target);
                        first_surviving_msg_label_count = 0;
                    }
                    if first_surviving_msg_label_target == Some(target) {
                        first_surviving_msg_label_count += 1;
                    }
                }
            })?;
        }
        // Only refuse here when newly added records alone exceed a ceiling regardless of removals.
        let msg_over = new_messages > limits.max_total_messages;
        let label_over = surviving_labels > limits.max_total_labels;
        let read_over = new_reads > limits.max_read_marks;
        if msg_over || label_over || read_over {
            let surviving_existing = |dots: BTreeSet<Dot>| -> Result<usize, RestoreError> {
                if dots.is_empty() {
                    return Ok(0);
                }
                let mut alive = dots;
                let mut in_span: Vec<Dot> = Vec::new();
                let _ = wire::stream_entry(self.board_id, entry, |event| match event {
                    RawEvent::Span(run) => {
                        in_span.clear();
                        in_span.extend(alive.range(run.first()..=run.last()).copied());
                    }
                    RawEvent::Claim(dot, _) => {
                        if let Ok(pos) = in_span.binary_search(&dot) {
                            let _ = in_span.remove(pos);
                        }
                    }
                    RawEvent::SpanEnd => {
                        for dot in in_span.drain(..) {
                            let _ = alive.remove(&dot);
                        }
                    }
                })?;
                Ok(alive.len())
            };
            if msg_over
                && let Some(box_name) = first_msg_box
                && let Ok(addr) = Address::new(box_name)
                && let Some(existing) = self.index.mailboxes.get(&addr)
            {
                let dots: BTreeSet<Dot> = existing.iter().map(|at| at.id.dot()).collect();
                first_msg_box_count = first_msg_box_count.saturating_add(surviving_existing(dots)?);
            }
            if label_over
                && let Some(target) = first_surviving_msg_label_target
                && let Some(existing) = self.index.attached.get(&target)
            {
                let dots: BTreeSet<Dot> = existing.iter().copied().collect();
                first_surviving_msg_label_count =
                    first_surviving_msg_label_count.saturating_add(surviving_existing(dots)?);
            }
            // Return the refusal for the earliest offending category in dot order.
            let candidates = [
                first_msg_dot.filter(|_| msg_over).map(|dot| {
                    let refusal = if first_msg_box_count > limits.max_messages_per_box {
                        Refusal::Limit {
                            limit: Limit::MessagesPerBox,
                            max: limits.max_messages_per_box,
                        }
                    } else {
                        Refusal::Limit {
                            limit: Limit::TotalMessages,
                            max: limits.max_total_messages,
                        }
                    };
                    (dot, refusal)
                }),
                first_label_dot.filter(|_| label_over).map(|dot| {
                    let refusal = if first_surviving_msg_label_count > limits.max_labels_per_message
                    {
                        Refusal::Limit {
                            limit: Limit::LabelsPerMessage,
                            max: limits.max_labels_per_message,
                        }
                    } else {
                        Refusal::Limit {
                            limit: Limit::TotalLabels,
                            max: limits.max_total_labels,
                        }
                    };
                    (dot, refusal)
                }),
                first_read_dot.filter(|_| read_over).map(|dot| {
                    (
                        dot,
                        Refusal::Limit {
                            limit: Limit::ReadMarks,
                            max: limits.max_read_marks,
                        },
                    )
                }),
            ];
            if let Some((_, refusal)) = candidates.into_iter().flatten().min_by_key(|(dot, _)| *dot)
            {
                return Err(refusal.into());
            }
        }
        Ok(())
    }
}

fn admit_raw(claim: &RawClaim<'_>, limits: &Limits) -> Result<(), Refusal> {
    let bytes = match claim {
        RawClaim::Withheld => return Ok(()),
        RawClaim::Message {
            payload_len, bytes, ..
        } => {
            Refusal::unless(Limit::PayloadBytes, *payload_len, limits.max_payload_bytes)?;
            *bytes
        }
        RawClaim::Read { run_count, bytes } => {
            Refusal::unless(Limit::ReadRuns, *run_count, limits.max_read_runs)?;
            *bytes
        }
        RawClaim::Tag { bytes, .. } => *bytes,
    };
    Refusal::unless(
        Limit::FrameBytes,
        bytes.len().saturating_add(wire::RECORD_OVERHEAD),
        limits.max_frame_bytes,
    )
}

/// Validates a snapshot body and enforces ceilings before decoding records into `Arc<Sealed>` maps.
/// Preserves exact `DecodeError > Stations > admit > Gaps > Index::within > closed-label` precedence.
fn preflight_snapshot_spans(snapshot: &[u8], limits: &Limits) -> Result<(), RestoreError> {
    let mut prev_station = 0u32;
    let mut stations = 0usize;
    let mut gaps = 0usize;
    let mut first_admit = None::<Refusal>;
    let mut messages = 0usize;
    let mut non_msg_labels = 0usize;
    let mut msg_labels = 0usize;
    let mut reads = 0usize;
    // Track single-mailbox counts on the stack so valid snapshots and single-mailbox over-limit
    // rejections allocate 0 B during preflight.
    let mut single_box: Option<(&str, usize)> = None;
    let mut multi_box = false;

    let _ = wire::stream_snapshot_spans(snapshot, |event| match event {
        RawEvent::Span(run) => {
            if run.station() != prev_station {
                prev_station = run.station();
                stations += 1;
            }
            if run.first().counter() > 1 {
                gaps += 1;
            }
        }
        RawEvent::Claim(_, claim) => {
            if first_admit.is_none()
                && let Err(refusal) = admit_raw(&claim, limits)
            {
                first_admit = Some(refusal);
            }
            match claim {
                RawClaim::Message { to, .. } => {
                    messages += 1;
                    if !multi_box {
                        match &mut single_box {
                            None => single_box = Some((to, 1)),
                            Some((name, count)) if *name == to => *count += 1,
                            Some(_) => multi_box = true,
                        }
                    }
                }
                RawClaim::Tag { target: None, .. } => non_msg_labels += 1,
                RawClaim::Tag {
                    target: Some(_), ..
                } => msg_labels += 1,
                RawClaim::Read { .. } => reads += 1,
                RawClaim::Withheld => {}
            }
        }
        RawEvent::SpanEnd => {}
    })?;

    Refusal::unless(Limit::Stations, stations, limits.max_stations)?;
    if let Some(refusal) = first_admit {
        return Err(refusal.into());
    }
    Refusal::unless(Limit::Gaps, gaps, limits.max_gaps)?;

    // Fast path: record counts fit within ceilings, so full restore stays small and handles every check.
    if messages <= limits.max_total_messages
        && reads <= limits.max_read_marks
        && non_msg_labels.saturating_add(msg_labels) <= limits.max_total_labels
    {
        return Ok(());
    }

    // Slow path (a ceiling is exceeded): materialize mailbox counts only when multiple distinct
    // mailboxes exist so single-mailbox over-limit rejections stay 0 B.
    let mut boxed: BTreeMap<&str, usize> = BTreeMap::new();
    let mut boxes_over = if !multi_box {
        single_box.is_some() && limits.max_boxes == 0
    } else {
        let mut over = false;
        let _ = wire::stream_snapshot_spans(snapshot, |event| {
            if let RawEvent::Claim(_, RawClaim::Message { to, .. }) = event {
                if let Some(count) = boxed.get_mut(to) {
                    *count += 1;
                } else {
                    if boxed.len() >= limits.max_boxes {
                        over = true;
                    }
                    if boxed.len() <= limits.max_boxes {
                        let _ = boxed.insert(to, 1);
                    }
                }
            }
        })?;
        over
    };
    let _ = &mut boxes_over;

    // At least one record count exceeds ceilings. If message-targeted labels exist, resolve which
    // ones message-label closure would drop (bounding the set by min(messages, msg_labels)).
    let (spans, live_msgs) = if msg_labels > 0 {
        let mut spans = DotRuns::new();
        let mut live_msgs = BTreeSet::new();
        if messages <= msg_labels {
            let _ = wire::stream_snapshot_spans(snapshot, |event| match event {
                RawEvent::Span(run) => {
                    let _ = spans.push(run);
                }
                RawEvent::Claim(dot, RawClaim::Message { .. }) => {
                    let _ = live_msgs.insert(dot);
                }
                _ => {}
            })?;
        } else {
            let mut targets = BTreeSet::new();
            let _ = wire::stream_snapshot_spans(snapshot, |event| match event {
                RawEvent::Span(run) => {
                    let _ = spans.push(run);
                }
                RawEvent::Claim(
                    _,
                    RawClaim::Tag {
                        target: Some(target),
                        ..
                    },
                ) => {
                    let _ = targets.insert(target);
                }
                _ => {}
            })?;
            let _ = wire::stream_snapshot_spans(snapshot, |event| {
                if let RawEvent::Claim(dot, RawClaim::Message { .. }) = event
                    && targets.contains(&dot)
                {
                    let _ = live_msgs.insert(dot);
                }
            })?;
        }
        (spans, live_msgs)
    } else {
        (DotRuns::new(), BTreeSet::new())
    };
    let is_closed = |target: Dot| spans.contains(target) && !live_msgs.contains(&target);

    let mut surviving_labels = non_msg_labels;
    let mut closed_any = false;
    let mut attached: BTreeMap<Dot, usize> = BTreeMap::new();
    if msg_labels > 0 {
        let _ = wire::stream_snapshot_spans(snapshot, |event| {
            if let RawEvent::Claim(
                _,
                RawClaim::Tag {
                    target: Some(target),
                    ..
                },
            ) = event
            {
                if is_closed(target) {
                    closed_any = true;
                } else {
                    surviving_labels += 1;
                    if let Some(count) = attached.get_mut(&target) {
                        *count += 1;
                    } else if attached.len() <= limits.max_total_labels {
                        let _ = attached.insert(target, 1);
                    }
                }
            }
        })?;
    }

    // Replicate Index::within in ascending dot order on surviving claims.
    let mut first_refusal = None::<Refusal>;
    let _ = wire::stream_snapshot_spans(snapshot, |event| {
        if first_refusal.is_some() {
            return;
        }
        let RawEvent::Claim(_, claim) = event else {
            return;
        };
        let check = match claim {
            RawClaim::Message { to, .. } => {
                let count = if !multi_box {
                    single_box.map_or(1, |(_, count)| count)
                } else {
                    boxed.get(to).copied().unwrap_or(1)
                };
                Refusal::unless(Limit::MessagesPerBox, count, limits.max_messages_per_box)
                    .and(Refusal::unless(
                        Limit::TotalMessages,
                        messages,
                        limits.max_total_messages,
                    ))
                    .and(if boxes_over {
                        Err(Refusal::Limit {
                            limit: Limit::Boxes,
                            max: limits.max_boxes,
                        })
                    } else {
                        Ok(())
                    })
            }
            RawClaim::Tag { target, .. } => {
                if let Some(target) = target {
                    if is_closed(target) {
                        return;
                    }
                    let count = attached.get(&target).copied().unwrap_or(1);
                    Refusal::unless(
                        Limit::LabelsPerMessage,
                        count,
                        limits.max_labels_per_message,
                    )
                    .and_then(|()| {
                        Refusal::unless(
                            Limit::TotalLabels,
                            surviving_labels,
                            limits.max_total_labels,
                        )
                    })
                } else {
                    Refusal::unless(
                        Limit::TotalLabels,
                        surviving_labels,
                        limits.max_total_labels,
                    )
                }
            }
            RawClaim::Read { .. } => {
                Refusal::unless(Limit::ReadMarks, reads, limits.max_read_marks)
            }
            RawClaim::Withheld => Ok(()),
        };
        if let Err(refusal) = check {
            first_refusal = Some(refusal);
        }
    })?;
    if let Some(refusal) = first_refusal {
        return Err(refusal.into());
    }
    if closed_any {
        return Err(DecodeError::NotCanonical("snapshot labels a retired message").into());
    }
    Ok(())
}

/// Takes a change through the closure rule and into the index, or refuses and leaves no trace.
/// The index holds what is returned, so commit it.
fn settle<'a>(
    index: &mut Index,
    limits: &Limits,
    mut preview: Staged<'a>,
) -> Result<Settled<'a>, Refusal> {
    close(index, &mut preview);
    let settled = preview.ready().map_err(causal::refused)?;
    index.apply(&settled, limits)?;
    Ok(settled)
}

/// Drops labels whose message is gone.
///
/// Being a closure (it only removes, and removing more never revives), it commutes with
/// the join: each replica derives the same removals without being told.
fn close(index: &Index, change: &mut Preview<'_>) {
    let dead = |dot: Dot| match change.standing(dot) {
        Standing::Unseen => false,
        Standing::Live(sealed) => sealed.message().is_none(),
        Standing::Gone => true,
    };
    let stillborn = change
        .added()
        .filter(|(_, sealed)| target(sealed).is_some_and(dead))
        .map(|(dot, _)| dot);
    // Only a dot that this change removes or learns of can have just died.
    let removed = change.removed().map(|(dot, _)| dot);
    let learned = change.learned().runs().flat_map(|run| {
        let labeled = index.attached.range(run.first()..=run.last());
        labeled.map(|(&dot, _)| dot)
    });
    let orphaned = removed
        .chain(learned)
        .filter(|&dot| dead(dot))
        .filter_map(|dot| index.attached.get(&dot))
        .flat_map(Set::iter)
        .copied();
    let doomed: Vec<Dot> = stillborn.chain(orphaned).collect();
    for dot in doomed {
        let _ = change.retire(dot);
    }
}

/// The latest stamp of any message among these records.
fn latest_stamp<'a>(records: impl Iterator<Item = (Dot, &'a Arc<Sealed>)>) -> Kairos {
    let stamps = records.filter_map(|(_, sealed)| Some(sealed.message()?.stamp));
    stamps.fold(dawn(), Kairos::max)
}

fn absorbed(settled: &Settled<'_>) -> Absorbed {
    let mut arrived = Vec::new();
    let mut retired = Vec::new();
    let mut mailboxes = Vec::new();
    let mut topics = Vec::new();
    let mut readers = Vec::new();
    let mut note = |record: &Record| match record {
        Record::Message(message) => {
            mailboxes.push(message.to.clone());
            topics.push(message.topic.clone());
        }
        Record::Tag(tag) => {
            if let Subject::Topic(topic) = &tag.subject {
                topics.push(topic.clone());
            }
        }
        Record::Read(mark) => {
            mailboxes.push(mark.mailbox.clone());
            readers.push(mark.reader.clone());
        }
    };
    for (dot, sealed) in settled.added() {
        if sealed.message().is_some() {
            arrived.push(MessageId(dot));
        }
        note(sealed.record());
    }
    for (dot, sealed) in settled.removed() {
        if sealed.message().is_some() {
            retired.push(MessageId(dot));
        }
        note(sealed.record());
    }
    mailboxes.sort_unstable();
    mailboxes.dedup();
    topics.sort_unstable();
    topics.dedup();
    readers.sort_unstable();
    readers.dedup();
    Absorbed {
        arrived,
        retired,
        mailboxes,
        topics,
        readers,
    }
}

/// The message a label depends on.
fn target(sealed: &Sealed) -> Option<Dot> {
    match sealed.record() {
        Record::Tag(tag) => match &tag.subject {
            Subject::Message(id) => Some(id.dot()),
            Subject::Thread(_) | Subject::Topic(_) => None,
        },
        Record::Message(_) | Record::Read(_) => None,
    }
}
