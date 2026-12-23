//! The replicated state and every read over it.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::sync::Arc;
use alloc::vec::Vec;
use core::iter;
use core::ops::Bound;

use minerva::kairos::Kairos;
use minerva::metis::{Dot, DotSet};
use thiserror::Error;

use crate::beacon::Beacon;
use crate::causal::{Causal, Change};
use crate::delta::{Delta, dawn};
use crate::id::{Cursor, MessageId, Position, ThreadId};
use crate::index::{Bearers, Index, Posting, thread_of};
use crate::limits::{Limits, LimitsError, Refusal};
use crate::name::{Address, Label, Topic};
use crate::query::{Entry, Order, Page, Query};
use crate::record::{Message, Record, Sealed, Subject};
use crate::runs::Runs;
use crate::wire::{self, DecodeError};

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

/// Read-only view of all live messages, labels, read marks, and causal history.
///
/// Only a [`Station`](crate::Station) can mutate a board. A read-only tool can restore a snapshot
/// directly into a `Board` without writer authority, though if a [`Journal`](crate::Journal) exists
/// alongside the snapshot, [`Board::restore`] will miss journaled updates. Use
/// [`Glance`](crate::Glance) to inspect a snapshot and journal together.
///
/// `PartialEq` compares `limits` and [`horizon`](Self::horizon) in addition to state, so two
/// converged boards can still compare unequal under `==`. Two boards agree when neither
/// [owes](Self::owed) the other anything.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Board {
    limits: Limits,
    causal: Causal,
    index: Index,
    /// No message seen was stamped later; every later local stamp is.
    horizon: Kairos,
}

impl Board {
    pub(crate) fn new(limits: Limits) -> Result<Self, LimitsError> {
        limits.check()?;
        Ok(Self {
            limits,
            causal: Causal::default(),
            index: Index::default(),
            horizon: dawn(),
        })
    }

    /// Restores a board written by [`snapshot`](Self::snapshot).
    ///
    /// # Errors
    ///
    /// [`RestoreError`] when the bytes are not a whole snapshot or do not fit `limits`.
    pub fn restore(limits: Limits, snapshot: &[u8]) -> Result<Self, RestoreError> {
        let mut board = Self::new(limits)?;
        let whole = wire::decode_snapshot(snapshot)?;
        let _ = board.settle(&whole)?;
        if board.causal.live().len() != whole.claims.len() {
            return Err(DecodeError::NotCanonical("snapshot labels a retired message").into());
        }
        Ok(board)
    }

    /// Serializes the entire board into one canonical byte buffer terminated by a zero sentinel and
    /// a 64-bit integrity fingerprint.
    ///
    /// Any truncation or single-word modification is caught deterministically on decode, and
    /// multi-word accidental corruption is caught with high probability (a 64-bit fingerprint, not
    /// cryptographic authentication).
    ///
    /// Total snapshot size is not bounded by [`Limits::max_frame_bytes`], though each encoded
    /// record plus framing overhead must still fit within `max_frame_bytes` when restored.
    #[must_use]
    pub fn snapshot(&self) -> Vec<u8> {
        wire::encode_snapshot(&self.causal.whole().under(self.horizon))
    }

    /// The ceilings in force.
    #[must_use]
    pub const fn limits(&self) -> &Limits {
        &self.limits
    }

    /// Every identity seen, live or retired. Keep a clone for [`Query::unseen_by`].
    #[must_use]
    pub const fn seen(&self) -> &DotSet {
        self.causal.seen()
    }

    /// The latest stamp known here, from retired messages too. No message seen was stamped later.
    ///
    /// It can be the newest message's own stamp, and [`Query::until`] leaves out what bears the
    /// stamp it is given.
    #[must_use]
    pub const fn horizon(&self) -> Kairos {
        self.horizon
    }

    // Reads.

    /// The live message named `id`.
    #[must_use]
    pub fn message(&self, id: MessageId) -> Option<&Message> {
        self.causal.live().get(&id.dot())?.message()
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

    /// Mailboxes holding a live message, with their sizes.
    pub fn mailboxes(&self) -> impl Iterator<Item = (&Address, usize)> {
        self.index
            .mailboxes
            .iter()
            .map(|(to, held)| (to, held.len()))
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
            .iter()
            .filter(move |((by, _), bearers)| by == owner && bearers.contains_key(subject))
            .map(|((_, label), _)| label)
    }

    /// Enumerates every active label as `(owner, subject, label)`, matching the arguments of
    /// [`Station::unlabel`](crate::Station::unlabel).
    ///
    /// Thread and topic labels outlive the messages they cover. A label matching no live messages
    /// locally may simply have arrived before its messages, and removing it removes it on all
    /// replicas.
    pub fn tagged_subjects(&self) -> impl Iterator<Item = (&Address, &Subject, &Label)> {
        self.index
            .labels
            .iter()
            .flat_map(|((owner, label), bearers)| {
                bearers.keys().map(move |subject| (owner, subject, label))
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
            .keys()
            .map(|(reader, mailbox)| (reader, mailbox))
    }

    /// Total live read-mark count as measured against [`Limits::max_read_marks`]. Concurrent marks
    /// from two stations count separately until replaced by the reader's next mark.
    #[must_use]
    pub const fn read_mark_count(&self) -> usize {
        self.index.read_count
    }

    /// Counts unread messages for `reader` in `mailbox`. To inspect a snapshot without restoring a
    /// full board, see [`Unread::peek`](crate::Unread::peek) or [`Glance`](crate::Glance).
    #[must_use]
    pub fn unread(&self, reader: &Address, mailbox: &Address) -> usize {
        self.unread_dots(reader, mailbox).count()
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
            .flatten()
            .map(|at| at.id.dot())
            .filter(move |&dot| !read.iter().any(|runs| runs.contains(dot)))
    }

    /// The read marks in force. Their union is what has been read.
    pub(crate) fn read_sets(&self, reader: &Address, mailbox: &Address) -> Vec<&Runs> {
        self.read_marks(reader, mailbox)
            .filter_map(|dot| match self.causal.live().get(&dot)?.record() {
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
        let key = (reader.clone(), mailbox.clone());
        self.index.reads.get(&key).into_iter().flatten().copied()
    }

    /// The dots supporting one label on one subject.
    pub(crate) fn supports(
        &self,
        owner: &Address,
        subject: &Subject,
        label: &Label,
    ) -> Option<&BTreeSet<Dot>> {
        self.bearers(owner, label)?.get(subject)
    }

    fn bearers(&self, owner: &Address, label: &Label) -> Option<&Bearers> {
        self.index.labels.get(&(owner.clone(), label.clone()))
    }

    /// Lists the messages matching `query`, a page at a time.
    ///
    /// Scans the shortest applicable posting, so work is bounded by the smallest of the named
    /// mailbox, sender, topic, or thread.
    #[must_use]
    pub fn query(&self, query: &Query) -> Page<'_> {
        let labels: Vec<_> = query
            .labels
            .iter()
            .map(|filter| (self.bearers(&filter.owner, &filter.label), filter.borne))
            .collect();
        let mut read_sets = BTreeMap::new();
        let mut matches = self
            .scan(query)
            .filter_map(|at| {
                let message = self.message(at.id)?;
                Some(Entry { id: at.id, message })
            })
            .filter(|entry| Self::admits(query, *entry))
            .filter(|entry| {
                let borne = |bearers: &Bearers| {
                    bearers.contains_key(&Subject::Message(entry.id))
                        || bearers.contains_key(&Subject::Thread(entry.thread()))
                        || bearers.contains_key(&Subject::Topic(entry.message.topic.clone()))
                };
                labels
                    .iter()
                    .all(|(bearers, wanted)| bearers.is_some_and(borne) == *wanted)
            })
            .filter(|entry| {
                query.reader.as_ref().is_none_or(|(reader, wanted)| {
                    let mailbox = &entry.message.to;
                    let sets = read_sets
                        .entry(mailbox)
                        .or_insert_with(|| self.read_sets(reader, mailbox));
                    sets.iter().any(|runs| runs.contains(entry.id.dot())) == *wanted
                })
            });
        let entries: Vec<_> = matches.by_ref().take(query.limit.get()).collect();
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

    /// Positions in the query's window and order, from the shortest applicable posting.
    fn scan(&self, query: &Query) -> impl Iterator<Item = Position> {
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

        // No message sits at a floor, so every bound can be exclusive.
        let floor = |stamp: Option<Kairos>| stamp.map(Position::floor_of);
        let after = |order| query.after.filter(|_| query.order == order).map(|at| at.0);
        let low = floor(query.since).max(after(Order::Ascending));
        let high = [floor(query.until), after(Order::Descending)];
        let high = high.into_iter().flatten().min();
        // `BTreeSet::range` panics on a reversed window.
        let window = shortest.filter(|_| low.zip(high).is_none_or(|(low, high)| low < high));
        let bound = |at: Option<Position>| at.map_or(Bound::Unbounded, Bound::Excluded);
        let mut range = window.map(|posting| posting.range((bound(low), bound(high))));
        let order = query.order;
        iter::from_fn(move || {
            let range = range.as_mut()?;
            match order {
                Order::Ascending => range.next(),
                Order::Descending => range.next_back(),
            }
            .copied()
        })
    }

    // Anti-entropy.

    /// Summarizes this board so a peer can compute what is missing via [`owed`](Self::owed).
    ///
    /// Always fits within [`Limits::max_frame_bytes`]: if gap exceptions would overflow a frame,
    /// the beacon falls back to gap-free floors plus a whole-beacon fingerprint, causing peers to
    /// resend slightly more than strictly necessary only when boards differ.
    #[must_use]
    pub fn beacon(&self) -> Beacon {
        let beacon = self.causal.beacon();
        let fits = |len| len <= self.limits.max_frame_bytes;
        if wire::beacon_len(&beacon).is_some_and(fits) {
            beacon
        } else {
            self.causal.crowded_beacon()
        }
    }

    /// Computes everything the beacon's sender needs to reach at least this board's state.
    ///
    /// Absorbing every frame of the returned delta repairs any loss in a single round trip. Returns
    /// an empty delta when both boards already agree.
    ///
    /// Persist this station's local writes before sending the reply: `owed` may include local
    /// writes that have not yet been published, and losing them in a crash would risk re-minting
    /// their identities.
    pub fn owed(&self, peer: &Beacon) -> Delta {
        let owed = self.causal.owed(peer);
        if owed.is_empty() {
            return owed;
        }
        owed.under(self.horizon)
    }

    /// Reports whether the beacon's sender may hold state that this board lacks.
    ///
    /// When `true`, send this board's own beacon back after transmitting any owed frames. Hosts
    /// should pace beacon replies: two boards that each refuse part of the other would otherwise
    /// exchange beacons continuously.
    #[must_use]
    pub fn lags(&self, peer: &Beacon) -> bool {
        self.causal.lags(peer)
    }

    // The one write.

    /// Joins `delta` into the board, or refuses and changes nothing.
    ///
    /// Whether a record is admitted never depends on what else is held, ceilings and conflicts
    /// aside; otherwise delivery order would show.
    pub(crate) fn settle(&mut self, delta: &Delta) -> Result<Settled, Refusal> {
        let mut change = self.causal.weigh(delta, &self.limits)?;
        self.close(&mut change, delta);
        self.index.apply(&change, &self.limits)?;
        let stamp = |sealed: &Arc<Sealed>| Some(sealed.message()?.stamp);
        let settled = Settled {
            added: messages(&change.add),
            dropped: messages(&change.drop),
            newest_dropped: change
                .drop
                .values()
                .filter_map(stamp)
                .fold(dawn(), Kairos::max),
            removed: change.drop.keys().copied().collect(),
        };
        self.causal.commit(change);
        self.horizon = self.horizon.max(delta.horizon);
        Ok(settled)
    }

    /// Drops labels whose message is gone.
    ///
    /// Being a closure (it only removes, and removing more never revives), it commutes with
    /// the join: each replica derives the same removals without being told.
    fn close(&self, change: &mut Change, delta: &Delta) {
        let live = self.causal.live();
        let is_live = |change: &Change, dot: &Dot| {
            let held = change
                .add
                .get(dot)
                .or_else(|| live.get(dot).filter(|_| !change.drop.contains_key(dot)));
            held.is_some_and(|sealed| sealed.message().is_some())
        };
        let is_seen = |change: &Change, dot| change.news.contains(dot) || self.seen().contains(dot);
        let dead = |change: &Change, dot: &Dot| is_seen(change, *dot) && !is_live(change, dot);

        let stillborn: Vec<Dot> = change
            .add
            .iter()
            .filter(|(_, sealed)| target(sealed).is_some_and(|dot| dead(change, &dot)))
            .map(|(&dot, _)| dot)
            .collect();
        for dot in stillborn {
            let _ = change.add.remove(&dot);
        }
        // Only a dot this delta speaks for can have just died.
        let orphaned: Vec<Dot> = delta
            .spans
            .as_slice()
            .iter()
            .flat_map(|run| self.index.attached.range(run.range()))
            .filter(|(dot, _)| dead(change, dot))
            .flat_map(|(_, labels)| labels.iter().copied())
            .collect();
        for dot in orphaned {
            if let Some(sealed) = live.get(&dot) {
                let _ = change.drop.insert(dot, Arc::clone(sealed));
            }
        }
    }

    /// The latest of `station`'s writes any record here refers to.
    pub(crate) fn latest_named(&self, station: u32) -> Option<Dot> {
        let records = self.causal.live().values();
        records
            .filter_map(|sealed| sealed.record().latest_named(station))
            .max()
    }

    pub(crate) fn is_live(&self, dot: Dot) -> bool {
        self.causal.live().contains_key(&dot)
    }

    pub(crate) fn has_thread(&self, thread: ThreadId) -> bool {
        self.index.threads.contains_key(&thread)
    }
}

/// What one settlement changed.
pub(crate) struct Settled {
    pub(crate) added: Vec<MessageId>,
    pub(crate) dropped: Vec<MessageId>,
    /// The latest stamp among `dropped`.
    pub(crate) newest_dropped: Kairos,
    /// Every dot removed, labels and read marks included.
    pub(crate) removed: Vec<Dot>,
}

fn messages(records: &BTreeMap<Dot, Arc<Sealed>>) -> Vec<MessageId> {
    records
        .iter()
        .filter(|(_, sealed)| sealed.message().is_some())
        .map(|(&dot, _)| MessageId(dot))
        .collect()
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
