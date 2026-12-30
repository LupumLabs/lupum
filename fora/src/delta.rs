//! The one unit of change.

use alloc::collections::BTreeMap;
use alloc::sync::Arc;
use alloc::vec::Vec;
use core::num::NonZeroUsize;

use minerva::kairos::Kairos;
use minerva::metis::Dot;
use rhapsody::domain::{Atom, Change, DotRuns, Run, Told};

use crate::causal;
use crate::id::{BoardId, MessageId};
use crate::limits::{Limits, Refusal};
use crate::name::{Address, Label};
use crate::record::{Message, Record, Sealed, Subject};
use crate::wire;

/// What a delta says about a dot that is still live.
pub(crate) type Claim = Told<Arc<Sealed>>;

/// The record a claim carries.
pub(crate) fn sealed(claim: &Claim) -> Option<&Sealed> {
    match claim {
        Told::Live(sealed) => Some(sealed),
        Told::Withheld(_) => None,
    }
}

/// The stamp before every other.
pub(crate) fn dawn() -> Kairos {
    Kairos::new(0, 0, 0, 0u16)
}

/// A set of causal claims: which dots are live and which spans have been seen and retired.
///
/// Absorbing deltas in any order, grouping, or multiplicity yields the same board. Whatever a station
/// says comes from [`Saving::done`](crate::Saving::done) or [`Saved::owed`](crate::Saved::owed), so it
/// is on disk and ready to ship.
#[derive(Clone, Debug, Eq, PartialEq)]
#[must_use = "ship this delta, or a peer hears of it only from an answer"]
pub struct Delta {
    pub(crate) board_id: BoardId,
    pub(crate) change: Change<Arc<Sealed>>,
    /// No message spoken for was stamped later. A removed one leaves no stamp, yet whoever
    /// learns of it must still stamp past it.
    pub(crate) horizon: Kairos,
}

impl Delta {
    /// An empty delta scoped to `board_id`.
    pub fn empty(board_id: BoardId) -> Self {
        Self::new(board_id, Change::default())
    }

    /// The board this delta belongs to.
    #[must_use]
    pub const fn board_id(&self) -> BoardId {
        self.board_id
    }

    /// Bounds the messages carried. Raise the horizon with [`under`](Self::under) for others.
    pub(crate) fn new(board_id: BoardId, change: Change<Arc<Sealed>>) -> Self {
        let claims = change.told().values();
        let horizon = claims
            .filter_map(|claim| Some(sealed(claim)?.message()?.stamp))
            .fold(dawn(), Kairos::max);
        Self {
            board_id,
            change,
            horizon,
        }
    }

    /// Takes claims apart from the spans they lie within.
    pub(crate) fn from_parts(
        board_id: BoardId,
        spans: DotRuns,
        claims: BTreeMap<Dot, Claim>,
    ) -> Self {
        // Both come out of this crate, so no bytes can make this false.
        let change = Change::from_parts(spans, claims);
        Self::new(board_id, change.expect("the spans hold every claim"))
    }

    /// Raises the horizon to at least `horizon`.
    pub(crate) fn under(mut self, horizon: Kairos) -> Self {
        self.horizon = self.horizon.max(horizon);
        self
    }

    /// The latest of `station`'s writes this delta speaks for or refers to.
    pub(crate) fn latest_named(&self, station: u32) -> Option<Dot> {
        let referred = |claim| sealed(claim)?.record().latest_named(station);
        let claims = self.change.told().values();
        claims
            .filter_map(referred)
            .chain(self.change.spans().latest(station))
            .max()
    }

    /// Combines `parts` into a single delta. When the joined delta is admitted on a board that
    /// would admit every part, absorbing it produces the exact same state as absorbing each part
    /// individually.
    ///
    /// Useful for shipping the news of several saves together: writes pack into shared frames, and any
    /// number of adjacent removals collapse into a few bytes. Peers accept or refuse each decoded
    /// frame atomically, so use [`atoms`](Self::atoms) to salvage a refused delta. Do **not** join
    /// what was salvaged: `Delta::join` itself can succeed while absorbing the joined delta returns
    /// [`Refusal::Conflict`] (if an earlier atom's retirement must close a label before a later atom is
    /// weighed).
    ///
    /// # Errors
    ///
    /// Returns [`Refusal::WrongBoard`] if any part carries a different [`BoardId`] than `board_id`,
    /// or [`Refusal::Conflict`] if two parts carry different records under the same dot and no
    /// part retires it.
    pub fn join(board_id: BoardId, parts: impl IntoIterator<Item = Self>) -> Result<Self, Refusal> {
        causal::join(board_id, parts.into_iter().collect())
    }

    /// Whether the delta says nothing, as after an operation that changed nothing.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.change.is_empty()
    }

    /// Encodes the delta as frames of at most [`Limits::max_frame_bytes`].
    ///
    /// Each frame is a delta by itself: peers absorb them in any order, and a lost one is
    /// repaired by the next beacon. Send them all, since dropping the tail every round would
    /// starve it, or send a few each round by [`frames_from`](Self::frames_from). Send an answer to
    /// a beacon in another order each time, as said there. An empty delta yields no frames.
    ///
    /// Pass the limits of the board that made the delta: a record never splits, so one admitted
    /// under larger limits can exceed a smaller frame.
    #[must_use]
    pub fn frames(&self, limits: &Limits) -> Vec<Vec<u8>> {
        wire::encode_delta(self, limits.max_frame_bytes)
    }

    /// Encodes at most `most` of the [`frames`](Self::frames), for a host that sends only so many a
    /// round.
    ///
    /// They start at the dot `from`, and wrap round to what lies before it, but a delta that fits one
    /// frame comes whole. With them comes the dot to start at next time, or `None` if they say the
    /// whole delta. Keep it for each peer, and pass it with whatever that peer is
    /// [owed](crate::Saved::owed) next, even if that has changed. Any dot will do to begin with, also
    /// after a restart. `None` is the first of all. The first of this station's own is better, which is
    /// the [`dot`](crate::MessageId::dot) of its first [`MessageId`](crate::MessageId::new): several peers
    /// may answer the same beacon, and should not all begin alike.
    ///
    /// Whatever stays owed then arrives within one turn through the dots, and what is lost comes
    /// again a turn later. How many rounds a turn takes can change on the way: news moves the ranges
    /// that the peer's beacon sums up, and the next answer repeats what lies in one with a difference.
    /// For a delta that stays the same, rounds from `None` say its [`frames`](Self::frames) in order.
    ///
    /// Send the frames of each round in another order, such as a random one. A full socket or a rate
    /// limit loses the same part of every burst. In one order that could be the same frames each turn,
    /// and they would never arrive.
    ///
    /// Do not send the first few [`frames`](Self::frames) every round instead. A beacon does not always
    /// tell which record differs, so those can repeat what the peer knows and never reach the news.
    #[must_use]
    pub fn frames_from(
        &self,
        from: Option<Dot>,
        most: NonZeroUsize,
        limits: &Limits,
    ) -> (Vec<Vec<u8>>, Option<Dot>) {
        wire::encode_window(self, from, most.get(), limits.max_frame_bytes)
    }

    /// Splits this delta into its smallest independent claims in ascending dot order.
    ///
    /// When [`Station::absorb`](crate::Station::absorb) refuses a multi-record delta, iterating
    /// `atoms()` lets the host admit everything that still fits so one full mailbox or oversized
    /// message does not block unrelated updates. Refused atoms will be re-offered on the next
    /// beacon.
    ///
    /// Do **not** salvage atoms after [`Refusal::Unminted`]: admitting other atoms would let a
    /// rolled-back station continue minting identities that peers already hold.
    ///
    /// Caveats when salvaging atom by atom:
    ///
    /// - Under [`Refusal::Ahead`], retirements are still refused because they carry the delta's
    ///   horizon.
    /// - Any refused write leaves a gap, which costs one of [`Limits::max_gaps`] until the
    ///   refused write fits or is retired.
    /// - A replacement read mark, or the end of mail that it leaves out, may be refused while the
    ///   retirement of the prior mark succeeds, causing messages to appear unread until it fits.
    pub fn atoms(&self) -> impl Iterator<Item = Self> + '_ {
        let board_id = self.board_id;
        self.change.atoms().map(move |atom| {
            let said = Self::new(board_id, atom.into());
            match atom {
                Atom::Gone(_) => said.under(self.horizon),
                Atom::Live(..) | Atom::Withheld(..) => said,
            }
        })
    }

    /// Live messages carried by this delta, in ascending dot order.
    pub fn messages(&self) -> impl Iterator<Item = (MessageId, &Message)> + '_ {
        self.change
            .told()
            .iter()
            .filter_map(|(&dot, claim)| Some((MessageId(dot), sealed(claim)?.message()?)))
    }

    /// Live labels carried by this delta as `(dot, owner, subject, label)`, in ascending dot order.
    pub fn labels(&self) -> impl Iterator<Item = (Dot, &Address, &Subject, &Label)> + '_ {
        self.change
            .told()
            .iter()
            .filter_map(|(&dot, claim)| match sealed(claim)?.record() {
                Record::Tag(tag) => Some((dot, &tag.owner, &tag.subject, &tag.label)),
                Record::Message(_) | Record::Read(_) => None,
            })
    }

    /// Live read marks carried by this delta as `(dot, reader, mailbox)`, in ascending dot order.
    pub fn read_marks(&self) -> impl Iterator<Item = (Dot, &Address, &Address)> + '_ {
        self.change
            .told()
            .iter()
            .filter_map(|(&dot, claim)| match sealed(claim)?.record() {
                Record::Read(mark) => Some((dot, &mark.reader, &mark.mailbox)),
                Record::Message(_) | Record::Tag(_) => None,
            })
    }

    /// Dots carried as withheld claims (fingerprint only) by this delta, in ascending dot order.
    pub fn withheld_dots(&self) -> impl Iterator<Item = Dot> + '_ {
        self.change
            .told()
            .iter()
            .filter_map(|(&dot, claim)| matches!(claim, Told::Withheld(_)).then_some(dot))
    }

    /// Retired dot runs carried by this delta, in ascending dot order.
    pub fn retired_runs(&self) -> impl Iterator<Item = Run> + '_ {
        self.change.atoms().filter_map(|atom| match atom {
            Atom::Gone(run) => Some(run),
            Atom::Live(..) | Atom::Withheld(..) => None,
        })
    }

    /// The delta less what it withholds. That changed no board that absorbed the delta, but it
    /// would clash with another write that has since arrived under the same identity.
    pub(crate) fn told(self) -> Self {
        Self {
            change: self.change.without_withheld(),
            ..self
        }
    }
}
