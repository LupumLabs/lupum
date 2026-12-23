//! The one unit of change.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::sync::Arc;
use alloc::vec::Vec;
use core::iter;

use minerva::kairos::Kairos;
use minerva::metis::Dot;

use crate::causal;
use crate::limits::{Limits, Refusal};
use crate::record::{Print, Sealed};
use crate::runs::{Run, Runs};
use crate::wire;

/// What a delta says about a dot that is still live.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Claim {
    /// Live, with its record.
    Live(Arc<Sealed>),
    /// Live, but the receiver said it has the record. Tells a receiver that lacks it nothing.
    Withheld(Print),
}

impl Claim {
    pub(crate) fn print(&self) -> Print {
        match self {
            Self::Live(sealed) => sealed.print(),
            Self::Withheld(print) => *print,
        }
    }

    fn sealed(&self) -> Option<&Sealed> {
        match self {
            Self::Live(sealed) => Some(sealed),
            Self::Withheld(_) => None,
        }
    }

    pub(crate) fn encoded_len(&self) -> usize {
        match self {
            Self::Live(sealed) => sealed.encoded_len(),
            Self::Withheld(_) => wire::WITHHELD_LEN,
        }
    }
}

/// The stamp before every other.
pub(crate) fn dawn() -> Kairos {
    Kairos::new(0, 0, 0, 0u16)
}

/// A set of causal claims: which dots are live and which spans have been seen and retired.
///
/// Absorbing deltas in any order, grouping, or multiplicity yields the same board. Always persist a
/// delta (or the resulting snapshot) before publishing its frames; otherwise a crash can re-mint
/// the same identity.
#[derive(Clone, Debug, Eq, PartialEq)]
#[must_use = "save this delta, then ship it"]
pub struct Delta {
    /// Every dot spoken for.
    pub(crate) spans: Runs,
    /// The live ones. Keys lie within `spans`.
    pub(crate) claims: BTreeMap<Dot, Claim>,
    /// No message spoken for was stamped later. A removed one leaves no stamp, yet whoever
    /// learns of it must still stamp past it.
    pub(crate) horizon: Kairos,
}

impl Default for Delta {
    fn default() -> Self {
        Self::new(Runs::new(), BTreeMap::new())
    }
}

impl Delta {
    /// Bounds the messages carried. Raise the horizon with [`under`](Self::under) for others.
    pub(crate) fn new(spans: Runs, claims: BTreeMap<Dot, Claim>) -> Self {
        let horizon = claims
            .values()
            .filter_map(|claim| Some(claim.sealed()?.message()?.stamp))
            .fold(dawn(), Kairos::max);
        Self {
            spans,
            claims,
            horizon,
        }
    }

    /// Raises the horizon to at least `horizon`.
    pub(crate) fn under(mut self, horizon: Kairos) -> Self {
        self.horizon = self.horizon.max(horizon);
        self
    }

    /// The latest of `station`'s writes this delta speaks for or refers to.
    pub(crate) fn latest_named(&self, station: u32) -> Option<Dot> {
        let referred = |claim: &Claim| claim.sealed()?.record().latest_named(station);
        self.claims
            .values()
            .filter_map(referred)
            .chain(self.spans.latest_of(station))
            .max()
    }

    /// Says `live` was written and `gone` was removed.
    pub(crate) fn of(
        live: Option<(Dot, Arc<Sealed>)>,
        gone: impl IntoIterator<Item = Dot>,
    ) -> Self {
        let claims: BTreeMap<_, _> = live
            .into_iter()
            .map(|(dot, sealed)| (dot, Claim::Live(sealed)))
            .collect();
        let gone: BTreeSet<_> = gone.into_iter().collect();
        let spans = Runs::from_ascending(claims.keys().copied()).union(&Runs::from_ascending(gone));
        Self::new(spans, claims)
    }

    /// Combines `parts` into a single delta. When the joined delta is admitted on a board that
    /// would admit every part, absorbing it produces the exact same state as absorbing each part
    /// individually.
    ///
    /// Useful for batching a station's own writes to persist and ship together: writes pack into
    /// shared frames, and any number of adjacent removals collapse into a few bytes. Peers accept
    /// or refuse each decoded frame atomically (a multi-frame batch may arrive frame by frame over
    /// the network, whereas [`Journal::entry`](crate::Journal::entry) recovers the joined batch
    /// atomically), so use [`atoms`](Self::atoms) to salvage a refused delta. Do **not** join
    /// salvaged peer atoms before journaling: `Delta::join` itself can succeed while absorbing or
    /// replaying the joined delta returns [`Refusal::Conflict`] (if an earlier atom's retirement
    /// must close a label before a later atom is weighed); journal salvaged atoms separately in
    /// absorption order.
    ///
    /// # Errors
    ///
    /// Returns [`Refusal::Conflict`] if two parts carry different records under the same dot and no
    /// part retires it.
    pub fn join(parts: impl IntoIterator<Item = Self>) -> Result<Self, Refusal> {
        causal::join(parts.into_iter().collect())
    }

    /// The dots spoken for and not live.
    pub(crate) fn removed(&self) -> Runs {
        self.spans.without(self.claims.keys().copied())
    }

    /// Whether the delta says nothing, as after an operation that changed nothing.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.spans.is_empty()
    }

    /// Encodes the delta as frames of at most [`Limits::max_frame_bytes`].
    ///
    /// Each frame is a delta by itself: peers absorb them in any order, and a lost one is
    /// repaired by the next beacon. Send them all, since dropping the tail every round would
    /// starve it. An empty delta yields no frames.
    ///
    /// Pass the limits of the board that made the delta: a record never splits, so one admitted
    /// under larger limits can exceed a smaller frame.
    #[must_use]
    pub fn frames(&self, limits: &Limits) -> Vec<Vec<u8>> {
        wire::encode_delta(self, limits.max_frame_bytes)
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
    /// - Any refused write leaves a gap; later writes from that station count against
    ///   [`Limits::max_context_exceptions`] until the refused write fits or is retired.
    /// - A replacement read mark may be refused while the retirement of the prior mark succeeds,
    ///   causing messages to appear unread until the new mark fits.
    pub fn atoms(&self) -> impl Iterator<Item = Self> + '_ {
        let mut gone = self.removed().as_slice().to_vec().into_iter().peekable();
        let mut live = self.claims.iter().peekable();
        iter::from_fn(move || {
            let is_next = |run: &Run| live.peek().is_none_or(|(dot, _)| run.first() < **dot);
            if let Some(run) = gone.next_if(is_next) {
                let atom = Self::new(Runs::from_run(run), BTreeMap::new());
                return Some(atom.under(self.horizon));
            }
            let (&dot, claim) = live.next()?;
            let claims = BTreeMap::from([(dot, claim.clone())]);
            Some(Self::new(Runs::from_ascending([dot]), claims))
        })
    }

    /// The delta less what it withholds. That changed no board that absorbed the delta, but it
    /// would clash with another write that has since arrived under the same identity.
    pub(crate) fn told(mut self) -> Self {
        let withheld = |claim: &Claim| matches!(claim, Claim::Withheld(_));
        let claims = self.claims.iter();
        let untold = claims.filter_map(|(&dot, claim)| withheld(claim).then_some(dot));
        self.spans = self.spans.without(untold);
        self.claims.retain(|_, claim| !withheld(claim));
        self
    }

    pub(crate) fn withholds(&self) -> bool {
        self.claims
            .values()
            .any(|claim| matches!(claim, Claim::Withheld(_)))
    }
}
