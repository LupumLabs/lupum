//! Replicated plain text: the replica, and the changes, claims and snapshots that it exchanges.

mod anchor;
pub mod coords;
mod error;
pub(crate) mod run;
mod snapshot;
pub(crate) mod sync;

use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;
use core::num::NonZeroU32;
use core::ops::Range;

use minerva::metis::Dot;

use run::InsertionRun;
use sync::Admission;

use crate::Writer;

pub use anchor::{Anchor, Bias};
pub use error::TextError;
pub use snapshot::Snapshot;
pub use sync::{Change, Claim};

/// One sequential visible edit produced by [`Text::receive_delta`] or
/// [`DurableText::receive_delta`](crate::DurableText::receive_delta).
///
/// Applying each delta in order to the visible text as it stood before the
/// merge yields the exact visible text after the merge. Deletes are emitted
/// first in strictly descending offset order (keeping earlier offsets stable),
/// followed by inserts in strictly ascending final-offset order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TextDelta {
    /// Removes a half-open Unicode scalar range from the current visible text.
    Delete {
        /// Half-open scalar range in the text as it stands before this op.
        range: Range<usize>,
    },
    /// Inserts Unicode scalars at a scalar offset in the current visible text.
    Insert {
        /// Scalar offset in the text as it stands before this op.
        offset: usize,
        /// Inserted Unicode scalars.
        text: String,
    },
}

/// Caller-assigned identifier unique to one document generation.
///
/// Use a fresh identifier when starting a new causal history. It is routing
/// data and carries no authentication.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DocumentId(pub u128);

impl fmt::Display for DocumentId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

/// How many characters a text retains at most, tombstones of removed ones included.
///
/// Give the replicas of one document the same limits. One with lower limits
/// refuses what its peers admit, and stays behind for good, because no removal
/// makes room.
///
/// The default is 100,000 characters, and frames of up to 4.2 MB. A long-lived
/// document may need more:
///
/// ```
/// use rhapsode::text::TextLimits;
///
/// let limits = TextLimits::default().with_max_retained(500_000);
/// assert_eq!(limits.max_retained(), 500_000);
/// assert_eq!(TextLimits::MAX.max_retained(), 1_000_000);
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TextLimits {
    max_retained: usize,
}

/// 100,000 characters.
impl Default for TextLimits {
    fn default() -> Self {
        Self::MAX.with_max_retained(100_000)
    }
}

impl TextLimits {
    /// A million characters, the most that any text retains.
    // Below the capacity of Minerva's identity plane.
    pub const MAX: Self = Self {
        max_retained: 1_000_000,
    };

    /// These limits with another [`Self::max_retained`], or that of [`Self::MAX`]
    /// if it is less.
    #[must_use]
    pub const fn with_max_retained(mut self, max_retained: usize) -> Self {
        let most = Self::MAX.max_retained;
        self.max_retained = if max_retained < most {
            max_retained
        } else {
            most
        };
        self
    }

    /// The most characters and tombstones that a text retains.
    #[must_use]
    pub const fn max_retained(self) -> usize {
        self.max_retained
    }

    /// The length of the longest frame that these limits admit. Apply it before
    /// buffering an incoming frame.
    #[must_use]
    pub const fn max_bytes(self) -> usize {
        crate::wire::max_text_bytes(self.max_retained)
    }

    /// The length of the longest claim that these limits admit, never more than
    /// [`Self::max_bytes`].
    #[must_use]
    pub const fn max_claim_bytes(self) -> usize {
        crate::wire::max_claim_bytes(self.max_retained)
    }

    // A count past `usize` saturates, which leaves a lower bound.
    pub(crate) fn check(self, required: impl TryInto<usize>) -> Result<(), TextError> {
        let limit = self.max_retained;
        let required = required.try_into().unwrap_or(usize::MAX);
        if required <= limit {
            Ok(())
        } else {
            Err(TextError::LimitExceeded { limit, required })
        }
    }
}

/// Replicated plain text with an active writer. A successful edit is applied
/// before it returns.
#[derive(Debug)]
pub struct Text {
    pub(crate) writer: Writer,
    pub(crate) limits: TextLimits,
    pub(crate) snapshot: Snapshot,
}

impl AsRef<Snapshot> for Text {
    fn as_ref(&self) -> &Snapshot {
        &self.snapshot
    }
}

impl Text {
    /// Starts an empty replica under a station fresh for this document.
    #[must_use]
    pub fn new(document: DocumentId, writer: Writer, limits: TextLimits) -> Self {
        Self {
            writer,
            limits,
            snapshot: Snapshot::empty(document),
        }
    }

    /// Resumes a writer from its latest state, or joins that of a peer under a
    /// station fresh for this document.
    ///
    /// # Errors
    ///
    /// Refuses a snapshot over the writer's retained-state cap. The caller
    /// warrants that state for a reused station covers all its prior writes.
    pub fn restore(
        snapshot: Snapshot,
        writer: Writer,
        limits: TextLimits,
    ) -> Result<Self, TextError> {
        limits.check(snapshot.sequence().skeleton_len())?;
        Ok(Self {
            writer,
            limits,
            snapshot,
        })
    }

    /// Borrows the state to send, persist, or clone for a later restore.
    #[must_use]
    pub const fn snapshot(&self) -> &Snapshot {
        &self.snapshot
    }

    /// Consumes the active writer and returns its state.
    #[must_use]
    pub fn into_snapshot(self) -> Snapshot {
        self.snapshot
    }

    /// Builds a clean, zero-tombstone [`Snapshot`] of the current visible text
    /// under `next_document` and `seed_station`.
    ///
    /// Follow the freeze, drain/acknowledgement barrier, and shared-base
    /// cutover preconditions documented on [`Snapshot::compact_into`] before
    /// publishing the result to peers.
    ///
    /// # Errors
    ///
    /// Same refusals as [`Snapshot::compact_into`].
    pub fn compact_snapshot(
        &self,
        next_document: DocumentId,
        seed_station: u32,
        limits: TextLimits,
    ) -> Result<Snapshot, TextError> {
        self.snapshot
            .compact_into(next_document, seed_station, limits)
    }

    /// The document that this is a replica of.
    #[must_use]
    pub const fn document(&self) -> DocumentId {
        self.snapshot.document
    }

    /// The station that edits of this replica bear.
    #[must_use]
    pub const fn station(&self) -> u32 {
        self.writer.station()
    }

    /// The limits that every edit and received change is held to.
    #[must_use]
    pub const fn limits(&self) -> TextLimits {
        self.limits
    }

    /// The number of visible Unicode scalars.
    #[must_use]
    pub fn len(&self) -> usize {
        self.snapshot.sequence().order_len()
    }

    /// Whether there are any visible scalars.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Reads the visible text in document order through the visible position index.
    #[must_use]
    pub fn text(&self) -> String {
        let visible = self.snapshot.sequence().order_len();
        self.slice_range(0..visible)
    }

    /// Reads a half-open Unicode scalar range of the visible text.
    ///
    /// # Errors
    ///
    /// Refuses an out-of-bounds or inverted range with [`TextError::InvalidRange`].
    pub fn slice(&self, range: Range<usize>) -> Result<String, TextError> {
        check_range(self.len(), &range)?;
        Ok(self.slice_range(range))
    }

    /// Captures a sticky [`Anchor`] at a Unicode scalar offset (`0..=len`).
    ///
    /// # Errors
    ///
    /// Refuses an offset past [`Self::len`] with [`TextError::InvalidRange`].
    pub fn anchor_at(&self, offset: usize, bias: Bias) -> Result<Anchor, TextError> {
        self.snapshot.anchor_at(offset, bias)
    }

    /// Resolves a sticky [`Anchor`] to its current Unicode scalar offset.
    ///
    /// Returns `Ok(None)` when the anchor refers to an edit not yet received by
    /// this replica.
    ///
    /// # Errors
    ///
    /// Refuses an anchor from another document generation with
    /// [`TextError::DocumentMismatch`].
    pub fn resolve_anchor(&self, anchor: Anchor) -> Result<Option<usize>, TextError> {
        self.snapshot.resolve_anchor(anchor)
    }

    fn slice_range(&self, range: Range<usize>) -> String {
        if range.is_empty() {
            return String::new();
        }
        let mut out = String::with_capacity(range.len());
        out.extend(self.snapshot.visible_chars_in(range));
        out
    }

    /// Inserts at the given scalar offset. See [`Self::replace`] for errors.
    pub fn insert(&mut self, offset: usize, text: &str) -> Result<Change, TextError> {
        self.replace(offset..offset, text)
    }

    /// Deletes a scalar range. See [`Self::replace`] for errors.
    pub fn delete(&mut self, range: Range<usize>) -> Result<Change, TextError> {
        self.replace(range, "")
    }

    /// Replaces a half-open range in the current text in one operation.
    ///
    /// Offsets count Unicode scalars. Concurrent insertions survive removal
    /// of the dots currently present in the range. No normalization is applied.
    ///
    /// The edit is already applied here. Deliver the returned change to peers,
    /// or drop it and let them ask through [`Self::changes_since`].
    ///
    /// # Errors
    ///
    /// An invalid range or an exceeded limit leaves the replica unchanged.
    pub fn replace(&mut self, range: Range<usize>, replacement: &str) -> Result<Change, TextError> {
        let station = self.station();
        let snapshot = &mut self.snapshot;
        replace_snapshot(snapshot, station, self.limits, range, replacement)
    }

    /// Describes the held history. See [`Snapshot::claim`].
    #[must_use]
    pub fn claim(&self) -> Claim {
        self.snapshot.claim()
    }

    /// Computes every edit that a peer's claim lacks. See [`Snapshot::changes_since`].
    ///
    /// # Errors
    ///
    /// Refuses a claim for another document. [`TextError::WriterBehind`] indicates that the peer
    /// reports a counter past this local writer's history: if the claim is authentic, the local
    /// writer resumed from stale state and must stop editing until recovered from its latest
    /// authoritative state.
    pub fn changes_since(&self, claim: &Claim) -> Result<Change, TextError> {
        if claim.document() == self.snapshot.document() {
            let station = self.station();
            self.snapshot
                .check_writer(station, claim.held_by(station))?;
        }
        self.snapshot.changes_since(claim)
    }

    /// Applies a peer's edits, or its whole snapshot as a change. Returns whether
    /// the replica learned any history, even without a visible effect.
    ///
    /// Replicas that have admitted the same truthful changes converge in any
    /// order of delivery, if they were correctly restored and the union of their
    /// histories fits every cap. Duplicate and overlapping delivery is harmless.
    /// A refused change is not kept, so it must be delivered again, or fetched by
    /// [`Self::claim`] and [`Self::changes_since`].
    ///
    /// Independently admitted edits can exceed the cap after a partition. Removal
    /// retains tombstones, so freeing visible text cannot make that union fit.
    /// Applications can coordinate a shared history budget, restore with higher
    /// limits, or reconcile into a new document generation.
    ///
    /// # Errors
    ///
    /// Refuses a change that builds on history this replica lacks with
    /// [`TextError::Premature`]. Send [`Self::claim`] to a peer and apply its
    /// answer instead of buffering. Also refuses a different document,
    /// conflicting bindings, impossible ranks, state ahead of the local
    /// writer, or a limit violation. A refusal leaves the replica unchanged.
    pub fn receive(&mut self, change: &Change) -> Result<bool, TextError> {
        let admission = Admission::check(&self.snapshot, self.station(), self.limits, change)?;
        let changed = !admission.is_empty();
        if changed {
            admission.apply(&mut self.snapshot);
        }
        Ok(changed)
    }

    /// Applies a peer's edits, or its whole snapshot as a change, and returns
    /// the sequential visible [`TextDelta`] ops needed to patch an external
    /// mirror of the text from its pre-merge state to its post-merge state.
    ///
    /// Returns an empty vector when the change is already known or only admits
    /// tombstones with no visible effect.
    ///
    /// # Errors
    ///
    /// Same admission rules and refusals as [`Self::receive`]. A refusal leaves
    /// the replica unchanged.
    pub fn receive_delta(&mut self, change: &Change) -> Result<Vec<TextDelta>, TextError> {
        let admission = Admission::check(&self.snapshot, self.station(), self.limits, change)?;
        if admission.is_empty() {
            return Ok(Vec::new());
        }
        let pending = admission.prepare_deltas(&self.snapshot);
        admission.apply(&mut self.snapshot);
        Ok(pending.finish(&self.snapshot))
    }
}

fn replace_snapshot(
    snapshot: &mut Snapshot,
    station: u32,
    limits: TextLimits,
    range: Range<usize>,
    replacement: &str,
) -> Result<Change, TextError> {
    let change = plan_edit(snapshot, station, limits, range, replacement)?;
    Admission::of_edit(snapshot, &change).apply(snapshot);
    Ok(change)
}

/// Checks a local edit and names its dots without applying it.
///
/// Durable records rely on this: recovery plans each stored edit again. The same
/// history and arguments must give the same dots, ticks and removals in every
/// version. Only the anchor may be another one for the same place.
pub(crate) fn plan_edit(
    snapshot: &Snapshot,
    station: u32,
    limits: TextLimits,
    range: Range<usize>,
    replacement: &str,
) -> Result<Change, TextError> {
    check_range(snapshot.sequence().order_len(), &range)?;
    let sequence = snapshot.sequence();
    let available = limits.max_retained.saturating_sub(sequence.skeleton_len());
    let inserted = replacement.chars().take(available + 1).count();
    limits.check(sequence.skeleton_len() + inserted)?;

    let removed = range
        .clone()
        .map(|offset| sequence.order_at(offset).expect("range is in bounds"))
        .collect();

    let mut inserted_run = None;
    if let Some(len) = NonZeroU32::new(inserted as u32) {
        let predecessor = range
            .start
            .checked_sub(1)
            .and_then(|i| sequence.order_at(i));
        let anchor = sequence.anchor_for_visual_insert(predecessor.map(Into::into));
        // Complete station prefixes and the retained cap bound every counter.
        let counter = snapshot.end_of(station) + 1;
        let first = Dot::from_parts(station, counter).expect("one-based counter");
        let span = InsertionRun {
            first,
            anchor,
            len,
            first_tick: snapshot.last_rank + 1,
        };
        inserted_run = Some((span, String::from(replacement)));
    }
    Ok(Change::from_edit(snapshot.document, inserted_run, removed))
}

pub(crate) fn check_range(len: usize, range: &Range<usize>) -> Result<(), TextError> {
    if range.start > range.end || range.end > len {
        return Err(TextError::InvalidRange {
            start: range.start,
            end: range.end,
            len,
        });
    }
    Ok(())
}
