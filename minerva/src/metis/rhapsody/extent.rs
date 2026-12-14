//! The span-boundary read: [`Verge`], [`Extent`], and
//! [`Rhapsody::extent`] (PRD 0021, the mark store's sequence half).
//!
//! A [`Verge`] names one sided boundary in the sequence's *identity* space:
//! not a position (positions drift under concurrent inserts) but a slot edge
//! pinned to an element that never moves. Two verges delimit a span, and
//! [`Rhapsody::extent`] projects that span onto the current document order,
//! classifying honestly instead of choosing: the covered content, the empty
//! span, the crossed ends, or the boundary facts the current store proves.
//!
//! The sided vocabulary is deliberate, and it is the whole expansion story
//! (Peritext's per-mark expand flags, expressed structurally): whether text
//! typed at a span's edge joins the span is decided by *which element and
//! which side* the caller anchored, not by a stored behavior field.
//!
//! * start [`After(d)`](Verge::After): the expanding left edge. New elements
//!   anchored after `d` land inside.
//! * start [`Before(e)`](Verge::Before): the non-expanding left edge. New
//!   elements woven before `e` land outside; the span still begins at `e`.
//! * end [`Before(f)`](Verge::Before): the expanding right edge. New
//!   elements woven before `f` land inside.
//! * end [`After(e)`](Verge::After): the non-expanding right edge. New
//!   elements anchored after `e` land outside; the span still ends at `e`.
//!
//! [`Origin`](Verge::Origin) and [`Terminus`](Verge::Terminus) are the two
//! fixed document edges (a span to `Terminus` expands with every append),
//! so every combination of edge behaviors is expressible with no schema and
//! no policy in the store; meaning stays the caller's.

extern crate alloc;

use alloc::vec::Vec;

use super::Rhapsody;
use super::placement::{Dot, RawDot};

/// One sided boundary of a span in a sequence's identity space (PRD 0021).
///
/// A verge is where a span's edge sits, said in identities: the fixed
/// document edges ([`Origin`](Self::Origin) before all content,
/// [`Terminus`](Self::Terminus) after all of it), or a slot edge pinned to
/// a woven element ([`Before`](Self::Before) / [`After`](Self::After) a
/// dot), live or order tombstone. Identity anchoring is the hazard cure:
/// a position-anchored span drifts under concurrent inserts (the annotation
/// ends up bolding the wrong words); an identity-anchored span cannot,
/// because a dot never moves and a deleted element still holds its order
/// slot as a tombstone. The side is the expansion rule (the module note):
/// which element and which side a caller anchors decides whether edge
/// inserts join the span, so no expansion field and no schema exists.
///
/// The vocabulary extends the placement [`Anchor`](super::Anchor) (PRD
/// 0018) by the one boundary placement cannot need: `Terminus`, the
/// document end (an insert has a place already; a span may cover "to the
/// end of the document, whatever arrives").
// Deliberately no `Ord`: the derived enum order would not be the document
// boundary order, and a sortable verge invites exactly that misread (the
// created-order hazard one level up). Boundary order is a read against a
// sequence (`extent`), never a property of the vocabulary.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Verge {
    /// The fixed left edge of the document, before all content, present
    /// and future: a span starting here expands with every prepend.
    Origin,
    /// The boundary immediately *before* this element's slot (after any
    /// elements woven before it): as a start, the non-expanding left edge;
    /// as an end, the expanding right edge.
    Before(RawDot),
    /// The boundary immediately *after* this element's slot (before any
    /// elements anchored after it): as a start, the expanding left edge;
    /// as an end, the non-expanding right edge.
    After(RawDot),
    /// The fixed right edge of the document, after all content, present
    /// and future: a span ending here expands with every append.
    Terminus,
}

impl Verge {
    /// The coordinate this verge is pinned to, side-agnostically; the
    /// fixed document edges (`Origin`, `Terminus`) are pinned to none.
    ///
    /// A [`RawDot`], not an identity claim: a verge is payload, so it may
    /// dangle or spell the non-dot zero, and [`Rhapsody::extent`] reads it
    /// totally (a coordinate with no place projects as
    /// [`Extent::Dangling`], never a refusal).
    #[must_use]
    pub const fn dot(self) -> Option<RawDot> {
        match self {
            Self::Origin | Self::Terminus => None,
            Self::Before(dot) | Self::After(dot) => Some(dot),
        }
    }
}

/// Why a dot-anchored verge has no place in the current document order.
///
/// Causes report only facts derivable from the current [`Rhapsody`]. In
/// particular, a locus that has not arrived and one excised by `condense`
/// are both [`LocusUnavailable`](Self::LocusUnavailable): the store retains
/// no provenance that could distinguish them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum DanglingCause {
    /// The raw counter is zero and therefore cannot name a [`Dot`].
    Malformed,
    /// No locus for this identity is present in the current store.
    LocusUnavailable,
    /// The locus exists, but its anchor chain does not reach the origin.
    ///
    /// This is a present-state verdict, not a promise that later input can
    /// repair the chain.
    Unplaced,
}

/// The non-empty set of dangling span ends and each end's current cause.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum DanglingEnds {
    /// Only the start verge dangles.
    Start(DanglingCause),
    /// Only the end verge dangles.
    End(DanglingCause),
    /// Both verges dangle, possibly for different causes.
    Both {
        /// Why the start verge dangles.
        start: DanglingCause,
        /// Why the end verge dangles.
        end: DanglingCause,
    },
}

impl DanglingEnds {
    /// The start cause, if the start verge dangles.
    #[must_use]
    pub const fn start(self) -> Option<DanglingCause> {
        match self {
            Self::Start(cause) | Self::Both { start: cause, .. } => Some(cause),
            Self::End(_) => None,
        }
    }

    /// The end cause, if the end verge dangles.
    #[must_use]
    pub const fn end(self) -> Option<DanglingCause> {
        match self {
            Self::End(cause) | Self::Both { end: cause, .. } => Some(cause),
            Self::Start(_) => None,
        }
    }

    const fn from_causes(start: Option<DanglingCause>, end: Option<DanglingCause>) -> Option<Self> {
        match (start, end) {
            (Some(start), Some(end)) => Some(Self::Both { start, end }),
            (Some(start), None) => Some(Self::Start(start)),
            (None, Some(end)) => Some(Self::End(end)),
            (None, None) => None,
        }
    }
}

/// The projection of a span onto one replica's current document order: what
/// [`Rhapsody::extent`] hands back, a verdict and never a choice.
///
/// Classification is total, deterministic, non-repairing, and derived only
/// from current store state. It has no wire or persisted representation.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Extent {
    /// The end boundary lies at or ahead of the start: the covered visible
    /// dots, in document order. Empty is a covered verdict (the span
    /// survives with nothing currently inside it), not an error.
    Covered(Vec<Dot>),
    /// The end boundary lies behind the start (distinct identities reading
    /// in reverse order): representable under concurrent mark edits, so it
    /// is surfaced for the caller's policy, never silently swapped.
    Inverted,
    /// At least one dot-anchored verge has no place in the current order.
    ///
    /// Each end reports only its current [`DanglingCause`]. Historical
    /// provenance such as "excised" or "removed" is not representable.
    Dangling(DanglingEnds),
}

impl Extent {
    /// The covered dots when the verdict is [`Covered`](Self::Covered),
    /// in document order.
    #[must_use]
    pub fn covered(&self) -> Option<&[Dot]> {
        match self {
            Self::Covered(dots) => Some(dots),
            Self::Inverted | Self::Dangling(_) => None,
        }
    }
}

impl Rhapsody {
    fn dangling_cause(&self, raw: RawDot) -> Option<DanglingCause> {
        let Ok(dot) = Dot::try_from(raw) else {
            return Some(DanglingCause::Malformed);
        };
        if !self.skeleton.contains(dot) {
            return Some(DanglingCause::LocusUnavailable);
        }
        self.unplaced
            .contains(&dot)
            .then_some(DanglingCause::Unplaced)
    }

    fn dangling_ends(&self, start: Verge, end: Verge) -> Option<DanglingEnds> {
        DanglingEnds::from_causes(
            start.dot().and_then(|raw| self.dangling_cause(raw)),
            end.dot().and_then(|raw| self.dangling_cause(raw)),
        )
    }

    /// Projects the span between two verges onto the current document order:
    /// the mark store's sequence-side read (PRD 0021).
    ///
    /// The classification is total and the machine chooses nothing:
    ///
    /// * [`Extent::Covered`] carries the visible dots strictly between the
    ///   two boundaries, in document order (possibly none: a span whose
    ///   content was deleted, or whose boundaries currently coincide, is
    ///   *empty*, and empty is a covered verdict, not an error).
    /// * [`Extent::Inverted`] surfaces ends whose boundaries read in reverse
    ///   order (the end at or left of the start with distinct identity):
    ///   representable under concurrent mark edits, so it is a verdict,
    ///   never a panic and never a silent swap.
    /// * [`Extent::Dangling`] surfaces at least one dot-anchored verge with
    ///   no current place. [`DanglingCause::Malformed`] identifies counter
    ///   zero, [`DanglingCause::LocusUnavailable`] identifies both an
    ///   unwoven and an excised locus, and [`DanglingCause::Unplaced`]
    ///   identifies a present locus whose anchor chain does not reach origin.
    ///
    /// Verdicts are identity-based. They read boundaries in the walk order,
    /// with [`Origin`](Verge::Origin) leftmost and
    /// [`Terminus`](Verge::Terminus) rightmost. Equal verges are the empty
    /// span. Distinct verges classify by scan, so a positionally coincident
    /// but backwards pair reads `Inverted`, deterministically at every
    /// converged replica. One such pair is `[Before(first), Origin]` in a
    /// document with nothing before `first`.
    ///
    /// # Shape and cost
    ///
    /// The scan resumes at the start boundary through the same lazy walk the
    /// windowed order read uses (S183). A covered span therefore costs
    /// `O(climb + extent)` in slots stepped, tombstones included, never the
    /// document. The inverted verdict costs the suffix past the start: the
    /// scan must exhaust it to know the end lies behind. The dangling verdict
    /// is two placement-set lookups. An eager `Vec` is the honest contract for
    /// reading covered content (the `order()` precedent); a lazy sibling waits
    /// on a consumer's number (PRD 0021 R6).
    #[must_use]
    pub fn extent(&self, start: Verge, end: Verge) -> Extent {
        if let Some(ends) = self.dangling_ends(start, end) {
            return Extent::Dangling(ends);
        }
        // Identical verges are the empty span by identity, no scan owed.
        if start == end {
            return Extent::Covered(Vec::new());
        }
        let mut covered = Vec::new();
        // Position the slot scan at the start boundary.
        let mut walk = match start {
            Verge::Origin => self.order_walk(),
            // Nothing lies past the terminus, and the end is a distinct
            // verge, so it lies at or before the start: backwards.
            Verge::Terminus => return Extent::Inverted,
            // The boundary immediately after the slot: the resumed walk's
            // own contract (everything strictly after it).
            Verge::After(raw) => {
                let Some(walk) = Dot::try_from(raw)
                    .ok()
                    .and_then(|dot| self.order_walk_after(dot))
                else {
                    debug_assert!(
                        false,
                        "a boundary classified as placed must admit a suffix walk"
                    );
                    return Extent::Dangling(DanglingEnds::Start(DanglingCause::LocusUnavailable));
                };
                walk
            }
            // The boundary immediately before the slot: the named element
            // itself is the first covered candidate, then its suffix.
            Verge::Before(raw) => {
                let ends_here = end == Verge::After(raw);
                // The dangle verdict above already proved this coordinate
                // names a placed element, so the crossing is total here.
                let start_dot = Dot::try_from(raw).ok();
                if let Some(dot) = start_dot
                    && self.is_visible(dot)
                {
                    covered.push(dot);
                }
                // The one-element span [Before(d), After(d)].
                if ends_here {
                    return Extent::Covered(covered);
                }
                let Some(walk) = start_dot.and_then(|dot| self.order_walk_after(dot)) else {
                    debug_assert!(
                        false,
                        "a boundary classified as placed must admit a suffix walk"
                    );
                    return Extent::Dangling(DanglingEnds::Start(DanglingCause::LocusUnavailable));
                };
                walk
            }
        };
        loop {
            let Some((slot, visible)) = walk.next_slot() else {
                // The document ran out. A Terminus end closes the span
                // there; any other end (a placed slot never stepped past,
                // or the Origin) lies at or before the start boundary.
                return match end {
                    Verge::Terminus => Extent::Covered(covered),
                    _ => Extent::Inverted,
                };
            };
            // The Before boundary sits immediately left of its slot, so it
            // closes the span before the slot is collected; the After
            // boundary sits immediately right, so it closes after.
            let raw_slot: RawDot = slot.into();
            if end == Verge::Before(raw_slot) {
                return Extent::Covered(covered);
            }
            if visible {
                covered.push(slot);
            }
            if end == Verge::After(raw_slot) {
                return Extent::Covered(covered);
            }
        }
    }
}
