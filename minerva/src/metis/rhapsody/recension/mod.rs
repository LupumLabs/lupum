//! The recension: the movement replay read (PRD 0022, stage C's reorder
//! half).
//!
//! A [`Recension`] is the document order that results from resolving every
//! *placement testimony*, the births the skeleton records and the moves a
//! [`Metatheses`] record carries, in one fixed public order. The name is
//! the philologists' own: a recension is the critical text an editor
//! derives from the transmitted witnesses, never itself a witness. The
//! type enforces exactly that: it is a *decision-layer read*, derived from
//! the two records, exposing the sequence reads and nothing that could
//! re-enter a merge, so the chosen reading can never masquerade as the
//! record (the production-recording-decision rule, applied by
//! construction).
//!
//! # The replay rule, whole
//!
//! Every testimony has the same shape, `(target, Locus)`: a birth places a
//! fresh identity, a metathesis re-places an existing one.
//!
//! Births apply first, unconditionally. The weave accepts dangling anchors
//! and may contain an unplaced birth-anchor cycle, because birth placement is
//! record state and is never adjudicated as a movement refusal.
//!
//! Moves then apply in one total order. The locus rank orders first, and the
//! metathesis dot breaks ties. *Applying*
//! means overwriting the target's effective locus. A move is *refused*,
//! readably and deterministically, iff applying it would place its own target
//! inside its anchor cycle: the walk from the new anchor through the current
//! effective skeleton reaches the target. Later moves for the same target
//! simply win, so an element's effective locus is its highest-rank surviving
//! non-refused placement, and a refusal rejects only the candidate edge
//! without rewriting birth state.
//!
//! This is the replicated tree-move design read through the crate's own
//! separation. The *record* is monotone state under the survivor law, so
//! undoing a move is an observed-remove of its testimony and convergence is
//! state convergence rather than log-replay agreement; the *decision* is this
//! read; and the winner rule is the same public order the delivery buffer
//! uses. The machine still never chooses: refusal and rank are fixed public
//! rules, and every refusal is surfaced.
//!
//! # What it cures
//!
//! Move-as-delete-plus-reinsert forks identity: a concurrent edit anchors
//! to the deleted copy and converges stranded at the old slot (alma
//! COLLAB-8, the field twin of PRD 0019 stage A's exhibit). Here the
//! moved element keeps its dot, so a concurrent edit anchored to it
//! follows it: its own birth locus still names the same identity, and the
//! recension walk renders it beside the element's *new* place. Subtrees
//! follow for free, because followers anchor through the moved identity.

extern crate alloc;

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;

use super::super::DotSet;
use super::super::metathesis::{Metatheses, Metathesis};
use super::ancestry::{Coordinate, CoordinateError};
use super::placement::Dot;
use super::possession::OccupancyPlane;
use super::{Anchor, Extent, Locus, OrderWalk, Rhapsody, Verge};

mod ancestry;
mod batch;
mod collation;
mod cycle;
#[cfg(feature = "instrumentation")]
mod measurement;
#[cfg(feature = "timing")]
mod profile;
mod replay;

use crate::metis::dot::RawDot;
use ancestry::synchronize_coordinate;
pub use ancestry::{AncestryAdmissionError, ExactAncestry};
pub use batch::{MovementBatch, MovementBatchError};
#[cfg(feature = "instrumentation")]
pub use measurement::RecensionProfile;
#[cfg(feature = "timing")]
pub use profile::{
    MovementBatchMoveProfile, MovementCycleValidationProfile, MovementCycleValidationWork,
    MovementTopologyPhases, MovementTopologyProfile, MovementTopologyWork, ProfiledMovement,
};
use replay::{Play, PlayKey, Verdict, as_identity, woven_target};

/// The resolved document: an effective sequence derived from the birth
/// skeleton and a movement record, plus the replay's surfaced verdicts.
///
/// Deliberately a sealed view: it exposes the sequence *reads* (the walk,
/// the extent projection, placement and visibility queries) by delegation,
/// and no path back to a mergeable store, so the derived reading cannot be
/// folded, shipped, or witnessed as if it were record state. In
/// particular it deliberately does NOT expose a recording-possession
/// witness: an anti-entropy witness must come from the canonical store,
/// never from a derived view.
///
/// Since S203 the view is also *maintainable*: [`collate`](Self::collate)
/// brings it to the pair's current state at the cost of the changed
/// regions' replay work plus per-call possession scans (since S205 one
/// `O(pages)` word-comparison walk over the visible occupancy planes
/// plus extraction of the flipped dots, the visible scan's cost
/// independent of its have-set fragmentation, beside the woven
/// have-set diff and a walk over the surviving testimonies; the method
/// doc carries the bound in full), with the
/// eager [`Rhapsody::recension`] the contract form the collation must
/// agree with exactly. The retained collation state (the
/// play log, the walk guard, the folded record, and the possession marks)
/// is maintenance machinery, excluded from equality: two recensions are
/// equal exactly when their performed sequence and surfaced verdicts are.
#[derive(Clone, Debug)]
pub struct Recension {
    /// The effective sequence: the canonical store's visible plane over
    /// the replayed skeleton.
    performed: Rhapsody,
    /// Exact side-free ancestry over `performed`, or the structural reason the
    /// derived coordinate cannot currently be served.
    ancestry: Result<Coordinate, CoordinateError>,
    /// The refused moves (cycle-formers), in replay order, by metathesis
    /// dot. Only moves are refutable: births are canonical and never
    /// refused, so a refusal never detaches content.
    refused: Vec<Dot>,
    /// Movement testimonies whose target has no birth here yet (the move
    /// delta outran the weave), by testimony dot, ascending: they take no
    /// part in this replay and resolve in a later one.
    pending: Vec<Dot>,
    /// The participating moves in replay order, each with its verdict and
    /// (when applied) the locus it displaced: the unwind log.
    plays: Vec<Play>,
    /// The walk guard: every dot some present locus has ever anchored to,
    /// monotone and never pruned (a stale entry costs a needless walk,
    /// never a wrong verdict).
    anchored: BTreeSet<RawDot>,
    /// Unborn dots some folded locus anchors to, each with the earliest
    /// play key whose verdict could depend on that birth (`None`: the
    /// whole log, for a birth-locus reference, which precedes every
    /// play). A chain can only ever grow at an unborn terminus, and every
    /// such terminus is anchored by some folded locus, so recording the
    /// reference at fold time is complete where recording it at walk time
    /// is not: the near-linearity guard SKIPS walks whose verdicts a
    /// later birth can still flip (the anchor itself unborn, or a chain
    /// ending unborn behind a childless target). When the birth arrives,
    /// the verdicts from the recorded key on are re-earned. Entries are
    /// over-approximate after unwinds (sound: an extra replay, never a
    /// missed one).
    dangling: BTreeMap<RawDot, Option<PlayKey>>,
    /// The movement record as last collated (witness dot to testimony):
    /// the diff base for the record's presence changes, sufficient
    /// because a testimony is immutable under its dot (axis law 3).
    folded: BTreeMap<Dot, Metathesis>,
    /// The text skeleton's key set as last collated: the diff base for
    /// births (and, shrinking, for the condense fallback).
    woven_mark: DotSet,
    /// The text's visible plane as last collated, in paged occupancy
    /// form (S205): the diff base for visibility flips, walked against
    /// the pair's own occupancy realization in `O(pages)` word compares
    /// instead of a membership probe per retained have-set exception
    /// (the churned-document term alma COLLAB-9 priced at ~135 us per
    /// keystroke). Content-exact for any pair: masks are compared, so
    /// this narrows no contract.
    visible_mark: OccupancyPlane,
    /// Suffix replays run by collations (accounting for the tests).
    #[cfg(test)]
    replays: usize,
    /// Whole-replay fallbacks run by collations (accounting for the
    /// tests).
    #[cfg(test)]
    rebuilds: usize,
    /// Pending-vector slots touched by collations compacting parked
    /// departures out (accounting for the tests): the observable that
    /// makes the departure path's cost claim falsifiable, since a
    /// per-witness splice and a single compaction agree on every value
    /// the view surfaces.
    #[cfg(test)]
    compacted: usize,
}

// The retained collation state is maintenance machinery, a pure function
// of the two records collated so far; the value is the performed sequence
// and the surfaced verdicts (the realization discipline's rule, applied to the
// decision layer).
impl PartialEq for Recension {
    fn eq(&self, other: &Self) -> bool {
        self.performed == other.performed
            && self.refused == other.refused
            && self.pending == other.pending
    }
}
impl Eq for Recension {}

impl Recension {
    /// Borrows the exact ancestry coordinate for this effective reading.
    ///
    /// # Errors
    ///
    /// Refuses before invoking `use_ancestry` when any effective identity is
    /// unplaced or the derived coordinate is structurally unavailable.
    pub fn with_exact_ancestry<R>(
        &mut self,
        use_ancestry: impl FnOnce(&mut ExactAncestry<'_>) -> R,
    ) -> Result<R, AncestryAdmissionError> {
        if !self.performed.unplaced.is_empty() {
            return Err(AncestryAdmissionError::UnplacedReading);
        }
        let coordinate = self
            .ancestry
            .as_mut()
            .map_err(|error| AncestryAdmissionError::Coordinate(*error))?;
        Ok(use_ancestry(&mut ExactAncestry::new(coordinate)))
    }

    /// Document order under the movement record: the visible dots of the
    /// effective sequence, front to back.
    #[must_use]
    pub fn order(&self) -> Vec<Dot> {
        self.performed.order()
    }

    /// The performed sequence itself, for the one in-crate reader that
    /// needs its tombstone-inclusive coordinates: the seal consignment's
    /// re-spelling walk (PRD 0024 stage four). Deliberately not public:
    /// the recension stays a sealed view, and the reading crosses back
    /// into record state only through the epoch seal's witnessed door.
    pub(in crate::metis::rhapsody) const fn performed(&self) -> &Rhapsody {
        &self.performed
    }

    /// The lazy in-order walk over the effective sequence.
    #[must_use]
    pub fn order_walk(&self) -> OrderWalk<'_> {
        self.performed.order_walk()
    }

    /// The walk resumed after a placed element of the effective sequence
    /// (`None` for a dot with no place in it).
    #[must_use]
    pub fn order_walk_after(&self, dot: Dot) -> Option<OrderWalk<'_>> {
        self.performed.order_walk_after(dot)
    }

    /// The effective order's length without materializing it (the
    /// positional reads delegate like the walks: the recension's thread is
    /// the effective sequence's own, arc 11 phase three).
    #[must_use]
    pub fn order_len(&self) -> usize {
        self.performed.order_len()
    }

    /// The element at visible offset `offset` of the effective order.
    #[must_use]
    pub fn order_at(&self, offset: usize) -> Option<Dot> {
        self.performed.order_at(offset)
    }

    /// The visible offset of an element's slot in the effective order.
    #[must_use]
    pub fn offset_of(&self, dot: Dot) -> Option<usize> {
        self.performed.offset_of(dot)
    }

    /// The reverse walk over the effective order, from its end.
    #[must_use]
    pub fn order_walk_rev(&self) -> super::OrderWalkRev<'_> {
        self.performed.order_walk_rev()
    }

    /// The reverse walk resumed immediately before a placed element of the
    /// effective order.
    #[must_use]
    pub fn order_walk_rev_before(&self, dot: Dot) -> Option<super::OrderWalkRev<'_>> {
        self.performed.order_walk_rev_before(dot)
    }

    /// The span projection against the effective sequence: a mark's
    /// verges resolve at the moved places, which is how marks and moves
    /// compose (PRD 0021 meets PRD 0022).
    #[must_use]
    pub fn extent(&self, start: Verge, end: Verge) -> Extent {
        self.performed.extent(start, end)
    }

    /// The effective locus of `(station, dot)`: its highest-rank
    /// surviving, non-refused placement. By value, as
    /// [`Rhapsody::locus`](super::Rhapsody::locus) is (S199).
    #[must_use]
    pub fn locus(&self, dot: Dot) -> Option<Locus> {
        self.performed.locus(dot)
    }

    /// Whether the element is visible (visibility is the canonical
    /// store's, untouched by movement).
    #[must_use]
    pub fn is_visible(&self, dot: Dot) -> bool {
        self.performed.is_visible(dot)
    }

    /// Whether the element has a place in the effective order.
    #[must_use]
    pub fn is_reachable(&self, dot: Dot) -> bool {
        self.performed.is_reachable(dot)
    }

    /// The effective skeleton children of `anchor`, in stored sibling
    /// order (the rank to beat when minting above the bucket).
    pub fn children_of(&self, anchor: Anchor) -> impl Iterator<Item = Dot> + '_ {
        self.performed.children_of(anchor)
    }

    /// The anchor that places a fresh top-rank element immediately after
    /// the visible element the caret sits on, computed against the
    /// EFFECTIVE sequence: an editor displaying a recension inserts
    /// against the order its user sees.
    #[must_use]
    pub fn anchor_for_visual_insert(&self, after: Option<RawDot>) -> Anchor {
        self.performed.anchor_for_visual_insert(after)
    }

    /// Visible elements in the effective sequence.
    #[must_use]
    pub fn visible_len(&self) -> usize {
        self.performed.visible_len()
    }

    /// Moves the replay refused as cycle-formers, in replay order, by
    /// metathesis dot: surfaced, deterministic at every converged replica,
    /// and empty for every history without concurrent conflicting moves.
    /// Births are never refused, so refusal never detaches content.
    #[must_use]
    pub fn refused(&self) -> &[Dot] {
        &self.refused
    }

    /// Movement testimonies whose target has no birth here yet, by
    /// testimony dot: the out-of-order-delivery surface, resolved by the
    /// weave's arrival, never fabricated into a placement.
    #[must_use]
    pub fn pending(&self) -> &[Dot] {
        &self.pending
    }
}

impl Rhapsody {
    /// Resolves this sequence under a movement record: the replay read
    /// (PRD 0022), handing back the [`Recension`] whose order every
    /// display should use once moves exist.
    ///
    /// The replay applies the skeleton's births first, then the record's
    /// moves in ascending rank order (ties broken by the metathesis dot),
    /// overwriting the target's effective locus, and refuses exactly the
    /// moves whose application would place their target inside its own
    /// anchor chain. Births are canonical record state and are never refused;
    /// dangling anchors and unplaced birth-anchor cycles remain represented as
    /// woven state. Applying all births before any move ensures a movement
    /// refusal rejects only its candidate edge, even when a malformed record
    /// carries a move ranked below its anchor's birth. The winner among
    /// concurrent moves of one element is therefore the highest-rank surviving
    /// move, by the same fixed public `Kairos` rule the delivery buffer
    /// linearizes with; the machine chooses nothing, and every refusal is
    /// readable ([`Recension::refused`]).
    ///
    /// Identity is preserved by construction: a moved element keeps its
    /// dot, so concurrent edits anchored to it (and whole subtrees
    /// anchoring through it) follow it to its new place, which is the
    /// cure for the delete-plus-reinsert identity fork (PRD 0019 stage
    /// A's exhibit; alma COLLAB-8's stranded edit).
    ///
    /// A move whose target has no birth here yet takes no part and is
    /// surfaced ([`Recension::pending`]); a move whose *anchor* has not
    /// arrived applies and parks unplaced, exactly as a dangling weave
    /// does. Visibility is untouched: moving neither revives nor deletes.
    ///
    /// # Shape and cost
    ///
    /// One eager replay: births applied in a linear pass, `O(M log M)` to order
    /// the moves, and one `from_parts` rebuild of the positional coordinates.
    /// A fully placed reading maintains the exact ancestry coordinate through
    /// replay. Lawful unknown or unplaced anchors use the bounded parent walk;
    /// its finite-skeleton failsafe and monotone child guard retain the total
    /// replay semantics. Births perform no cycle query.
    #[must_use]
    pub fn recension(&self, moves: &Metatheses) -> Recension {
        Recension::replay_full(self, moves)
    }
}
