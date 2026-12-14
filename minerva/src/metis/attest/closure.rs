use core::cmp::Ordering;

use super::Cut;
use crate::metis::{CausalIdeal, VersionVector};

/// A [`Cut`] witnessed *causally closed*: a down-set of one shared history.
///
/// # The invariant
///
/// `ClosedCut` says that its coordinate came from a construction whose result
/// contains, for every event it covers, every cause of that event. This is
/// strictly stronger than [`Cut`]'s per-station gap freedom: a floor over a
/// reordered have-set can contain an event and omit the event's cross-station
/// cause, so it is a lawful `Cut` and not a lawful `ClosedCut` (S375, ruling
/// R-95).
///
/// # The hazard this type kills
///
/// Resuming a causal buffer above an unclosed cut breaks the down-set
/// contract: the contained event's replay is stale forever while its omitted
/// cause still delivers, so the event's payload is lost without refusal. A
/// documented precondition on the resume door would be an assertion, not a
/// construction (the doctrine that closed [`Cut`]'s own set, PRD 0012).
/// `ClosedCut` moves the refusal to the type: the door that would admit the
/// unclosed base does not exist.
///
/// # Construction, not assertion
///
/// The public constructor set is closed over closure-proving sources
/// ([`bottom`](Self::bottom), [`delivered_by`](Self::delivered_by)) plus the
/// closures [`meet`](Self::meet) and [`merge`](Self::merge) over witnesses
/// already established. [`Cut::floor_of`] and [`Cut::restrict`] have no
/// counterpart here: a floor proves shape and never provenance of causes,
/// and restriction drops stations whose events the kept region still
/// depends on (R-95 delineates the whole set). There is no door from a bare
/// [`VersionVector`] and none from a bare [`Cut`].
///
/// The absent doors are pinned by `compile_fail`:
///
/// ```compile_fail
/// use minerva::metis::{ClosedCut, Cut};
/// // No `From<Cut>` (nor `new(cut)`): gap freedom is not closure, so an
/// // upgrade door would be the assertion the set refuses.
/// let forged = ClosedCut::from(Cut::bottom());
/// ```
///
/// ```compile_fail
/// use minerva::metis::{ClosedCut, DotSet};
/// // No `floor_of`: the floor of a reordered have-set can contain an event
/// // and omit the event's cross-station cause.
/// let forged = ClosedCut::floor_of(&DotSet::new());
/// ```
///
/// ```compile_fail
/// use minerva::metis::ClosedCut;
/// // No `Default`: the empty witness is spelled `ClosedCut::bottom()`.
/// let forged = ClosedCut::default();
/// ```
///
/// ```compile_fail
/// use minerva::metis::{ClosedCut, Cut};
/// let witness = ClosedCut::bottom();
/// // No `Deref<Target = Cut>`: deref would expose `restrict` through the
/// // witness, and restriction does not preserve closure. The borrow is the
/// // explicit `as_cut`.
/// fn takes_cut(_: &Cut) {}
/// takes_cut(&witness);
/// ```
///
/// # One shared history
///
/// Closure is a law *relative to a history*: the same coordinate can be
/// closed for one execution and unclosed for another. Every operation here
/// is sound for witnesses of one shared history, and that premise is
/// caller-declared, like every domain in this crate (PRD 0013 R4): the
/// deployment names the universe (a document, a lineage, a generation), and
/// the type does not carry it. [`meet`](Self::meet) and
/// [`merge`](Self::merge) state the premise where it binds.
///
/// # Transport
///
/// None. `ClosedCut` has no codec and no `serde`, deliberately: a
/// serialized coordinate is a peer claim, and closure is process-local
/// evidence. A future boundary that must move this witness needs its own
/// ruled trust seam, the road R-57 built for the snapshot
/// (`docs/metis-trust-grades.adoc`).
///
/// # The honest limitation
///
/// Closure is stable once constructed, relative to its one shared history.
/// Every other claim stays the caller's burden: whose history, whether the
/// value is current, and whether any peer told the truth about anything.
/// `ClosedCut` is evidence about causes, never about authority or
/// freshness.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ClosedCut(Cut);

impl ClosedCut {
    /// The empty witness, trivially closed (it covers no event, so it omits
    /// no cause), the witness form of [`Cut::bottom`].
    ///
    /// The identity for [`merge`](Self::merge) and the absorber for
    /// [`meet`](Self::meet).
    #[must_use]
    pub const fn bottom() -> Self {
        Self(Cut::bottom())
    }

    /// A causal buffer's delivered coordinate: closed by the gate theorem.
    ///
    /// The [`Causal`](crate::metis::Causal) gate releases an event only once
    /// every dependency is delivered (PRD 0005), and a buffer starts at
    /// bottom or resumes above a witness of this type, so its delivered set
    /// is a down-set of the history that flowed through it by induction over
    /// releases. The buffer proves closure for its own execution; which
    /// execution that is stays the caller's declaration.
    #[must_use]
    pub fn delivered_by<T>(buffer: &CausalIdeal<T>) -> Self {
        Self(Cut::delivered_by(buffer))
    }

    /// The pointwise-minimum witness: the greatest closed cut below both.
    ///
    /// Closed by *theorem*, for witnesses of one shared history: an event
    /// covered by the meet is covered by both down-sets, so each cause is
    /// covered by both, hence by their pointwise minimum. The shared-history
    /// premise is the caller's, declared at the deployment boundary and not
    /// carried by the type (PRD 0013 R4); meeting witnesses of two different
    /// histories proves nothing.
    #[must_use]
    pub fn meet(&self, other: &Self) -> Self {
        Self(self.0.meet(&other.0))
    }

    /// The pointwise-maximum witness: the least closed cut above both.
    ///
    /// Closed by *theorem*, for witnesses of one shared history: the union
    /// of two down-sets of one order is a down-set, so every covered event's
    /// causes are covered by one side or the other. The shared-history
    /// premise is the caller's, declared at the deployment boundary and not
    /// carried by the type (PRD 0013 R4); merging witnesses of two different
    /// histories proves nothing.
    #[must_use]
    pub fn merge(&self, other: &Self) -> Self {
        Self(self.0.merge(&other.0))
    }

    /// Wraps a coordinate whose producing path already established causal
    /// closure.
    ///
    /// The internal boundary, `pub(crate)` and never public: it is the
    /// assertion door the public constructor set refuses, sound only where
    /// the caller has proved closure by theorem. The callers, audited at
    /// S378 (ruling R-98), number two, both in the causal-history module
    /// and both instances of one theorem: a reachable cut of a validated
    /// [`CausalHistory`](crate::metis::CausalHistory) above a closed base
    /// is closed, because every cause of a covered event is either at or
    /// below the base (the base's own witness) or a retained predecessor
    /// the walk has already delivered (construction refuses the rest).
    /// [`CausalHistory::tip`](crate::metis::CausalHistory::tip) is the full
    /// such cut and [`HistoryWalk::cut`](crate::metis::HistoryWalk::cut)
    /// the general one. Gap freedom holds on the same ground (retention
    /// above the base is per-station contiguous by the missing-predecessor
    /// refusal), so the inner [`Cut`] leg is proven, not asserted. The
    /// audit counts shipped callers; a test may also mint here to place a
    /// base no bounded drive reaches (the counter-ceiling pin).
    pub(crate) const fn from_witnessed(vector: VersionVector) -> Self {
        Self(Cut::from_witnessed(vector))
    }

    /// Borrows the weaker witness: every closed cut is a cut.
    ///
    /// The explicit downgrade for callers that need [`Cut`] evidence (a
    /// stability report, owed-difference arithmetic). One-way as a borrow;
    /// see [`into_cut`](Self::into_cut) for the surrender.
    #[must_use]
    pub const fn as_cut(&self) -> &Cut {
        &self.0
    }

    /// Surrenders the weaker witness, consuming the `ClosedCut`.
    ///
    /// One-way across the public API: no public door lifts a [`Cut`] back
    /// to a `ClosedCut`, so surrendering drops the closure evidence
    /// deliberately.
    #[must_use]
    pub fn into_cut(self) -> Cut {
        self.0
    }

    /// Borrows the witnessed vector, through the inner cut.
    #[must_use]
    pub const fn as_vector(&self) -> &VersionVector {
        self.0.as_vector()
    }

    /// Surrenders the witnessed vector, consuming the `ClosedCut`.
    ///
    /// One-way for the same reason as [`into_cut`](Self::into_cut): no
    /// public vector-taking constructor exists at either witness grade.
    #[must_use]
    pub fn into_vector(self) -> VersionVector {
        self.0.into_vector()
    }
}

/// Pointwise causal order, delegating to the inner [`Cut`]: a `ClosedCut`
/// precedes another exactly when its witnessed vector does.
///
/// The order is preserved by both closures: [`meet`](ClosedCut::meet) lands
/// at or below both operands and [`merge`](ClosedCut::merge) at or above
/// both. Partial, not total: two witnesses can be concurrent, exactly as
/// their vectors are.
impl PartialOrd for ClosedCut {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        self.0.partial_cmp(&other.0)
    }
}
