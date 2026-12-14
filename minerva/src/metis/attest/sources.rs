use super::Cut;
use crate::metis::{CausalIdeal, DotSet, Purview, VersionVector};

impl Cut {
    /// The empty cut, trivially gap-free (every station's prefix is empty, so no
    /// station has a hole).
    ///
    /// The identity for [`merge`](Self::merge) and the absorber for
    /// [`meet`](Self::meet), the witness form of [`VersionVector::new`].
    #[must_use]
    pub const fn bottom() -> Self {
        Self(VersionVector::new())
    }

    /// The interior of a have-set: the greatest gap-free prefix `have` contains,
    /// gap-free by PRD 0012's construction ([`DotSet::floor`]).
    ///
    /// When `have` is a replica's durably retained application-delivery set, this
    /// is its honest [`Stability`](crate::metis::Stability) report even if receipt
    /// ran past holes. When `have` is decoded from a peer, this witnesses only the
    /// gap-free interior of the peer's claim. The floor cannot copy that set's
    /// high-water past one of its own holes; it does not prove the set's
    /// provenance (ruling R-97).
    #[must_use]
    pub fn floor_of(have: &DotSet) -> Self {
        Self(have.floor())
    }

    /// A causal buffer's delivered cut: the per-sender count of events the buffer
    /// has released, gap-free by gate contiguity (PRD 0005/0009).
    ///
    /// The [`Causal`](crate::metis::Causal) gate releases an event only once all
    /// its dependencies are delivered, so the delivered set is downward-closed
    /// under happens-before, an order ideal; its
    /// [`delivered`](crate::metis::Ideal::delivered) vector is therefore a
    /// genuine cut by construction, never a high-water over holes. In test
    /// builds a buffer may also resume above a
    /// [`ClosedCut`](crate::metis::ClosedCut) through the test-only
    /// `Ideal::above` (R-95, re-typed at S378); gate contiguity preserves
    /// gap freedom above such an origin, so the read stays honest there
    /// too.
    #[must_use]
    pub fn delivered_by<T>(buffer: &CausalIdeal<T>) -> Self {
        Self(buffer.delivered().clone())
    }

    /// The collective-knowledge floor of a [`Purview`]: the greatest gap-free cut
    /// every roster row reports, gap-free by construction
    /// ([`Purview::common_floor`], the floor of the rows' intersection).
    ///
    /// The intersection may itself run past holes (a peer received a dot out of
    /// order); its floor is the honest cut, so wrapping it here witnesses the
    /// gap-freedom the raw common knowledge does not carry. Any provenance
    /// comes from the [`Purview`]'s [`Received`](crate::metis::Received)
    /// inputs, not from `Cut`.
    #[must_use]
    pub fn common_of(view: &Purview) -> Self {
        Self(view.common_floor())
    }

    /// Wraps a vector whose producing path already established structural
    /// gap-freedom.
    ///
    /// The internal boundary, `pub(crate)` and never public: it is a
    /// vector-taking door, exactly the shape the public constructor set refuses
    /// (it would be the rejected `Horizon` newtype). It is sound only where the
    /// caller has proved the vector is a cut by a closure theorem, a validated
    /// decode, or another explicitly ruled trust seam. This door adds no
    /// provenance, freshness, authority, or causal-closure claim of its own.
    ///
    /// The four production call sites, audited at S377 (ruling R-97), extended
    /// at S378 (ruling R-98), and narrowed at S389 (ruling R-108), each prove
    /// structural gap-freedom.
    /// [`Stability::watermark_cut`](crate::metis::Stability::watermark_cut)
    /// folds by [`VersionVector::meet`] over slots that are each a join of
    /// witnessed cuts, and gates the call on every report having been
    /// witnessed. The epoch shadow's translated prefix is the second
    /// machine-established call site. The epoch
    /// snapshot decoder restores through the ruled trust seam (R-57) over
    /// the machine's own checkpoint. The declaration and confirmation
    /// record decoders no longer call this door: since S389 (ruling
    /// R-108) they receive the witness directly from
    /// [`Cut::from_prefix`], which proves the embedding through
    /// [`Cut::floor_of`] under a zero-exception budget (PRD 0025 sections
    /// 4 and 6), so the R-97 spelling artifact is retired. What a decoded
    /// record's cut cannot witness is the *sender's* honesty; that stays
    /// a peer claim, at the record's own documentation. The fourth call site
    /// is [`ClosedCut`](crate::metis::ClosedCut)'s own internal
    /// door (S378): its two history-module callers prove causal closure,
    /// which entails gap freedom, so the inner leg rides the stronger
    /// theorem.
    pub(crate) const fn from_witnessed(vector: VersionVector) -> Self {
        Self(vector)
    }
}
