use super::VersionVector;

mod closure;
mod lattice;
mod sources;
mod views;

pub use closure::ClosedCut;

/// A [`VersionVector`] witnessed structurally gap-free: a genuine cut by
/// construction.
///
/// # The invariant
///
/// `Cut` says that its vector came from a construction or proof whose result
/// is a per-station prefix. It does not say whose set supplied that proof, that
/// the set describes anyone's actual holdings, or that a peer told the truth.
/// It also says nothing about freshness, authority, or cross-station causal
/// closure. Those are separate witnesses when a consumer needs them (R-95,
/// R-97); [`ClosedCut`] is the closure one (S378, ruling R-98).
///
/// # The shape trap this type kills
///
/// A [`Stability`](crate::metis::Stability) report is a cut claim: "I durably
/// retain application delivery below these counts." A meet of cuts is a cut. A meet that
/// includes an upper bound running past holes over-claims stability, in the
/// unrecoverable direction. Reclamation below an over-claimed watermark
/// destroys the last fillable copy of a hole.
///
/// The honest cut and the over-claiming bound are the same type, a bare
/// [`VersionVector`], indistinguishable at every boundary and unverifiable
/// by the tracker. [`DotSet::floor`](crate::metis::DotSet::floor) made an
/// honest cut *constructible*; `Cut` carries that construction across typed
/// boundaries. [`floor_of`](Self::floor_of) cannot copy a ragged set's raw
/// high-water into a `Cut`: it returns only the greatest contained prefix.
/// If the supplied set is itself a peer claim, the resulting `Cut` witnesses
/// the shape of that claim, not its truth.
///
/// # Construction, not assertion
///
/// PRD 0012 rejected a marker newtype, on the grounds that an assertion is
/// not a construction and merely moves the trap to its constructor. So the
/// public constructor set here is closed over shape-proving sources
/// ([`bottom`](Self::bottom), [`floor_of`](Self::floor_of),
/// [`delivered_by`](Self::delivered_by), [`common_of`](Self::common_of),
/// and since S389 the wire door [`from_prefix`](Self::from_prefix), which
/// proves a decoded embedding's shape through the floor under a
/// zero-exception budget)
/// plus the closures [`meet`](Self::meet), [`merge`](Self::merge), and
/// [`restrict`](Self::restrict) over cuts already witnessed. There is no
/// public constructor from a bare vector: a decoded [`VersionVector`] stays a
/// claim unless an audited proof route establishes the shape. A decoded
/// [`DotSet`](crate::metis::DotSet), however, may lawfully become a `Cut`
/// through [`floor_of`](Self::floor_of). The epoch wire boundary proves an
/// even stronger spelling (PRD 0025 sections 4 and 6): it decodes a have-set
/// under a zero-exception budget, refuses a gapped embedding, and floors the
/// result before it enters a `Cut`-shaped role. That is structural witnessing,
/// not provenance (S377, ruling R-97).
///
/// The absent doors are pinned by `compile_fail`:
///
/// ```compile_fail
/// use minerva::metis::{Cut, VersionVector};
/// let v = VersionVector::new();
/// // The field is private forever: wrapping a bare vector would bypass the
/// // shape-proving route `Cut` exists to require.
/// let forged = Cut(v);
/// ```
///
/// ```compile_fail
/// use minerva::metis::{Cut, VersionVector};
/// let v = VersionVector::new();
/// // No `From<VersionVector>` (nor `new(vector)`): an assertion door would
/// // be the rejected newtype.
/// let forged = Cut::from(v);
/// ```
///
/// ```compile_fail
/// use minerva::metis::Cut;
/// // No `Default`: a defaulted cut would be a vector-free construction
/// // path. The empty cut is spelled `Cut::bottom()`.
/// let forged = Cut::default();
/// ```
///
/// ```compile_fail
/// use minerva::metis::{Cut, VersionVector};
/// let cut = Cut::bottom();
/// // No `Deref<Target = VersionVector>`: deref would expose every vector
/// // method through the witness. The borrow is the explicit `as_vector`.
/// fn takes_vector(_: &VersionVector) {}
/// takes_vector(&cut);
/// ```
///
/// `serde` is not a dependency, so its absence cannot be pinned by doctest;
/// the attest suite's negative-trait test holds that ban.
///
/// # The closures are theorems
///
/// Pointwise minimum, pointwise maximum, and whole-fiber restriction of
/// gap-free prefixes are gap-free prefixes. Each returns a witness because
/// the closure is a theorem about the vector lattice rather than a re-claim,
/// and each is pinned by property test.
///
/// # The one-way surrender
///
/// [`as_vector`](Self::as_vector) borrows,
/// [`into_vector`](Self::into_vector) surrenders, and surrender is one-way
/// because no public vector-taking constructor exists. That is the adoption bridge:
/// `tracker.report(crate::metis::Vouched::trust(peer, cut.as_vector()))` needs no signature change,
/// because the report's value was always a `&VersionVector`. `Cut` changes
/// the proof carried at the typed boundary, not the report's wire shape.
///
/// # The honest limitation
///
/// Structural gap-freedom is stable once constructed. Every semantic claim
/// around it remains the caller's burden: which replica holds the prefix,
/// whether a decoded sender was truthful, whether the value is current, and
/// whether the prefix is causally closed. A consumer needing any of those
/// facts must require its corresponding evidence rather than infer it from
/// `Cut`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Cut(VersionVector);
