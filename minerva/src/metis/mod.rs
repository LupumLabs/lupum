//! Causal decisions over [`Kairos`](crate::kairos::Kairos) stamps.
//!
//! A total order respects causality but cannot detect concurrency. This module
//! adds the missing partial-order state and the machines that consume it.
//!
//! # Core primitives
//!
//! - [`VersionVector`] detects causal order and concurrency.
//! - [`Ideal`] buffers disordered [`Event`] values behind a caller-chosen
//!   [`Gate`]. [`Causal`], [`Fifo`], and [`And`] provide standard gates.
//! - [`Producer`] mints the send half of causal broadcast. Receipt and delivery
//!   remain separate operations.
//! - [`Stability`] meets attributed application-progress reports over the
//!   declared family. Durability, report truth, and reclamation remain caller premises.
//! - [`DotSet`] records exactly which dots arrived, in any order. Its
//!   [`floor`][DotSet::floor] is a genuine cut. Its
//!   [`high_water`][DotSet::high_water] can run past holes, so it is an
//!   upper bound of a cut, never a stability report.
//! - [`Dotted`] combines a [`DotStore`] with its causal context. Its merge
//!   supports replicated removal without resurrection.
//! - [`Composer`] mints dots and absorbs attributed deltas for one causal pair.
//!   [`Purview`] tracks, per peer, the context attributed by the caller's
//!   receive boundary.
//! - [`Influence`] is a reflexive relation over a bounded station set. Its
//!   temporal product records propagation through a specified graph sequence.
//!   Agreement bounds require the declared graph-family and schedule premises.
//! - [`Spoiler`] is the negative certificate that two states of finite
//!   labelled transition systems are not bisimilar: one challenge per pair
//!   with every reply cited. [`Spoiler::check`] recomputes it against two
//!   systems given as [`Steps`] tables, one per label, and reports the
//!   verified depth; a refusal is never an answer.
//! - [`SignedEnvelope`] is the declared envelope of signed dependencies of a
//!   door set over a bounded station set. [`SignedEnvelope::admits`] decides
//!   the exact universal law under unit updates: every inflationary network
//!   inside the envelope is fork-free from every seed exactly when no station
//!   that may retain its value may be lowered by another; a [`Refusal`] names
//!   the pair. [`SignedEnvelope::is_monotone`] is the stricter law the jump
//!   discipline needs. The caller must relate its target to those permissions.
//! - [`RankedProgram`] checks a bounded expression forest and descending blocker
//!   ranks. [`RankedExecution`] performs unit selections and tests demand
//!   completion; its generated-model correspondence remains scoped by the proofs.
//! - [`PetriNet`] checks a dense weighted P/T net. [`PetriExecution`] owns the
//!   marking and opaque local state; [`PetriFiring`] binds one prepared firing
//!   to an exclusive execution borrow. Provider failure leaves owned state intact
//!   when the provider respects its borrowed-input contract.
//!
//! [`AffineSegment`] checks exact unit-velocity delays on the closed unit interval.
//! Its canonical rational source, positive duration, and endpoint are immutable.
//! [`AffineStep`] binds a checked delay or contact reset to live execution.
//!
//! [`Spoiler`], [`Steps`] and their supporting types are `issy::bisimulation`'s
//! types, re-exported here.
//!
//! # Stores and reads
//!
//! [`DotFun`] stores values by dot. [`DotAgreement`] checks shared bindings
//! across batches of stores. [`DotMap`] composes stores by caller key.
//! [`Rhapsody`] stores an ordered sequence. Its span projection distinguishes
//! malformed, unavailable, and unplaced boundaries using current state only.
//! [`Spot`] combines register, map, and sequence shapes under one identity.
//! [`DisplayPolicy`] compiles permitted key-presence observations for a
//! bounded set of dots. Each [`DisplayMonitor`] follows one copy.
//!
//! Restriction scopes prevent a verdict for one station family from use in
//! another family. Difference reads report the state that one replica owes
//! another. Wire decoders validate canonical form under explicit allocation
//! bounds.
//!
//! # Epochs and membership
//!
//! [`Epochs`] runs the sealed-epoch lifecycle: declaration, confirmation,
//! adoption, seal. [`EpochLedgerSnapshot`] is its canonical checkpoint.
//! [`EpochGate`] holds native epoch traffic until the adoption witness fixes
//! its address; [`EpochIdeal`] is the buffered form. Recorded membership
//! rides the same rounds: [`ArrivalRound`] collects [`Endorsement`] values
//! for an [`Admission`], and the [`Stability`] departure door narrows its
//! active family with typed refusals.
//!
//! # Witnesses
//!
//! [`Cut`], [`ClosedCut`], [`Received`], and [`Retired`] make distinct
//! boundary facts types. `Cut` proves structural gap freedom, not provenance;
//! `ClosedCut` proves cross-station causal closure over one shared history;
//! `Received` records a merged context with its caller-vouched source;
//! `Retired` carries the retirement fold's application claim. Consuming seams
//! require the fact they use rather than a bare set. Public `trust` constructors
//! transfer the obligation to the caller; possession cannot distinguish an
//! earned value from an assertion when both constructors return the same type.
//!
//! # Causal histories
//!
//! [`CausalHistory`] validates a bounded history interval above a
//! [`ClosedCut`] base and exposes its order: frontier traversal
//! ([`HistoryWalk`]), antichain layers, schedule counts exact below their
//! saturation ceiling, budgeted enumeration, and the stamp-least normal form. Read-only and
//! process-local; semantic commutation stays the consumer's proof (R-98).
//!
//! Minerva does not choose trust, conflict-resolution, retry, reclamation, or
//! membership policy. Callers make those decisions from typed results and
//! witness values.
//!
//! [`VersionVector`]: crate::metis::VersionVector
//! [`Ideal`]: crate::metis::Ideal
//! [`Event`]: crate::metis::Event
//! [`Gate`]: crate::metis::Gate
//! [`Causal`]: crate::metis::Causal
//! [`Fifo`]: crate::metis::Fifo
//! [`And`]: crate::metis::And
//! [`Producer`]: crate::metis::Producer
//! [`Stability`]: crate::metis::Stability
//! [`DotSet`]: crate::metis::DotSet
//! [DotSet::floor]: crate::metis::DotSet::floor
//! [DotSet::high_water]: crate::metis::DotSet::high_water
//! [`Dotted`]: crate::metis::Dotted
//! [`DotStore`]: crate::metis::DotStore
//! [`DotFun`]: crate::metis::DotFun
//! [`DotMap`]: crate::metis::DotMap
//! [`Rhapsody`]: crate::metis::Rhapsody
//! [`Spot`]: crate::metis::Spot
//! [`Epochs`]: crate::metis::Epochs
//! [`EpochLedgerSnapshot`]: crate::metis::EpochLedgerSnapshot
//! [`EpochGate`]: crate::metis::EpochGate
//! [`EpochIdeal`]: crate::metis::EpochIdeal
//! [`ArrivalRound`]: crate::metis::ArrivalRound
//! [`Endorsement`]: crate::metis::Endorsement
//! [`Admission`]: crate::metis::Admission
//! [`Cut`]: crate::metis::Cut
//! [`ClosedCut`]: crate::metis::ClosedCut
//! [`CausalHistory`]: crate::metis::CausalHistory
//! [`HistoryWalk`]: crate::metis::HistoryWalk
//! [`Received`]: crate::metis::Received
//! [`Retired`]: crate::metis::Retired
//! [`Composer`]: crate::metis::Composer
//! [`Purview`]: crate::metis::Purview
//! [`Influence`]: crate::metis::Influence

mod agreement;
mod attest;
mod causal_store;
mod checked_producer;
mod composer;
mod display;
mod dot;
mod dot_fun;
mod dot_set;
mod envelope;
mod epoch;
mod event;
mod gate;
mod history;
mod ideal;
mod influence;
mod metathesis;
mod petri;
mod producer;
mod purview;
mod ranked;
mod retirement;
mod rhapsody;
mod scholia;
mod scope;
mod span;
mod spot;
mod stability;
// The harness tree is a test module in every ordinary build. Under
// `--cfg fuzzing` its fleet slice compiles too, so the coverage-guided
// leg drives the shipped recipe instead of a copy of it (ruling R-71's
// named path; `fuzz_harness` below is the whole exposure).
//
// Two mutually exclusive declarations rather than one `any(test, fuzzing)`
// gate, deliberately: clippy recognizes harness code by the *literal*
// `#[cfg(test)]` attribute on an ancestor module and suppresses the lints
// that only make sense for shipped surface (const-ness, clone-assignment)
// there. A combined gate silently un-suppresses them across the whole
// harness tree, which would put pre-existing test code under the shipped
// crate's lint contract.
#[cfg(fuzzing)]
pub mod fuzz_harness;
#[cfg(test)]
#[doc(hidden)]
pub mod tests;
#[cfg(all(fuzzing, not(test)))]
mod tests;
mod version_vector;

pub use agreement::DotAgreement;
pub use attest::{ClosedCut, Cut};
pub use causal_store::{DotCollision, DotMap, DotMapIter, DotStore, Dotted, UncoveredDot};
pub use composer::Composer;
pub use display::{DisplayMonitor, DisplayPolicy, DisplayPolicyError, DisplayRefusal};
pub use dot::{Dot, InvalidDot, RawDot};
pub use dot_fun::{DotFun, DotFunIter};
pub use dot_set::{
    DotSet, DotSetIter, DotSetStation, HaveSetDecodeBudget, HaveSetDecodeError, HaveSetEncodeError,
    HaveSetFrameV1,
};
pub use envelope::{ENVELOPE_MAX_STATIONS, Refusal, SignedEnvelope};
#[cfg(feature = "instrumentation")]
pub use epoch::EpochShadowProfile;
pub use epoch::{
    Admission, Adopted, AdoptionReportDecodeError, AdoptionReportRecord, ArrivalRefusal,
    ArrivalRound, CandidateContentCommitment, CandidateReference, ConfirmationDecodeError,
    ConfirmationRecord, Consigned, ContentBoundAdoptionReportRecord,
    ContentBoundConfirmationRecord, Declaration, DeclarationDecodeError, Endorsement,
    EndorsementDecodeBudget, EndorsementDecodeError, EpochAddress, EpochAdoptionMismatch,
    EpochBasis, EpochBasisError, EpochBootstrapError, EpochConsignment, EpochConsignmentError,
    EpochDepartureError, EpochGate, EpochLedgerCollection, EpochLedgerDecodeBudget,
    EpochLedgerDecodeError, EpochLedgerEncodeError, EpochLedgerRehydrateError, EpochLedgerSnapshot,
    EpochLedgerVectorField, EpochPreparation, EpochPreparationFold, EpochPreparationMiss,
    EpochProfile, EpochProjection, EpochRefusal, EpochShadow, EpochStratum, EpochStratumError,
    EpochTransition, Epochs, InvalidEpochAddress, LineageNode, LineageProofDecodeBudget,
    LineageProofDecodeError, LineageProofEntry, LineageProofRecord, PredecessorRecordCommitment,
    RecordedEviction, RetainedBoundary, RetainedGroundClaim, RetainedGroundError,
    RetainedGroundVerifier, RetainedMembership, SealDecodeBudget, SealDecodeError, SealRecord,
    SealedEpoch, SweptIdentity, VerifiedRetainedGround, Vouched, WireCutError,
};
pub use event::Event;
pub use gate::{
    And, AndProgress, Causal, Fifo, Gate, GateLawCheckError, GateLawPoint, ReleaseDrivenGate,
    check_gate_laws,
};
pub use history::{
    CausalHistory, HistoryBudget, HistoryError, HistoryWalk, ScheduleBudgetExhausted,
    ScheduleRankRefusal, WalkError,
};
pub use ideal::{AtCapacity, BoundedInsert, CausalIdeal, FifoIdeal, Ideal, Released};
pub use influence::{INFLUENCE_MAX_STATIONS, Influence};
pub use petri::fusion as petri_fusion;
pub use petri::{
    AffineCheckError, AffineContent, AffineContentError, AffineDelayError, AffineDuration,
    AffineDurationError, AffinePreparationError, AffineRequest, AffineSegment, AffineStep,
    CROSSING_MAX_GUARDS, CrossingBracket, CrossingClear, CrossingError, CrossingFlow,
    CrossingOutcome, CrossingSearch, PetriActionRef, PetriAllocationError, PetriArcSide,
    PetriAssembly, PetriAssemblyError, PetriAssemblyLimits, PetriCompiledExpression,
    PetriComponent, PetriEvent, PetriExecution, PetriExpression, PetriExpressionBound,
    PetriExpressionError, PetriExpressionLimits, PetriFiring, PetriInvariant, PetriInvariantError,
    PetriLimits, PetriLink, PetriNamedComponent, PetriNamedEvent, PetriNet, PetriPort, PetriScope,
    PetriSelectionError, PetriTransition, PetriValidationError,
};
pub use ranked::{
    RankedCompletion, RankedExecution, RankedGuard, RankedLimits, RankedNumeric, RankedProgram,
    RankedResource, RankedRow, RankedRun, RankedSelectionError, RankedStateError, RankedStep,
    RankedSyntax, RankedValidationError,
};
/// Native epoch traffic held until the adoption witness fixes its address.
pub type EpochIdeal<T> = Ideal<T, EpochGate>;
pub use checked_producer::{CheckedProducer, ProducerCounterExhausted, ProducerObserveError};
pub use issy::bisimulation::{
    Challenge, Fault, SPOILER_MAX_STATES, Shape, Spoiler, SpoilerBudget, SpoilerQuery,
    SpoilerRefusal, SpoilerResource, Steps, Verdict,
};
pub use metathesis::{Metatheses, MetathesesDecodeBudget, MetathesesDecodeError, Metathesis};
pub use producer::{ClockCarrier, Producer};
pub use purview::{Purview, Received};
pub use retirement::{Retired, Retirement};
pub use rhapsody::{
    AncestryAdmissionError, AncestryCoordinateError, AncestryQueryError, AncestryRelation, Anchor,
    Crossing, DanglingCause, DanglingEnds, ExactAncestry, Extent, Locus, MovementBatch,
    MovementBatchError, OrderWalk, OrderWalkRev, Recension, RefoundMap, RefoundMapDecodeBudget,
    RefoundMapDecodeError, RefoundStructuralComposeError, Refounded, Rhapsody, RhapsodyDecodeError,
    SnapshotDecodeError, UnsealedStratum, Verge,
};
#[cfg(feature = "instrumentation")]
pub use rhapsody::{AncestryProfile, RecensionProfile, RhapsodyProfile};
#[cfg(feature = "timing")]
pub use rhapsody::{
    MovementBatchMoveProfile, MovementCycleValidationProfile, MovementCycleValidationWork,
    MovementTopologyPhases, MovementTopologyProfile, MovementTopologyWork, ProfiledMovement,
};
pub use spot::{Kind, KindPlurality, Kinds, Spot, SpotContent};

/// The snapshot chain law's successor half, surfaced crate-internally for
/// the clock-fold agreement harness and its sampled twin (never public: the
/// codec is the consumer, the harness the auditor).
#[cfg(any(test, kani))]
pub(crate) use rhapsody::rank_successor;
pub use scholia::{Scholia, Scholion};
pub use scope::{Scope, Scoped, ScopedPeek, with_scope};
pub use stability::{
    AbandonRefusal, Abandoned, Departed, Departure, DepartureRefusal, Fenced, Stability,
    UnknownStation,
};
pub use version_vector::{
    DecodeError, Disagreement, EncodeError as VersionVectorEncodeError, Iter, VersionVector,
};
