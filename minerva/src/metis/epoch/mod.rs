//! The epoch lifecycle: declaration, confirmation, adoption, seal
//! (PRD 0024 stage two).
//!
//! [`Epochs`] records one replica's re-foundation rounds and owns exactly one
//! question: when a re-foundation is *licensed*, and when it is *settled*.
//! The fold itself is [`Rhapsody::refound`](crate::metis::Rhapsody::refound);
//! old-addressed judgment is [`EpochShadow`]; cadence, transport, and
//! membership stay caller-side.
//!
//! # The rounds
//!
//! [`declare`](Epochs::declare) mints a [`Declaration`] only over a witnessed
//! [`Stability::watermark_cut`] that has *risen* to the caller-declared epoch
//! basis, so the sealed stratum is complete and identical everywhere before a
//! window opens. Witnessed is not risen: a fresh tracker witnesses the bottom
//! cut, and declaring on that alone opens a window no replica can adopt
//! ([`EpochRefusal::Unwitnessed`], [`EpochRefusal::Unrisen`]).
//!
//! A delivered declaration is *provisional*. Members keep minting
//! old-addressed and each returns a confirmation report: its delivered cut at
//! delivery. Any concurrent declaration was minted before its own minter's
//! confirmation cut, so once the watermark covers the join of those cuts the
//! candidate set is complete everywhere and every member latches the same
//! winner by the public `(rank, dot)` rule. Losers stay visible as superseded
//! candidates rather than being dropped.
//!
//! Members then [`adopt`](Epochs::adopt) and report their own-station cut.
//! The seal fires when the watermark covers the join of those reports: no
//! old-addressed delta can lawfully remain in flight, the window closes, and
//! the sealed join retires into the lineage as the duplicate recognizer.
//!
//! # The lineage horizon
//!
//! The lineage retains the last `k` sealed recognizers, `k` caller-declared.
//! Within it, [`recognize`](Epochs::recognize) answers an old-addressed dot
//! with the duplicate verdict or [`EpochRefusal::AddressMiss`]; below it the
//! machine cannot tell duplicate from violation and refuses to guess
//! ([`EpochRefusal::BeyondHorizon`]). A transport replaying frames older than
//! `k` sealed epochs is outside the contract the caller declared.
//!
//! # What the machine trusts
//!
//! [`EpochProfile::CrashOnly`] retains the original crash-only honest-peer
//! contract. [`EpochProfile::Recorded`] binds every report to immutable
//! candidate content and admits a departure only from a durable, exact-match
//! machine-held round. The profile is fixed when the machine is constructed or
//! rehydrated, never selected by a declaration.
//!
//! Reports are cut claims this crate cannot verify (PRD 0011 R8). The roster records permanent occupied seats; admissions
//! widen it and departures never narrow it. The active family is the set the
//! epoch rounds consume. It must match the caller's [`Stability`] tracker,
//! since a mismatch misreads the watermark. The caller rebuilds that tracker
//! from recorded membership state at each seal. A silent active member freezes
//! both rounds, which stalls without corrupting.
//!
//! [`Vouched`] binds a peer's claim to the station that made it. That closes
//! *misattribution* and not equivocation: a Byzantine station can validly
//! vouch different claims to different peers, and detecting the contradiction
//! needs cross-member evidence this crate structurally cannot hold.
//!
//! # Two duties the types do not carry
//!
//! *A seal record is certifiable only once its consignment is accepted.*
//! [`try_seal`](Epochs::try_seal) returning a [`SealedEpoch`] means this
//! replica's rounds completed, not that its peers hold the same record. Under
//! equivocated reports those differ, and
//! [`EpochShadow::consign`](crate::metis::EpochShadow::consign) is where the
//! difference is caught and the sole earned mint of [`Consigned`], which a caller
//! binds its certificate over. Acceptance is a *local* fact: no quorum, no
//! signature, no evidence a peer accepted the same record.
//!
//! *Each entry door re-proves a different subset of the ledger invariants*,
//! because each arrives with a different warrant. The audit table is
//! `docs/metis-epoch-entry-doors.adoc`; the Byzantine failure surface is
//! mapped in `tests/fleet/byzantine.rs`.

extern crate alloc;

mod arrival;
mod basis;
mod bootstrap;
mod commitment;
mod consigned;
mod departure;
mod error;
mod eviction;
mod gate;
mod preparation;
mod profile;
mod record;
mod retained_ground;
mod run;
mod shadow;
mod snapshot;
mod state;
mod vouched;
mod wire;

pub use arrival::{Admission, ArrivalRefusal, ArrivalRound, Endorsement};
pub use basis::{EpochBasis, EpochBasisError};
pub use bootstrap::EpochBootstrapError;
pub use commitment::{CandidateContentCommitment, CandidateReference, PredecessorRecordCommitment};
pub use consigned::Consigned;
pub use departure::EpochDepartureError;
pub use error::EpochRefusal;
pub use eviction::RecordedEviction;
pub use gate::{EpochAddress, EpochAdoptionMismatch, EpochGate, InvalidEpochAddress};
pub use preparation::{EpochPreparation, EpochPreparationFold, EpochPreparationMiss};
pub use profile::EpochProfile;
pub use record::{Adopted, Declaration, SealedEpoch};
pub use retained_ground::{
    RetainedBoundary, RetainedGroundClaim, RetainedGroundError, RetainedGroundVerifier,
    RetainedMembership, VerifiedRetainedGround,
};
#[cfg(feature = "instrumentation")]
pub use shadow::EpochShadowProfile;
pub use shadow::{
    EpochConsignment, EpochConsignmentError, EpochProjection, EpochShadow, EpochStratum,
    EpochStratumError, EpochTransition, SweptIdentity,
};
pub use snapshot::{
    EpochLedgerCollection, EpochLedgerDecodeBudget, EpochLedgerDecodeError, EpochLedgerEncodeError,
    EpochLedgerRehydrateError, EpochLedgerSnapshot, EpochLedgerVectorField,
};
pub use state::Epochs;
use state::{Candidates, LatchedWinner, ProfileState, Round, Window};
pub use vouched::Vouched;
pub use wire::{
    AdoptionReportDecodeError, AdoptionReportRecord, ConfirmationDecodeError, ConfirmationRecord,
    ContentBoundAdoptionReportRecord, ContentBoundConfirmationRecord, DeclarationDecodeError,
    EndorsementDecodeBudget, EndorsementDecodeError, LineageNode, LineageProofDecodeBudget,
    LineageProofDecodeError, LineageProofEntry, LineageProofRecord, SealDecodeBudget,
    SealDecodeError, SealRecord, WireCutError,
};
