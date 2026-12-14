use crate::metis::{Dot, RawDot};

use super::{CandidateContentCommitment, EpochAddress, EpochProfile, RecordedEviction};

/// The epoch lifecycle's typed refusals: PRD 0024's refusal vocabulary,
/// plus the adoption door's guard. Every variant names its evidence; none
/// is ever a guess or a positional re-anchor.
///
/// `#[non_exhaustive]` so a future refusal is additive.
#[non_exhaustive]
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum EpochRefusal {
    /// The opening frontier belongs to a different exact predecessor record.
    #[error(
        "epoch basis does not bind the current seal: expected {expected:?}, offered {offered:?}"
    )]
    BasisMismatch {
        /// The current predecessor, absent in the founding plane.
        expected: Option<EpochAddress>,
        /// The offered predecessor; equal addresses can still conceal different records.
        offered: Option<EpochAddress>,
    },
    /// A lifecycle door from the other immutable protocol profile was used.
    #[error("epoch profile mismatch: machine is {configured:?}, door requires {required:?}")]
    ProfileMismatch {
        /// The profile fixed at construction or rehydration.
        configured: EpochProfile,
        /// The profile required by the attempted door.
        required: EpochProfile,
    },
    /// A recorded-profile report names different content from the candidate
    /// bound at declaration entry.
    #[error("candidate content mismatch at {epoch:?}")]
    CandidateContentMismatch {
        /// The candidate address.
        epoch: EpochAddress,
        /// The commitment bound when the declaration entered.
        held: CandidateContentCommitment,
        /// The commitment carried by the attempted operation.
        offered: CandidateContentCommitment,
    },
    /// `EpochUnwitnessed` (R1): the declaration license is
    /// [`Stability::watermark_cut`](crate::metis::Stability::watermark_cut)
    /// and nothing else, and the tracker could
    /// not produce a witnessed cut (a bare report withdrew the witness, or
    /// nothing is stable yet).
    #[error("epoch unwitnessed: no watermark cut licenses a declaration")]
    Unwitnessed,
    /// `EpochUnrisen` (R1's risen half, ruling R-40): the witnessed
    /// watermark has not risen to the caller-declared epoch basis, so the
    /// declaration would re-found at a stratum that does not cover the
    /// generation's base. Witnessed is necessary, not sufficient: a fresh
    /// tracker witnesses the bottom cut, and a legal frontier is not a
    /// complete one. The evidence is the first basis entry the cut leaves
    /// uncovered.
    #[error("epoch unrisen: witnessed {witnessed} for station {station} is below basis {required}")]
    Unrisen {
        /// The first basis station the witnessed cut leaves uncovered.
        station: u32,
        /// The declared basis floor for `station`.
        required: u64,
        /// The witnessed watermark's count for `station`.
        witnessed: u64,
    },
    /// `EpochWindowOpen` (R5): one window is open at a time. Minting a new
    /// declaration causally after a delivered one and before the seal, or
    /// delivering a declaration the completed confirmation round proved
    /// cannot lawfully exist, refuses with the open window's address.
    #[error("epoch window open: declaration {open:?} is not yet sealed")]
    WindowOpen {
        /// The open window's provisional (or fixed) declaration dot.
        open: EpochAddress,
    },
    /// The adoption guard (R5's "no replica mints natively before the
    /// confirmation watermark fixes the winner"): the confirmation round
    /// has not completed under the delivery watermark, so there is no
    /// irrevocable winner to adopt.
    #[error("epoch unconfirmed: the confirmation watermark has not fixed a winner")]
    Unconfirmed,
    /// A declaration dot is already covered by its own witnessed cut.
    /// Declaration identity must be fresh in the old epoch's causal space.
    #[error("epoch declaration {dot} is not fresh above ceiling {ceiling}")]
    StaleDeclaration {
        /// The already-covered declaration identity.
        dot: Dot,
        /// The witnessed high water for `dot`'s station.
        ceiling: u64,
    },
    /// A declaration was minted by a station outside the active family.
    #[error("epoch declaration station {station} is outside the active family")]
    InactiveDeclarationStation {
        /// The inactive declaration minter.
        station: u32,
    },
    /// A confirmation report does not prove receipt of the declaration it
    /// names.
    #[error("epoch confirmation from {station} covers {covered}, below declaration {epoch:?}")]
    ConfirmationDoesNotCover {
        /// The declaration address being confirmed.
        epoch: EpochAddress,
        /// The reporting roster member.
        station: u32,
        /// The report's high water for the declaration minter.
        covered: u64,
    },
    /// `EpochAddressMiss` (R6): an old dot not covered by its epoch's
    /// sealed join, or a report or delta addressed to a declaration this
    /// replica has never seen. An active-family violation or a replay outside
    /// the lawful window is typed, evidence-carrying, and never absorbed.
    #[error("epoch address miss: dot {dot} is not covered by epoch {epoch:?}")]
    AddressMiss {
        /// The epoch address the traffic named.
        epoch: EpochAddress,
        /// The offending coordinate. `(station, 0)` when only the station
        /// is in evidence: a family refusal or a report door names its
        /// speaker, not an event, and the raw spelling carries that
        /// honestly ([`RawDot`], ruling R-91).
        dot: RawDot,
    },
    /// `EpochBeyondHorizon` (R6): the named epoch is below the caller's
    /// declared replay horizon (or was never sealed at all, which the
    /// machine can no longer distinguish), so duplicate cannot be told from
    /// violation and the machine refuses to guess.
    #[error("epoch beyond horizon: {epoch:?} is below the retained lineage")]
    BeyondHorizon {
        /// The epoch address the traffic named.
        epoch: EpochAddress,
    },
    /// A tagged declaration whose boundary's base is not this machine's
    /// newest sealed record (PRD 0028 R2). Prevents, on agreed inputs: by
    /// the time a declaration for this generation folds, every honest
    /// replica holds the same predecessor record, so this refusal is
    /// identical everywhere. Unreachable from an honest declarer, whose
    /// machine tags only a round it located against the same lineage.
    #[error("admission base discord: offered {offered:?}, sealed {sealed:?}")]
    AdmissionBaseDiscord {
        /// The tagged boundary's base.
        offered: EpochAddress,
        /// This machine's newest sealed address, `None` before a first
        /// seal.
        sealed: Option<EpochAddress>,
    },
    /// A tagged declaration admitting a station already on the roster
    /// (PRD 0028 R2). Prevents, on agreed inputs; with R-84's permanent
    /// roster seats this is also the door that refuses a departed station
    /// re-entering under its own identity.
    #[error("admission already present: station {station} is on the roster")]
    AdmissionAlreadyPresent {
        /// The joining station already present.
        station: u32,
    },
    /// An eviction-tagged declaration has no completed local departure round
    /// that assents to the exact pair. A peer claim cannot create local
    /// departure evidence.
    #[error("unassented eviction: offered {offered:?}")]
    UnassentedEviction {
        /// The peer-claimed eviction pair.
        offered: RecordedEviction,
    },
    /// A recorded-profile candidate omitted the completed local departure.
    #[error("recorded eviction required: held {held:?}")]
    EvictionRequired {
        /// The completed machine-held departure that must ride the record.
        held: RecordedEviction,
    },
    /// A recorded-profile candidate disagrees with the completed local round.
    #[error("recorded eviction mismatch: offered {offered:?}, held {held:?}")]
    EvictionMismatch {
        /// The peer-claimed pair.
        offered: RecordedEviction,
        /// This machine's completed pair.
        held: RecordedEviction,
    },
    /// A recorded departure exists but has not completed, so no candidate
    /// may open before its membership act is settled.
    #[error("departure round for station {station} is incomplete")]
    DepartureIncomplete {
        /// The pending evictee.
        station: u32,
    },
    /// The completed machine round has not been installed into the caller's
    /// stability tracker, so the watermark still ranges over the evictee.
    #[error("departure {held:?} is not active in stability (attested {attested:?})")]
    DepartureNotActivated {
        /// The completed machine-held pair.
        held: RecordedEviction,
        /// The tracker coordinate, absent while the evictee remains active.
        attested: Option<u64>,
    },
    /// The recorded window's frozen substitution differs from the caller's
    /// current attestation set. No later lifecycle authority may be earned
    /// from a tracker whose membership evidence changed mid-window.
    #[error(
        "recorded substitution mismatch at station {station}: expected {expected:?}, attested {attested:?}"
    )]
    DepartureSubstitutionMismatch {
        /// The first captured-family station whose coordinate differs.
        station: u32,
        /// The coordinate fixed by the declaration, if this is the evictee.
        expected: Option<u64>,
        /// The tracker's current coordinate.
        attested: Option<u64>,
    },
    /// The stability meet ranges over a different family than the recorded
    /// window captured. Bare abandonment cannot alter a frozen substitution.
    #[error(
        "recorded family mismatch at station {station}: expected surviving {expected_surviving}, observed {surviving}"
    )]
    DepartureFamilyMismatch {
        /// The first station whose participation differs.
        station: u32,
        /// Whether the frozen window requires the station in the meet.
        expected_surviving: bool,
        /// Whether the tracker currently includes it in the meet.
        surviving: bool,
    },
    /// The tracker contains surviving stations outside the captured family.
    #[error(
        "recorded family size mismatch: expected {expected_survivors} survivors, observed {survivors}"
    )]
    DepartureFamilySizeMismatch {
        /// The survivor count implied by the frozen substitution.
        expected_survivors: usize,
        /// The tracker meet's current survivor count.
        survivors: usize,
    },
    /// The supplied tracker was built over a different permanent roster.
    #[error("recorded roster mismatch at station {station}: expected membership {expected_member}")]
    DepartureRosterMismatch {
        /// The first station present on only one side.
        station: u32,
        /// Whether the station belongs to the machine's permanent roster.
        expected_member: bool,
    },
    /// A local recorded operation tried to spend another station's durable
    /// departure fence.
    #[error("departure round belongs to station {held}, local operation names station {station}")]
    DepartureVoiceMismatch {
        /// The station whose local fence the held round records.
        held: u32,
        /// The declaring or adopting station.
        station: u32,
    },
    /// A tagged winner this machine has not endorsed (PRD 0028 R2, ruling
    /// R-89): the adoption is the assent, and it reads this machine's own
    /// arrival round, never the network. Prevents: the winner's adoption
    /// round cannot complete anywhere without every speaking member's
    /// assent, so a fabricated boundary wedges before any seal exists
    /// instead of riding into an agreed record. Recoverable by
    /// [`Epochs::open_arrival`](super::Epochs::open_arrival) over the same
    /// boundary.
    #[error(
        "unassented admission: winner {winner:?} carries a boundary this machine did not endorse"
    )]
    UnassentedAdmission {
        /// The tagged winner awaiting this machine's assent.
        winner: EpochAddress,
    },
}
