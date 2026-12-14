extern crate alloc;

use alloc::collections::BTreeSet;

use crate::kairos::Kairos;
use crate::metis::{Cut, Dot, VersionVector};

use super::arrival::Admission;
use super::eviction::{DeclaredMembership, SealedMembership};
use super::gate::EpochAddress;
use super::{PredecessorRecordCommitment, RecordedEviction};

/// The replicated re-foundation record: "this epoch re-founds at cut `C`".
///
/// Its address pairs the lineage generation with its own minting dot, so two
/// concurrent declarations and a tuple reused after horizon eviction can
/// never be confused (requirement R5); its rank is the declaration's
/// [`Kairos`] stamp, the first component of the fixed winner rule. The carried
/// [`Cut`] is the sealed stratum's boundary. Local records are minted only by
/// [`Epochs::declare`](super::Epochs::declare) and
/// [`Epochs::declare_recorded`](super::Epochs::declare_recorded). Both read
/// the license from the caller's [`Stability`](crate::metis::Stability)
/// tracker and refuse a watermark that has not risen to the caller-declared
/// epoch basis. Declaration wire decoders also rebuild records: their cut is
/// proven gap-free at decode under a zero-exception budget (PRD 0025), so
/// the rebuilt `Cut` carries the same structural witness as a minted one.
/// What decode cannot establish is the sender's honesty; whether the
/// declarer truly delivered what its cut spells is a peer claim, judged
/// by the round (confirmation covers the winner or refuses), never by
/// the type (ruling R-97).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Declaration {
    /// The durable address: the lineage generation and the minting dot,
    /// each carrying its own law on the type (ruling R-91).
    pub(super) address: EpochAddress,
    pub(super) rank: Kairos,
    pub(super) cut: Cut,
    /// The declaration's sole membership act. The enum keeps admission and
    /// eviction mutually exclusive at every construction boundary.
    pub(super) membership: Option<DeclaredMembership>,
}

impl Declaration {
    /// The declaration's causal identity within its parent epoch.
    #[must_use]
    pub const fn dot(&self) -> Dot {
        self.address.declaration()
    }

    /// The durable epoch address: lineage generation plus declaration dot.
    #[must_use]
    pub const fn address(&self) -> EpochAddress {
        self.address
    }

    /// The declaration's stamp: the winner rule's leading component.
    #[must_use]
    pub const fn rank(&self) -> Kairos {
        self.rank
    }

    /// The cut the epoch re-founds at: the sealed stratum's boundary,
    /// structurally gap-free on the minted and the decoded path alike
    /// (ruling R-97), and identical at every member that agrees on the
    /// winner. On a locally minted declaration, the profile-specific
    /// [`Epochs::declare`](super::Epochs::declare) or
    /// [`Epochs::declare_recorded`](super::Epochs::declare_recorded) license
    /// additionally proves the declarer's own watermark rose to it. On a
    /// wire-rebuilt record that half is the declarer's claim, judged by the
    /// confirmation round.
    #[must_use]
    pub const fn cut(&self) -> &Cut {
        &self.cut
    }

    /// The membership boundary this declaration carries, or `None`.
    #[must_use]
    pub const fn admission(&self) -> Option<&Admission> {
        match &self.membership {
            Some(DeclaredMembership::Admission { admission, .. }) => Some(admission),
            None | Some(DeclaredMembership::Eviction(_)) => None,
        }
    }

    /// The tagging round's record commitment, present exactly when an
    /// admission is (PRD 0028 R7).
    #[must_use]
    pub const fn admission_commitment(&self) -> Option<PredecessorRecordCommitment> {
        match &self.membership {
            Some(DeclaredMembership::Admission { commitment, .. }) => Some(*commitment),
            None | Some(DeclaredMembership::Eviction(_)) => None,
        }
    }

    /// The recorded eviction this declaration carries, or `None`.
    #[must_use]
    pub const fn eviction(&self) -> Option<RecordedEviction> {
        match &self.membership {
            Some(DeclaredMembership::Eviction(eviction)) => Some(*eviction),
            None | Some(DeclaredMembership::Admission { .. }) => None,
        }
    }

    /// The fixed public winner key, `(rank, dot)`: the same shape the move
    /// replay orders by, so concurrent declarations resolve without
    /// negotiation.
    pub(super) const fn key(&self) -> (Kairos, Dot) {
        (self.rank, self.address.declaration())
    }

    /// Whether this declaration's witnessed past contains `dot`.
    pub(super) fn covers(&self, dot: Dot) -> bool {
        self.cut.as_vector().get(dot.station()) >= dot.counter()
    }
}

/// Opaque proof that this replica completed confirmation and adopted the
/// fixed winner.
///
/// Only [`Epochs::adopt`](super::Epochs::adopt) and
/// [`Epochs::adopt_recorded`](super::Epochs::adopt_recorded) construct this
/// witness. Holding a declaration is insufficient: it may still be
/// provisional or may lose the fixed race.
#[derive(Debug, PartialEq, Eq)]
pub struct Adopted {
    pub(super) declaration: Declaration,
}

impl Adopted {
    /// The fixed winning declaration.
    #[must_use]
    pub const fn declaration(&self) -> &Declaration {
        &self.declaration
    }

    /// The winning declaration's causal identity within its parent epoch.
    #[must_use]
    pub const fn dot(&self) -> Dot {
        self.declaration.dot()
    }

    /// The durable winning epoch address.
    #[must_use]
    pub const fn address(&self) -> EpochAddress {
        self.declaration.address()
    }

    /// The winning declaration's fixed-rule rank.
    #[must_use]
    pub const fn rank(&self) -> Kairos {
        self.declaration.rank()
    }

    /// The winning declaration's structurally witnessed stratum boundary.
    /// Adoption proves which declaration won; it does not add provenance to
    /// the frontier that a remote declarer claimed (ruling R-97).
    #[must_use]
    pub const fn cut(&self) -> &Cut {
        self.declaration.cut()
    }
}

/// A sealed epoch's retained record: the winning address, every candidate
/// address the window closed over, and the duplicate recognizer
/// (requirement R6).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SealedEpoch {
    /// The immutable lifecycle profile that produced this record.
    pub(super) profile: super::EpochProfile,
    /// The durable winning epoch address.
    pub(super) declaration: EpochAddress,
    /// Every candidate address the window closed over, the winner included.
    /// Losing declarations and their reports remain lawful duplicates.
    pub(super) candidates: BTreeSet<EpochAddress>,
    /// Every declaration dot the window accepted, displaced provisional
    /// records included: the generation's protocol-plane event ledger,
    /// candidate-count-bound.
    pub(super) protocol: BTreeSet<Dot>,
    /// The sealed join: active members' own-station adoption cuts plus every
    /// carried recorded-departure coordinate. An old-addressed dot at or
    /// below it is an already-delivered duplicate; one above it is a
    /// violation.
    pub(super) sealed_join: VersionVector,
    /// The record's sole membership act, copied from the winning declaration.
    pub(super) membership: Option<SealedMembership>,
}

impl SealedEpoch {
    /// The immutable lifecycle profile that produced this record.
    #[must_use]
    pub const fn profile(&self) -> super::EpochProfile {
        self.profile
    }

    /// The durable winning epoch address.
    #[must_use]
    pub const fn declaration(&self) -> EpochAddress {
        self.declaration
    }

    /// The sealed join of adoption reports and carried departures.
    #[must_use]
    pub const fn sealed_join(&self) -> &VersionVector {
        &self.sealed_join
    }

    /// Whether `declaration` was a candidate of this seal's window, the
    /// winner included.
    #[must_use]
    pub fn contains(&self, declaration: EpochAddress) -> bool {
        self.candidates.contains(&declaration)
    }

    /// Every candidate address this seal closed over, the winner included,
    /// ascending. This is the seal's first retained set, mirrored from the
    /// wire twin's `candidates` read so a certificate layer binds over both
    /// retained sets from the live entry without cloning a record. The S287
    /// under-coverage rule names both sets as part of the covered tuple.
    pub fn candidates(&self) -> impl Iterator<Item = EpochAddress> + '_ {
        self.candidates.iter().copied()
    }

    /// The membership boundary this record carries, or `None`.
    #[must_use]
    pub const fn admission(&self) -> Option<&Admission> {
        match &self.membership {
            Some(SealedMembership::Admission(admission)) => Some(admission),
            None | Some(SealedMembership::Eviction(_)) => None,
        }
    }

    /// The recorded eviction this seal carries, or `None`.
    #[must_use]
    pub const fn eviction(&self) -> Option<RecordedEviction> {
        match &self.membership {
            Some(SealedMembership::Eviction(eviction)) => Some(*eviction),
            None | Some(SealedMembership::Admission(_)) => None,
        }
    }

    /// The declaration dots this seal accounts for: the winner's, every
    /// retired candidate's, and every displaced provisional record's, the
    /// generation's protocol-plane events outside the two document pairs.
    /// The consignment door derives its sealed-join coverage from this
    /// record. Nothing caller-claimed can mask a missing delivery, so the
    /// witnessed seam stays witnessed end to end. A declaration delivered
    /// and then displaced by its own predecessor still counts. Its dot raised
    /// floors everywhere, and losing it would wedge the consignment on
    /// `Incomplete` with no cure.
    pub fn declaration_dots(&self) -> impl Iterator<Item = Dot> + '_ {
        self.protocol.iter().copied()
    }
}
