//! Authenticated membership ground for retained-lineage bootstrap.

extern crate alloc;

use alloc::collections::{BTreeMap, BTreeSet};

use thiserror::Error;

use super::{EpochAddress, LineageNode, LineageProofRecord};

/// The lineage position immediately before the oldest retained seal.
///
/// The node is carrier-owned. Minerva preserves it so the consumer's
/// verifier can authenticate the exact ground and suffix together.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RetainedBoundary {
    /// The retained proof starts at generation one.
    Origin {
        /// The carrier's origin node.
        node: LineageNode,
    },
    /// The retained proof continues after a sealed predecessor.
    Predecessor {
        /// The predecessor record address.
        record: EpochAddress,
        /// The predecessor's lineage node.
        node: LineageNode,
    },
}

impl RetainedBoundary {
    /// Builds the origin boundary.
    #[must_use]
    pub const fn origin(node: LineageNode) -> Self {
        Self::Origin { node }
    }

    /// Builds a boundary after one sealed predecessor.
    #[must_use]
    pub const fn predecessor(record: EpochAddress, node: LineageNode) -> Self {
        Self::Predecessor { record, node }
    }

    /// The carrier-owned node before the retained suffix.
    #[must_use]
    pub const fn node(self) -> LineageNode {
        match self {
            Self::Origin { node } | Self::Predecessor { node, .. } => node,
        }
    }

    /// The predecessor record, absent only at generation one.
    #[must_use]
    pub const fn record(self) -> Option<EpochAddress> {
        match self {
            Self::Origin { .. } => None,
            Self::Predecessor { record, .. } => Some(record),
        }
    }
}

/// Structural refusal while assembling an unverified retained-ground claim.
#[non_exhaustive]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum RetainedGroundError {
    /// Bootstrap requires at least one retained seal.
    #[error("retained ground has no lineage proof")]
    EmptyProof,
    /// A recorded fleet always retains at least one active member.
    #[error("retained ground has an empty active family")]
    EmptyFamily,
    /// An active member has no permanent roster seat.
    #[error("retained ground family member {station} is outside the roster")]
    FamilyOutsideRoster {
        /// The active station missing from the roster.
        station: u32,
    },
    /// Two historical-bound rows name the same inactive seat.
    #[error("retained ground repeats departure bound for station {station}")]
    DuplicateDeparture {
        /// The repeated station.
        station: u32,
    },
    /// A historical-bound row names an active or foreign seat.
    #[error("retained ground departure station {station} is not an inactive roster member")]
    UnexpectedDeparture {
        /// The active or foreign station.
        station: u32,
    },
    /// An inactive seat has no authenticated historical bound.
    #[error("retained ground omits departure bound for inactive station {station}")]
    MissingDeparture {
        /// The inactive station without a bound.
        station: u32,
    },
    /// Generation one must continue from the origin boundary.
    #[error("retained proof starts at generation one after a predecessor record")]
    PredecessorBeforeGenerationOne,
    /// A proof above generation one must name its immediate predecessor.
    #[error("retained proof starts at generation {oldest} without a predecessor record")]
    MissingPredecessor {
        /// The oldest retained generation.
        oldest: u64,
    },
    /// The predecessor record is not directly before the oldest retained seal.
    #[error(
        "retained proof starts at generation {oldest} after predecessor generation {predecessor}"
    )]
    NonAdjacentPredecessor {
        /// The oldest retained generation.
        oldest: u64,
        /// The offered predecessor generation.
        predecessor: u64,
    },
}

/// Membership and exact inactive-seat bounds in one named historical plane.
///
/// The three collections are one invariant: `family` is a subset of `roster`,
/// empty only when `roster` is empty, and `departures` has exactly one row for
/// every member of `roster \ family`. Zero is a value, not an absent row.
/// Bootstrap interprets these numbers in the oldest retained plane; snapshot
/// migration uses its explicitly authenticated newest closing plane. Neither
/// use supplies the successor plane's consigned basis.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RetainedMembership {
    roster: BTreeSet<u32>,
    family: BTreeSet<u32>,
    departures: BTreeMap<u32, u64>,
}

impl RetainedMembership {
    /// Builds structurally complete retained membership ground.
    ///
    /// # Errors
    ///
    /// Returns [`RetainedGroundError`] when a nonempty roster has an empty or
    /// foreign family, or the departure rows are duplicate, missing, active,
    /// or foreign. Empty membership remains representable for snapshot
    /// migration; retained bootstrap claims reject it at their own boundary.
    pub fn try_new(
        roster: impl IntoIterator<Item = u32>,
        family: impl IntoIterator<Item = u32>,
        departures: impl IntoIterator<Item = (u32, u64)>,
    ) -> Result<Self, RetainedGroundError> {
        let roster: BTreeSet<u32> = roster.into_iter().collect();
        let family: BTreeSet<u32> = family.into_iter().collect();
        if family.is_empty() && !roster.is_empty() {
            return Err(RetainedGroundError::EmptyFamily);
        }
        if let Some(&station) = family.iter().find(|station| !roster.contains(station)) {
            return Err(RetainedGroundError::FamilyOutsideRoster { station });
        }
        let mut bounds = BTreeMap::new();
        for (station, bound) in departures {
            if bounds.insert(station, bound).is_some() {
                return Err(RetainedGroundError::DuplicateDeparture { station });
            }
        }
        if let Some(&station) = bounds
            .keys()
            .find(|station| !roster.contains(station) || family.contains(station))
        {
            return Err(RetainedGroundError::UnexpectedDeparture { station });
        }
        if let Some(&station) = roster
            .difference(&family)
            .find(|station| !bounds.contains_key(station))
        {
            return Err(RetainedGroundError::MissingDeparture { station });
        }
        Ok(Self {
            roster,
            family,
            departures: bounds,
        })
    }

    /// The permanent roster.
    pub fn roster(&self) -> impl Iterator<Item = u32> + '_ {
        self.roster.iter().copied()
    }

    /// The active family.
    pub fn family(&self) -> impl Iterator<Item = u32> + '_ {
        self.family.iter().copied()
    }

    /// The exact inactive-seat bounds, ascending by station.
    pub fn departures(&self) -> impl Iterator<Item = (u32, u64)> + '_ {
        self.departures
            .iter()
            .map(|(&station, &bound)| (station, bound))
    }

    pub(super) const fn roster_set(&self) -> &BTreeSet<u32> {
        &self.roster
    }

    pub(super) const fn family_set(&self) -> &BTreeSet<u32> {
        &self.family
    }

    pub(super) const fn departure_map(&self) -> &BTreeMap<u32, u64> {
        &self.departures
    }
}

/// One unverified assertion that binds membership state to a retained suffix.
///
/// Construction proves local shape only. The carrier's authority must verify
/// the boundary node, complete membership state, and proof before this claim
/// can enter [`Epochs::bootstrap`](super::Epochs::bootstrap).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RetainedGroundClaim {
    membership: RetainedMembership,
    boundary: RetainedBoundary,
    newest: EpochAddress,
    proof: LineageProofRecord,
}

impl RetainedGroundClaim {
    /// Assembles one structurally valid, still-unverified claim.
    ///
    /// # Errors
    ///
    /// [`RetainedGroundError`] when membership has no active family, the proof
    /// is empty, or the boundary is not the oldest seal's immediate
    /// predecessor. Membership shape is proven by
    /// [`RetainedMembership::try_new`].
    pub fn try_new(
        membership: RetainedMembership,
        boundary: RetainedBoundary,
        proof: LineageProofRecord,
    ) -> Result<Self, RetainedGroundError> {
        if membership.family_set().is_empty() {
            return Err(RetainedGroundError::EmptyFamily);
        }
        let (Some(oldest), Some(newest)) = (proof.entries().first(), proof.entries().last()) else {
            return Err(RetainedGroundError::EmptyProof);
        };
        let newest = newest.seal().declaration();
        let oldest = oldest.seal().declaration().generation();
        match (oldest, boundary.record()) {
            (1, None) => {}
            (1, Some(_)) => return Err(RetainedGroundError::PredecessorBeforeGenerationOne),
            (oldest, None) => return Err(RetainedGroundError::MissingPredecessor { oldest }),
            (oldest, Some(predecessor))
                if predecessor.generation().checked_add(1) != Some(oldest) =>
            {
                return Err(RetainedGroundError::NonAdjacentPredecessor {
                    oldest,
                    predecessor: predecessor.generation(),
                });
            }
            _ => {}
        }

        Ok(Self {
            membership,
            boundary,
            newest,
            proof,
        })
    }

    /// The permanent roster at the retained boundary.
    pub fn roster(&self) -> impl Iterator<Item = u32> + '_ {
        self.membership.roster()
    }

    /// The active family at the retained boundary.
    pub fn family(&self) -> impl Iterator<Item = u32> + '_ {
        self.membership.family()
    }

    /// The authenticated historical bounds for every inactive seat.
    pub fn departures(&self) -> impl Iterator<Item = (u32, u64)> + '_ {
        self.membership.departures()
    }

    /// The position immediately before the retained suffix.
    #[must_use]
    pub const fn boundary(&self) -> RetainedBoundary {
        self.boundary
    }

    /// The exact retained proof this claim accompanies.
    #[must_use]
    pub const fn proof(&self) -> &LineageProofRecord {
        &self.proof
    }

    /// Authenticates this exact claim through a carrier-owned verifier.
    ///
    /// The verifier sees membership, historical bounds, boundary, and proof as one
    /// immutable value. Success consumes them into a capability, so a caller
    /// cannot later substitute a different suffix at bootstrap.
    ///
    /// # Errors
    ///
    /// Returns the verifier's typed refusal without producing a capability.
    pub fn verify<V>(self, verifier: &V) -> Result<VerifiedRetainedGround, V::Error>
    where
        V: RetainedGroundVerifier,
    {
        verifier.verify(&self)?;
        Ok(VerifiedRetainedGround { claim: self })
    }
}

/// Consumer capability that authenticates retained-ground claims.
///
/// Signature, certificate, and lineage-hash policy stay outside Minerva. The
/// verifier's error remains the caller's typed refusal vocabulary.
pub trait RetainedGroundVerifier {
    /// Carrier-specific authentication or splice refusal.
    type Error;

    /// Verifies the complete claim without mutating lifecycle state.
    ///
    /// # Errors
    ///
    /// Returns the implementation's typed authentication or splice refusal.
    fn verify(&self, claim: &RetainedGroundClaim) -> Result<(), Self::Error>;
}

/// Membership ground and retained proof accepted by one external authority.
///
/// The fields are private and the proof is owned, making a post-verification
/// ground/proof splice unrepresentable at the bootstrap door.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedRetainedGround {
    claim: RetainedGroundClaim,
}

impl VerifiedRetainedGround {
    /// The permanent roster at the retained boundary.
    pub fn roster(&self) -> impl Iterator<Item = u32> + '_ {
        self.claim.roster()
    }

    /// The active family at the retained boundary.
    pub fn family(&self) -> impl Iterator<Item = u32> + '_ {
        self.claim.family()
    }

    /// The authenticated historical bounds for every inactive seat.
    pub fn departures(&self) -> impl Iterator<Item = (u32, u64)> + '_ {
        self.claim.departures()
    }

    /// The authenticated retained boundary.
    #[must_use]
    pub const fn boundary(&self) -> RetainedBoundary {
        self.claim.boundary()
    }

    /// The authenticated proof, inseparable from its membership ground.
    #[must_use]
    pub const fn proof(&self) -> &LineageProofRecord {
        self.claim.proof()
    }

    pub(super) const fn roster_set(&self) -> &BTreeSet<u32> {
        self.claim.membership.roster_set()
    }

    pub(super) const fn family_set(&self) -> &BTreeSet<u32> {
        self.claim.membership.family_set()
    }

    pub(super) const fn departure_map(&self) -> &BTreeMap<u32, u64> {
        self.claim.membership.departure_map()
    }

    pub(super) const fn newest(&self) -> EpochAddress {
        self.claim.newest
    }
}
