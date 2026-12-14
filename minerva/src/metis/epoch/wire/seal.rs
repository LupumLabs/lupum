extern crate alloc;

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;

use crate::metis::dot::Dot;
use crate::metis::dot_set::HAVE_SET_WIRE_HEADER_LEN;
use crate::metis::{HaveSetEncodeError, VersionVector};

use super::super::SealedEpoch;
use super::super::arrival::Admission;
use super::super::eviction::SealedMembership;
use super::super::gate::EpochAddress;
use super::super::{EpochProfile, RecordedEviction};
use super::shared::{
    WIRE_ADDRESS_LEN, WIRE_DOT_LEN, cut_embedding_len, encode_address_into, encode_cut_into,
    encode_dot_into,
};

mod decode;
mod error;

pub use decode::SealDecodeBudget;
pub use error::SealDecodeError;

/// Version tag for the canonical seal wire encoding.
const SEAL_WIRE_V1: u8 = 0x01;
/// Version tag for the admission-bearing sibling encoding (PRD 0028 R7,
/// ruling R-89): the version-1 layout followed by one admission section.
/// Emitted exactly when the record carries an admission, so each version
/// keeps its own canonical bijection; a version-1 reader refuses it as
/// [`SealDecodeError::UnknownVersion`], which is the fail-closed shed
/// guard. An admission never drops silently out of a spelling.
const SEAL_WIRE_V2: u8 = 0x02;
/// Version tag for the eviction-bearing sibling encoding (PRD 0029 R1).
const SEAL_WIRE_V3: u8 = 0x03;
/// Recorded-profile sibling without a membership act.
const SEAL_WIRE_V4: u8 = 0x04;
/// Recorded-profile sibling carrying an admission.
const SEAL_WIRE_V5: u8 = 0x05;
/// Recorded-profile sibling carrying an eviction.
const SEAL_WIRE_V6: u8 = 0x06;
/// Version, winner, two empty sets, and an empty join.
pub(super) const SEAL_WIRE_MIN_LEN: usize = 1 + WIRE_ADDRESS_LEN + 4 + 4 + HAVE_SET_WIRE_HEADER_LEN;

/// A sealed epoch's record in wire shape (S284; the PRD 0025 kind-8
/// payload): the winning address, two distinct retained sets, and sealed
/// join.
///
/// The decoded value is a peer claim. Live receivers compare it with
/// their locally derived [`SealedEpoch`]; bootstrap installation remains
/// gated by [`Epochs::bootstrap`](crate::metis::Epochs::bootstrap).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SealRecord {
    profile: EpochProfile,
    declaration: EpochAddress,
    candidates: BTreeSet<EpochAddress>,
    protocol: BTreeSet<Dot>,
    sealed_join: VersionVector,
    membership: Option<SealedMembership>,
}

impl SealRecord {
    /// Spells a locally derived seal as a report record. The immutable profile
    /// and membership act jointly select one canonical sibling.
    #[must_use]
    pub fn from_sealed(sealed: &SealedEpoch) -> Self {
        Self {
            profile: sealed.profile,
            declaration: sealed.declaration,
            candidates: sealed.candidates.clone(),
            protocol: sealed.protocol.clone(),
            sealed_join: sealed.sealed_join.clone(),
            membership: sealed.membership.clone(),
        }
    }

    /// The immutable lifecycle profile that produced this seal.
    #[must_use]
    pub const fn profile(&self) -> EpochProfile {
        self.profile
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

    /// The winning epoch address.
    #[must_use]
    pub const fn declaration(&self) -> EpochAddress {
        self.declaration
    }

    /// The sealed join of adoption reports and carried departures.
    #[must_use]
    pub const fn sealed_join(&self) -> &VersionVector {
        &self.sealed_join
    }

    /// The candidate addresses, winner included, ascending.
    pub fn candidates(&self) -> impl Iterator<Item = EpochAddress> + '_ {
        self.candidates.iter().copied()
    }

    /// The protocol declaration-dot ledger, ascending.
    pub fn declaration_dots(&self) -> impl Iterator<Item = Dot> + '_ {
        self.protocol.iter().copied()
    }

    /// Encodes this record as its canonical profile-and-membership sibling.
    ///
    /// # Errors
    ///
    /// Returns [`HaveSetEncodeError`] if the embedded sealed join is not
    /// v1-encodable.
    pub fn to_bytes(&self) -> Result<Vec<u8>, HaveSetEncodeError> {
        let mut out = Vec::with_capacity(self.encoded_len()?);
        out.push(match (self.profile, &self.membership) {
            (EpochProfile::CrashOnly, None) => SEAL_WIRE_V1,
            (EpochProfile::CrashOnly, Some(SealedMembership::Admission(_))) => SEAL_WIRE_V2,
            (EpochProfile::CrashOnly, Some(SealedMembership::Eviction(_))) => SEAL_WIRE_V3,
            (EpochProfile::Recorded, None) => SEAL_WIRE_V4,
            (EpochProfile::Recorded, Some(SealedMembership::Admission(_))) => SEAL_WIRE_V5,
            (EpochProfile::Recorded, Some(SealedMembership::Eviction(_))) => SEAL_WIRE_V6,
        });
        encode_address_into(&mut out, self.declaration);
        let candidate_count = u32::try_from(self.candidates.len()).unwrap_or(u32::MAX);
        out.extend_from_slice(&candidate_count.to_be_bytes());
        for candidate in &self.candidates {
            encode_address_into(&mut out, *candidate);
        }
        let ledger_count = u32::try_from(self.protocol.len()).unwrap_or(u32::MAX);
        out.extend_from_slice(&ledger_count.to_be_bytes());
        for &dot in &self.protocol {
            encode_dot_into(&mut out, dot);
        }
        encode_cut_into(&mut out, &self.sealed_join)?;
        if let Some(SealedMembership::Admission(admission)) = &self.membership {
            encode_address_into(&mut out, admission.base());
            let joiner_count = u32::try_from(admission.joiners().count()).unwrap_or(u32::MAX);
            out.extend_from_slice(&joiner_count.to_be_bytes());
            for joiner in admission.joiners() {
                out.extend_from_slice(&joiner.to_be_bytes());
            }
        } else if let Some(SealedMembership::Eviction(eviction)) = self.membership.as_ref() {
            out.extend_from_slice(&eviction.station().to_be_bytes());
            out.extend_from_slice(&eviction.bound().to_be_bytes());
        }
        Ok(out)
    }

    /// The exact frame length, computed allocation-free.
    ///
    /// # Errors
    ///
    /// Returns [`HaveSetEncodeError`] under the same condition as [`to_bytes`](Self::to_bytes).
    pub fn encoded_len(&self) -> Result<usize, HaveSetEncodeError> {
        Ok(1 + WIRE_ADDRESS_LEN
            + 4
            + self.candidates.len() * WIRE_ADDRESS_LEN
            + 4
            + self.protocol.len() * WIRE_DOT_LEN
            + cut_embedding_len(&self.sealed_join)?
            + match &self.membership {
                None => 0,
                Some(SealedMembership::Admission(admission)) => {
                    WIRE_ADDRESS_LEN + 4 + admission.joiners().count() * 4
                }
                Some(SealedMembership::Eviction(_)) => 12,
            })
    }

    pub(super) fn migrate_recorded(&mut self, departures: &BTreeMap<u32, u64>) {
        self.profile = EpochProfile::Recorded;
        for (&station, &bound) in departures {
            self.sealed_join.observe(station, bound);
        }
    }
}
