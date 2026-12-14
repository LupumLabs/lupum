extern crate alloc;

use alloc::vec::Vec;

use crate::metis::dot_set::HAVE_SET_WIRE_HEADER_LEN;
use crate::metis::{Cut, HaveSetEncodeError};
use thiserror::Error;

use super::super::gate::{EpochAddress, InvalidEpochAddress};
use super::super::{CandidateContentCommitment, CandidateReference};
use super::error::WireCutError;
use super::shared::{
    WIRE_ADDRESS_LEN, cut_embedding_len, encode_address_into, encode_cut_into, read_address_parts,
};

/// Version tag for the canonical confirmation wire encoding.
const CONFIRMATION_WIRE_V1: u8 = 0x01;
/// Content-bound confirmation sibling for the recorded-eviction profile.
const CONFIRMATION_WIRE_V2: u8 = 0x02;
/// Version and candidate address.
const CONFIRMATION_WIRE_PREFIX_LEN: usize = 1 + WIRE_ADDRESS_LEN;
/// The fixed prefix plus an empty cut embedding.
const CONFIRMATION_WIRE_MIN_LEN: usize = CONFIRMATION_WIRE_PREFIX_LEN + HAVE_SET_WIRE_HEADER_LEN;
/// Version, content-bound candidate, and an empty cut embedding.
const CONTENT_BOUND_CONFIRMATION_WIRE_MIN_LEN: usize =
    CONFIRMATION_WIRE_PREFIX_LEN + 32 + HAVE_SET_WIRE_HEADER_LEN;

/// Decode failure for a confirmation wire frame.
#[non_exhaustive]
#[derive(Error, Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConfirmationDecodeError {
    /// The leading version byte is not recognized.
    #[error("unknown confirmation wire version: {0:#04x}")]
    UnknownVersion(u8),
    /// The input is too short or carries trailing bytes.
    #[error("unexpected confirmation frame length: expected {expected}, found {found}")]
    UnexpectedLength {
        /// Required lower bound, or exact length for trailing input.
        expected: usize,
        /// Supplied input length.
        found: usize,
    },
    /// The candidate address is invalid.
    #[error("confirmation address: {0}")]
    Address(#[from] InvalidEpochAddress),
    /// The witnessed-cut embedding refused.
    #[error("confirmation cut: {0}")]
    Cut(#[from] WireCutError),
}

/// A member's confirmation report in wire shape (S284; the PRD 0025
/// kind-6 payload).
///
/// The reporter is the authenticated envelope sender. The decoded record
/// feeds [`Epochs::confirm`](crate::metis::Epochs::confirm) with that
/// identity. Decode proves the delivered cut's gap-free shape; whether that
/// shape is the sender's true delivered frontier remains a peer claim (R-97).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConfirmationRecord {
    epoch: EpochAddress,
    delivered: Cut,
}

impl ConfirmationRecord {
    /// Builds the report a confirming member emits.
    #[must_use]
    pub const fn new(epoch: EpochAddress, delivered: Cut) -> Self {
        Self { epoch, delivered }
    }

    /// The candidate address this report confirms.
    #[must_use]
    pub const fn epoch(&self) -> EpochAddress {
        self.epoch
    }

    /// The reporter's claimed delivered frontier, in structurally gap-free
    /// `Cut` shape.
    #[must_use]
    pub const fn delivered(&self) -> &Cut {
        &self.delivered
    }

    /// Consumes the record into the pair accepted by `Epochs::confirm`.
    #[must_use]
    pub fn into_parts(self) -> (EpochAddress, Cut) {
        (self.epoch, self.delivered)
    }

    /// Encodes this report as its canonical version-1 wire frame.
    ///
    /// # Errors
    ///
    /// Returns [`HaveSetEncodeError`] if the embedded cut is not v1-encodable.
    pub fn to_bytes(&self) -> Result<Vec<u8>, HaveSetEncodeError> {
        let mut out = Vec::with_capacity(self.encoded_len()?);
        out.push(CONFIRMATION_WIRE_V1);
        encode_address_into(&mut out, self.epoch);
        encode_cut_into(&mut out, self.delivered.as_vector())?;
        Ok(out)
    }

    /// The exact frame length, computed allocation-free.
    ///
    /// # Errors
    ///
    /// Returns [`HaveSetEncodeError`] under the same condition as [`to_bytes`](Self::to_bytes).
    pub fn encoded_len(&self) -> Result<usize, HaveSetEncodeError> {
        Ok(CONFIRMATION_WIRE_PREFIX_LEN + cut_embedding_len(self.delivered.as_vector())?)
    }

    /// Decodes one canonical frame, rejecting trailing bytes.
    ///
    /// # Errors
    ///
    /// Returns [`ConfirmationDecodeError`] for an unknown version,
    /// invalid length, impossible address, or malformed cut.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, ConfirmationDecodeError> {
        if bytes.len() < CONFIRMATION_WIRE_MIN_LEN {
            return Err(ConfirmationDecodeError::UnexpectedLength {
                expected: CONFIRMATION_WIRE_MIN_LEN,
                found: bytes.len(),
            });
        }
        let version = bytes[0];
        if version != CONFIRMATION_WIRE_V1 {
            return Err(ConfirmationDecodeError::UnknownVersion(version));
        }
        let short = ConfirmationDecodeError::UnexpectedLength {
            expected: CONFIRMATION_WIRE_MIN_LEN,
            found: bytes.len(),
        };
        let ((generation, dot), rest) = read_address_parts(&bytes[1..]).ok_or(short)?;
        let epoch = EpochAddress::try_from_parts(generation, dot)?;
        let (delivered, tail) = Cut::from_prefix(rest)?;
        if !tail.is_empty() {
            return Err(ConfirmationDecodeError::UnexpectedLength {
                expected: bytes.len() - tail.len(),
                found: bytes.len(),
            });
        }
        Ok(Self { epoch, delivered })
    }
}

/// A recorded-profile confirmation bound to the candidate's exact content.
///
/// This is the version-2 sibling. Keeping it distinct makes a missing content
/// commitment unrepresentable at the codec boundary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContentBoundConfirmationRecord {
    candidate: CandidateReference,
    delivered: Cut,
}

impl ContentBoundConfirmationRecord {
    /// Builds the report a recorded-profile member emits.
    #[must_use]
    pub const fn new(candidate: CandidateReference, delivered: Cut) -> Self {
        Self {
            candidate,
            delivered,
        }
    }

    /// The exact candidate address and content commitment.
    #[must_use]
    pub const fn candidate(&self) -> CandidateReference {
        self.candidate
    }

    /// The reporter's structurally gap-free delivered frontier.
    #[must_use]
    pub const fn delivered(&self) -> &Cut {
        &self.delivered
    }

    /// Consumes the record into the pair needed by a content-aware door.
    #[must_use]
    pub fn into_parts(self) -> (CandidateReference, Cut) {
        (self.candidate, self.delivered)
    }

    /// Encodes this report as the canonical version-2 frame.
    ///
    /// # Errors
    ///
    /// Returns [`HaveSetEncodeError`] if the embedded cut is not v1-encodable.
    pub fn to_bytes(&self) -> Result<Vec<u8>, HaveSetEncodeError> {
        let mut out = Vec::with_capacity(self.encoded_len()?);
        out.push(CONFIRMATION_WIRE_V2);
        encode_address_into(&mut out, self.candidate.address());
        out.extend_from_slice(self.candidate.content().as_bytes());
        encode_cut_into(&mut out, self.delivered.as_vector())?;
        Ok(out)
    }

    /// The exact frame length, computed allocation-free.
    ///
    /// # Errors
    ///
    /// Returns [`HaveSetEncodeError`] under the same condition as [`to_bytes`](Self::to_bytes).
    pub fn encoded_len(&self) -> Result<usize, HaveSetEncodeError> {
        Ok(CONFIRMATION_WIRE_PREFIX_LEN + 32 + cut_embedding_len(self.delivered.as_vector())?)
    }

    /// Decodes one canonical version-2 frame, rejecting trailing bytes.
    ///
    /// # Errors
    ///
    /// Returns [`ConfirmationDecodeError`] for an unknown version,
    /// invalid length, impossible address, or malformed cut.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, ConfirmationDecodeError> {
        if bytes.len() < CONTENT_BOUND_CONFIRMATION_WIRE_MIN_LEN {
            return Err(ConfirmationDecodeError::UnexpectedLength {
                expected: CONTENT_BOUND_CONFIRMATION_WIRE_MIN_LEN,
                found: bytes.len(),
            });
        }
        let version = bytes[0];
        if version != CONFIRMATION_WIRE_V2 {
            return Err(ConfirmationDecodeError::UnknownVersion(version));
        }
        let short = ConfirmationDecodeError::UnexpectedLength {
            expected: CONTENT_BOUND_CONFIRMATION_WIRE_MIN_LEN,
            found: bytes.len(),
        };
        let ((generation, dot), rest) = read_address_parts(&bytes[1..]).ok_or(short)?;
        let address = EpochAddress::try_from_parts(generation, dot)?;
        let content = rest
            .get(..32)
            .and_then(|bytes| bytes.try_into().ok())
            .map(CandidateContentCommitment::new)
            .ok_or(short)?;
        let (delivered, tail) = Cut::from_prefix(&rest[32..])?;
        if !tail.is_empty() {
            return Err(ConfirmationDecodeError::UnexpectedLength {
                expected: bytes.len() - tail.len(),
                found: bytes.len(),
            });
        }
        Ok(Self {
            candidate: CandidateReference::new(address, content),
            delivered,
        })
    }
}
