use crate::metis::dot::Dot;
use thiserror::Error;

use super::super::super::gate::{EpochAddress, InvalidEpochAddress};
use super::super::error::WireCutError;
/// Decode failure for a [`super::SealRecord`] wire frame.
#[non_exhaustive]
#[derive(Error, Debug, Clone, Copy, PartialEq, Eq)]
pub enum SealDecodeError {
    /// The leading version byte is not recognized.
    #[error("unknown seal wire version: {0:#04x}")]
    UnknownVersion(u8),
    /// The input is too short for its counts or carries trailing bytes.
    #[error("unexpected seal frame length: expected {expected}, found {found}")]
    UnexpectedLength {
        /// Required lower bound, or exact length for trailing input.
        expected: usize,
        /// Supplied input length.
        found: usize,
    },
    /// The winner or a candidate address is invalid.
    #[error("seal address: {0}")]
    Address(#[from] InvalidEpochAddress),
    /// The candidate set is not in canonical ascending order.
    #[error("seal candidates not ascending: {found} after {previous}")]
    NonAscendingCandidates {
        /// Last well-ordered address.
        previous: EpochAddress,
        /// Out-of-order address.
        found: EpochAddress,
    },
    /// A ledger row carries the non-dot counter zero.
    #[error("seal ledger dot at station {station} has the non-dot counter zero")]
    ZeroLedgerDot {
        /// Station attached to the malformed row.
        station: u32,
    },
    /// The declaration-dot ledger is not in canonical ascending order.
    #[error("seal ledger not ascending: {found} after {previous}")]
    NonAscendingLedger {
        /// Last well-ordered ledger dot.
        previous: Dot,
        /// Out-of-order ledger dot.
        found: Dot,
    },
    /// The candidate count exceeds the caller's budget.
    #[error("seal frame declares {count} candidates, past the budget's {budget}")]
    TooManyCandidates {
        /// Declared candidate count.
        count: u64,
        /// Caller budget.
        budget: u64,
    },
    /// The ledger count exceeds the caller's budget.
    #[error("seal frame declares {count} ledger dots, past the budget's {budget}")]
    TooManyLedgerDots {
        /// Declared ledger-dot count.
        count: u64,
        /// Caller budget.
        budget: u64,
    },
    /// The sealed-join embedding refused.
    #[error("sealed join: {0}")]
    Cut(#[from] WireCutError),
    /// A version-2 frame with an empty joiner set.
    #[error("seal admission carries no joiners")]
    EmptyAdmission,
    /// The admission's joiner set is not in canonical ascending order.
    #[error("seal joiners not ascending: {found} after {previous}")]
    NonAscendingJoiners {
        /// Last well-ordered joiner.
        previous: u32,
        /// Out-of-order joiner.
        found: u32,
    },
    /// The joiner count exceeds the caller's admission-joiner ceiling.
    #[error("seal frame declares {count} joiners, past the budget's {budget}")]
    TooManyJoiners {
        /// Declared joiner count.
        count: u64,
        /// Caller budget.
        budget: u64,
    },
    /// The admission base is not the record's predecessor generation.
    #[error("seal admission base at generation {base}, record at {record}")]
    AdmissionBaseMismatch {
        /// The admission base's generation.
        base: u64,
        /// The record's generation.
        record: u64,
    },
}
