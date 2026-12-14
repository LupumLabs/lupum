//! Indexed input failures and resource refusals preserve their distinct causes.

use core::fmt;

use intuit::{Error, Refusal, Rejection};

use crate::SearchUsage;

/// A catalog could not be admitted under its supplied bounds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CatalogError {
    /// The offered catalog exceeds its entry-count limit.
    ProbeLimit {
        /// Number of caller-offered entries.
        offered: usize,
        /// Maximum allowed entries.
        maximum: usize,
    },
    /// A concrete entry has an invalid source.
    InvalidProbe {
        /// Entry position in the caller's catalog.
        index: usize,
        /// Intuit's structural rejection for this header.
        rejection: Rejection,
    },
    /// A complete atom profile does not fit in its independent storage.
    ProfileRange {
        /// Entry position in the caller's catalog.
        index: usize,
        /// Supplied starting position.
        offset: usize,
        /// Vocabulary width retained by the subject.
        width: usize,
        /// Number of supplied profile cells.
        available: usize,
    },
    /// Admission lacks work or a required range overflows `usize`.
    Refused(Refusal),
}

impl fmt::Display for CatalogError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ProbeLimit { offered, maximum } => {
                write!(
                    formatter,
                    "catalog has {offered} probes; limit is {maximum}"
                )
            }
            Self::InvalidProbe { index, rejection } => {
                write!(formatter, "invalid probe {index}: {rejection:?}")
            }
            Self::ProfileRange {
                index,
                offset,
                width,
                available,
            } => write!(
                formatter,
                "probe {index} profile at {offset} needs {width} cells; {available} supplied"
            ),
            Self::Refused(refusal) => write!(formatter, "catalog admission refused: {refusal}"),
        }
    }
}

impl core::error::Error for CatalogError {}

/// Search stopped without supplying a selection or completing the catalog.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SelectionError {
    /// The next attempt's reservation could not be made.
    Refused {
        /// Entry whose checker was not invoked.
        next: usize,
        /// Overflow or insufficient total selection work.
        cause: Refusal,
        /// Reservations for preceding completed attempts.
        usage: SearchUsage,
    },
    /// Intuit returned an error after this attempt was reserved.
    Checker {
        /// Entry whose checker returned the error.
        index: usize,
        /// Exact Intuit error, preserving resource versus structural cause.
        error: Error,
        /// Reservations including the failed attempt.
        usage: SearchUsage,
    },
}

impl fmt::Display for SelectionError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Refused { next, cause, .. } => {
                write!(formatter, "selection refused before probe {next}: {cause}")
            }
            Self::Checker { index, error, .. } => {
                write!(formatter, "probe {index} check failed: {error}")
            }
        }
    }
}

impl core::error::Error for SelectionError {}
