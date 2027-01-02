//! Recovery policy for the final, unterminated bytes of a line log.

use crate::position::Position;

/// One record, without its newline.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Record<'a> {
    /// Counted from 1, saturating at [`u64::MAX`].
    pub number: u64,
    /// Bytes before the record, saturating at [`u64::MAX`].
    pub start: u64,
    /// The record itself.
    pub bytes: &'a [u8],
}

/// How a log ends.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum End<'a> {
    /// With the newline of its last record, or empty.
    Clean,
    /// The predicate reports a strict prefix. Truncating to `keep` requires the full length
    /// to fit in `u64`, verification of all prior records and the documented
    /// [repair conditions](crate::log).
    Torn {
        /// Bytes up to and including the last newline.
        keep: u64,
    },
    /// With bytes that no newline follows and that are not a record cut short. If they verify as a
    /// record, then under the conditions [for log repair](crate::log) only the newline is missing, and it must be
    /// written before anything else is appended. If they do not, the log is damaged.
    Unended(Record<'a>),
}

/// A record passed the effective ceiling set by [`crate::log::Reader::new`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RecordTooLong {
    /// The record, counted from 1 and saturating at [`u64::MAX`].
    pub number: u64,
    /// Bytes before the record, saturating at [`u64::MAX`].
    pub start: u64,
    /// The ceiling, in bytes.
    pub max: usize,
}

impl<'a> Record<'a> {
    pub(super) const fn new(p: Position, bytes: &'a [u8]) -> Self {
        Self {
            number: p.number(),
            start: p.start,
            bytes,
        }
    }

    pub(super) fn finish(
        self,
        passed: Option<usize>,
        cut_short: impl FnOnce(&'a [u8]) -> bool,
    ) -> Result<End<'a>, RecordTooLong> {
        if let Some(max) = passed {
            return Err(RecordTooLong {
                number: self.number,
                start: self.start,
                max,
            });
        }
        Ok(if self.bytes.is_empty() {
            End::Clean
        } else if cut_short(self.bytes) {
            End::Torn { keep: self.start }
        } else {
            End::Unended(self)
        })
    }
}
