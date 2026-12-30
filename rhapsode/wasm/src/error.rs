//! Structured binary refusal encoding without `core::fmt` string formatting.

use rhapsode::FrameError;
use rhapsode::collections::{CollectionError, Resource};
use rhapsode::domain::Scope;
use rhapsode::text::TextError;
use rhapsode::text::coords::CoordError;

use crate::codec::Writer;

/// Return status from `rhapsode_call`.
pub(crate) const STATUS_OK: u32 = 0;
pub(crate) const STATUS_REFUSAL: u32 = 1;
pub(crate) const STATUS_TYPE_ERROR: u32 = 2;
pub(crate) const STATUS_RANGE_ERROR: u32 = 3;

// Numeric refusal codes returned in byte 0 of `STATUS_REFUSAL` responses.
pub(crate) const CODE_INVALID_FORMAT: u8 = 1;
pub(crate) const CODE_CHECKSUM_MISMATCH: u8 = 2;
pub(crate) const CODE_UNKNOWN_VERSION: u8 = 3;
pub(crate) const CODE_UNKNOWN_FAMILY: u8 = 4;
pub(crate) const CODE_UNKNOWN_KIND: u8 = 5;
pub(crate) const CODE_UNEXPECTED: u8 = 6;
pub(crate) const CODE_BUFFER_UNAVAILABLE: u8 = 7;
pub(crate) const CODE_INVALID_RANGE: u8 = 8;
pub(crate) const CODE_LIMIT_EXCEEDED: u8 = 9;
pub(crate) const CODE_DOCUMENT_MISMATCH: u8 = 10;
pub(crate) const CODE_SCOPE_MISMATCH: u8 = 11;
pub(crate) const CODE_WRITER_BEHIND: u8 = 12;
pub(crate) const CODE_CONFLICT: u8 = 13;
pub(crate) const CODE_PREMATURE: u8 = 14;
pub(crate) const CODE_HISTORY_GAP: u8 = 15;
pub(crate) const CODE_INVALID_RANK: u8 = 16;
pub(crate) const CODE_UNPLACED: u8 = 17;
pub(crate) const CODE_COUNTER_EXHAUSTED: u8 = 18;
pub(crate) const CODE_SAME_DOCUMENT: u8 = 19;
pub(crate) const CODE_SCALAR_OUT_OF_BOUNDS: u8 = 20;
pub(crate) const CODE_UTF16_OUT_OF_BOUNDS: u8 = 21;
pub(crate) const CODE_INVALID_UTF16_BOUNDARY: u8 = 22;
pub(crate) const CODE_UTF8_OUT_OF_BOUNDS: u8 = 23;
pub(crate) const CODE_INVALID_UTF8_BOUNDARY: u8 = 24;
pub(crate) const CODE_LINE_OUT_OF_BOUNDS: u8 = 25;
pub(crate) const CODE_COLUMN_OUT_OF_BOUNDS: u8 = 26;
pub(crate) const CODE_CLOSED: u8 = 27;
pub(crate) const CODE_CHANGE_UNAVAILABLE: u8 = 28;
pub(crate) const CODE_DELTA_UNAVAILABLE: u8 = 29;

// Structured field tags attached to a refusal record.
const FIELD_NONE: u8 = 0;
const FIELD_RANGE: u8 = 1;
const FIELD_LIMIT_TEXT: u8 = 2;
const FIELD_LIMIT_COLLECTION: u8 = 3;
const FIELD_STATION: u8 = 4;
const FIELD_PREMATURE: u8 = 5;
const FIELD_WRITER_BEHIND: u8 = 6;
const FIELD_SCOPE_MISMATCH: u8 = 7;
const FIELD_CONFLICT: u8 = 8;

fn resource_id(resource: Resource) -> u8 {
    match resource {
        Resource::Live => 0,
        Resource::Stations => 1,
        Resource::Runs => 2,
        Resource::Keys => 3,
        Resource::Versions => 4,
        _ => 0,
    }
}

#[inline(never)]
pub(crate) fn closed(w: &mut Writer<'_>) -> u32 {
    w.clear();
    w.u8(CODE_CLOSED);
    w.u8(FIELD_NONE);
    STATUS_REFUSAL
}

#[inline(never)]
pub(crate) fn change_unavailable(w: &mut Writer<'_>) -> u32 {
    w.clear();
    w.u8(CODE_CHANGE_UNAVAILABLE);
    w.u8(FIELD_NONE);
    STATUS_REFUSAL
}

#[inline(never)]
pub(crate) fn delta_unavailable(w: &mut Writer<'_>) -> u32 {
    w.clear();
    w.u8(CODE_DELTA_UNAVAILABLE);
    w.u8(FIELD_NONE);
    STATUS_REFUSAL
}

#[inline(never)]
pub(crate) fn type_error(w: &mut Writer<'_>, id: u8) -> u32 {
    w.clear();
    w.u8(id);
    STATUS_TYPE_ERROR
}

#[inline(never)]
pub(crate) fn range_error(w: &mut Writer<'_>, id: u8) -> u32 {
    w.clear();
    w.u8(id);
    STATUS_RANGE_ERROR
}

#[inline(never)]
pub(crate) fn frame(w: &mut Writer<'_>, err: FrameError) -> u32 {
    w.clear();
    match err {
        FrameError::Invalid(err) => text(w, err),
        FrameError::InvalidFormat => {
            w.u8(CODE_INVALID_FORMAT);
            w.u8(FIELD_NONE);
            STATUS_REFUSAL
        }
        FrameError::ChecksumMismatch => {
            w.u8(CODE_CHECKSUM_MISMATCH);
            w.u8(FIELD_NONE);
            STATUS_REFUSAL
        }
        FrameError::UnknownVersion(_) => {
            w.u8(CODE_UNKNOWN_VERSION);
            w.u8(FIELD_NONE);
            STATUS_REFUSAL
        }
        FrameError::UnknownFamily(_) => {
            w.u8(CODE_UNKNOWN_FAMILY);
            w.u8(FIELD_NONE);
            STATUS_REFUSAL
        }
        FrameError::UnknownKind { .. } => {
            w.u8(CODE_UNKNOWN_KIND);
            w.u8(FIELD_NONE);
            STATUS_REFUSAL
        }
        FrameError::Unexpected { .. } => {
            w.u8(CODE_UNEXPECTED);
            w.u8(FIELD_NONE);
            STATUS_REFUSAL
        }
        FrameError::BufferUnavailable => {
            w.u8(CODE_BUFFER_UNAVAILABLE);
            w.u8(FIELD_NONE);
            STATUS_REFUSAL
        }
        _ => {
            w.u8(CODE_INVALID_FORMAT);
            w.u8(FIELD_NONE);
            STATUS_REFUSAL
        }
    }
}

#[inline(never)]
pub(crate) fn text(w: &mut Writer<'_>, err: TextError) -> u32 {
    w.clear();
    match err {
        TextError::InvalidRange { start, end, len } => {
            w.u8(CODE_INVALID_RANGE);
            w.u8(FIELD_RANGE);
            w.u32(start as u32);
            w.u32(end as u32);
            w.u32(len as u32);
        }
        TextError::LimitExceeded { limit, required } => {
            w.u8(CODE_LIMIT_EXCEEDED);
            w.u8(FIELD_LIMIT_TEXT);
            w.u32(limit as u32);
            w.u64(required as u64);
        }
        TextError::DocumentMismatch { .. } => {
            w.u8(CODE_DOCUMENT_MISMATCH);
            w.u8(FIELD_NONE);
        }
        TextError::SameDocument { .. } => {
            w.u8(CODE_SAME_DOCUMENT);
            w.u8(FIELD_NONE);
        }
        TextError::HistoryGap { station } => {
            w.u8(CODE_HISTORY_GAP);
            w.u8(FIELD_STATION);
            w.u32(station);
        }
        TextError::Premature { dot } => {
            w.u8(CODE_PREMATURE);
            w.u8(FIELD_PREMATURE);
            w.dot(dot);
        }
        TextError::WriterBehind {
            station,
            held,
            incoming,
        } => {
            w.u8(CODE_WRITER_BEHIND);
            w.u8(FIELD_WRITER_BEHIND);
            w.u32(station);
            w.u64(held);
            w.u64(incoming);
        }
        TextError::InvalidRank { .. } => {
            w.u8(CODE_INVALID_RANK);
            w.u8(FIELD_NONE);
        }
        TextError::Unplaced { .. } => {
            w.u8(CODE_UNPLACED);
            w.u8(FIELD_NONE);
        }
        TextError::Conflict { .. } => {
            w.u8(CODE_CONFLICT);
            w.u8(FIELD_NONE);
        }
        _ => {
            w.u8(CODE_INVALID_FORMAT);
            w.u8(FIELD_NONE);
        }
    }
    STATUS_REFUSAL
}

#[inline(never)]
pub(crate) fn coord(w: &mut Writer<'_>, err: CoordError) -> u32 {
    w.clear();
    let code = match err {
        CoordError::ScalarOutOfBounds { .. } => CODE_SCALAR_OUT_OF_BOUNDS,
        CoordError::Utf16OutOfBounds { .. } => CODE_UTF16_OUT_OF_BOUNDS,
        CoordError::InvalidUtf16Boundary { .. } => CODE_INVALID_UTF16_BOUNDARY,
        CoordError::Utf8OutOfBounds { .. } => CODE_UTF8_OUT_OF_BOUNDS,
        CoordError::InvalidUtf8Boundary { .. } => CODE_INVALID_UTF8_BOUNDARY,
        CoordError::LineOutOfBounds { .. } => CODE_LINE_OUT_OF_BOUNDS,
        CoordError::ColumnOutOfBounds { .. } => CODE_COLUMN_OUT_OF_BOUNDS,
        _ => CODE_INVALID_FORMAT,
    };
    w.u8(code);
    w.u8(FIELD_NONE);
    STATUS_REFUSAL
}

#[inline(never)]
pub(crate) fn collection(w: &mut Writer<'_>, scope: Scope, err: CollectionError) -> u32 {
    w.clear();
    match err {
        CollectionError::ScopeMismatch { expected, received } => {
            w.u8(CODE_SCOPE_MISMATCH);
            w.u8(FIELD_SCOPE_MISMATCH);
            w.scope(expected);
            w.scope(received);
        }
        CollectionError::WriterBehind {
            station,
            held,
            incoming,
        } => {
            w.u8(CODE_WRITER_BEHIND);
            w.u8(FIELD_WRITER_BEHIND);
            w.u32(station);
            w.u64(held);
            w.u64(incoming);
        }
        CollectionError::Conflict { dot } => {
            w.u8(CODE_CONFLICT);
            w.u8(FIELD_CONFLICT);
            w.scope(scope);
            w.dot(dot);
        }
        CollectionError::CounterExhausted { station } => {
            w.u8(CODE_COUNTER_EXHAUSTED);
            w.u8(FIELD_STATION);
            w.u32(station);
        }
        CollectionError::LimitExceeded {
            resource,
            limit,
            required,
        } => {
            w.u8(CODE_LIMIT_EXCEEDED);
            w.u8(FIELD_LIMIT_COLLECTION);
            w.u8(resource_id(resource));
            w.u32(limit as u32);
            w.u64(required as u64);
        }
        _ => {
            w.u8(CODE_INVALID_FORMAT);
            w.u8(FIELD_NONE);
        }
    }
    STATUS_REFUSAL
}
