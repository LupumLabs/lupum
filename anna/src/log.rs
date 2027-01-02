//! The records of an append-only log, and what a crash left at its end.
//!
//! The log is newline-ended records, one line each. [`Reader::finish`] tells its three possible
//! ends apart, and which repair each allows. The repair is safe if:
//!
//! - the entire log, including any incomplete tail, fits in `u64` bytes.
//! - no whole record is the start of another. JSON objects qualify. Decimal numbers do not: `4`
//!   may be a record, or what a crash left of `42`;
//! - the writer appends a record and its newline in one write, syncs, and only then acknowledges it;
//! - storage keeps what was synced, and an append stopped partway leaves a prefix of what was being
//!   written;
//! - nothing else writes to the log, or repairs it, from the first byte read until the repair is
//!   done: hold a lock across all three.
//!
//! The end is judged by its bytes, not its history. Storage that later loses the end of a synced
//! record leaves the same bytes as a crash, and they are called torn. Bytes that could not start a
//! record, such as the zeros some power cuts leave, are not.

use core::fmt;

use crate::lines::Lines;
use crate::position::Position;

mod end;
pub use end::{End, Record, RecordTooLong};

/// Reads a log's records in order, counting where each one starts.
///
/// Positions saturate at [`u64::MAX`]. Recovery requires a log whose byte length fits in `u64`.
///
/// ```
/// use anna::{json, log::{End, Reader}};
///
/// let mut log = Reader::new(1024);
/// let mut input = &b"{\"id\":1}\n{\"id\":2}\n{\"id\""[..];
/// while let Some(record) = log.next_record(&mut input)? {
///     // Verify the record here. Stop on a bad one: the log is damaged.
///     assert!(record.bytes.starts_with(b"{\"id\":"));
/// }
/// // Every record held, so what is left of the third may be cut.
/// let end = log.finish(|bytes| json::cut_short(b"{\"id\":", bytes))?;
/// assert_eq!(end, End::Torn { keep: 18 });
/// # Ok::<(), anna::log::RecordTooLong>(())
/// ```
#[derive(Clone, Debug)]
pub struct Reader {
    lines: Lines,
    position: Position,
}

impl Reader {
    /// Reads records of at most `max` bytes, newline excluded. The
    /// effective ceiling is at most [`isize::MAX`] as in [`Lines::new`].
    #[must_use]
    pub const fn new(max: usize) -> Self {
        Self {
            lines: Lines::new(max),
            position: Position::first(),
        }
    }

    /// Takes bytes from the front of `input` up to the end of the next record and returns it, or
    /// takes them all and returns `None` when no record ends in them.
    ///
    /// # Errors
    ///
    /// [`RecordTooLong`] once a record passes the ceiling, and on every later call.
    pub fn next_record<'a, 'b: 'a>(
        &'a mut self,
        input: &mut &'b [u8],
    ) -> Result<Option<Record<'a>>, RecordTooLong> {
        let position = self.position;
        let line = self.lines.next_line(input).map_err(|error| RecordTooLong {
            number: position.number(),
            start: position.start,
            max: error.max,
        })?;
        let Some(bytes) = line else {
            return Ok(None);
        };
        self.position = position.after_line(bytes.len());
        Ok(Some(Record::new(position, bytes)))
    }

    /// Says how the log ends, given that all of it was read. `cut_short` is asked whether the bytes
    /// after the last newline are the start of a record and not a whole one.
    ///
    /// Repair the log only if every record returned was verified and the [conditions](self) hold.
    ///
    /// # Errors
    ///
    /// [`RecordTooLong`] if reading already failed with it: such a log has no known end.
    pub fn finish(&self, cut_short: impl FnOnce(&[u8]) -> bool) -> Result<End<'_>, RecordTooLong> {
        Record::new(self.position, self.lines.rest()).finish(self.lines.passed(), cut_short)
    }
}

impl fmt::Display for RecordTooLong {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "record {} at byte {} is longer than {} bytes",
            self.number, self.start, self.max
        )
    }
}

impl core::error::Error for RecordTooLong {}

#[cfg(test)]
mod tests {
    use alloc::vec::Vec;
    use std::format;

    use proptest::prelude::*;
    use serde_json::{Value, json};

    use super::*;
    use crate::json::cut_short;

    const OPENING: &[u8] = b"{\"id\":";

    /// What a reader makes of `log`: its records, and the log after the repair its end asks for.
    fn recover(log: &[u8], size: usize) -> Result<(Vec<Value>, Vec<u8>), RecordTooLong> {
        let mut reader = Reader::new(4096);
        let mut records = Vec::new();
        let mut seen = 0;
        for mut piece in log.chunks(size) {
            while let Some(record) = reader.next_record(&mut piece)? {
                assert_eq!(
                    (record.number, record.start),
                    (records.len() as u64 + 1, seen)
                );
                seen += record.bytes.len() as u64 + 1;
                records.push(serde_json::from_slice(record.bytes).expect("a whole record"));
            }
        }
        let mut repaired = log.to_vec();
        match reader.finish(|bytes| cut_short(OPENING, bytes))? {
            End::Clean => {}
            End::Torn { keep } => repaired.truncate(usize::try_from(keep).expect("short log")),
            End::Unended(record) => {
                records.push(serde_json::from_slice(record.bytes).expect("only a newline short"));
                repaired.push(b'\n');
            }
        }
        Ok((records, repaired))
    }

    fn line(record: &Value) -> Vec<u8> {
        format!("{record}\n").into_bytes()
    }

    #[test]
    fn newline_and_record_counters_never_wrap() {
        let mut reader = Reader::new(2);
        reader.position = Position {
            ended: u64::MAX - 1,
            start: u64::MAX - 1,
        };
        let mut input = &b"x\n\ny"[..];
        let first = reader.next_record(&mut input).unwrap().unwrap();
        assert_eq!((first.number, first.start), (u64::MAX, u64::MAX - 1));
        let empty = reader.next_record(&mut input).unwrap().unwrap();
        assert_eq!((empty.number, empty.start), (u64::MAX, u64::MAX));
        assert_eq!(reader.next_record(&mut input), Ok(None));
        assert_eq!(
            reader.finish(|_| false),
            Ok(End::Unended(Record {
                number: u64::MAX,
                start: u64::MAX,
                bytes: b"y"
            }))
        );
    }

    #[test]
    fn only_a_nonempty_pending_record_reaches_the_tail_predicate() {
        let mut reader = Reader::new(2);
        assert_eq!(reader.finish(|_| panic!("empty log")), Ok(End::Clean));
        assert_eq!(reader.next_record(&mut &b"{"[..]), Ok(None));
        assert_eq!(
            reader.finish(|bytes| cut_short(b"{", bytes)),
            Ok(End::Torn { keep: 0 })
        );
        let mut rest = &b"}\n{}"[..];
        let record = reader.next_record(&mut rest).unwrap().unwrap();
        assert_eq!(record.bytes, b"{}");
        assert_eq!(reader.finish(|_| panic!("ended line")), Ok(End::Clean));
        assert_eq!(reader.next_record(&mut rest), Ok(None));
        assert_eq!(
            reader.finish(|bytes| cut_short(b"{", bytes)),
            Ok(End::Unended(Record {
                number: 2,
                start: 3,
                bytes: b"{}",
            }))
        );
        let err = reader.next_record(&mut &b"x\n"[..]).unwrap_err();
        assert_eq!(reader.finish(|_| panic!("overlong")), Err(err));
    }

    #[test]
    fn an_overlong_record_leaves_no_end_to_repair() {
        let mut reader = Reader::new(4);
        let too_long = RecordTooLong {
            number: 2,
            start: 3,
            max: 4,
        };
        let mut input = &b"{}\n{\"id\":"[..];
        assert!(reader.next_record(&mut input).expect("short").is_some());
        assert_eq!(reader.next_record(&mut input), Err(too_long));
        assert_eq!(reader.finish(|_| true), Err(too_long));
    }

    /// Why no whole record may be the start of another: `42` cut short is a record too, and nothing
    /// here can tell. Records that are JSON objects cannot do this.
    #[test]
    fn a_record_that_starts_another_is_not_called_torn() {
        let mut reader = Reader::new(8);
        assert_eq!(reader.next_record(&mut &b"4"[..]), Ok(None));
        let end = reader.finish(|bytes| !bytes.iter().all(u8::is_ascii_digit));
        assert!(matches!(end, Ok(End::Unended(Record { bytes: b"4", .. }))));
    }

    #[test]
    fn bytes_that_are_no_record_are_never_called_torn() {
        for tail in [
            &b"notes"[..],
            b"{\"id\":1",
            b"{\"id\":\0\0",
            b"{\"id\":1}x",
            b"\0\0\0",
        ] {
            let mut log = b"{\"id\":0}\n".to_vec();
            log.extend_from_slice(tail);
            let mut reader = Reader::new(64);
            let mut input = &log[..];
            while reader.next_record(&mut input).expect("short").is_some() {}
            let end = reader.finish(|bytes| cut_short(OPENING, bytes));
            if tail == b"{\"id\":1" {
                assert_eq!(end, Ok(End::Torn { keep: 9 }));
            } else {
                assert!(matches!(end, Ok(End::Unended(_))), "{tail:?}: {end:?}");
            }
        }
    }

    proptest! {
        /// A crash at any byte loses only a record that lacks more than its newline, and the
        /// repaired log takes the next record as if nothing had happened.
        #[test]
        fn a_crash_at_any_byte_loses_no_whole_record(
            ids in proptest::collection::vec((any::<i64>(), ".{0,12}"), 1..6),
            size in 1usize..40,
        ) {
            let records: Vec<Value> =
                ids.iter().map(|(id, text)| json!({ "id": id, "text": text })).collect();
            let log: Vec<u8> = records.iter().flat_map(line).collect();
            let next = json!({ "id": 7, "text": "next" });
            for cut in 0..=log.len() {
                // Written whole: ended, or followed by its newline in the log that was meant.
                let whole = |end: usize| log[..end].iter().filter(|&&byte| byte == b'\n').count();
                let kept = whole(log.len().min(cut + 1));
                let (found, mut repaired) = recover(&log[..cut], size).expect("short records");
                prop_assert_eq!(&found[..], &records[..kept]);
                let lines: Vec<u8> = records[..kept].iter().flat_map(line).collect();
                prop_assert_eq!(&repaired, &lines);
                repaired.extend(line(&next));
                let (again, untouched) = recover(&repaired, size).expect("short records");
                prop_assert_eq!(untouched, repaired);
                prop_assert_eq!(&again[..found.len()], &found[..]);
                prop_assert_eq!(&again[found.len()..], std::slice::from_ref(&next));
            }
        }
    }
}
