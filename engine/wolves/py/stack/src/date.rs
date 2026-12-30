//! Calendar dates and windows, without a clock.
//!
//! The host says what day it is, and answers for it. Everything that expires carries a
//! [`DateWindow`] and not a bare last day, so that a day before the window activates nothing. A
//! clock that was never set usually reads 1970, which lies before any window that begins later. A
//! host that cannot trust its clock does not ask.
//!
//! ```
//! use wolves_stack::date::{CalendarDate, DateWindow};
//!
//! let day = |text| CalendarDate::parse(text).unwrap();
//! let window = DateWindow::new(day("2026-12-01"), day("2026-12-31")).unwrap();
//! assert!(window.contains(day("2026-12-31")));
//! assert!(!window.contains(day("2027-01-01")));
//! assert!(!window.contains(day("1970-01-01")));
//! ```

use core::fmt;

#[cfg(feature = "serde")]
use serde::{Deserialize, Deserializer, Serialize, Serializer};

#[cfg(feature = "serde")]
use crate::decode;

/// Day of the proleptic Gregorian calendar in the years 1 to 9999, ordered in time.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct CalendarDate {
    year: u16,
    month: u8,
    day: u8,
}

impl CalendarDate {
    /// Returns the day, if the calendar has it.
    pub const fn new(year: u16, month: u8, day: u8) -> Result<Self, DateError> {
        if year == 0 || year > 9999 || day == 0 || day > days_in(year, month) {
            return Err(DateError::NoSuchDay);
        }
        Ok(Self { year, month, day })
    }

    /// Parses exactly `YYYY-MM-DD`.
    pub fn parse(raw: impl AsRef<str>) -> Result<Self, DateError> {
        let &[y1, y2, y3, y4, b'-', m1, m2, b'-', d1, d2] = raw.as_ref().as_bytes() else {
            return Err(DateError::Malformed);
        };
        let pair = |tens: u8, ones: u8| {
            (tens.is_ascii_digit() && ones.is_ascii_digit())
                .then(|| (tens - b'0') * 10 + (ones - b'0'))
                .ok_or(DateError::Malformed)
        };
        let (century, year) = (pair(y1, y2)?, pair(y3, y4)?);
        let (month, day) = (pair(m1, m2)?, pair(d1, d2)?);
        Self::new(u16::from(century) * 100 + u16::from(year), month, day)
    }

    /// Returns the year.
    pub const fn year(self) -> u16 {
        self.year
    }

    /// Returns the month, from 1.
    pub const fn month(self) -> u8 {
        self.month
    }

    /// Returns the day of the month, from 1.
    pub const fn day(self) -> u8 {
        self.day
    }
}

/// Length of the month, or 0 if there is no such month.
const fn days_in(year: u16, month: u8) -> u8 {
    match month {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 if year.is_multiple_of(4) && (!year.is_multiple_of(100) || year.is_multiple_of(400)) => {
            29
        }
        2 => 28,
        _ => 0,
    }
}

impl fmt::Display for CalendarDate {
    /// Writes the text that [`CalendarDate::parse`] reads back.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:04}-{:02}-{:02}", self.year, self.month, self.day)
    }
}

/// Days from a first to a last, both included. Never empty.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[cfg_attr(feature = "serde", derive(Serialize))]
pub struct DateWindow {
    first: CalendarDate,
    last: CalendarDate,
}

impl DateWindow {
    /// Returns the window, unless it would end before it begins.
    pub fn new(first: CalendarDate, last: CalendarDate) -> Result<Self, DateError> {
        if last < first {
            return Err(DateError::InvertedWindow);
        }
        Ok(Self { first, last })
    }

    /// Returns the first day.
    pub const fn first(self) -> CalendarDate {
        self.first
    }

    /// Returns the last day.
    pub const fn last(self) -> CalendarDate {
        self.last
    }

    /// Returns `true` from the first day through the last.
    pub fn contains(self, day: CalendarDate) -> bool {
        (self.first..=self.last).contains(&day)
    }
}

impl fmt::Display for DateWindow {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}..={}", self.first, self.last)
    }
}

/// Refusal of a date or window. It never holds the refused text.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DateError {
    /// The text was not `YYYY-MM-DD`.
    Malformed,
    /// The calendar has no such day, or it lies outside the years 1 to 9999.
    NoSuchDay,
    /// The window would end before it begins.
    InvertedWindow,
}

impl fmt::Display for DateError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Malformed => "date must be written YYYY-MM-DD",
            Self::NoSuchDay => "date is not a day in the years 1 to 9999",
            Self::InvertedWindow => "date window ends before it begins",
        })
    }
}

impl core::error::Error for DateError {}

#[cfg(feature = "serde")]
impl Serialize for CalendarDate {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_str(self)
    }
}

#[cfg(feature = "serde")]
impl<'de> Deserialize<'de> for CalendarDate {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        decode::text(deserializer, "a date written YYYY-MM-DD", |raw| {
            Self::parse(raw)
        })
    }
}

#[cfg(feature = "serde")]
impl<'de> Deserialize<'de> for DateWindow {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields, rename = "DateWindow")]
        struct RawDateWindow {
            first: CalendarDate,
            last: CalendarDate,
        }
        let raw = RawDateWindow::deserialize(decode::Strict(deserializer))?;
        Self::new(raw.first, raw.last).map_err(serde::de::Error::custom)
    }
}

#[cfg(test)]
mod tests {
    use alloc::string::ToString;

    use proptest::prelude::*;

    use super::*;

    #[test]
    fn the_calendar_has_its_days_and_no_others() {
        let days = |years: core::ops::Range<u16>| {
            let mut previous = None;
            let mut count = 0;
            for year in years {
                for month in 0..=13 {
                    for day in 0..=32 {
                        if let Ok(date) = CalendarDate::new(year, month, day) {
                            assert!(previous < Some(date), "{date} is out of order");
                            assert_eq!(CalendarDate::parse(date.to_string()), Ok(date));
                            previous = Some(date);
                            count += 1;
                        }
                    }
                }
            }
            count
        };
        assert_eq!(days(1900..1901), 365);
        assert_eq!(days(2000..2001), 366);
        // One Gregorian cycle.
        assert_eq!(days(2000..2400), 146_097);
        for (year, month, day) in [
            (0, 1, 1),
            (10_000, 1, 1),
            (2026, 0, 1),
            (2026, 13, 1),
            (2026, 1, 0),
            (2026, 2, 29),
            (2100, 2, 29),
        ] {
            let refused = CalendarDate::new(year, month, day);
            assert_eq!(refused, Err(DateError::NoSuchDay));
        }
        assert!(CalendarDate::new(9999, 12, 31).is_ok());
    }

    #[test]
    fn only_the_canonical_spelling_parses() {
        for raw in [
            "",
            "2026-1-01",
            "2026-01-1",
            "+026-01-01",
            " 026-01-01",
            "2026/01/01",
            "2026-01-01 ",
            "2026-01-01T00:00:00Z",
            "20260101",
            "\u{662}026-01-01",
            "2026-01-\u{b2}",
        ] {
            assert_eq!(
                CalendarDate::parse(raw),
                Err(DateError::Malformed),
                "{raw:?}"
            );
        }
        for raw in ["0000-01-01", "2026-02-30", "2026-00-10", "2026-99-99"] {
            assert_eq!(CalendarDate::parse(raw), Err(DateError::NoSuchDay), "{raw}");
        }
    }

    #[test]
    fn windows_include_both_ends_and_are_never_inverted() {
        let day = |day| CalendarDate::new(2026, 6, day).unwrap();
        let window = DateWindow::new(day(10), day(12)).unwrap();
        let inside = (1..=30).filter(|&d| window.contains(day(d)));
        assert!(inside.eq(10..=12));
        assert!(DateWindow::new(day(10), day(10)).unwrap().contains(day(10)));
        assert_eq!(
            DateWindow::new(day(10), day(9)),
            Err(DateError::InvertedWindow)
        );
        assert_eq!(window.to_string(), "2026-06-10..=2026-06-12");

        // The window knows nothing of clocks: one that begins at the epoch holds on that day.
        let epoch = CalendarDate::new(1970, 1, 1).unwrap();
        assert!(!window.contains(epoch));
        assert!(DateWindow::new(epoch, day(12)).unwrap().contains(epoch));
    }

    proptest! {
        #[test]
        fn accepted_text_is_kept_verbatim(raw in "[0-9]{4}-[0-9]{2}-[0-9]{2}|[0-9-]{8,12}|.*") {
            match CalendarDate::parse(&raw) {
                Ok(date) => prop_assert_eq!(date.to_string(), raw),
                Err(error) => prop_assert!(matches!(
                    error,
                    DateError::Malformed | DateError::NoSuchDay
                )),
            }
        }
    }

    #[cfg(feature = "serde")]
    #[test]
    fn windows_round_trip_and_decode_by_the_same_rules_as_code() {
        let json = r#"{"first":"2026-06-10","last":"2026-06-12"}"#;
        let window: DateWindow = serde_json::from_str(json).unwrap();
        assert_eq!(serde_json::to_string(&window).unwrap(), json);
        for refused in [
            r#"{"first":"2026-06-12","last":"2026-06-10"}"#,
            r#"{"first":"2026-06-12"}"#,
            r#"{"last":"2026-06-12"}"#,
            r#"{"first":"2026-06-10","last":"2026-06-31"}"#,
            r#"{"first":"2026-06-10","last":"2026-06-12","open":true}"#,
            r#"{"first":20260610,"last":20260612}"#,
        ] {
            let decoded = serde_json::from_str::<DateWindow>(refused);
            assert!(decoded.is_err(), "{refused}");
        }
        let error = serde_json::from_str::<CalendarDate>(r#""sk-proj-ab""#).unwrap_err();
        assert!(!error.to_string().contains("sk-proj"));
    }
}
