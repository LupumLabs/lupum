//! Incremental Server-Sent Events (WHATWG SSE) framing under strict memory ceilings.
//!
//! [`Decoder`] handles arbitrary chunk splits, strips a UTF-8 BOM only at byte 0 of the stream,
//! accepts `\r\n`, `\n`, and `\r` line endings, enforces per-line and per-event byte ceilings,
//! yields completed items before any mid-chunk error, and fails closed on invalid UTF-8 or
//! streams cut off mid-line or mid-event.

use alloc::borrow::ToOwned;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;
use core::str;

/// Byte ceilings enforced by [`Decoder`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Limits {
    /// Maximum bytes in a single SSE line, line ending excluded.
    pub max_line: usize,
    /// Maximum accumulated bytes across all `data:` lines of one event, joining `\n`s included.
    pub max_data: usize,
    /// Maximum bytes in a single `event:` type value.
    pub max_event_type: usize,
    /// Maximum bytes in a single `id:` value.
    pub max_id: usize,
}

impl Limits {
    /// Creates limits with `max_line` and `max_data`, bounding `event:` and `id:` by `max_line`.
    #[must_use]
    pub const fn new(max_line: usize, max_data: usize) -> Self {
        Self {
            max_line,
            max_data,
            max_event_type: max_line,
            max_id: max_line,
        }
    }
}

/// Cursor change from an SSE `id:` field, committed when its block ends on a blank line.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum IdUpdate {
    /// Set the last-event-ID cursor to a non-empty value.
    Set(String),
    /// Reset the last-event-ID cursor to empty (an `id:` field with an empty value).
    Reset,
}

/// A completed SSE event emitted on a blank line after at least one `data:` line.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Event {
    /// The `event:` field value, or `None` when omitted or reset to empty.
    pub event_type: Option<String>,
    /// Joined `data:` lines separated by `\n`.
    pub data: String,
    /// Any `id:` cursor change committed by this event block.
    pub id: Option<IdUpdate>,
}

impl Event {
    /// The event type, defaulting to `"message"` per the WHATWG SSE specification.
    #[must_use]
    pub fn event_type_or_default(&self) -> &str {
        self.event_type.as_deref().unwrap_or("message")
    }
}

/// An item emitted by [`Decoder::next_item`] in stream arrival order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Item {
    /// A completed event block containing at least one `data:` line.
    Event(Event),
    /// A blank-line-terminated block with an `id:` field and no `data:` line.
    Cursor(IdUpdate),
    /// A valid `retry:` reconnection delay in milliseconds (all ASCII digits fitting in `u64`).
    Retry(u64),
}

/// Terminal error returned by [`Decoder::next_item`] or [`Decoder::finish`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    /// A line exceeded [`Limits::max_line`].
    LineTooLong {
        /// The configured ceiling, in bytes.
        max: usize,
    },
    /// Accumulated `data:` payload exceeded [`Limits::max_data`].
    DataTooLarge {
        /// The configured ceiling, in bytes.
        max: usize,
    },
    /// An `event:` type value exceeded [`Limits::max_event_type`].
    EventTypeTooLong {
        /// The configured ceiling, in bytes.
        max: usize,
    },
    /// An `id:` value exceeded [`Limits::max_id`].
    IdTooLong {
        /// The configured ceiling, in bytes.
        max: usize,
    },
    /// Bytes were not valid UTF-8 (including a truncated leading UTF-8 BOM).
    InvalidUtf8,
    /// Stream ended mid-line or with uncommitted `data:`, `event:`, or `id:` fields.
    Truncated,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::LineTooLong { max } => write!(f, "SSE line is longer than {max} bytes"),
            Self::DataTooLarge { max } => write!(f, "SSE event data is longer than {max} bytes"),
            Self::EventTypeTooLong { max } => {
                write!(f, "SSE event type is longer than {max} bytes")
            }
            Self::IdTooLong { max } => write!(f, "SSE event id is longer than {max} bytes"),
            Self::InvalidUtf8 => write!(f, "SSE stream is not valid UTF-8"),
            Self::Truncated => write!(f, "SSE stream ended mid-line or mid-event"),
        }
    }
}

impl core::error::Error for Error {}

/// Sans-I/O incremental WHATWG Server-Sent Events decoder.
///
/// ```
/// use anna::sse::{Decoder, Event, IdUpdate, Item, Limits};
///
/// let mut dec = Decoder::new(Limits::new(1024, 4096));
/// let mut items = Vec::new();
/// for mut piece in [&b"\xef\xbb\xbfid: 1\r\ndata: hel"[..], b"lo\r\ndata: world\r\n\r\n"] {
///     while let Some(item) = dec.next_item(&mut piece)? {
///         items.push(item);
///     }
/// }
/// dec.finish()?;
/// assert_eq!(
///     items,
///     [Item::Event(Event {
///         event_type: None,
///         data: "hello\nworld".into(),
///         id: Some(IdUpdate::Set("1".into())),
///     })]
/// );
/// # Ok::<(), anna::sse::Error>(())
/// ```
#[derive(Clone)]
pub struct Decoder {
    limits: Limits,
    /// 0 = at stream byte 0, 1 = saw 0xEF, 2 = saw 0xEF 0xBB, 3 = past BOM check.
    bom_stage: u8,
    pending_cr: bool,
    line_buf: Vec<u8>,
    event_type: Option<String>,
    data_buf: String,
    has_data: bool,
    pending_id: Option<IdUpdate>,
    terminal: Option<Error>,
}

impl fmt::Debug for Decoder {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Decoder")
            .field("limits", &self.limits)
            .field("buffered_line_bytes", &self.line_buf.len())
            .field("buffered_data_bytes", &self.data_buf.len())
            .field("has_data", &self.has_data)
            .field("has_event_type", &self.event_type.is_some())
            .field("has_pending_id", &self.pending_id.is_some())
            .field("terminal", &self.terminal)
            .finish()
    }
}

impl Decoder {
    /// Creates a new SSE decoder enforcing `limits`.
    #[must_use]
    pub const fn new(limits: Limits) -> Self {
        Self {
            limits,
            bom_stage: 0,
            pending_cr: false,
            line_buf: Vec::new(),
            event_type: None,
            data_buf: String::new(),
            has_data: false,
            pending_id: None,
            terminal: None,
        }
    }

    /// Consumes bytes from the front of `input` until the next [`Item`] completes or `input` is
    /// empty.
    ///
    /// Completed items earlier in `input` are returned before any error later in the same slice.
    ///
    /// # Errors
    ///
    /// Returns a sticky [`Error`] if a ceiling is exceeded or invalid UTF-8 is encountered. Every
    /// later call returns the same error.
    pub fn next_item(&mut self, input: &mut &[u8]) -> Result<Option<Item>, Error> {
        self.next_item_with_id_filter(input, |_| true)
    }

    /// Like [`Decoder::next_item`], but calls `accept_id` before accepting any non-empty `id:`
    /// field (after the WHATWG NUL check and [`Limits::max_id`] check).
    ///
    /// When `accept_id` returns `false`, that `id:` line is ignored without replacing an earlier
    /// pending `id:` or empty-`id:` reset in the same block and without leaving an uncommitted
    /// field at EOF.
    ///
    /// # Errors
    ///
    /// Returns a sticky [`Error`] if a ceiling is exceeded or invalid UTF-8 is encountered. Every
    /// later call returns the same error.
    pub fn next_item_with_id_filter(
        &mut self,
        input: &mut &[u8],
        mut accept_id: impl FnMut(&str) -> bool,
    ) -> Result<Option<Item>, Error> {
        if let Some(err) = self.terminal {
            return Err(err);
        }
        while let Some((&byte, rest)) = input.split_first() {
            *input = rest;
            match self.step_byte(byte, &mut accept_id) {
                Ok(Some(item)) => return Ok(Some(item)),
                Ok(None) => {}
                Err(err) => {
                    self.fail(err);
                    return Err(err);
                }
            }
        }
        Ok(None)
    }

    /// Verifies that the stream ended cleanly on a line boundary with no truncated BOM, partial
    /// line, or uncommitted `data:` / `event:` / `id:` fields.
    ///
    /// # Errors
    ///
    /// Returns the sticky [`Error`] if decoding already failed, [`Error::InvalidUtf8`] on a
    /// truncated leading BOM, or [`Error::Truncated`] if an unterminated line or event remains.
    pub fn finish(&mut self) -> Result<(), Error> {
        if let Some(err) = self.terminal {
            return Err(err);
        }
        if self.bom_stage == 1 || self.bom_stage == 2 {
            self.fail(Error::InvalidUtf8);
            return Err(Error::InvalidUtf8);
        }
        if !self.line_buf.is_empty()
            || self.has_data
            || self.pending_id.is_some()
            || self.event_type.is_some()
        {
            self.fail(Error::Truncated);
            return Err(Error::Truncated);
        }
        Ok(())
    }

    fn fail(&mut self, err: Error) {
        self.terminal = Some(err);
        self.line_buf = Vec::new();
        self.data_buf = String::new();
        self.event_type = None;
        self.pending_id = None;
        self.has_data = false;
    }

    fn step_byte(
        &mut self,
        byte: u8,
        accept_id: &mut impl FnMut(&str) -> bool,
    ) -> Result<Option<Item>, Error> {
        match self.bom_stage {
            0 => {
                if byte == 0xef {
                    self.bom_stage = 1;
                    return Ok(None);
                }
                self.bom_stage = 3;
            }
            1 => {
                if byte == 0xbb {
                    self.bom_stage = 2;
                    return Ok(None);
                }
                self.bom_stage = 3;
                self.push_line_byte(0xef)?;
            }
            2 => {
                self.bom_stage = 3;
                if byte == 0xbf {
                    return Ok(None);
                }
                self.push_line_byte(0xef)?;
                self.push_line_byte(0xbb)?;
            }
            _ => {}
        }

        if self.pending_cr {
            self.pending_cr = false;
            if byte == b'\n' {
                return Ok(None);
            }
        }

        match byte {
            b'\r' => {
                self.pending_cr = true;
                self.process_line(accept_id)
            }
            b'\n' => self.process_line(accept_id),
            other => {
                self.push_line_byte(other)?;
                Ok(None)
            }
        }
    }

    fn push_line_byte(&mut self, byte: u8) -> Result<(), Error> {
        if self.line_buf.len() >= self.limits.max_line {
            return Err(Error::LineTooLong {
                max: self.limits.max_line,
            });
        }
        self.line_buf.push(byte);
        Ok(())
    }

    fn process_line(
        &mut self,
        accept_id: &mut impl FnMut(&str) -> bool,
    ) -> Result<Option<Item>, Error> {
        if self.line_buf.is_empty() {
            return Ok(self.dispatch_event());
        }
        let line = str::from_utf8(&self.line_buf).map_err(|_| Error::InvalidUtf8)?;
        if line.starts_with(':') {
            self.line_buf.clear();
            return Ok(None);
        }
        let (field, raw_value) = match line.split_once(':') {
            Some((name, rest)) => (name, rest.strip_prefix(' ').unwrap_or(rest)),
            None => (line, ""),
        };
        let result = match field {
            "data" => {
                let sep = usize::from(self.has_data);
                let next_len = self
                    .data_buf
                    .len()
                    .checked_add(sep)
                    .and_then(|n| n.checked_add(raw_value.len()))
                    .ok_or(Error::DataTooLarge {
                        max: self.limits.max_data,
                    })?;
                if next_len > self.limits.max_data {
                    return Err(Error::DataTooLarge {
                        max: self.limits.max_data,
                    });
                }
                if self.has_data {
                    self.data_buf.push('\n');
                }
                self.data_buf.push_str(raw_value);
                self.has_data = true;
                None
            }
            "event" => {
                if raw_value.len() > self.limits.max_event_type {
                    return Err(Error::EventTypeTooLong {
                        max: self.limits.max_event_type,
                    });
                }
                self.event_type = Some(raw_value.to_owned());
                None
            }
            "id" => {
                if raw_value.contains('\0') {
                    // Per WHATWG SSE, `id:` values containing U+0000 are ignored.
                } else if raw_value.is_empty() {
                    self.pending_id = Some(IdUpdate::Reset);
                } else if raw_value.len() > self.limits.max_id {
                    return Err(Error::IdTooLong {
                        max: self.limits.max_id,
                    });
                } else if accept_id(raw_value) {
                    self.pending_id = Some(IdUpdate::Set(raw_value.to_owned()));
                }
                None
            }
            "retry" => {
                if !raw_value.is_empty()
                    && raw_value.bytes().all(|b| b.is_ascii_digit())
                    && let Ok(ms) = raw_value.parse::<u64>()
                {
                    Some(Item::Retry(ms))
                } else {
                    None
                }
            }
            _ => None,
        };
        self.line_buf.clear();
        Ok(result)
    }

    fn dispatch_event(&mut self) -> Option<Item> {
        let pending_id = self.pending_id.take();
        if !self.has_data {
            self.event_type = None;
            self.data_buf.clear();
            return pending_id.map(Item::Cursor);
        }
        self.has_data = false;
        let data = core::mem::take(&mut self.data_buf);
        let event_type = self.event_type.take().filter(|s| !s.is_empty());
        Some(Item::Event(Event {
            event_type,
            data,
            id: pending_id,
        }))
    }
}

#[cfg(test)]
mod tests {
    use alloc::vec;

    use super::*;
    use proptest::prelude::*;

    type Outcome = (Vec<Item>, Option<Error>);

    fn decode<'a>(limits: Limits, pieces: impl IntoIterator<Item = &'a [u8]>) -> Outcome {
        let mut dec = Decoder::new(limits);
        let mut items = Vec::new();
        for mut piece in pieces {
            loop {
                match dec.next_item(&mut piece) {
                    Ok(Some(item)) => items.push(item),
                    Ok(None) => break,
                    Err(err) => return (items, Some(err)),
                }
            }
        }
        match dec.finish() {
            Ok(()) => (items, None),
            Err(err) => (items, Some(err)),
        }
    }

    #[test]
    fn bom_line_endings_fields_and_cursor_updates_follow_whatwg_sse() {
        let stream = concat!(
            "\u{feff}",
            ": comment line\r\n",
            "retry: 1500\r",
            "retry: +10\n",
            "retry: 10ms\n",
            "event: custom\n",
            "id: cur-1\r\n",
            "data:  two leading spaces\r",
            "data:\tkeep tab\n",
            "data\r\n",
            "\r\n",
            "id: bad\0nul\n",
            "id:\n",
            "\n",
            "event: ignored-without-data\n",
            "\n",
            "event: reset-me\n",
            "event:\n",
            "data: back to default\n",
            "\r",
        );
        let (items, err) = decode(Limits::new(128, 256), [stream.as_bytes()]);
        assert_eq!(err, None);
        assert_eq!(
            items,
            std::vec![
                Item::Retry(1500),
                Item::Event(Event {
                    event_type: Some("custom".into()),
                    data: " two leading spaces\n\tkeep tab\n".into(),
                    id: Some(IdUpdate::Set("cur-1".into())),
                }),
                Item::Cursor(IdUpdate::Reset),
                Item::Event(Event {
                    event_type: None,
                    data: "back to default".into(),
                    id: None,
                }),
            ]
        );
        if let Item::Event(ev) = &items[3] {
            assert_eq!(ev.event_type_or_default(), "message");
        } else {
            panic!("expected final event");
        }
    }

    #[test]
    fn bom_is_stripped_only_at_byte_zero_and_truncated_bom_is_invalid_utf8() {
        // BOM after a comment line is NOT stripped and becomes part of the field name.
        let (items, err) = decode(
            Limits::new(64, 64),
            [": ok\n\u{feff}data: ignored\n\n".as_bytes()],
        );
        assert_eq!((items, err), (Vec::new(), None));

        for partial in [&b"\xef"[..], &b"\xef\xbb"[..]] {
            assert_eq!(
                decode(Limits::new(64, 64), [partial]),
                (Vec::new(), Some(Error::InvalidUtf8))
            );
        }
        assert_eq!(
            decode(Limits::new(0, 0), [&b"\xef\xbb\xbf"[..]]),
            (Vec::new(), None)
        );
        assert_eq!(
            decode(Limits::new(0, 0), [&b"\xef\n"[..]]),
            (Vec::new(), Some(Error::LineTooLong { max: 0 }))
        );
    }

    #[test]
    fn ceilings_prefixes_before_error_and_sticky_failure_hold() {
        // Completed event earlier in the same chunk is emitted before the error on the next line.
        let mut dec = Decoder::new(Limits {
            max_line: 16,
            max_data: 8,
            max_event_type: 4,
            max_id: 4,
        });
        let mut chunk = &b"data: ok\n\ndata: 123456789\n\n"[..];
        assert_eq!(
            dec.next_item(&mut chunk),
            Ok(Some(Item::Event(Event {
                event_type: None,
                data: "ok".into(),
                id: None,
            })))
        );
        assert_eq!(
            dec.next_item(&mut chunk),
            Err(Error::DataTooLarge { max: 8 })
        );
        // Error stays sticky on both `next_item` and `finish`.
        assert_eq!(
            dec.next_item(&mut &b"data: after\n\n"[..]),
            Err(Error::DataTooLarge { max: 8 })
        );
        assert_eq!(dec.finish(), Err(Error::DataTooLarge { max: 8 }));

        // Joining `\n` counts toward `max_data`.
        assert_eq!(
            decode(Limits::new(16, 4), [&b"data: ab\ndata: cd\n\n"[..]]),
            (Vec::new(), Some(Error::DataTooLarge { max: 4 }))
        );
        assert_eq!(
            decode(Limits::new(16, 5), [&b"data: ab\ndata: cd\n\n"[..]]).1,
            None
        );

        // `event:` and `id:` ceilings fail closed; NUL in `id:` is ignored even when longer.
        let tight = Limits {
            max_line: 32,
            max_data: 32,
            max_event_type: 3,
            max_id: 3,
        };
        assert_eq!(
            decode(tight, [&b"event: toolong\n\n"[..]]),
            (Vec::new(), Some(Error::EventTypeTooLong { max: 3 }))
        );
        assert_eq!(
            decode(tight, [&b"id: toolong\n\n"[..]]),
            (Vec::new(), Some(Error::IdTooLong { max: 3 }))
        );
        assert_eq!(
            decode(tight, [&b"id: long\0ignored\ndata: x\n\n"[..]]),
            (
                std::vec![Item::Event(Event {
                    event_type: None,
                    data: "x".into(),
                    id: None,
                })],
                None
            )
        );
    }

    #[test]
    fn finish_rejects_unterminated_lines_and_uncommitted_event_fields() {
        for truncated in [
            &b"data: hi"[..],
            &b"data: hi\n"[..],
            &b"id: 1\n"[..],
            &b"id:\n"[..],
            &b"event: custom\n"[..],
            &b"event:\n"[..],
            &b": comment without eol"[..],
            &b"retry: 100"[..],
        ] {
            assert_eq!(
                decode(Limits::new(64, 64), [truncated]),
                (Vec::new(), Some(Error::Truncated)),
                "{:?}",
                str::from_utf8(truncated)
            );
        }
        // Completed comments, retries, and blank lines end cleanly.
        for clean in [
            &b""[..],
            &b"\n"[..],
            &b"\r\n"[..],
            &b": ping\n"[..],
            &b"retry: 5\n"[..],
        ] {
            assert_eq!(decode(Limits::new(64, 64), [clean]).1, None);
        }

        // Rejected IDs via `next_item_with_id_filter` preserve earlier IDs/resets and EOF cleanliness.
        let mut dec = Decoder::new(Limits::new(64, 64));
        let mut input =
            "id: good\nid: é\ndata: x\n\nid:\nid: é\ndata: y\n\nid: cur\nid: é\n\nid: é\n"
                .as_bytes();
        let mut items = Vec::new();
        while let Some(item) = dec
            .next_item_with_id_filter(&mut input, |id| id.is_ascii())
            .unwrap()
        {
            items.push(item);
        }
        assert_eq!(dec.finish(), Ok(()));
        assert_eq!(
            items,
            vec![
                Item::Event(Event {
                    event_type: None,
                    data: "x".into(),
                    id: Some(IdUpdate::Set("good".into())),
                }),
                Item::Event(Event {
                    event_type: None,
                    data: "y".into(),
                    id: Some(IdUpdate::Reset),
                }),
                Item::Cursor(IdUpdate::Set("cur".into())),
            ]
        );
    }

    proptest! {
        #[test]
        fn pieces_never_change_decoded_items_or_errors(
            bytes in proptest::collection::vec(
                prop_oneof![
                    Just(b'\n'),
                    Just(b'\r'),
                    Just(b':'),
                    Just(b' '),
                    Just(b'\0'),
                    Just(0xef),
                    Just(0xbb),
                    Just(0xbf),
                    Just(b'd'),
                    Just(b'a'),
                    Just(b't'),
                    Just(b'i'),
                    Just(b'e'),
                    Just(b'v'),
                    Just(b'n'),
                    Just(b'r'),
                    Just(b'y'),
                    Just(b'0'),
                    any::<u8>(),
                ],
                0..96,
            ),
            max_line in 0usize..24,
            max_data in 0usize..24,
            size in 1usize..13,
        ) {
            let limits = Limits::new(max_line, max_data);
            let whole = decode(limits, [&bytes[..]]);
            let chunked = decode(limits, bytes.chunks(size));
            prop_assert_eq!(&whole, &chunked);
            for item in &whole.0 {
                if let Item::Event(ev) = item {
                    prop_assert!(ev.data.len() <= max_data);
                    if let Some(ty) = &ev.event_type {
                        prop_assert!(!ty.is_empty() && ty.len() <= limits.max_event_type);
                    }
                    if let Some(IdUpdate::Set(id)) = &ev.id {
                        prop_assert!(!id.is_empty() && !id.contains('\0') && id.len() <= limits.max_id);
                    }
                }
            }
        }

        #[test]
        fn valid_sse_streams_survive_any_chunk_split_and_detect_truncation(
            events in proptest::collection::vec(
                (
                    prop::option::of("[a-z]{0,8}"),
                    prop::option::of("[a-z0-9]{0,8}"),
                    proptest::collection::vec("[a-z0-9 ]{0,10}", 1..4),
                    prop::sample::select(&["\n", "\r\n", "\r"][..]),
                ),
                1..5,
            ),
            with_bom in any::<bool>(),
            chunk_size in 1usize..17,
        ) {
            let mut raw = Vec::new();
            if with_bom {
                raw.extend_from_slice(&[0xef, 0xbb, 0xbf]);
            }
            let mut expected = Vec::new();
            for (ev_ty, id, data_lines, eol) in &events {
                if let Some(ty) = ev_ty {
                    raw.extend_from_slice(b"event: ");
                    raw.extend_from_slice(ty.as_bytes());
                    raw.extend_from_slice(eol.as_bytes());
                }
                if let Some(id_val) = id {
                    raw.extend_from_slice(b"id: ");
                    raw.extend_from_slice(id_val.as_bytes());
                    raw.extend_from_slice(eol.as_bytes());
                }
                for line in data_lines {
                    raw.extend_from_slice(b"data: ");
                    raw.extend_from_slice(line.as_bytes());
                    raw.extend_from_slice(eol.as_bytes());
                }
                raw.extend_from_slice(eol.as_bytes());
                expected.push(Item::Event(Event {
                    event_type: ev_ty.clone().filter(|s| !s.is_empty()),
                    data: data_lines.join("\n"),
                    id: id.as_ref().map(|s| {
                        if s.is_empty() {
                            IdUpdate::Reset
                        } else {
                            IdUpdate::Set(s.clone())
                        }
                    }),
                }));
            }
            let limits = Limits::new(128, 256);
            prop_assert_eq!(decode(limits, [&raw[..]]), (expected.clone(), None));
            prop_assert_eq!(decode(limits, raw.chunks(chunk_size)), (expected, None));
            // Cutting off the final line ending of the last event must always report Truncated.
            let last_eol_len = events.last().unwrap().3.len();
            let cut = &raw[..raw.len() - last_eol_len];
            prop_assert_eq!(decode(limits, [cut]).1, Some(Error::Truncated));
        }
    }
}
