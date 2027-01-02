//! Whether bytes are a compact JSON object that was cut short.

use crate::prefix::{Read, Stop};

/// Deepest nesting followed, which is as deep as `serde_json` reads.
pub(crate) const MAX_DEPTH: u32 = 127;

/// No writer leaves these bytes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Foreign;

/// What follows a value, or `None` if the bytes end before it does.
pub(crate) type Rest<'a> = Result<Option<&'a [u8]>, Foreign>;

/// Whether `bytes` are the start of a compact JSON object beginning with `opening`, and not a
/// whole one.
///
/// `opening` is what every such object starts with, such as `{"id":`. Compact means as `serde_json`
/// writes it: no space between tokens, and in strings only the escapes that JSON requires. A
/// `true` therefore says that a writer of these objects could have been stopped here, and
/// a `false` that it could not, or that it had written everything but what follows the object.
///
/// The caller supplies a possible opening. Only its overlap with `bytes` is checked.
/// A number may be larger than any reader would accept. Objects and
/// arrays nested more than 127 deep, which `serde_json` does not read back, give `false`.
///
/// ```
/// use anna::json::cut_short;
///
/// assert!(cut_short(b"{\"id\":", b"{\"id\":7,\"na"));
/// assert!(!cut_short(b"{\"id\":", b"{\"id\":7}")); // whole
/// assert!(!cut_short(b"{\"id\":", b"{\"id\": 7")); // not compact
/// assert!(!cut_short(b"{\"id\":", b"{\"name\":")); // another object
/// ```
#[must_use]
pub fn cut_short(opening: &[u8], bytes: &[u8]) -> bool {
    if matches!(crate::prefix::literal(opening, bytes), Err(Stop::Foreign)) {
        return false;
    }
    is_open_object(bytes)
}

/// Whether `bytes` are UTF-8, but for a cut that may fall inside the last character.
pub(crate) fn is_text_so_far(bytes: &[u8]) -> bool {
    crate::utf8::accepts(bytes, 3)
}

/// What the grammar allows next.
#[derive(Clone, Copy, Eq, PartialEq)]
enum Want {
    Value,
    /// A value, or the end of the array just opened.
    ValueOrEnd,
    Key,
    /// A key, or the end of the object just opened.
    KeyOrEnd,
    Colon,
    /// `,` or the end of the innermost container.
    Next,
}

/// Containers opened and not yet closed, innermost in the lowest bit.
#[derive(Clone, Copy)]
struct Open {
    depth: u32,
    /// Set bits are arrays, clear ones objects.
    arrays: u128,
}

impl Open {
    const fn empty() -> Self {
        Self {
            depth: 0,
            arrays: 0,
        }
    }

    fn push(&mut self, array: bool) -> bool {
        if self.depth >= MAX_DEPTH {
            return false;
        }
        self.arrays = self.arrays << 1 | if array { 1 } else { 0 };
        self.depth += 1;
        true
    }

    const fn in_array(self) -> bool {
        self.arrays & 1 == 1
    }

    /// A mismatched closer leaves the stack intact.
    fn pop(&mut self, end: u8) -> bool {
        if self.depth == 0 || end != if self.in_array() { b']' } else { b'}' } {
            return false;
        }
        self.arrays >>= 1;
        self.depth -= 1;
        true
    }

    fn close(&mut self, want: Want, byte: u8) -> bool {
        matches!(want, Want::KeyOrEnd | Want::ValueOrEnd | Want::Next) && self.pop(byte)
    }

    fn enter(&mut self, array: bool) -> Result<(Want, usize), Stop> {
        if !self.push(array) {
            return Err(Stop::Foreign);
        }
        let want = if array {
            Want::ValueOrEnd
        } else {
            Want::KeyOrEnd
        };
        Ok((want, 1))
    }

    /// On success, consume a nonempty part of the current container.
    /// A cut or rejection leaves the stack intact.
    fn step(&mut self, want: Want, bytes: &[u8]) -> Result<(Want, usize), Stop> {
        if bytes.is_empty() {
            return Err(Stop::Cut);
        }
        let byte = bytes[0];
        if self.close(want, byte) {
            return Ok((Want::Next, 1));
        }
        match want {
            Want::Colon if byte == b':' => Ok((Want::Value, 1)),
            Want::Next if byte == b',' => {
                let next = if self.in_array() {
                    Want::Value
                } else {
                    Want::Key
                };
                Ok((next, 1))
            }
            Want::Key | Want::KeyOrEnd => Ok((Want::Colon, after_string(bytes, bytes.len())?)),
            Want::Value | Want::ValueOrEnd => match byte {
                b'{' => self.enter(false),
                b'[' => self.enter(true),
                _ => Ok((Want::Next, after_scalar(bytes)?)),
            },
            _ => Err(Stop::Foreign),
        }
    }
}

/// Whether `bytes` start an object and end before it does, breaking no rule on the way.
fn is_open_object(bytes: &[u8]) -> bool {
    if bytes.is_empty() {
        return true;
    }
    if bytes[0] != b'{' {
        return false;
    }
    let mut open = Open::empty();
    open.push(false);
    let mut want = Want::KeyOrEnd;
    let mut i = 1;
    while i < bytes.len() {
        match open.step(want, &bytes[i..]) {
            Ok((next, n)) => {
                if open.depth == 0 {
                    // Whole, possibly followed by extra bytes.
                    return false;
                }
                want = next;
                i += n;
            }
            Err(Stop::Cut) => return true,
            Err(Stop::Foreign) => return false,
        }
    }
    true
}

/// A compact non-container value. Any delimiter belongs to the caller.
fn after_scalar(bytes: &[u8]) -> Read {
    if bytes.is_empty() {
        return Err(Stop::Cut);
    }
    match bytes[0] {
        b'"' => after_string(bytes, bytes.len()),
        b't' => crate::prefix::literal(b"true", bytes),
        b'f' => crate::prefix::literal(b"false", bytes),
        b'n' => crate::prefix::literal(b"null", bytes),
        _ => after_number(bytes),
    }
}

/// Read a quoted string of at most `most` characters, counting escapes once.
pub(crate) fn after_string(bytes: &[u8], mut most: usize) -> Read {
    if bytes.is_empty() {
        return Err(Stop::Cut);
    }
    if bytes[0] != b'"' {
        return Err(Stop::Foreign);
    }
    let mut i = 1;
    while i < bytes.len() {
        if bytes[i] == b'"' {
            return Ok(i + 1);
        }
        if most == 0 {
            return Err(Stop::Foreign);
        }
        i += character(&bytes[i..])?;
        most -= 1;
    }
    Err(Stop::Cut)
}

/// One string character, including its escape if required.
fn character(bytes: &[u8]) -> Read {
    if bytes.is_empty() {
        return Err(Stop::Cut);
    }
    let first = bytes[0];
    if first < 0x20 || first == b'"' {
        return Err(Stop::Foreign);
    }
    if first == b'\\' {
        return Ok(1 + escape(&bytes[1..])?);
    }
    if first < 0x80 {
        return Ok(1);
    }
    crate::utf8::scalar(bytes)
}

/// Bytes after a backslash. Only controls without a short escape use hex.
fn escape(bytes: &[u8]) -> Read {
    if bytes.is_empty() {
        return Err(Stop::Cut);
    }
    if short_escape(bytes[0]) {
        return Ok(1);
    }
    crate::prefix::literal(b"u00", bytes)?;
    if bytes.len() == 3 {
        return Err(Stop::Cut);
    }
    let high = bytes[3];
    if high != b'0' && high != b'1' {
        return Err(Stop::Foreign);
    }
    if bytes.len() == 4 {
        return Err(Stop::Cut);
    }
    if control_digit(high, bytes[4]) {
        Ok(5)
    } else {
        Err(Stop::Foreign)
    }
}

fn short_escape(byte: u8) -> bool {
    matches!(byte, b'"' | b'\\' | b'b' | b'f' | b'n' | b'r' | b't')
}

fn control_digit(high: u8, low: u8) -> bool {
    if high == b'0' {
        matches!(low, b'0'..=b'7' | b'b' | b'e' | b'f')
    } else {
        matches!(low, b'0'..=b'9' | b'a'..=b'f')
    }
}

/// RFC 8259 decimal syntax. A number need not fit a machine type.
#[derive(Clone, Copy)]
enum Number {
    Start,
    Minus,
    Zero,
    Integer,
    Point,
    Fraction,
    Marker,
    Sign,
    Exponent,
}

impl Number {
    fn complete(self) -> bool {
        matches!(
            self,
            Self::Zero | Self::Integer | Self::Fraction | Self::Exponent
        )
    }

    fn step(self, byte: u8) -> Option<Self> {
        use Number::*;
        match byte {
            b'0'..=b'9' => match self {
                Start | Minus if byte == b'0' => Some(Zero),
                Start | Minus | Integer => Some(Integer),
                Zero => None,
                Point | Fraction => Some(Fraction),
                Marker | Sign | Exponent => Some(Exponent),
            },
            _ => match self {
                Start if byte == b'-' => Some(Minus),
                Zero | Integer if byte == b'.' => Some(Point),
                Zero | Integer | Fraction if byte == b'e' || byte == b'E' => Some(Marker),
                Marker if byte == b'+' || byte == b'-' => Some(Sign),
                _ => None,
            },
        }
    }
}

/// In the integer, fraction and exponent runs, digits preserve the state.
fn past_digits(bytes: &[u8], mut i: usize) -> usize {
    while i < bytes.len() {
        match bytes[i] {
            b'0'..=b'9' => i += 1,
            _ => break,
        }
    }
    i
}

/// The enclosing container checks the delimiter after a complete number.
fn after_number(bytes: &[u8]) -> Read {
    let mut state = Number::Start;
    let mut i = 0;
    while i < bytes.len() {
        let Some(next) = state.step(bytes[i]) else {
            return if state.complete() {
                Ok(i)
            } else {
                Err(Stop::Foreign)
            };
        };
        state = next;
        i += 1;
        if matches!(state, Number::Integer | Number::Fraction | Number::Exponent) {
            i = past_digits(bytes, i);
        }
    }
    if state.complete() {
        Ok(i)
    } else {
        Err(Stop::Cut)
    }
}

#[cfg(test)]
mod tests {
    use alloc::string::{String, ToString};
    use alloc::vec::Vec;
    use std::format;

    use proptest::prelude::*;
    use serde_json::{Map, Value};

    use super::*;

    const OPENING: &[u8] = b"{\"id\":";

    fn value() -> impl Strategy<Value = Value> {
        let leaf = prop_oneof![
            Just(Value::Null),
            any::<bool>().prop_map(Value::from),
            any::<i64>().prop_map(Value::from),
            any::<f64>().prop_map(Value::from),
            any::<String>().prop_map(Value::from),
            "[\u{0}-\u{1f}\"\\\\é\u{1f43a}]{0,6}".prop_map(Value::from),
        ];
        leaf.prop_recursive(4, 24, 4, |inner| {
            prop_oneof![
                proptest::collection::vec(inner.clone(), 0..4).prop_map(Value::from),
                proptest::collection::vec((any::<String>(), inner), 0..4)
                    .prop_map(|pairs| Value::from(pairs.into_iter().collect::<Map<_, _>>())),
            ]
        })
    }

    /// An object that starts with [`OPENING`], as a writer would write it.
    fn written() -> impl Strategy<Value = Vec<u8>> {
        (value(), value()).prop_map(|(id, rest)| format!("{{\"id\":{id},\"z\":{rest}}}").into())
    }

    /// Whether `serde_json` finds nothing wrong before the bytes run out. It calls a number cut
    /// after its sign, point, or `e` malformed, so it may also see one more digit.
    fn runs_out(bytes: &[u8]) -> bool {
        [bytes, &[bytes, b"0"].concat()].iter().any(|bytes| {
            serde_json::from_slice::<Value>(bytes).is_err_and(|error| {
                error.is_eof() || error.to_string().starts_with("number out of range")
            })
        })
    }

    #[test]
    fn what_no_writer_leaves_is_refused() {
        for bytes in [
            &br#"{"id":1}"#[..],
            br#"{"id":1}{"id":"#,
            br#"{"id":01"#,
            br#"{"id":1."a"#,
            br#"{"id":-,"#,
            br#"{"id":1 "#,
            br#"{"id":1,}"#,
            br#"{"id":[1,]"#,
            br#"{"id":{"a":1,}"#,
            br#"{"id":[}"#,
            br#"{"id":nul1"#,
            br#"{"id":"\u00e9"#,
            br#"{"id":"\u0008"#,
            br#"{"id":"\u0009"#,
            br#"{"id":"\u000a"#,
            br#"{"id":"\u000c"#,
            br#"{"id":"\u000d"#,
            br#"{"id":"\u0020"#,
            br#"{"id":"\u001F"#,
            br#"{"id":"\/"#,
            b"{\"id\":\"a\tb",
            b"{\"id\":\"\xff",
            b"{\"id\":\"\xc3\"",
            b"{\"id\":\0\0\0",
            b"{\"id\"\0",
            b"plain text",
        ] {
            assert!(!cut_short(OPENING, bytes), "{}", bytes.escape_ascii());
        }
    }

    #[test]
    fn a_rejected_push_or_closer_preserves_every_open_container() {
        let mut stack = Open::empty();
        assert!(!stack.pop(b'}'));
        for i in 0..MAX_DEPTH {
            assert!(stack.push(i % 2 == 1));
        }
        assert!(!stack.push(true));
        assert!(!stack.push(false));
        for i in (0..MAX_DEPTH).rev() {
            let array = i % 2 == 1;
            assert_eq!(stack.in_array(), array);
            assert!(!stack.pop(if array { b'}' } else { b']' }));
            assert!(stack.pop(if array { b']' } else { b'}' }));
        }
        assert!(!stack.pop(b']'));
        assert_eq!(stack.depth, 0);
    }

    proptest! {
        #[test]
        fn mixed_container_operations_match_an_explicit_stack(
            ops in proptest::collection::vec(0u8..7, 0..512),
        ) {
            let mut stack = Open::empty();
            let mut model = Vec::new();
            for op in ops {
                let (got, want) = if op < 4 {
                    let array = op % 2 == 1;
                    let fits = model.len() < MAX_DEPTH as usize;
                    if fits {
                        model.push(array);
                    }
                    (stack.push(array), fits)
                } else {
                    let byte = b"]},"[usize::from(op - 4)];
                    let matches = model.last().is_some_and(|&array| {
                        byte == if array { b']' } else { b'}' }
                    });
                    if matches {
                        model.pop();
                    }
                    (stack.pop(byte), matches)
                };
                prop_assert_eq!(got, want);
                prop_assert_eq!(stack.depth as usize, model.len());
                prop_assert_eq!(stack.in_array(), model.last().copied().unwrap_or(false));
            }
        }
    }

    #[test]
    fn nesting_is_followed_as_deep_as_it_can_be_read() {
        for arrays in [1, 125, 126, 127, 128, 4096] {
            let start = format!("{{\"id\":{}", "[".repeat(arrays));
            let whole = format!("{start}{}}}", "]".repeat(arrays));
            let read = serde_json::from_str::<Value>(&whole).is_ok();
            assert_eq!(read, arrays < 127);
            assert_eq!(cut_short(OPENING, start.as_bytes()), read, "{arrays}");
            // The start of a longer opening is held to the same rules.
            assert_eq!(cut_short(whole.as_bytes(), start.as_bytes()), read);
        }
    }

    #[test]
    fn a_whole_object_is_not_cut_short_whatever_the_opening() {
        assert!(!cut_short(b"{}\n", b"{}"));
        assert!(cut_short(b"{}\n", b"{"));
    }

    #[test]
    fn escapes_are_exactly_the_shortest_spellings_of_controls_quotes_and_backslashes() {
        let spellings: Vec<_> = (0..=0x1f)
            .chain(*b"\"\\")
            .map(|byte| {
                let written = serde_json::to_string(&char::from(byte)).unwrap();
                assert!(written.starts_with("\"\\"));
                written.as_bytes()[2..written.len() - 1].to_vec()
            })
            .collect();
        let check = |bytes: &[u8]| {
            let expected = if let Some(word) = spellings.iter().find(|word| bytes.starts_with(word))
            {
                Ok(word.len())
            } else if spellings.iter().any(|word| word.starts_with(bytes)) {
                Err(Stop::Cut)
            } else {
                Err(Stop::Foreign)
            };
            assert_eq!(escape(bytes), expected, "{}", bytes.escape_ascii());
        };
        for word in &spellings {
            for end in 0..=word.len() {
                check(&word[..end]);
            }
            check(&[word.as_slice(), b"\""].concat());
        }
        for first in 0..=u8::MAX {
            check(&[first]);
            check(&[b'u', b'0', b'0', first]);
            for last in 0..=u8::MAX {
                check(&[b'u', b'0', b'0', first, last]);
            }
        }
    }

    proptest! {
        #[test]
        fn each_json_character_consumes_one_slot_and_stops_before_the_next_byte(
            c in prop_oneof![any::<char>(), (0..=127u8).prop_map(char::from)],
            next: u8,
        ) {
            let written = serde_json::to_string(&c).unwrap();
            let spelling = &written.as_bytes()[1..written.len() - 1];
            for cut in 0..spelling.len() {
                prop_assert_eq!(character(&spelling[..cut]), Err(Stop::Cut));
            }
            let input = [spelling, &[next]].concat();
            prop_assert_eq!(character(&input), Ok(spelling.len()));
            prop_assert_eq!(after_string(written.as_bytes(), 0), Err(Stop::Foreign));
            prop_assert_eq!(after_string(written.as_bytes(), 1), Ok(written.len()));
        }
    }

    #[test]
    fn a_quote_closes_the_string_even_at_the_character_limit() {
        assert_eq!(after_string(b"", 0), Err(Stop::Cut));
        assert_eq!(after_string(b"x", 1), Err(Stop::Foreign));
        assert_eq!(after_string(b"\"\"\xff", 0), Ok(2));
        assert_eq!(after_string(b"\"\\", 0), Err(Stop::Foreign));
        assert_eq!(after_string(b"\"\\", 1), Err(Stop::Cut));
        assert_eq!(after_string(b"\"\\\"\"", 1), Ok(4));
        assert_eq!(after_string(b"\"\xf4\x90", 1), Err(Stop::Foreign));
        assert_eq!(after_string(b"\"\xc3\xa9\xef", 1), Err(Stop::Foreign));
    }

    proptest! {
        #[test]
        fn quoted_cuts_obey_the_character_limit_even_inside_an_escape_or_scalar(
            text in "[\u{0}-\u{1f}\"\\\\azé老\u{1f43a}]{0,32}",
            most in 0..36usize,
            next: u8,
        ) {
            let whole = serde_json::to_string(&text).unwrap();
            let bounded = text.chars().take(most).collect::<String>();
            let last = serde_json::to_string(&bounded).unwrap().len() - 1;
            for end in 0..whole.len() {
                let want = if end <= last { Stop::Cut } else { Stop::Foreign };
                prop_assert_eq!(after_string(&whole.as_bytes()[..end], most), Err(want));
            }
            let input = [whole.as_bytes(), &[next]].concat();
            let want = if text == bounded { Ok(whole.len()) } else { Err(Stop::Foreign) };
            prop_assert_eq!(after_string(&input, most), want);
        }
    }

    #[test]
    fn a_reserved_word_stops_before_the_container_delimiter() {
        assert_eq!(after_scalar(&[]), Err(Stop::Cut));
        for word in [&b"true"[..], b"false", b"null"] {
            for i in 0..word.len() {
                let mut wrong = word[..i].to_vec();
                assert_eq!(after_scalar(&wrong), Err(Stop::Cut));
                wrong.push(word[i].to_ascii_uppercase());
                assert_eq!(after_scalar(&wrong), Err(Stop::Foreign));
            }
            for next in 0..=u8::MAX {
                let bytes = [word, &[next]].concat();
                assert_eq!(after_scalar(&bytes), Ok(word.len()));
                let object = [OPENING, &bytes].concat();
                assert_eq!(cut_short(OPENING, &object), next == b',');
            }
        }
    }

    #[test]
    fn failed_members_leave_the_same_container_ready_for_a_retry() {
        let mut open = Open::empty();
        assert!(open.push(false));
        for (want, bytes, stop) in [
            (Want::KeyOrEnd, &b"\"key"[..], Stop::Cut),
            (Want::Key, b"}", Stop::Foreign),
            (Want::Colon, b",", Stop::Foreign),
            (Want::Value, b"nu", Stop::Cut),
            (Want::Value, b"1e-", Stop::Cut),
            (Want::Next, b"]", Stop::Foreign),
        ] {
            assert_eq!(open.step(want, bytes).err(), Some(stop));
            assert_eq!(open.depth, 1);
            assert!(!open.in_array());
        }
        assert!(matches!(
            open.step(Want::KeyOrEnd, b"}"),
            Ok((Want::Next, 1))
        ));
        assert_eq!(open.depth, 0);
    }

    #[test]
    fn the_last_container_slot_is_available_only_after_a_close() {
        let mut open = Open::empty();
        for _ in 0..MAX_DEPTH {
            assert!(open.push(true));
        }
        for opener in [b"[", b"{"] {
            assert_eq!(open.step(Want::Value, opener).err(), Some(Stop::Foreign));
        }
        assert!(matches!(
            open.step(Want::ValueOrEnd, b"]"),
            Ok((Want::Next, 1))
        ));
        assert!(matches!(open.step(Want::Next, b","), Ok((Want::Value, 1))));
        assert!(matches!(
            open.step(Want::Value, b"{"),
            Ok((Want::KeyOrEnd, 1))
        ));
        assert_eq!(open.depth, MAX_DEPTH);
        assert!(!open.in_array());
    }

    proptest! {
        #[test]
        fn every_container_step_makes_bounded_progress_or_preserves_the_stack(
            arrays in proptest::collection::vec(any::<bool>(), 1..=127),
            at in 0..6usize,
            bytes in proptest::collection::vec(any::<u8>(), 0..80),
        ) {
            let wants = [
                Want::Key, Want::KeyOrEnd, Want::Value, Want::ValueOrEnd, Want::Colon, Want::Next
            ];
            let mut open = Open::empty();
            for array in &arrays {
                prop_assert!(open.push(*array));
            }
            match open.step(wants[at], &bytes) {
                Ok((_, n)) => {
                    prop_assert!((1..=bytes.len()).contains(&n));
                    prop_assert!(open.depth.abs_diff(arrays.len() as u32) <= 1);
                }
                Err(_) => {
                    for array in arrays.into_iter().rev() {
                        let end = if array { b']' } else { b'}' };
                        prop_assert!(open.pop(end));
                    }
                    prop_assert_eq!(open.depth, 0);
                }
            }
        }
    }

    #[test]
    fn a_whole_root_cannot_be_extended_or_reopened() {
        for object in [
            &b"{}"[..],
            br#"{"a":[0,{"b":"}"}]}"#,
            br#"{"x":"\"","n":-2.50e+7}"#,
        ] {
            for i in 0..=object.len() {
                let opening = &object[..i];
                for end in 0..=object.len() {
                    assert_eq!(cut_short(opening, &object[..end]), end < object.len());
                }
                for next in 0..=u8::MAX {
                    assert!(!cut_short(opening, &[object, &[next]].concat()));
                }
            }
        }
    }

    proptest! {
        #[test]
        fn a_late_opening_mismatch_matters_only_when_the_input_reaches_it(
            whole in written(), at: prop::sample::Index, delta in 1..=u8::MAX,
        ) {
            let at = 1 + at.index(whole.len() - 2);
            let mut opening = whole.clone();
            opening[at] ^= delta;
            prop_assert!(cut_short(&opening, &whole[..at]));
            prop_assert!(!cut_short(&opening, &whole[..=at]));
            prop_assert!(!cut_short(&opening[..=at], &whole[..whole.len() - 1]));
        }

        #[test]
        fn a_partial_opening_constrains_only_the_overlapping_bytes(
            whole in written(),
            end: prop::sample::Index,
            opening in proptest::collection::vec(any::<u8>(), 0..64),
        ) {
            let input = &whole[..end.index(whole.len())];
            let common = input.len().min(opening.len());
            prop_assert_eq!(cut_short(&opening, input), input[..common] == opening[..common]);
        }
    }

    #[test]
    fn long_digit_runs_stop_before_the_next_part_or_delimiter() {
        let digits = "1234567890".repeat(1024);
        let number = format!("-{digits}.{digits}E+{digits}");
        for close in b",]}" {
            let bytes = [number.as_bytes(), &[*close]].concat();
            assert_eq!(after_number(&bytes), Ok(number.len()));
        }
        let zero = format!("0{digits}");
        assert_eq!(after_number(zero.as_bytes()), Ok(1));
        assert!(!cut_short(OPENING, &[OPENING, zero.as_bytes()].concat()));
    }

    #[test]
    fn a_decimal_cannot_end_at_a_minus_point_marker_or_exponent_sign() {
        for token in [&b"-"[..], b"-0.", b"1e", b"2E+", b"3.45e-"] {
            assert_eq!(after_number(token), Err(Stop::Cut));
            let invalid = [token, b"]"].concat();
            assert_eq!(after_number(&invalid), Err(Stop::Foreign));
            let valid = [token, b"8}"].concat();
            assert_eq!(after_number(&valid), Ok(token.len() + 1));
        }
        assert_eq!(after_number(b"01"), Ok(1));
        assert_eq!(after_number(b"-01"), Ok(2));
        assert!(!cut_short(OPENING, br#"{"id":-01"#));
    }

    proptest! {
        #[test]
        fn decimal_cuts_and_container_delimiters_match_the_json_grammar(
            spelling in r"-?(0|[1-9][0-9]{0,30})(\.[0-9]{1,30})?([Ee][+-]?[0-9]{1,30})?",
            close in prop::sample::select(&b",]}"[..]),
        ) {
            let token = spelling.as_bytes();
            for end in 0..=token.len() {
                let cut = end == 0 || !token[end - 1].is_ascii_digit();
                let expected = if cut { Err(Stop::Cut) } else { Ok(end) };
                prop_assert_eq!(after_number(&token[..end]), expected);
            }
            let full = [token, &[close]].concat();
            prop_assert_eq!(after_number(&full), Ok(token.len()));
        }
    }

    #[test]
    fn a_number_is_held_to_the_grammar_and_not_to_a_size() {
        assert!(cut_short(OPENING, br#"{"id":-7e9002202061703295"#));
    }

    proptest! {
        #[test]
        fn every_cut_of_an_object_is_one_and_the_object_is_not(bytes in written(), next: u8) {
            for cut in 0..bytes.len() {
                prop_assert!(cut_short(OPENING, &bytes[..cut]), "{}", bytes[..cut].escape_ascii());
            }
            prop_assert!(!cut_short(OPENING, &bytes));
            let mut longer = bytes;
            longer.push(next);
            prop_assert!(!cut_short(OPENING, &longer));
        }

        /// A string is taken for a cut one exactly if `serde_json` writes some string that starts
        /// so.
        #[test]
        fn a_string_is_held_to_the_spelling_of_the_writer(
            pieces in proptest::collection::vec(
                prop_oneof![
                    prop::sample::select(&["\\", "u", "0", "00", "000", "1", "7", "a", "c", "f"][..]),
                    prop::sample::select(&["b", "d", "n", "t", "D", "/", " ", "\n", "\u{7f}", "é"][..]),
                ],
                0..8,
            ),
        ) {
            let text = pieces.concat();
            let written = ["", "\\", "0", "00", "000", "0000"].iter().any(|rest| {
                let whole = format!("\"{text}{rest}\"");
                serde_json::from_str::<Value>(&whole)
                    .is_ok_and(|value| value.to_string().starts_with(&whole[..=text.len()]))
            });
            prop_assert_eq!(cut_short(OPENING, format!("{{\"id\":\"{text}").as_bytes()), written);
        }

        #[test]
        fn nothing_is_called_cut_that_was_already_wrong(
            bytes in written(),
            cut: prop::sample::Index,
            at: prop::sample::Index,
            put in prop_oneof![
                any::<u8>(),
                prop::sample::select(&b"{}[]\",:\\u01-+.eE tfn\0"[..]),
            ],
        ) {
            let mut bytes = bytes[..=cut.index(bytes.len())].to_vec();
            let at = at.index(bytes.len());
            bytes[at] = put;
            if cut_short(OPENING, &bytes) && bytes.len() > OPENING.len() {
                prop_assert!(runs_out(&bytes), "{}", bytes.escape_ascii());
            }
        }
    }
}
