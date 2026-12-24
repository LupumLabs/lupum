//! Whether bytes are a compact JSON object that was cut short.

use core::str;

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
/// Only the grammar is followed: a number may be larger than any reader would accept. Objects and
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
    let opens = bytes.starts_with(opening) || opening.starts_with(bytes);
    opens && is_text_so_far(bytes) && is_open_object(bytes)
}

/// Whether `bytes` are UTF-8, but for a cut that may fall inside the last character.
pub(crate) fn is_text_so_far(bytes: &[u8]) -> bool {
    str::from_utf8(bytes).map_or_else(|error| error.error_len().is_none(), |_| true)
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
#[derive(Clone, Copy, Default)]
struct Open {
    depth: u32,
    /// Set bits are arrays, clear ones objects.
    arrays: u128,
}

impl Open {
    fn push(&mut self, array: bool) -> bool {
        self.arrays = self.arrays << 1 | u128::from(array);
        self.depth += 1;
        self.depth <= MAX_DEPTH
    }

    const fn in_array(self) -> bool {
        self.arrays & 1 == 1
    }

    /// Closes the innermost container if `end` is what closes it.
    fn pop(&mut self, end: u8) -> bool {
        let closes = end == if self.in_array() { b']' } else { b'}' };
        if closes {
            self.arrays >>= 1;
            self.depth -= 1;
        }
        closes
    }
}

/// Whether `bytes` start an object and end before it does, breaking no rule on the way.
fn is_open_object(bytes: &[u8]) -> bool {
    let Some((b'{', mut rest)) = bytes.split_first() else {
        return bytes.is_empty();
    };
    let mut open = Open::default();
    open.push(false);
    let mut want = Want::KeyOrEnd;
    while let Some((&byte, after)) = rest.split_first() {
        let ends = matches!(want, Want::KeyOrEnd | Want::ValueOrEnd | Want::Next);
        if ends && open.pop(byte) {
            if open.depth == 0 {
                // Whole, or whole and followed by something else.
                return false;
            }
            (rest, want) = (after, Want::Next);
            continue;
        }
        (rest, want) = match (want, byte) {
            (Want::Colon, b':') => (after, Want::Value),
            (Want::Next, b',') if open.in_array() => (after, Want::Value),
            (Want::Next, b',') => (after, Want::Key),
            (Want::Key | Want::KeyOrEnd, b'"') => match after_string(after, usize::MAX) {
                Ok(after) => (after.unwrap_or_default(), Want::Colon),
                Err(Foreign) => return false,
            },
            (Want::Value | Want::ValueOrEnd, b'{' | b'[') => {
                let array = byte == b'[';
                if !open.push(array) {
                    return false;
                }
                (
                    after,
                    if array {
                        Want::ValueOrEnd
                    } else {
                        Want::KeyOrEnd
                    },
                )
            }
            (Want::Value | Want::ValueOrEnd, _) => match after_scalar(byte, rest) {
                Some(after) => (after, Want::Next),
                None => return false,
            },
            _ => return false,
        };
    }
    true
}

/// What follows the string, number, or word that `rest` starts with: nothing if it is cut short,
/// `None` if it is none of these.
fn after_scalar(first: u8, rest: &[u8]) -> Option<&[u8]> {
    match first {
        b'"' => after_string(&rest[1..], usize::MAX)
            .ok()
            .map(Option::unwrap_or_default),
        b't' => after_word(b"true", rest),
        b'f' => after_word(b"false", rest),
        b'n' => after_word(b"null", rest),
        _ => after_number(rest),
    }
}

fn after_word<'a>(word: &[u8], rest: &'a [u8]) -> Option<&'a [u8]> {
    rest.strip_prefix(word)
        .or_else(|| word.starts_with(rest).then_some(&[]))
}

/// `rest` starts just past the opening quote. No writer leaves more than `most` characters.
pub(crate) fn after_string(mut rest: &[u8], mut most: usize) -> Rest<'_> {
    loop {
        // The first byte of each, escaped or not.
        if !matches!(rest, [] | [b'"' | 0x80..=0xbf, ..]) {
            most = most.checked_sub(1).ok_or(Foreign)?;
        }
        rest = match rest {
            [] | [b'\\'] => return Ok(None),
            [b'"', after @ ..] => return Ok(Some(after)),
            [
                b'\\',
                b'"' | b'\\' | b'b' | b'f' | b'n' | b'r' | b't',
                after @ ..,
            ] => after,
            [b'\\', b'u', after @ ..] => {
                let (code, after) = after.split_at(after.len().min(4));
                if !starts_a_code(code) {
                    return Err(Foreign);
                }
                after
            }
            [b'\\' | 0..=0x1f, ..] => return Err(Foreign),
            [_, after @ ..] => after,
        };
    }
}

/// Whether `code` starts the four digits of a control character with no shorter escape, the only
/// characters written by number.
fn starts_a_code(code: &[u8]) -> bool {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    (0..0x20u8)
        .filter(|control| !matches!(control, 0x08 | b'\t' | b'\n' | 0x0c | b'\r'))
        .any(|control| {
            let [high, low] = [control >> 4, control & 0xf].map(|half| DIGITS[usize::from(half)]);
            [b'0', b'0', high, low].starts_with(code)
        })
}

fn after_number(rest: &[u8]) -> Option<&[u8]> {
    let rest = rest.strip_prefix(b"-").unwrap_or(rest);
    let rest = match rest {
        [b'0', after @ ..] => after,
        _ => after_digits(rest)?,
    };
    let rest = match rest {
        [b'.', after @ ..] => after_digits(after)?,
        _ => rest,
    };
    match rest {
        [b'e' | b'E', b'+' | b'-', after @ ..] | [b'e' | b'E', after @ ..] => after_digits(after),
        _ => Some(rest),
    }
}

/// What follows at least one digit, unless the bytes end where the digits should start.
fn after_digits(rest: &[u8]) -> Option<&[u8]> {
    let digits = rest.iter().take_while(|byte| byte.is_ascii_digit()).count();
    (digits > 0 || rest.is_empty()).then(|| &rest[digits..])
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
