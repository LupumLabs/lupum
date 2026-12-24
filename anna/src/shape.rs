//! The exact JSON that a writer emits, so that the start of it can be told from anything else.
//!
//! A crash leaves the start of what was being written. A parser cannot say whether bytes are that:
//! it takes spaces, unknown fields, fields in any order, and any text where a digest belongs.

use core::str;

use crate::json::{self, Foreign, Rest};

/// What a compact JSON value looks like when a writer such as `serde_json` is done with it.
///
/// Meant to be a constant, which has a mistake in it found as it is compiled.
///
/// ```
/// use anna::shape::{Field, Shape};
///
/// const RECORD: Shape = Shape::record(&[
///     Field::always("id", Shape::COUNT),
///     Field::sometimes("note", Shape::text(80)),
///     Field::always("digest", Shape::hex(4)),
/// ]);
///
/// assert!(RECORD.is_whole(br#"{"id":7,"digest":"09af"}"#));
/// assert!(RECORD.is_cut_short(br#"{"id":7,"note":"kep"#));
/// assert!(!RECORD.is_cut_short(br#"{"id":7,"digest":"xy"#)); // no digest starts so
/// assert!(!RECORD.is_cut_short(br#"{"digest":"#)); // the id comes first
/// const { assert!(RECORD.longest() < 1024) }; // every escape and digit counted
/// ```
///
/// A shape within itself does not compile, so that following one always ends:
///
/// ```compile_fail
/// use anna::shape::Shape;
///
/// static LIST: Shape = Shape::list_of(2, &LIST);
/// ```
#[derive(Clone, Copy, Debug)]
pub struct Shape {
    kind: Kind,
    /// Most lists and records around anything in it, itself among them.
    depth: u32,
    longest: usize,
}

#[derive(Clone, Copy, Debug)]
enum Kind {
    /// No more characters than this.
    Text(usize),
    Hex(usize),
    Count,
    /// At least one.
    Name(&'static [&'static str]),
    /// No more of them than this.
    List(usize, &'static Shape),
    /// No two of the same name.
    Record(&'static [Field]),
}

/// A field of a [`Shape::record`].
#[derive(Clone, Copy, Debug)]
pub struct Field {
    name: &'static str,
    always: bool,
    shape: Shape,
}

impl Field {
    /// A field that every record has.
    ///
    /// # Panics
    ///
    /// If JSON would escape anything in `name`.
    #[must_use]
    pub const fn always(name: &'static str, shape: Shape) -> Self {
        assert_plain(name);
        Self {
            name,
            always: true,
            shape,
        }
    }

    /// A field that is left out of some records, but is never there without a value.
    ///
    /// # Panics
    ///
    /// If JSON would escape anything in `name`.
    #[must_use]
    pub const fn sometimes(name: &'static str, shape: Shape) -> Self {
        assert_plain(name);
        Self {
            name,
            always: false,
            shape,
        }
    }

    /// Its name.
    #[must_use]
    pub const fn name(&self) -> &'static str {
        self.name
    }

    /// What its value looks like.
    #[must_use]
    pub const fn shape(&self) -> &Shape {
        &self.shape
    }

    /// Whether every record has it.
    #[must_use]
    pub const fn is_always_there(&self) -> bool {
        self.always
    }
}

impl Shape {
    /// A whole number from 0 to [`u64::MAX`].
    pub const COUNT: Self = Self::flat(Kind::Count, "18446744073709551615".len());

    /// A string of no more than `most` characters, with only the escapes that JSON requires.
    #[must_use]
    pub const fn text(most: usize) -> Self {
        let longest = most.saturating_mul("\\u001f".len()).saturating_add(QUOTES);
        Self::flat(Kind::Text(most), longest)
    }

    /// A string of this many lowercase hex digits.
    #[must_use]
    pub const fn hex(digits: usize) -> Self {
        Self::flat(Kind::Hex(digits), digits.saturating_add(QUOTES))
    }

    /// A string that is one of `names`.
    ///
    /// # Panics
    ///
    /// If there are none, or JSON would escape anything in them.
    #[must_use]
    pub const fn one_of(names: &'static [&'static str]) -> Self {
        assert!(!names.is_empty(), "no names to be one of");
        let mut longest = 0;
        let mut at = 0;
        while at < names.len() {
            assert_plain(names[at]);
            if names[at].len() > longest {
                longest = names[at].len();
            }
            at += 1;
        }
        Self::flat(Kind::Name(names), longest + QUOTES)
    }

    /// An array of no more than `most` of these.
    ///
    /// # Panics
    ///
    /// If this makes it more than 127 deep, as `serde_json` would not read it back.
    #[must_use]
    pub const fn list_of(most: usize, item: &'static Self) -> Self {
        // Each comes with a comma, or else a bracket.
        let items = item.longest.saturating_add(1).saturating_mul(most);
        let longest = items.saturating_add(if most == 0 { 2 } else { 1 });
        Self::around(Kind::List(most, item), item.depth, longest)
    }

    /// An object with these fields, in this order.
    ///
    /// # Panics
    ///
    /// If two fields have the same name, as nothing would say which of them is there, or if this
    /// makes it more than 127 deep, as `serde_json` would not read it back.
    #[must_use]
    pub const fn record(fields: &'static [Field]) -> Self {
        let mut deepest = 0;
        let mut longest: usize = "{}".len();
        let mut at = 0;
        while at < fields.len() {
            let mut before = 0;
            while before < at {
                assert!(
                    !is_same(fields[before].name, fields[at].name),
                    "two fields have the same name"
                );
                before += 1;
            }
            if fields[at].shape.depth > deepest {
                deepest = fields[at].shape.depth;
            }
            let name = fields[at].name.len() + if at == 0 { 0 } else { 1 } + QUOTES + ":".len();
            longest = longest.saturating_add(name.saturating_add(fields[at].shape.longest));
            at += 1;
        }
        Self::around(Kind::Record(fields), deepest, longest)
    }

    /// Whether such a value is any text of no more than so many characters.
    #[must_use]
    pub const fn is_text(&self) -> bool {
        matches!(self.kind, Kind::Text(_))
    }

    /// The names that such a value is one of, if it is.
    #[must_use]
    pub const fn names(&self) -> Option<&'static [&'static str]> {
        match self.kind {
            Kind::Name(names) => Some(names),
            _ => None,
        }
    }

    /// How many bytes the longest such value has, or [`usize::MAX`] if that is too few to tell.
    ///
    /// So a constant can tell that a limit on what is read is none on what is written.
    #[must_use]
    pub const fn longest(&self) -> usize {
        self.longest
    }

    const fn flat(kind: Kind, longest: usize) -> Self {
        Self {
            kind,
            depth: 0,
            longest,
        }
    }

    /// To know how deep it is takes what is in it, which therefore was there before.
    const fn around(kind: Kind, deepest: u32, longest: usize) -> Self {
        assert!(deepest < json::MAX_DEPTH, "too deep to be read back");
        Self {
            kind,
            depth: deepest + 1,
            longest,
        }
    }

    /// Whether `bytes` are the start of such a value, and not all of it.
    ///
    /// A `true` says that the writer could have been stopped here, not that it was: whether the
    /// value makes sense, or belongs here, is for the caller to judge. No bytes at all are the start
    /// of any value. A number that is not within a list or record is whole after any digit, so this
    /// cannot tell when one was cut.
    #[must_use]
    pub fn is_cut_short(&self, bytes: &[u8]) -> bool {
        json::is_text_so_far(bytes) && self.after(bytes) == Ok(None)
    }

    /// Whether `bytes` are such a value, with nothing before or after it.
    #[must_use]
    pub fn is_whole(&self, bytes: &[u8]) -> bool {
        str::from_utf8(bytes).is_ok() && self.after(bytes) == Ok(Some(b""))
    }

    fn after<'a>(&self, bytes: &'a [u8]) -> Rest<'a> {
        match self.kind {
            Kind::Text(most) => match after_all(&["\""], bytes)? {
                Some(rest) => json::after_string(rest, most),
                None => Ok(None),
            },
            Kind::Hex(digits) => after_hex(digits, bytes),
            Kind::Count => after_count(bytes),
            Kind::Name(names) => after_name(names, bytes),
            Kind::List(most, item) => after_list(most, item, bytes),
            Kind::Record(fields) => after_record(fields, bytes),
        }
    }
}

const QUOTES: usize = 2;

const fn assert_plain(name: &str) {
    let name = name.as_bytes();
    let mut at = 0;
    while at < name.len() {
        assert!(
            !matches!(name[at], b'"' | b'\\' | 0..=0x1f),
            "a name that JSON would escape"
        );
        at += 1;
    }
}

const fn is_same(a: &str, b: &str) -> bool {
    let (a, b) = (a.as_bytes(), b.as_bytes());
    let mut at = 0;
    while at < a.len() && at < b.len() && a[at] == b[at] {
        at += 1;
    }
    at == a.len() && at == b.len()
}

/// What follows `parts`, one after another.
fn after_all<'a>(parts: &[&str], bytes: &'a [u8]) -> Rest<'a> {
    let mut rest = bytes;
    for part in parts {
        rest = match rest.strip_prefix(part.as_bytes()) {
            Some(rest) => rest,
            None if part.as_bytes().starts_with(rest) => return Ok(None),
            None => return Err(Foreign),
        };
    }
    Ok(Some(rest))
}

/// Two names can fit only if the bytes end within both, and then either answers for the other.
fn after_name<'a>(names: &[&str], bytes: &'a [u8]) -> Rest<'a> {
    let mut each = names
        .iter()
        .map(|name| after_all(&["\"", name, "\""], bytes));
    each.find(Result::is_ok).unwrap_or(Err(Foreign))
}

fn after_hex(digits: usize, bytes: &[u8]) -> Rest<'_> {
    let Some(text) = after_all(&["\""], bytes)? else {
        return Ok(None);
    };
    let (held, rest) = text.split_at(digits.min(text.len()));
    if !held
        .iter()
        .all(|byte| matches!(byte, b'0'..=b'9' | b'a'..=b'f'))
    {
        return Err(Foreign);
    }
    after_all(&["\""], rest)
}

fn after_count(bytes: &[u8]) -> Rest<'_> {
    if bytes.is_empty() {
        return Ok(None);
    }
    let digits = bytes
        .iter()
        .take_while(|byte| byte.is_ascii_digit())
        .count();
    let (held, rest) = bytes.split_at(digits);
    let fits = str::from_utf8(held).is_ok_and(|text| text.parse::<u64>().is_ok());
    if !fits || (held[0] == b'0' && digits > 1) {
        return Err(Foreign);
    }
    Ok(Some(rest))
}

fn after_list<'a>(mut most: usize, item: &Shape, bytes: &'a [u8]) -> Rest<'a> {
    let Some(mut rest) = after_all(&["["], bytes)? else {
        return Ok(None);
    };
    match rest {
        // It may yet be empty, even if there are no such items.
        [] => return Ok(None),
        [b']', rest @ ..] => return Ok(Some(rest)),
        _ => {}
    }
    loop {
        most = most.checked_sub(1).ok_or(Foreign)?;
        rest = match item.after(rest)? {
            None | Some([]) => return Ok(None),
            Some([b']', rest @ ..]) => return Ok(Some(rest)),
            Some([b',', rest @ ..]) => rest,
            Some(_) => return Err(Foreign),
        }
    }
}

fn after_record<'a>(fields: &[Field], bytes: &'a [u8]) -> Rest<'a> {
    let Some(mut rest) = after_all(&["{"], bytes)? else {
        return Ok(None);
    };
    let mut comma = "";
    for field in fields {
        rest = match after_all(&[comma, "\"", field.name, "\":"], rest) {
            Ok(Some(value)) => match field.shape.after(value)? {
                Some(rest) => rest,
                None => return Ok(None),
            },
            Err(Foreign) if !field.always => continue,
            other => return other,
        };
        comma = ",";
    }
    after_all(&["}"], rest)
}

#[cfg(test)]
mod tests {
    use alloc::boxed::Box;
    use alloc::collections::BTreeSet;
    use alloc::string::{String, ToString};
    use alloc::vec::Vec;
    use std::format;

    use proptest::prelude::*;
    use serde_json::Value;

    use super::*;

    const TONES: &[&str] = &["high", "high_and_low", "low"];
    const RECORD: Shape = Shape::record(&[
        Field::always("count", Shape::COUNT),
        Field::sometimes("reply", Shape::text(32)),
        Field::always(
            "notes",
            Shape::list_of(
                2,
                &Shape::record(&[
                    Field::sometimes("tone", Shape::one_of(TONES)),
                    Field::always("said", Shape::text(32)),
                ]),
            ),
        ),
        Field::always("digest", Shape::hex(4)),
        Field::sometimes("last", Shape::COUNT),
    ]);

    /// A record as `serde_json` would write it.
    fn written() -> impl Strategy<Value = String> {
        let text = || {
            prop_oneof!["\\PC{0,32}", "[\u{0}-\u{1f}\"\\\\\u{7f}é]{0,4}"]
                .prop_map(|text| Value::from(text).to_string())
        };
        let or_none = |field: BoxedStrategy<String>| prop_oneof![Just(String::new()), field];
        let tone = prop::sample::select(TONES).prop_map(|tone| format!("\"tone\":\"{tone}\","));
        let note = (or_none(tone.boxed()), text())
            .prop_map(|(tone, said)| format!("{{{tone}\"said\":{said}}}"));
        (
            any::<u64>(),
            or_none(text().prop_map(|text| format!("\"reply\":{text},")).boxed()),
            proptest::collection::vec(note, 0..3),
            "[0-9a-f]{4}",
            or_none(
                (0_u64..200)
                    .prop_map(|last| format!(",\"last\":{last}"))
                    .boxed(),
            ),
        )
            .prop_map(|(count, reply, notes, digest, last)| {
                let notes = notes.join(",");
                format!(
                    "{{\"count\":{count},{reply}\"notes\":[{notes}],\"digest\":\"{digest}\"{last}}}"
                )
            })
    }

    proptest! {
        #[test]
        fn whatever_is_written_is_known_wherever_it_is_cut(whole in written()) {
            let whole = whole.as_bytes();
            prop_assert!(RECORD.is_whole(whole) && !RECORD.is_cut_short(whole));
            prop_assert!(whole.len() <= RECORD.longest());
            for end in 0..whole.len() {
                prop_assert!(RECORD.is_cut_short(&whole[..end]), "cut at {}", end);
                prop_assert!(!RECORD.is_whole(&whole[..end]), "cut at {}", end);
            }
        }

        /// What is known goes on to be whole, or a cut somewhere in it would be called one that no
        /// writer leaves.
        #[test]
        fn what_is_known_is_spelled_as_it_is_written(
            whole in written(), at: prop::sample::Index, put in prop_oneof![
                any::<u8>(), prop::sample::select(&b"{}[]\",:\\u019-+.eE afn\0"[..]),
            ],
        ) {
            let mut changed = whole.into_bytes();
            let at = at.index(changed.len());
            changed[at] = put;
            if !RECORD.is_whole(&changed) {
                return Ok(());
            }
            for end in 0..changed.len() {
                prop_assert!(RECORD.is_cut_short(&changed[..end]), "cut at {}", end);
            }
            let value: Value = serde_json::from_slice(&changed).expect("a record");
            prop_assert!(value["count"].is_u64());
            let text = str::from_utf8(&changed).expect("text");
            for field in ["count", "reply", "digest", "last"] {
                if let Some(value) = value.get(field) {
                    let field = format!("\"{field}\":{value}");
                    prop_assert!(text.contains(&field), "{}", field);
                }
            }
        }
    }

    #[test]
    fn what_no_writer_leaves_is_foreign_from_the_first_byte_that_shows_it() {
        for (start, next) in [
            ("", " "),
            ("", "["),
            ("{", " "),
            ("{", "}"),
            ("{\"", "n"),
            ("{\"count\":", "\""),
            ("{\"count\":", "-"),
            ("{\"count\":1", "."),
            ("{\"count\":0", "1"),
            ("{\"count\":1844674407370955161", "6"),
            ("{\"count\":1,\"", "d"),
            ("{\"count\":1,\"reply\":", "n"),
            ("{\"count\":1,\"reply\":\"\\", "/"),
            ("{\"count\":1,\"reply\":\"\\u00", "2"),
            ("{\"count\":1,\"reply\":\"\\u000", "9"),
            ("{\"count\":1,\"reply\":\"\\u001", "F"),
            ("{\"count\":1,\"reply\":\"", "\n"),
            ("{\"count\":1,\"notes\":[", ","),
            ("{\"count\":1,\"notes\":[{\"", "d"),
            ("{\"count\":1,\"notes\":[{\"tone\":\"high_and_low", "_"),
            (
                "{\"count\":1,\"notes\":[{\"tone\":\"low\",\"said\":\"\"}",
                "}",
            ),
            ("{\"count\":1,\"notes\":[],\"digest\":\"a", "A"),
            ("{\"count\":1,\"notes\":[],\"digest\":\"abc", "\""),
            ("{\"count\":1,\"notes\":[],\"digest\":\"abcd", "e"),
            ("{\"count\":1,\"notes\":[],\"digest\":\"abcd\",\"", "n"),
            ("{\"count\":1,\"notes\":[],\"digest\":\"abcd\"}", "\n"),
        ] {
            let whole = RECORD.is_whole(start.as_bytes());
            assert!(whole || RECORD.is_cut_short(start.as_bytes()), "{start}");
            let shown = [start, next].concat();
            assert_eq!(
                RECORD.after(shown.as_bytes()),
                after_the_end(whole),
                "{shown}"
            );
            assert!(!RECORD.is_whole(shown.as_bytes()) && !RECORD.is_cut_short(shown.as_bytes()));
        }
    }

    fn after_the_end(whole: bool) -> Rest<'static> {
        if whole { Ok(Some(b"\n")) } else { Err(Foreign) }
    }

    #[test]
    fn a_number_is_whole_after_any_digit_unless_something_has_to_follow() {
        assert!(Shape::COUNT.is_whole(b"12") && !Shape::COUNT.is_cut_short(b"12"));
        assert!(Shape::COUNT.is_cut_short(b"") && !Shape::COUNT.is_whole(b""));
        assert!(Shape::list_of(9, &Shape::COUNT).is_cut_short(b"[12"));
        assert!(!Shape::list_of(9, &Shape::COUNT).is_whole(b"[12"));
    }

    #[test]
    fn a_text_or_list_ends_where_it_may_not_go_on() {
        let text = Shape::text(3);
        for (three, longest) in [
            ("abc", false),
            ("é\\\"字", false),
            ("\\u0000\\u001f\\u000b", true),
        ] {
            let start = format!("\"{three}");
            assert!(text.is_cut_short(start.as_bytes()));
            let whole = format!("{start}\"");
            assert!(text.is_whole(whole.as_bytes()));
            assert_eq!(whole.len() == text.longest(), longest);
            for more in ["d", "\\", "\\n", "é"] {
                let bytes = [&start, more].concat();
                assert!(!text.is_cut_short(bytes.as_bytes()), "{bytes}");
                assert!(!text.is_whole([&bytes, "\""].concat().as_bytes()));
            }
            assert!(!text.is_cut_short(&[start.as_bytes(), b"\xc3"].concat()));
        }
        static EMPTY: Shape = Shape::hex(0);
        let of = |most| Shape::list_of(most, &EMPTY);
        assert!(of(2).is_cut_short(b"[\"\",") && of(2).is_whole(b"[\"\",\"\"]"));
        assert!(!of(2).is_cut_short(b"[\"\",\"\",") && !of(1).is_cut_short(b"[\"\","));
        assert!(of(0).is_whole(b"[]") && of(0).is_cut_short(b"[") && !of(0).is_cut_short(b"[\""));
        assert_eq!([0, 1, 2].map(|most| of(most).longest()), [2, 4, 7]);
        // So many times six or three bytes would start over at a small number.
        const HALF: usize = usize::MAX / 2 + 1;
        for shape in [Shape::text(HALF), Shape::hex(usize::MAX), of(HALF)] {
            let shape = Shape::record(Vec::leak(Vec::from([Field::always("a", shape)])));
            assert_eq!(shape.longest(), usize::MAX);
        }
        assert_eq!(
            Shape::COUNT.longest(),
            Value::from(u64::MAX).to_string().len()
        );
    }

    #[test]
    fn half_a_character_can_only_be_the_last_thing_there() {
        let reply = |bytes: &[u8]| [b"{\"count\":1,\"reply\":\"", bytes].concat();
        assert!(RECORD.is_cut_short(&reply(b"\xc3")));
        assert!(!RECORD.is_cut_short(&reply(b"\xff")));
        assert!(!RECORD.is_cut_short(&reply(b"\xc3\"")));
        assert!(!Shape::text(9).is_whole(b"\"\xc3\""));
    }

    #[test]
    fn of_a_few_values_exactly_the_starts_are_known() {
        const FEW: Shape = Shape::record(&[
            Field::sometimes("a", Shape::one_of(&["x", "xy"])),
            Field::always("b", Shape::hex(1)),
            Field::sometimes(
                "ab",
                Shape::record(&[Field::sometimes("c", Shape::one_of(&["y"]))]),
            ),
            Field::sometimes("d", Shape::list_of(2, &Shape::hex(0))),
        ]);
        let mut wholes = BTreeSet::new();
        for a in ["", "\"a\":\"x\",", "\"a\":\"xy\","] {
            for b in "0123456789abcdef".chars() {
                for ab in ["", ",\"ab\":{}", ",\"ab\":{\"c\":\"y\"}"] {
                    for d in ["", ",\"d\":[]", ",\"d\":[\"\"]", ",\"d\":[\"\",\"\"]"] {
                        wholes.insert(format!("{{{a}\"b\":\"{b}\"{ab}{d}}}").into_bytes());
                    }
                }
            }
        }
        assert_eq!(wholes.iter().map(Vec::len).max(), Some(FEW.longest()));
        let starts: BTreeSet<&[u8]> = wholes
            .iter()
            .flat_map(|whole| (0..whole.len()).map(|end| &whole[..end]))
            .collect();
        for start in &starts {
            assert!(FEW.is_cut_short(start) && !FEW.is_whole(start));
            for next in 0..=u8::MAX {
                let bytes = [start, &[next][..]].concat();
                let text = bytes.escape_ascii();
                assert_eq!(
                    FEW.is_cut_short(&bytes),
                    starts.contains(&bytes[..]),
                    "{text}"
                );
                assert_eq!(FEW.is_whole(&bytes), wholes.contains(&bytes), "{text}");
            }
        }
    }

    fn is_refused(shape: impl FnOnce() -> Shape + std::panic::UnwindSafe) -> bool {
        std::panic::catch_unwind(shape).is_err()
    }

    #[test]
    fn a_shape_tells_whether_it_is_a_text_and_the_names_that_it_allows() {
        const NAMES: &[&str] = &["one", "other"];
        let field = Field::always("kind", Shape::one_of(NAMES));
        assert_eq!(field.shape().names(), Some(NAMES));
        assert_eq!(Shape::text(3).names(), None);
        assert!(Shape::text(3).is_text());
        assert!(!field.shape().is_text() && !Shape::hex(3).is_text());
    }

    #[test]
    fn two_fields_of_one_name_are_refused() {
        for (names, refused) in [
            (&["x", "xy", "yx", "", "y"][..], false),
            (&["x", "x"], true),
            (&["x", "xy", "x"], true),
            (&["y", "", "x", ""], true),
        ] {
            let fields = names.iter().map(|name| Field::always(name, Shape::text(9)));
            let fields = Vec::leak(fields.collect());
            assert_eq!(is_refused(|| Shape::record(fields)), refused, "{names:?}");
        }
    }

    #[test]
    fn names_that_would_not_be_written_so_are_refused() {
        for name in ["\"", "a\\", "\n", "\u{1f}"] {
            assert!(is_refused(|| Shape::one_of(Vec::leak(Vec::from([
                "a", name
            ])))));
            for field in [Field::always, Field::sometimes] {
                assert!(std::panic::catch_unwind(|| field(name, Shape::text(9))).is_err());
            }
        }
        assert!(is_refused(|| Shape::one_of(&[])));
        assert!(Shape::one_of(&["", "\u{7f}é /"]).is_whole("\"\u{7f}é /\"".as_bytes()));
    }

    #[test]
    fn what_could_not_be_read_back_is_refused() {
        let list = |item: Shape| Shape::list_of(1, Box::leak(Box::new(item)));
        let record = |item: Shape| {
            let (flat, deep) = (
                Field::sometimes("flat", Shape::text(9)),
                Field::always("x", item),
            );
            Shape::record(Vec::leak(Vec::from([
                flat,
                deep,
                Field::sometimes("y", Shape::list_of(9, &Shape::COUNT)),
            ])))
        };
        let mut shape = Shape::COUNT;
        let (mut start, mut end) = (String::new(), String::new());
        for depth in 0..127 {
            if depth % 2 == 0 {
                shape = list(shape);
                (start, end) = (format!("[{start}"), format!("{end}]"));
            } else {
                shape = record(shape);
                (start, end) = (format!("{{\"x\":{start}"), format!("{end}}}"));
            }
        }
        let whole = format!("{start}7{end}");
        assert!(serde_json::from_str::<Value>(&whole).is_ok());
        assert!(shape.is_whole(whole.as_bytes()) && shape.is_cut_short(start.as_bytes()));
        assert!(is_refused(|| list(shape)) && is_refused(|| record(shape)));
        assert!(serde_json::from_str::<Value>(&format!("[{whole}]")).is_err());
    }
}
