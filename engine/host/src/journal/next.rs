//! What a crash may have left of the record that a ledger was writing.

use std::mem;

use anna::log::Record;
use anna::shape::{Field, Shape};
use serde::Serialize;
use serde::de::DeserializeOwned;
use serde_json::{Map, Value};

/// What a ledger is asked for as its journal is opened.
pub(crate) enum Step<'a, T> {
    /// To verify the next record, and hold what it says.
    Replay {
        record: Record<'a>,
        /// Whether its newline is there. If not, it is the last one, and gets its newline once it is
        /// verified.
        is_ended: bool,
    },
    /// To tell what it may write for the field of this name in the record that comes after all of
    /// those, going by what that one says. Only what the record can go on from is named, and whatever is
    /// due has to leave something that is for the fields after it.
    Field(&'a str, &'a Said, &'a mut Due),
    /// To give that record its [`Recorded::SEALS`].
    Seal(&'a mut T),
    /// To make what the records name last. All were replayed, and the journal is synced next.
    Sync,
}

/// What a ledger keeps in its journal. One that was read is written again just as it was.
pub(crate) trait Recorded: DeserializeOwned + Serialize {
    /// What every version writes. Nothing else is appended, nor taken for a record that a crash cut
    /// short.
    const FIELDS: &'static [Field];

    const SHAPE: Shape = Shape::record(Self::FIELDS);

    /// The fields that every record ends with, all of them texts that follow from the fields before
    /// them and from the records before.
    const SEALS: &'static [&'static str];
}

/// What a torn record says up to the field that is asked about.
#[derive(Default)]
pub(crate) struct Said {
    before: Map<String, Value>,
    asked: Asked,
}

/// What there is of the field that is asked about.
#[derive(Default)]
enum Asked {
    #[default]
    Nothing,
    /// It was cut after these bytes.
    Start(Vec<u8>),
    Whole(Value),
}

impl Said {
    /// The field `name`, if it is one before that.
    pub(crate) fn get<V: DeserializeOwned>(&self, name: &str) -> Option<V> {
        V::deserialize(self.before.get(name)?).ok()
    }

    /// The field that is asked about, if it is there in full.
    pub(crate) fn asked<V: DeserializeOwned>(&self) -> Option<V> {
        match &self.asked {
            Asked::Whole(value) => V::deserialize(value).ok(),
            Asked::Nothing | Asked::Start(_) => None,
        }
    }

    /// Of that field, if it is a list of records that was cut, those that are there in full, and what
    /// is there after them.
    pub(crate) fn begun<V: DeserializeOwned>(&self) -> Option<(Vec<V>, &[u8])> {
        let Asked::Start(start) = &self.asked else {
            return None;
        };
        let (mut records, mut rest) = (Vec::new(), start.strip_prefix(b"[")?);
        loop {
            let next = rest.strip_prefix(b",").unwrap_or(rest);
            let mut values = serde_json::Deserializer::from_slice(next).into_iter();
            // Nothing else tells by itself that it is whole.
            let Some(Ok(record)) = values.next().filter(|_| next.starts_with(b"{")) else {
                return Some((records, rest));
            };
            records.push(record);
            rest = &next[values.byte_offset()..];
        }
    }
}

/// What may be written for a field.
pub(crate) enum Due {
    /// Whatever has its shape.
    Any,
    /// One of these, as JSON. If there are none, neither is the field.
    OneOf(Vec<String>),
    /// A text for which `is` holds, as it does for whatever such a text starts with once one of
    /// `ends` follows, but not if less does. It may be asked about every character that there is, so
    /// no such text should be long. Not for a digest, for which no ending would do.
    Text {
        is: fn(&str) -> bool,
        ends: &'static [&'static str],
    },
    /// A number that is no greater.
    UpTo(u64),
    /// Whatever has its shape but this, as JSON: a text that is as long as any other there.
    AnyBut(String),
}

impl Due {
    pub(crate) fn one_of(values: impl IntoIterator<Item: Serialize>) -> Self {
        let values = values.into_iter();
        // No record holds what cannot be written as JSON.
        Self::OneOf(
            values
                .filter_map(|value| serde_json::to_string(&value).ok())
                .collect(),
        )
    }

    /// What may be left of a text without its control characters, cut to `MOST`, unless it is
    /// nothing.
    pub(crate) fn cleaned<const MOST: usize>() -> Self {
        const { assert!(MOST > 0, "nothing would be left of any text") };

        Self::Text {
            is: |text| {
                (1..=MOST).contains(&text.chars().count()) && !text.chars().any(char::is_control)
            },
            ends: &["", "a"],
        }
    }

    /// Whether `said` is such a value.
    fn is(&self, said: &[u8]) -> bool {
        match self {
            Self::Any => true,
            Self::OneOf(values) => values.iter().any(|value| value.as_bytes() == said),
            Self::Text { is, .. } => {
                serde_json::from_slice::<String>(said).is_ok_and(|text| is(&text))
            }
            Self::UpTo(most) => serde_json::from_slice(said).is_ok_and(|said: u64| said <= *most),
            Self::AnyBut(value) => value.as_bytes() != said,
        }
    }

    /// Whether there is such a value that starts with `said`, as one of this `shape` does, and has that
    /// shape too.
    fn starts_with(&self, said: &[u8], shape: &Shape) -> bool {
        let is_whole = |value: &[u8]| value.starts_with(said) && shape.is_whole(value);
        let is_one = |value: &[u8]| is_whole(value) && self.is(value);
        match (self, shape.names()) {
            (Self::Any, _) => true,
            // Only its quote is to come once every character is there.
            (Self::AnyBut(value), _) => {
                !(value.as_bytes().starts_with(said) && value.len() <= said.len() + 1)
            }
            (Self::OneOf(values), _) => values.iter().any(|value| is_whole(value.as_bytes())),
            (_, Some(names)) => names.iter().any(|name| is_one(&as_json(name))),
            (Self::Text { is, ends }, None) => texts_from(said).any(|text| {
                let mut ended = ends.iter().map(|end| [&text, *end].concat());
                ended.any(|text| is(&text) && is_whole(&as_json(&text)))
            }),
            // More digits only make it greater.
            (Self::UpTo(_), None) => is_one(if said.is_empty() { b"0" } else { said }),
        }
    }
}

fn as_json(text: &str) -> Vec<u8> {
    Value::from(text).to_string().into_bytes()
}

/// The shortest texts whose JSON may start with `said`: one, unless a character or an escape was cut.
fn texts_from(said: &[u8]) -> impl Iterator<Item = String> {
    // Either lacks its last byte at least.
    let (text, left) = (0..said.len().min(6))
        .find_map(|left| {
            let (whole, left) = said.split_at(said.len() - left);
            let text = serde_json::from_slice::<String>(&[whole, b"\""].concat()).ok()?;
            Some((text, left))
        })
        .unwrap_or_default();
    let is_left = |c: &char| match c {
        '\0'..='\\' => as_json(c.encode_utf8(&mut [0; 4]))[1..].starts_with(left),
        _ => c.encode_utf8(&mut [0; 4]).as_bytes().starts_with(left),
    };
    let whole = left.is_empty().then(|| text.clone());
    let lasts = whole.is_none().then(|| ('\0'..=char::MAX).filter(is_left));
    let cut = lasts
        .into_iter()
        .flatten()
        .map(move |last| format!("{text}{last}"));
    whole.into_iter().chain(cut)
}

/// Whether `tail` is a torn `T`, of which there is a whole one that `ledger` may write next.
///
/// It cannot know what it was asked to record, nor whether there was anything with such a digest. So
/// the tail is moved, not removed.
pub(crate) fn is_next<T: Recorded>(
    tail: &[u8],
    mut ledger: impl FnMut(Step<'_, T>) -> Result<(), String>,
) -> Result<bool, String> {
    if !T::SHAPE.is_cut_short(tail) {
        return Ok(false);
    }
    // A record that has yet to start does so with that.
    let tail = if tail.is_empty() { b"{" } else { tail };
    let mut said = Said::default();
    let mut due = |field: &Field, said: &Said| {
        let (mut due, shape) = (Due::Any, field.shape());
        ledger(Step::Field(field.name(), said, &mut due))?;
        if matches!(due, Due::Text { .. }) && !shape.is_text() && shape.names().is_none() {
            return Err(format!("`{}` is not a text", field.name()));
        }
        Ok(due)
    };
    let mut rest = tail.strip_prefix(b"{").unwrap_or(tail);
    let mut is_after_comma = false;
    for field in T::FIELDS {
        let name = format!("\"{}\":", field.name());
        let value = rest.strip_prefix(name.as_bytes());
        let is_cut = name.as_bytes().starts_with(rest);
        // Nothing else can follow by now, even if its name is not there yet.
        if T::SEALS.contains(&field.name()) && (value.is_some() || is_cut) {
            return is_as_sealed(tail, tail.len() - rest.len(), ledger);
        }
        let Some(value) = value else {
            if is_cut && due(field, &said)?.starts_with(b"", field.shape()) {
                return Ok(true);
            }
            if field.is_always_there() {
                return Ok(false);
            }
            continue;
        };
        let mut values = serde_json::Deserializer::from_slice(value).into_iter();
        let whole: Option<Value> = values.next().and_then(Result::ok);
        let (value, after) = value.split_at(values.byte_offset());
        // More digits may have been to come.
        let is_cut = after.is_empty() && value.last().is_some_and(u8::is_ascii_digit);
        let Some(whole) = whole.filter(|_| !is_cut) else {
            let start = [value, after].concat();
            said.asked = Asked::Start(start.clone());
            return Ok(due(field, &said)?.starts_with(&start, field.shape()));
        };
        said.asked = Asked::Whole(whole);
        if !due(field, &said)?.is(value) {
            return Ok(false);
        }
        if let Asked::Whole(whole) = mem::take(&mut said.asked) {
            said.before.insert(field.name().into(), whole);
        }
        is_after_comma = after.starts_with(b",");
        rest = after.strip_prefix(b",").unwrap_or(after);
    }
    Ok(rest.is_empty() && !is_after_comma)
}

/// Whether the seals of `tail`, a torn `T` that may only have them from `at` on, are what `ledger`
/// gives a record that says the same, as far as they are there.
fn is_as_sealed<T: Recorded>(
    tail: &[u8],
    at: usize,
    mut ledger: impl FnMut(Step<'_, T>) -> Result<(), String>,
) -> Result<bool, String> {
    let unsealed: Vec<_> = T::SEALS
        .iter()
        .map(|seal| format!("\"{seal}\":\"\""))
        .collect();
    let comma: &[u8] = match tail[..at].last() {
        Some(b'{' | b',') => b"",
        _ => b",",
    };
    let unsealed = [&tail[..at], comma, unsealed.join(",").as_bytes(), b"}"].concat();
    let mut record = serde_json::from_slice(&unsealed).map_err(|error| error.to_string())?;
    ledger(Step::Seal(&mut record))?;
    let sealed = serde_json::to_vec(&record).map_err(|error| error.to_string())?;
    Ok(sealed.starts_with(tail) && T::SHAPE.is_whole(&sealed))
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use serde::Deserialize;

    use super::*;

    #[derive(Deserialize, Serialize)]
    struct Entry {
        id: u64,
        #[serde(default)]
        note: String,
    }

    impl Recorded for Entry {
        const FIELDS: &'static [Field] = &[
            Field::always("id", Shape::COUNT),
            Field::sometimes("note", Shape::text(80)),
        ];
        const SEALS: &'static [&'static str] = &[];
    }

    /// With seals from its first field on, if there is no note, and a note that names one of them.
    #[derive(Deserialize, Serialize)]
    struct Sealed {
        #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
        note: BTreeMap<String, String>,
        first: String,
        second: String,
    }

    impl Recorded for Sealed {
        const FIELDS: &'static [Field] = &[
            Field::sometimes(
                "note",
                Shape::record(&[
                    Field::always("a", Shape::text(80)),
                    Field::always("first", Shape::text(80)),
                ]),
            ),
            Field::always("first", Shape::text(80)),
            Field::always("second", Shape::text(80)),
        ];
        const SEALS: &'static [&'static str] = &["first", "second"];
    }

    #[test]
    fn seals_are_checked_wherever_they_start() {
        let judge = |tail: &str| {
            is_next::<Sealed>(tail.as_bytes(), |step| {
                if let Step::Seal(record) = step {
                    (record.first, record.second) = ("one".into(), "two".into());
                }
                Ok(())
            })
        };
        let seals = "\"first\":\"one\",\"second\":\"two\"}";
        for before in ["{", "{\"note\":{\"a\":\"\",\"first\":\"\"},"] {
            let line = [before, seals].concat();
            for cut in 0..line.len() {
                assert_eq!(judge(&line[..cut]), Ok(true), "{}", &line[..cut]);
            }
            for wrong in ["\"first\":\"t", "\"first\":\"one\",\"second\":\"o"] {
                assert_eq!(judge(&[before, wrong].concat()), Ok(false), "{wrong}");
            }
        }
        let judge = |tail: &str| {
            is_next::<Sealed>(tail.as_bytes(), |step| match step {
                Step::Seal(_) => Err("no seal".into()),
                _ => Ok(()),
            })
        };
        for line in [
            "{\"first\":",
            "{\"note\":{\"a\":\"\",\"first\":\"\"},\"first\"",
        ] {
            // Until only a seal can follow.
            let open = line.find("},").unwrap_or(2);
            for cut in 1..=line.len() {
                let expected = if cut > open {
                    Err("no seal".into())
                } else {
                    Ok(true)
                };
                assert_eq!(judge(&line[..cut]), expected, "{}", &line[..cut]);
            }
        }
    }

    #[test]
    fn a_seal_that_has_not_its_shape_ends_no_record() {
        for (more, is_one) in [("", true), ("x", false)] {
            let judged = is_next::<Sealed>(b"{\"first\":\"one\",\"sec", |step| {
                if let Step::Seal(record) = step {
                    (record.first, record.second) = ("one".into(), "x".repeat(80) + more);
                }
                Ok(())
            });
            assert_eq!(judged, Ok(is_one));
        }
    }

    #[test]
    fn a_record_may_have_nothing_but_seals() {
        #[derive(Deserialize, Serialize)]
        struct Bare {
            seal: String,
        }

        impl Recorded for Bare {
            const FIELDS: &'static [Field] = &[Field::always("seal", Shape::text(80))];
            const SEALS: &'static [&'static str] = &["seal"];
        }

        let line = "{\"seal\":\"one\"}";
        for cut in 0..line.len() {
            let judged = is_next::<Bare>(&line.as_bytes()[..cut], |step| {
                if let Step::Seal(record) = step {
                    record.seal = "one".into();
                }
                Ok(())
            });
            assert_eq!(judged, Ok(true), "{}", &line[..cut]);
        }
    }

    #[test]
    fn a_field_that_is_not_due_has_not_been_started_either() {
        #[derive(Deserialize, Serialize)]
        struct Noted {}

        impl Recorded for Noted {
            const FIELDS: &'static [Field] =
                &[Field::sometimes("note", Shape::one_of(&["a", "bb"]))];
            const SEALS: &'static [&'static str] = &[];
        }

        for (tail, is_due) in [("{", true), ("{\"n", false), ("{\"note\":\"", false)] {
            let is_next = |held: fn() -> Due| {
                is_next::<Noted>(tail.as_bytes(), |step| {
                    if let Step::Field(_, _, due) = step {
                        *due = held();
                    }
                    Ok(())
                })
            };
            assert_eq!(is_next(|| Due::OneOf(Vec::new())), Ok(is_due), "{tail}");
            assert_eq!(is_next(Due::cleaned::<1>), Ok(true), "{tail}");
        }
    }

    #[test]
    fn a_digest_is_not_due_as_a_text() {
        #[derive(Deserialize, Serialize)]
        struct Digest {}

        impl Recorded for Digest {
            const FIELDS: &'static [Field] = &[Field::always("digest", Shape::hex(4))];
            const SEALS: &'static [&'static str] = &[];
        }

        for tail in [&b"{"[..], b"{\"digest\":\"09a", b"{\"digest\":\"09af\""] {
            let judged = is_next::<Digest>(tail, |step| {
                if let Step::Field(_, _, due) = step {
                    *due = Due::cleaned::<4>();
                }
                Ok(())
            });
            assert_eq!(judged, Err("`digest` is not a text".into()));
        }
    }

    #[test]
    fn a_text_that_is_ruled_out_is_told_before_its_quote() {
        #[derive(Deserialize, Serialize)]
        struct Digest {}

        impl Recorded for Digest {
            const FIELDS: &'static [Field] = &[Field::always("digest", Shape::hex(4))];
            const SEALS: &'static [&'static str] = &[];
        }

        for (said, may_be_left) in [
            ("", true),
            ("\"", true),
            ("\"09a", true),
            ("\"09af", false),
            ("\"09af\"", false),
            ("\"09ae", true),
            ("\"09ae\"", true),
        ] {
            let tail = format!("{{\"digest\":{said}");
            let judged = is_next::<Digest>(tail.as_bytes(), |step| {
                if let Step::Field(_, _, due) = step {
                    *due = Due::AnyBut(r#""09af""#.into());
                }
                Ok(())
            });
            assert_eq!(judged, Ok(may_be_left), "{tail}");
        }
    }

    #[test]
    fn nothing_is_asked_about_what_is_not_torn() {
        for tail in ["{\"id\":x", "\"id\":1", "{\"id\":1}"] {
            let judged = is_next::<Entry>(tail.as_bytes(), |_| Err("asked".into()));
            assert_eq!(judged, Ok(false), "{tail}");
        }
        let sealed = b"{\"first\":\"one\",\"second\":\"two\"}";
        let judged = is_next::<Sealed>(sealed, |_| Err("asked".into()));
        assert_eq!(judged, Ok(false));
    }

    #[test]
    fn a_comma_is_only_left_before_a_field_that_may_follow() {
        for (note, is_due) in [(Due::Any, true), (Due::OneOf(Vec::new()), false)] {
            let mut note = Some(note);
            let judged = is_next::<Entry>(b"{\"id\":1,", |step| {
                if let Step::Field("note", _, due) = step {
                    *due = note.take().unwrap();
                }
                Ok(())
            });
            assert_eq!(judged, Ok(is_due));
        }
        let unknown = is_next::<Entry>(b"{\"id\"", |_| Err("unknown".into()));
        assert_eq!(unknown, Err("unknown".into()));
    }

    /// What is due for a field goes by those before it, whether or not the field is there in full.
    #[test]
    fn a_field_does_not_come_before_itself() {
        #[derive(Deserialize, Serialize)]
        struct Either {}

        impl Recorded for Either {
            const FIELDS: &'static [Field] = &[
                Field::always("id", Shape::COUNT),
                Field::sometimes("one", Shape::text(80)),
                Field::sometimes("other", Shape::text(80)),
            ];
            const SEALS: &'static [&'static str] = &[];
        }

        let is_next = |tail: &str| {
            is_next::<Either>(tail.as_bytes(), |step| {
                if let Step::Field(name, said, due) = step {
                    let whole = said.asked::<String>();
                    assert!(whole.is_none_or(|text| text == name));
                    let is_taken = ["one", "other"]
                        .iter()
                        .any(|it| said.get::<String>(it).is_some());
                    if name != "id" && is_taken {
                        *due = Due::OneOf(Vec::new());
                    }
                }
                Ok(())
            })
        };
        for line in ["{\"id\":1,\"one\":\"one\"", "{\"id\":1,\"other\":\"other\""] {
            for cut in 1..=line.len() {
                assert_eq!(is_next(&line[..cut]), Ok(true), "{}", &line[..cut]);
            }
        }
        assert_eq!(is_next("{\"id\":1,\"one\":\"one\",\"o"), Ok(false));
    }

    #[test]
    fn a_value_that_json_cannot_hold_is_not_taken_for_one_that_is_to_come() {
        let due = || Due::one_of([BTreeMap::from([([1], 1)])]);
        for said in [&b""[..], b"1", b"\"\""] {
            assert!(!due().is(said) && !due().starts_with(said, &Shape::COUNT));
        }
        for tail in [&b"{"[..], b"{\"id", b"{\"id\":"] {
            for (is_due, held) in [(false, due as fn() -> Due), (true, || Due::one_of([1]))] {
                let is_next = is_next::<Entry>(tail, |step| {
                    if let Step::Field("id", _, id) = step {
                        *id = held();
                    }
                    Ok(())
                });
                assert_eq!(is_next, Ok(is_due));
            }
        }
    }

    #[test]
    fn a_text_may_be_cut_short_anywhere() {
        let few = Due::Text {
            is: |text| (1..=3).contains(&text.chars().count()),
            ends: &["", "a"],
        };
        for last in "a\"\\\n\u{1}\u{1f}é\u{800}\u{d7ff}\u{2003}\u{1f600}\u{10ffff}".chars() {
            let text = serde_json::to_string(&format!("aa{last}")).unwrap();
            for cut in 0..text.len() {
                assert!(
                    few.starts_with(&text.as_bytes()[..cut], &Shape::text(3)),
                    "{cut} of {text}"
                );
            }
        }
        for not_few in [
            &b"\"aaaa"[..],
            b"\"aaa\\",
            b"\"aaa\xc3",
            b"\"\xff",
            b"\"\"",
            b"1",
        ] {
            assert!(!few.starts_with(not_few, &Shape::text(9)));
        }
        let none = Due::Text {
            is: |_| false,
            ends: &[""],
        };
        assert!(!none.starts_with(b"", &Shape::text(9)));
        // What a cut character or escape can become may be allowed only in part.
        let picky = Due::Text {
            is: |text| text.chars().all(|c| "\\\n\u{1f}é".contains(c)),
            ends: &[""],
        };
        for (cut, is_start) in [
            (&b"\"\\"[..], true),
            (b"\"\\u", true),
            (b"\"\\u001", true),
            (b"\"\\u000", false),
            (b"\"\\\\\\", true),
            (b"\"\\\"", false),
            (b"\"\xc3", true),
            (b"\"\xc2", false),
            (b"\"\xe2\x80", false),
        ] {
            let judged = picky.starts_with(cut, &Shape::text(9));
            assert_eq!(judged, is_start, "{}", cut.escape_ascii());
        }
    }

    #[test]
    fn a_value_is_to_come_only_if_it_has_both_the_shape_and_what_is_due() {
        const NAMES: Shape = Shape::one_of(&["a", "bb", "bcd"]);
        const TEXT: Shape = Shape::text(2);
        let starting = |c: char| Due::one_of([format!("{c}"), format!("{c}{c}{c}")]);
        for (due, start, shape, is_start) in [
            (Due::cleaned::<1>(), "", &NAMES, true),
            (Due::cleaned::<1>(), "\"a", &NAMES, true),
            (Due::cleaned::<1>(), "\"b", &NAMES, false),
            (Due::cleaned::<2>(), "\"b", &NAMES, true),
            (Due::cleaned::<2>(), "\"bc", &NAMES, false),
            (Due::cleaned::<3>(), "\"bc", &NAMES, true),
            (starting('a'), "\"a", &NAMES, true),
            (starting('b'), "\"b", &NAMES, false),
            (starting('b'), "", &NAMES, false),
            (Due::cleaned::<3>(), "\"aa", &TEXT, true),
            (Due::cleaned::<3>(), "\"aa\\", &TEXT, false),
            (starting('c'), "\"c", &TEXT, true),
            (starting('c'), "\"cc", &TEXT, false),
            (Due::UpTo(7), "", &Shape::COUNT, true),
            (Due::UpTo(7), "7", &Shape::COUNT, true),
            (Due::UpTo(7), "8", &Shape::COUNT, false),
            (Due::UpTo(7), "", &NAMES, false),
            (Due::UpTo(7), "", &TEXT, false),
        ] {
            assert_eq!(
                due.starts_with(start.as_bytes(), shape),
                is_start,
                "{start}"
            );
        }
    }
}
