//! The exact JSON that a writer emits, so that the start of it can be told from anything else.
//!
//! A crash leaves the start of what was being written. A parser cannot say whether bytes are that:
//! it takes spaces, unknown fields, fields in any order, and any text where a digest belongs.

use self::kind::Opening;
use self::summary::{Limits, Width};
use crate::first::Rule;
use crate::json::Rest;
use crate::prefix::Prefix;

mod choice;
pub(crate) mod emit;
mod integer;
mod kind;
mod overlap;
mod read;
mod spelling;
mod summary;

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
    /// Possible leading token classes, independent of wrapper depth.
    first: u8,
    /// Every spelling that fits a slice has exactly `longest` bytes.
    fixed: bool,
    /// Most lists and records around anything in it, itself among them.
    depth: u32,
    /// Nested compound shapes (`list_of`, `record`, `nullable`, `any_of`) around anything in it.
    wrappers: u32,
    /// Worst-case multiplicative union fanout across nested [`Shape::any_of`] alternatives.
    fanout: u32,
    longest: usize,
}

type Kind = kind::Kind<'static, Shape, Field>;

impl Kind {
    const fn first(self) -> u8 {
        match self.opening() {
            Opening::Known(tokens) => tokens,
            Opening::Nullable(null, inner) => summary::merge(null, inner.first),
            Opening::Alternatives(variants) => {
                let mut first = 0;
                let mut i = 0;
                while i < variants.len() {
                    first = summary::merge(first, variants[i].first);
                    i += 1;
                }
                first
            }
        }
    }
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
        summary::assert_plain(name.as_bytes());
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
        summary::assert_plain(name.as_bytes());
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
    /// Either `true` or `false`.
    pub const BOOL: Self = Self::flat(Kind::Bool, Width::BOOL);

    /// A whole number from 0 to [`u64::MAX`].
    pub const COUNT: Self = Self::flat(Kind::Count, Width::INTEGER);

    /// A signed whole number from [`i64::MIN`] to [`i64::MAX`], written without `+` or `-0`.
    pub const INT: Self = Self::flat(Kind::Int, Width::INTEGER);

    /// A string of no more than `most` characters, with only the escapes that JSON requires.
    #[must_use]
    pub const fn text(most: usize) -> Self {
        Self::flat(Kind::Text(most), Width::text(most))
    }

    /// A string of this many lowercase hex digits.
    #[must_use]
    pub const fn hex(digits: usize) -> Self {
        Self::flat(Kind::Hex(digits), Width::quoted(digits))
    }

    /// A string that is one of `names`.
    ///
    /// # Panics
    ///
    /// If there are none, or JSON would escape anything in them.
    #[must_use]
    pub const fn one_of(names: &'static [&'static str]) -> Self {
        let mut width = Width::empty();
        let mut at = 0;
        while at < names.len() {
            summary::assert_plain(names[at].as_bytes());
            width = width.choice(Width::quoted(names[at].len()));
            at += 1;
        }
        Self::flat(Kind::Name(names), width.names())
    }

    /// An array of no more than `most` of these.
    ///
    /// # Panics
    ///
    /// If this makes JSON nesting more than 127 deep (as `serde_json` would not read it back), or
    /// exceeds the internal compound-shape wrapper limit.
    #[must_use]
    pub const fn list_of(most: usize, item: &'static Self) -> Self {
        Self::assemble(
            Kind::List(most, item),
            item.limits().container(),
            item.width().list(most),
        )
    }

    /// An object with these fields, in this order.
    ///
    /// # Panics
    ///
    /// If two fields have the same name (as nothing would say which of them is there), if this
    /// makes JSON nesting more than 127 deep (as `serde_json` would not read it back), or if it
    /// exceeds the internal compound-shape wrapper limit.
    #[must_use]
    pub const fn record(fields: &'static [Field]) -> Self {
        let mut limits = Limits::LEAF;
        let mut width = Width::record();
        let mut at = 0;
        while at < fields.len() {
            let mut before = 0;
            while before < at {
                summary::distinct(fields[before].name.as_bytes(), fields[at].name.as_bytes());
                before += 1;
            }
            let field = &fields[at];
            limits = limits.field(field.shape.limits());
            width = width.field(at != 0, field.name.len(), field.always, field.shape.width());
            at += 1;
        }
        Self::assemble(Kind::Record(fields), limits.container(), width)
    }

    /// Either `null` or `inner`.
    ///
    /// # Panics
    ///
    /// If nesting compound shapes exceeds the internal wrapper limit.
    #[must_use]
    pub const fn nullable(inner: &'static Self) -> Self {
        Self::assemble(
            Kind::Nullable(inner),
            inner.limits().wrap(),
            inner.width().nullable(),
        )
    }

    /// A value matching any one of `variants`.
    ///
    /// # Panics
    ///
    /// If `variants` is empty, nesting compound shapes exceeds the internal wrapper limit, or
    /// aggregate union expansion across nested `any_of` shapes exceeds the work bound (`256`).
    #[must_use]
    pub const fn any_of(variants: &'static [Self]) -> Self {
        let mut limits = Limits::alternatives();
        let mut longest = 0;
        let mut at = 0;
        while at < variants.len() {
            limits = limits.variant(variants[at].limits());
            longest = summary::longer(longest, variants[at].longest);
            at += 1;
        }
        // Stop checking uniformity at the first variable or shorter variant.
        let mut fixed = 0;
        while fixed < variants.len() && variants[fixed].width().fixed_at(longest) {
            fixed += 1;
        }
        let width = Width {
            longest,
            fixed: fixed == variants.len(),
        };
        Self::assemble(Kind::AnyOf(variants), limits.wrap(), width)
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

    pub(crate) fn admits(&self, bytes: &[u8]) -> bool {
        crate::first::admits_json(self.first, self.longest, bytes, |input| {
            self.recognize(input)
        })
    }

    pub(crate) const fn starts_with(&self, byte: u8) -> bool {
        Rule::Json(self.first).accepts(byte)
    }

    pub(crate) const fn first_bytes(&self) -> [bool; 256] {
        Rule::Json(self.first).table()
    }

    const fn limits(&self) -> Limits {
        Limits {
            depth: self.depth,
            wrappers: self.wrappers,
            fanout: self.fanout,
        }
    }

    const fn width(&self) -> Width {
        Width {
            longest: self.longest,
            fixed: self.fixed,
        }
    }

    const fn flat(kind: Kind, width: Width) -> Self {
        Self::assemble(kind, Limits::LEAF, width)
    }

    const fn assemble(kind: Kind, limits: Limits, width: Width) -> Self {
        Self {
            kind,
            first: kind.first(),
            fixed: width.fixed,
            depth: limits.depth,
            wrappers: limits.wrappers,
            fanout: limits.fanout,
            longest: width.longest,
        }
    }

    /// Whether `bytes` are the start of such a value, and not all of it.
    ///
    /// A `true` says that the writer could have been stopped here, not that it was: whether the
    /// value makes sense, or belongs here, is for the caller to judge. No bytes at all are the start
    /// of any value. A number that is not within a list or record is whole after any digit, so this
    /// cannot tell when one was cut (a standalone `-` for [`Shape::INT`] is cut short).
    #[must_use]
    pub fn is_cut_short(&self, bytes: &[u8]) -> bool {
        self.recognize(bytes) == Prefix::Cut
    }

    /// Whether `bytes` are such a value, with nothing before or after it.
    #[must_use]
    pub fn is_whole(&self, bytes: &[u8]) -> bool {
        self.recognize(bytes) == Prefix::Whole
    }

    pub(crate) fn recognize(&self, bytes: &[u8]) -> Prefix {
        read::recognize(bytes, |input| self.after(input))
    }

    fn after<'a>(&self, bytes: &'a [u8]) -> Rest<'a> {
        #[cfg(test)]
        if matches!(self.kind, Kind::AnyOf(_)) {
            tests::UNION_VISITS.set(tests::UNION_VISITS.get() + 1);
        }

        read::dispatch(
            self.kind,
            bytes,
            |name| spelling::named(name.as_bytes(), bytes),
            |field| (field.always, field.name.as_bytes()),
            |field, input| field.shape.after(input),
            Self::after,
        )
    }
}

#[cfg(test)]
mod tests {
    use alloc::boxed::Box;
    use alloc::collections::BTreeSet;
    use alloc::string::{String, ToString};
    use alloc::vec::Vec;
    use core::str;
    use std::format;

    use proptest::prelude::*;
    use serde_json::Value;

    use super::integer::{after_count, after_int};
    use super::*;
    use crate::json::{self, Foreign};
    use crate::prefix::Stop;

    std::thread_local! {
        pub(super) static UNION_VISITS: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };
    }

    #[test]
    fn a_list_waits_for_a_delimiter_but_never_for_an_excess_item() {
        const ONE: Shape = Shape::list_of(1, &Shape::INT);
        const TWO: Shape = Shape::list_of(2, &Shape::INT);
        const ZERO: Shape = Shape::list_of(0, &Shape::INT);
        assert!(ZERO.is_cut_short(b"["));
        assert!(ZERO.is_whole(b"[]"));
        assert!(!ZERO.admits(b"[-"));
        assert!(ONE.is_cut_short(b"[-"));
        assert!(ONE.is_cut_short(b"[-1"));
        assert!(ONE.is_whole(b"[-1]"));
        assert!(!ONE.admits(b"[-1,"));
        assert!(TWO.is_cut_short(b"[-1,"));
        assert!(TWO.is_cut_short(b"[-1,-"));
        assert!(!TWO.admits(b"[-1,]"));
        assert!(!TWO.admits(b"[-1,0,"));
        assert!(TWO.is_whole(b"[-1,0]"));
    }

    proptest! {
        #[test]
        fn bounded_boolean_lists_match_their_seven_spellings(
            bytes in prop_oneof![
                r"\[(true|false)?(,(false|true)?){0,3}\]?".prop_map(String::into_bytes),
                proptest::collection::vec(any::<u8>(), 0..24),
            ],
            end in 0..25usize,
            most in 0..=2usize,
        ) {
            let input = &bytes[..bytes.len().min(end)];
            let list = Shape::list_of(most, &Shape::BOOL);
            let all: &[&[u8]] = &[
                b"[]", b"[true]", b"[false]", b"[true,true]", b"[true,false]",
                b"[false,true]", b"[false,false]",
            ];
            let words = &all[..[1, 3, 7][most]];
            let whole = words.contains(&input);
            let prefix = words.iter().any(|word| word.starts_with(input));
            prop_assert_eq!(list.is_whole(input), whole);
            prop_assert_eq!(list.is_cut_short(input), prefix && !whole);
            prop_assert_eq!(list.admits(input), prefix);
        }
    }

    #[test]
    fn optional_members_keep_the_comma_until_a_complete_key_claims_it() {
        const R: Shape = Shape::record(&[
            Field::sometimes("a", Shape::BOOL),
            Field::sometimes("ab", Shape::COUNT),
            Field::always("ac", Shape::INT),
        ]);
        assert!(R.is_whole(br#"{"ac":0}"#));
        assert!(R.is_whole(br#"{"ab":10,"ac":-1}"#));
        assert!(R.is_whole(br#"{"a":true,"ac":2}"#));
        assert!(R.is_cut_short(br#"{"a":false,"a"#));
        assert!(R.is_cut_short(br#"{"a":false,"ac":-"#));
        assert!(!R.admits(br#"{"a":0"#));
        assert!(!R.admits(br#"{"ab":-1"#));
        assert!(!R.admits(br#"{"a":false,"a""#));
        assert!(!R.admits(br#"{"a":false,}"#));
        assert!(!R.admits(br#"{"ac":0,"ab":"#));
    }

    proptest! {
        #[test]
        fn compact_optional_records_match_every_field_subset(
            mask in 0usize..8, end in 0usize..48, extra in proptest::collection::vec(any::<u8>(), 0..4),
        ) {
            const R: Shape = Shape::record(&[
                Field::sometimes("", Shape::hex(0)),
                Field::sometimes("a", Shape::one_of(&["q"])),
                Field::sometimes("ab", Shape::one_of(&["é"])),
            ]);
            let all: Vec<_> = (0u8..8)
                .map(|bits| {
                    let fields: Vec<_> = [r#""":"""#, r#""a":"q""#, r#""ab":"é""#]
                        .into_iter().enumerate()
                        .filter_map(|(i, field)| (bits & (1 << i) != 0).then_some(field))
                        .collect();
                    format!("{{{}}}", fields.join(",")).into_bytes()
                })
                .collect();
            let word = &all[mask];
            let mut input = word[..word.len().min(end)].to_vec();
            input.extend(extra);
            let whole = all.contains(&input);
            let prefix = all.iter().any(|w| w.starts_with(&input));
            prop_assert_eq!(R.is_whole(&input), whole);
            prop_assert_eq!(R.is_cut_short(&input), prefix && !whole);
            prop_assert_eq!(R.admits(&input), prefix);
        }
    }

    #[test]
    fn count_and_int_keep_distinct_sign_rules_in_a_container() {
        const COUNT: Shape = Shape::record(&[Field::always("n", Shape::COUNT)]);
        const INT: Shape = Shape::record(&[Field::always("n", Shape::INT)]);
        for value in [br#"{"n":-"#.as_slice(), br#"{"n":-1"#, br#"{"n":-1}"#] {
            assert!(!COUNT.admits(value));
            assert!(INT.admits(value));
        }
        assert!(INT.is_whole(br#"{"n":-1}"#));
        assert!(COUNT.is_whole(br#"{"n":1}"#));
        assert!(!INT.admits(br#"{"n":-0}"#));
    }

    proptest! {
        #[test]
        fn cached_admission_agrees_with_the_composite_writer(
            index in 0..7usize,
            cut in 0..16usize,
            extra in proptest::option::of(any::<u8>()),
        ) {
            const VALUE: Shape = Shape::any_of(&[
                Shape::nullable(&Shape::one_of(&["a", "ab"])),
                Shape::record(&[Field::always("k", Shape::list_of(1, &Shape::BOOL))]),
                Shape::hex(0),
            ]);
            let words: &[&[u8]] = &[
                b"null", br#""a""#, br#""ab""#, br#"{"k":[]}"#,
                br#"{"k":[true]}"#, br#"{"k":[false]}"#, br#""""#,
            ];
            let word = words[index];
            let mut input = word[..word.len().min(cut)].to_vec();
            input.extend(extra);
            let whole = words.contains(&input.as_slice());
            let prefix = words.iter().any(|w| w.starts_with(&input));
            prop_assert_eq!(VALUE.admits(&input), prefix);
            prop_assert_eq!(VALUE.is_whole(&input), whole);
            prop_assert_eq!(VALUE.is_cut_short(&input), prefix && !whole);
        }
    }

    #[test]
    fn hex_requires_exactly_the_requested_digits_before_its_quote() {
        assert_eq!(read::after_hex(0, br#"""[]"#), Ok(Some(&b"[]"[..])));
        assert_eq!(read::after_hex(3, br#""0af"}"#), Ok(Some(&b"}"[..])));
        assert_eq!(read::after_hex(3, br#""0af"#), Ok(None));
        assert_eq!(read::after_hex(usize::MAX, br#""0af"#), Ok(None));
        assert_eq!(read::after_hex(usize::MAX, br#""0af""#), Err(Foreign));
        assert_eq!(read::after_hex(3, br#""0aF""#), Err(Foreign));
        assert_eq!(read::after_hex(3, br#""0aff""#), Err(Foreign));
    }

    proptest! {
        #[test]
        fn nullable_scalar_prefixes_match_a_finite_writer(
            word in prop_oneof!["true|false|null", r#""[0-9a-f]""#],
            end in 0..6usize,
            tail in proptest::collection::vec(any::<u8>(), 0..4),
        ) {
            const SCALAR: Shape = Shape::nullable(&Shape::any_of(&[Shape::hex(1), Shape::BOOL]));
            let mut bytes = word.as_bytes()[..end.min(word.len())].to_vec();
            bytes.extend(tail);
            let words: &[&[u8]] = &[
                b"true", b"false", b"null", br#""0""#, br#""1""#, br#""2""#, br#""3""#,
                br#""4""#, br#""5""#, br#""6""#, br#""7""#, br#""8""#, br#""9""#,
                br#""a""#, br#""b""#, br#""c""#, br#""d""#, br#""e""#, br#""f""#,
            ];
            let whole = words.contains(&bytes.as_slice());
            let prefix = words.iter().any(|value| value.starts_with(&bytes));
            prop_assert_eq!(SCALAR.is_whole(&bytes), whole);
            prop_assert_eq!(SCALAR.is_cut_short(&bytes), prefix && !whole);
            prop_assert_eq!(SCALAR.admits(&bytes), prefix);
        }
    }

    #[test]
    fn widths_count_commas_only_between_present_entries() {
        const NAME: Shape = Shape::one_of(&["ab", "é"]);
        const VALUE: Shape = Shape::nullable(&Shape::any_of(&[NAME, Shape::hex(2)]));
        const PAIR: Shape = Shape::record(&[
            Field::always("v", VALUE),
            Field::always("l", Shape::list_of(0, &Shape::BOOL)),
        ]);
        const MAYBE: Shape = Shape::record(&[
            Field::sometimes("a", Shape::text(0)),
            Field::always("é", VALUE),
        ]);
        const NULL_OR_HEX: Shape = Shape::nullable(&Shape::hex(3));
        const DIFFERENT: Shape = Shape::any_of(&[Shape::hex(0), Shape::hex(1)]);
        for shape in [NAME, VALUE, PAIR] {
            assert!(shape.fixed);
        }
        for shape in [MAYBE, NULL_OR_HEX, DIFFERENT, Shape::one_of(&["a", "é"])] {
            assert!(!shape.fixed);
        }
        for word in [r#"{"v":null,"l":[]}"#, r#"{"v":"é","l":[]}"#] {
            assert!(PAIR.is_whole(word.as_bytes()));
            assert_eq!(PAIR.longest(), word.len());
        }
        assert!(MAYBE.is_whole(r#"{"é":"ab"}"#.as_bytes()));
        assert_eq!(MAYBE.longest(), r#"{"a":"","é":null}"#.len());
    }

    proptest! {
        #[test]
        fn list_and_text_limits_saturate_without_losing_a_zero_bound(
            n in prop_oneof![0..1024usize, any::<usize>(), Just(usize::MAX)],
        ) {
            const ITEM: Shape = Shape::hex(usize::MAX);
            prop_assert_eq!(Shape::text(n).longest(), n.saturating_mul(6).saturating_add(2));
            prop_assert_eq!(Shape::list_of(n, &ITEM).longest(), if n == 0 { 2 } else { usize::MAX });
            let list = Shape::list_of(n, &Shape::BOOL);
            let bytes = if n == 0 { 2 } else { n.saturating_mul(6).saturating_add(1) };
            prop_assert_eq!(list.longest(), bytes);
            prop_assert_eq!(list.fixed, n == 0);
        }
    }

    #[test]
    fn an_impossible_opener_skips_all_overlapping_alternatives() {
        const UNION: Shape = Shape::any_of(&[Shape::text(8); 256]);
        let format = crate::discriminate::Format::Json(&UNION);
        UNION_VISITS.set(0);
        assert!(!format.admits(b"null"));
        assert_eq!(UNION_VISITS.get(), 0);

        assert!(format.admits(b"\""));
        assert_eq!(UNION_VISITS.get(), 1);
        assert!(format.admits(b""));
    }

    proptest! {
        #[test]
        fn a_cached_opener_never_filters_a_prefix(
            bytes in prop_oneof![
                written().prop_map(String::into_bytes),
                proptest::collection::vec(any::<u8>(), 0..64),
                r#"(null|true|false|-?[0-9]{1,22}|"[a-f0-9]{0,7}"|\[true,false\]|\{\})"#.prop_map(String::into_bytes),
            ],
            len in any::<usize>(),
        ) {
            const UNION: Shape = Shape::any_of(&[
                Shape::nullable(&Shape::any_of(&[Shape::INT, Shape::text(8)])),
                Shape::record(&[]),
                Shape::list_of(2, &Shape::BOOL),
            ]);
            let input = &bytes[..len % (bytes.len() + 1)];
            for shape in [
                Shape::COUNT, Shape::BOOL, Shape::INT, Shape::hex(4), Shape::text(3),
                Shape::one_of(&["", "🐺"]), Shape::nullable(&Shape::BOOL),
                Shape::list_of(2, &Shape::BOOL), Shape::record(&[]), RECORD, UNION,
            ] {
                let expected = input.len() <= shape.longest() && shape.recognize(input) != Prefix::Foreign;
                prop_assert_eq!(crate::discriminate::Format::Json(&shape).admits(input), expected);
            }
        }
    }

    #[test]
    fn malformed_text_never_reaches_overlapping_alternatives() {
        const SHAPE: Shape = Shape::any_of(&[Shape::text(65536); 256]);
        let mut bytes = alloc::vec![0x80; 65536];
        bytes[0] = b'"';
        bytes.push(0x1f);
        UNION_VISITS.set(0);
        assert!(!SHAPE.is_whole(&bytes));
        assert!(!SHAPE.is_cut_short(&bytes));
        assert!(!crate::discriminate::Format::Json(&SHAPE).admits(&bytes));
        assert_eq!(UNION_VISITS.get(), 0);

        assert!(SHAPE.is_cut_short(b"\"\xe2"));
        assert_eq!(UNION_VISITS.get(), 1);
    }

    #[test]
    fn a_partial_scalar_never_completes_a_quoted_variant() {
        const SHAPE: Shape = Shape::any_of(&[Shape::one_of(&["é", "猫", "🐺"]), Shape::text(1)]);
        for scalar in ["é", "猫", "🐺"] {
            let whole = format!("\"{scalar}\"");
            let bytes = whole.as_bytes();
            for cut in 2..=scalar.len() {
                assert_eq!(SHAPE.recognize(&bytes[..cut]), Prefix::Cut);
                let closed = [&bytes[..cut], b"\""].concat();
                assert_eq!(SHAPE.recognize(&closed), Prefix::Foreign);
            }
            assert_eq!(SHAPE.recognize(bytes), Prefix::Whole);
        }
    }

    proptest! {
        #[test]
        fn whole_values_always_end_on_a_utf8_boundary(
            bytes in prop_oneof![
                written().prop_map(String::into_bytes),
                any::<String>().prop_map(|s| Value::from(s).to_string().into_bytes()),
                proptest::collection::vec(any::<u8>(), 0..64),
            ],
            suffix in proptest::collection::vec(any::<u8>(), 0..4),
            at: prop::sample::Index,
        ) {
            const SHAPE: Shape = Shape::any_of(&[
                RECORD, Shape::text(128), Shape::nullable(&Shape::INT), Shape::BOOL,
                Shape::list_of(2, &Shape::text(32)), Shape::one_of(&["é", "🐺"]),
            ]);
            let cut = at.index(bytes.len() + 1);
            let changed = [&bytes[..cut], &suffix].concat();
            for input in [bytes, changed] {
                if SHAPE.is_whole(&input) {
                    prop_assert!(str::from_utf8(&input).is_ok());
                }
            }
        }
    }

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
            let format = crate::discriminate::Format::Json(&RECORD);
            let opening = br#"{"count":"#;
            let whole = whole.as_bytes();
            prop_assert!(RECORD.is_whole(whole) && !RECORD.is_cut_short(whole));
            prop_assert!(whole.len() <= RECORD.longest());
            prop_assert!(format.admits(whole));
            prop_assert!(!json::cut_short(opening, whole));
            for end in 0..whole.len() {
                let prefix = &whole[..end];
                prop_assert!(RECORD.is_cut_short(prefix), "cut at {}", end);
                prop_assert!(!RECORD.is_whole(prefix), "cut at {}", end);
                prop_assert!(format.admits(prefix), "cut at {}", end);
                prop_assert!(json::cut_short(opening, prefix), "cut at {}", end);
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
    fn a_decimal_overflow_cannot_be_repaired_by_a_delimiter() {
        assert_eq!(after_count(b"18446744073709551615,"), Ok(Some(&b","[..])));
        assert_eq!(after_int(b"9223372036854775807}"), Ok(Some(&b"}"[..])));
        assert_eq!(after_int(b"-9223372036854775808]"), Ok(Some(&b"]"[..])));
        assert_eq!(after_count(b"18446744073709551616,"), Err(Foreign));
        assert_eq!(after_int(b"9223372036854775808}"), Err(Foreign));
        assert_eq!(after_int(b"-9223372036854775809]"), Err(Foreign));
        assert_eq!(after_int(b"-0,"), Err(Foreign));
        assert_eq!(after_count(b"00,"), Err(Foreign));
        assert_eq!(after_int(b"-"), Ok(None));
        assert_eq!(after_count(b"-"), Err(Foreign));
        assert_eq!(after_int(b"0\xff"), Ok(Some(&b"\xff"[..])));
        assert!(!Shape::INT.is_whole(b"0\xff"));
        assert!(json::cut_short(b"{", br#"{"n":-0.5e+3"#));
    }

    proptest! {
        #[test]
        fn shape_integers_stop_at_the_first_non_digit(
            token in prop_oneof![
                any::<u64>().prop_map(|v| v.to_string()),
                any::<i64>().prop_map(|v| v.to_string()),
                "-?[0-9]{0,26}",
            ],
            stop in prop_oneof![0u8..=47, 58u8..=255],
            extra in proptest::collection::vec(any::<u8>(), 0..32),
        ) {
            prop_assume!(!token.is_empty() || stop != b'-');
            let mut bytes = token.as_bytes().to_vec();
            bytes.push(stop);
            bytes.extend_from_slice(&extra);
            let suffix = &bytes[token.len()..];
            let canonical = token == "0" || !token.trim_start_matches('-').starts_with('0');
            let accepted = Ok(Some(suffix));
            let count = canonical && token.parse::<u64>().is_ok();
            let int = canonical && token.parse::<i64>().is_ok();
            prop_assert_eq!(after_count(&bytes), if count { accepted } else { Err(Foreign) });
            prop_assert_eq!(after_int(&bytes), if int { accepted } else { Err(Foreign) });
            prop_assert_eq!(Shape::COUNT.is_whole(token.as_bytes()), count);
            prop_assert_eq!(Shape::INT.is_whole(token.as_bytes()), int);
            prop_assert_eq!(Shape::COUNT.is_cut_short(token.as_bytes()), token.is_empty());
            prop_assert_eq!(Shape::INT.is_cut_short(token.as_bytes()), token.is_empty() || token == "-");
        }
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
    fn a_skipped_key_keeps_the_comma_and_a_present_key_commits_to_its_value() {
        const KEYS: Shape = Shape::record(&[
            Field::sometimes("", Shape::BOOL),
            Field::sometimes("a", Shape::BOOL),
            Field::sometimes("ab", Shape::INT),
            Field::always("abc", Shape::one_of(&["x", "xy"])),
            Field::sometimes("é", Shape::BOOL),
            Field::sometimes("éa", Shape::INT),
        ]);
        for valid in [
            r#"{"abc":"x"}"#,
            r#"{"a":true,"abc":"xy","éa":-1}"#,
            r#"{"":false,"ab":4,"abc":"x","é":false}"#,
        ] {
            assert!(KEYS.is_whole(valid.as_bytes()));
            for n in 0..valid.len() {
                assert!(KEYS.is_cut_short(&valid.as_bytes()[..n]));
            }
        }
        for invalid in [
            r#"{"a":0"#,
            r#"{"ab":false"#,
            r#"{"abc":null"#,
            r#"{"abc"}"#,
            r#"{"abc":"x","é":3"#,
            r#"{"a":true,}"#,
            r#"{"a":true,"a""#,
            r#"{"abc":"x","ab""#,
            r#"{"abc":"xy",,"é""#,
            r#"{,"a""#,
            "{}",
        ] {
            assert_eq!(
                KEYS.recognize(invalid.as_bytes()),
                Prefix::Foreign,
                "{invalid}"
            );
        }
    }

    proptest! {
        #[test]
        fn a_key_matches_its_exact_writer_bytes(
            comma in any::<bool>(),
            required in any::<bool>(),
            name in "[a-z0-9 ,:{}é🐺]{0,32}",
            cut: prop::sample::Index,
            extra in proptest::collection::vec(any::<u8>(), 0..8),
        ) {
            use spelling::Key;
            let head = format!("{}\"{name}\":", if comma { "," } else { "" });
            let word = head.as_bytes();
            let input = [&word[..cut.index(word.len() + 1)], &extra].concat();
            let got = spelling::key(comma, required, name.as_bytes(), &input);
            if let Some(rest) = input.strip_prefix(word) {
                prop_assert!(matches!(got, Ok(Key::Value(value)) if core::ptr::eq(value, rest)));
            } else if word.starts_with(&input) {
                prop_assert!(matches!(got, Err(Stop::Cut)));
            } else if required {
                prop_assert!(matches!(got, Err(Stop::Foreign)));
            } else {
                prop_assert!(matches!(got, Ok(Key::Skip)));
            }
        }
    }

    proptest! {
        #[test]
        fn name_checks_follow_writer_bytes(a in ".{0,48}", b in ".{0,48}") {
            for name in [&a, &b] {
                let quoted = serde_json::to_string(name).unwrap();
                let literal = &quoted[1..quoted.len() - 1] == name;
                prop_assert_eq!(
                    std::panic::catch_unwind(|| summary::assert_plain(name.as_bytes())).is_ok(),
                    literal
                );
            }
            let different = std::panic::catch_unwind(|| summary::distinct(a.as_bytes(), b.as_bytes()));
            prop_assert_eq!(different.is_ok(), a != b);
        }
    }

    #[test]
    fn records_share_the_largest_branch_budget_but_unions_add_them() {
        const LEFT: Shape = Shape::any_of(&[Shape::BOOL; 127]);
        const RIGHT: Shape = Shape::any_of(&[Shape::COUNT; 129]);
        const RECORD: Shape =
            Shape::record(&[Field::always("a", LEFT), Field::sometimes("b", RIGHT)]);
        const FULL: Shape = Shape::any_of(&[RECORD, LEFT]);
        assert!(FULL.is_whole(br#"{"a":false,"b":123}"#));
        assert!(FULL.is_whole(b"true"));
        assert!(is_refused(|| Shape::any_of(&[FULL, Shape::INT])));
        assert!(is_refused(|| Shape::any_of(&[FULL, FULL])));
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
        // Wrapping a depth-127 container in `nullable` or `any_of` does not add JSON nesting.
        let boxed = Box::leak(Box::new(shape));
        let wrapped = Shape::nullable(boxed);
        assert!(wrapped.is_whole(b"null") && wrapped.is_whole(whole.as_bytes()));
        assert!(is_refused(|| list(shape)) && is_refused(|| record(shape)));
        assert!(serde_json::from_str::<Value>(&format!("[{whole}]")).is_err());
        // Excessive non-container wrapper nesting fails closed at construction time.
        let mut deep_wrap = Shape::BOOL;
        for _ in 0..summary::MAX_WRAPPERS {
            deep_wrap = Shape::nullable(Box::leak(Box::new(deep_wrap)));
        }
        assert!(deep_wrap.is_whole(b"null") && deep_wrap.is_whole(b"true"));
        assert!(is_refused(|| Shape::nullable(Box::leak(Box::new(
            deep_wrap
        )))));
        assert!(is_refused(|| Shape::any_of(Vec::leak(Vec::from([
            deep_wrap
        ])))));
    }

    #[test]
    fn booleans_and_signed_ints_are_known_at_every_byte() {
        assert_eq!(Shape::BOOL.longest(), "false".len());
        for whole in ["true", "false"] {
            assert!(Shape::BOOL.is_whole(whole.as_bytes()));
            assert!(!Shape::BOOL.is_cut_short(whole.as_bytes()));
            for end in 0..whole.len() {
                assert!(Shape::BOOL.is_cut_short(&whole.as_bytes()[..end]));
                assert!(!Shape::BOOL.is_whole(&whole.as_bytes()[..end]));
            }
        }
        for bad in ["TRUE", "False", "tX", "truX", "false1", "null", "0"] {
            assert!(!Shape::BOOL.is_whole(bad.as_bytes()), "{bad}");
            assert!(!Shape::BOOL.is_cut_short(bad.as_bytes()), "{bad}");
        }

        assert_eq!(
            Shape::INT.longest(),
            Value::from(i64::MIN).to_string().len()
        );
        assert!(Shape::INT.is_cut_short(b"") && !Shape::INT.is_whole(b""));
        assert!(Shape::INT.is_cut_short(b"-") && !Shape::INT.is_whole(b"-"));
        for ok in [
            "0",
            "1",
            "-1",
            "42",
            "-42",
            "9223372036854775807",
            "-9223372036854775808",
        ] {
            assert!(Shape::INT.is_whole(ok.as_bytes()), "{ok}");
            assert!(!Shape::INT.is_cut_short(ok.as_bytes()), "{ok}");
        }
        for bad in [
            "-0",
            "-01",
            "00",
            "01",
            "+1",
            "-a",
            "1.0",
            "-9223372036854775809",
            "9223372036854775808",
        ] {
            assert!(!Shape::INT.is_whole(bad.as_bytes()), "{bad}");
            assert!(!Shape::INT.is_cut_short(bad.as_bytes()), "{bad}");
        }
        let ints = Shape::list_of(4, &Shape::INT);
        assert!(ints.is_cut_short(b"[-") && ints.is_cut_short(b"[-1"));
        assert!(!ints.is_cut_short(b"[-0") && !ints.is_cut_short(b"[01"));
        assert!(ints.is_whole(b"[-9223372036854775808,0,9223372036854775807]"));
    }

    #[test]
    fn a_cut_or_a_borrowed_remainder_ends_the_union_search() {
        for hit in [None, Some(b",next".as_slice())] {
            let last = core::cell::Cell::new(0);
            let answer = choice::first(&[1, 2, 3], |&i| {
                last.set(i);
                if i == 1 { Err(Foreign) } else { Ok(hit) }
            });
            assert_eq!(answer, Ok(hit));
            assert_eq!(last.get(), 2);
        }

        let input = b"\"abc\",next";
        let returned = Shape::one_of(&["a", "ab", "abc"])
            .after(input)
            .unwrap()
            .unwrap();
        assert!(core::ptr::eq(returned, &input[5..]));
    }

    proptest! {
        #[test]
        fn matching_alternatives_agree_on_the_remainder(
            bytes in prop_oneof![
                written().prop_map(String::into_bytes),
                r#"(null|true|false|-?[0-9]{1,22}|"[a-f0-9]{0,7}"|\[true,false\]|\{\})"#.prop_map(String::into_bytes),
                prop::sample::select(&["\"é\"", "\"🐺\"", "\"ab\"", "[42]", "[\"ab\"]"])
                    .prop_map(|s| s.as_bytes().to_vec()),
                proptest::collection::vec(any::<u8>(), 0..64),
            ],
            cut: prop::sample::Index,
            tail in proptest::collection::vec(any::<u8>(), 0..5),
        ) {
            const VARIANTS: &[Shape] = &[
                Shape::nullable(&Shape::COUNT), Shape::INT, Shape::nullable(&Shape::BOOL),
                Shape::one_of(&["a", "ab", "abc", "é", "🐺"]), Shape::text(4), Shape::hex(2),
                Shape::list_of(2, &Shape::BOOL), Shape::list_of(3, &Shape::INT),
                Shape::list_of(1, &Shape::text(4)), Shape::list_of(1, &Shape::one_of(&["ab"])),
                Shape::record(&[]), RECORD,
            ];
            let end = cut.index(bytes.len() + 1);
            let input = [&bytes[..end], &tail].concat();
            let hit = Shape::any_of(VARIANTS).after(&input);
            let mut found = false;
            for variant in VARIANTS {
                if let Ok(rest) = variant.after(&input) {
                    prop_assert_eq!(hit, Ok(rest));
                    found = true;
                }
            }
            prop_assert_eq!(hit.is_ok(), found);
        }
    }

    #[test]
    fn nullable_and_any_of_handle_overlaps_and_bounds() {
        assert!(is_refused(|| Shape::any_of(&[])));
        const NULL_HEX0: Shape = Shape::nullable(&Shape::hex(0));
        assert_eq!(NULL_HEX0.longest(), "null".len());
        const NULL_COUNT: Shape = Shape::nullable(&Shape::COUNT);
        assert_eq!(NULL_COUNT.longest(), Shape::COUNT.longest());

        // Overlapping integer shapes: COUNT (u64) + INT (i64).
        const NUMBER: Shape = Shape::any_of(&[Shape::COUNT, Shape::INT]);
        assert_eq!(NUMBER.longest(), 20);
        assert!(NUMBER.is_cut_short(b"") && NUMBER.is_cut_short(b"-"));
        for ok in [
            "0",
            "42",
            "-1",
            "-9223372036854775808",
            "18446744073709551615",
        ] {
            assert!(NUMBER.is_whole(ok.as_bytes()), "{ok}");
        }
        for bad in ["-0", "-9223372036854775809", "18446744073709551616"] {
            assert!(!NUMBER.is_whole(bad.as_bytes()), "{bad}");
            assert!(!NUMBER.is_cut_short(bad.as_bytes()), "{bad}");
        }

        // Overlapping records sharing an opening field and structurally nested prefix.
        const SHORT: Shape = Shape::record(&[Field::always("a", Shape::BOOL)]);
        const LONG: Shape = Shape::record(&[
            Field::always("a", Shape::BOOL),
            Field::always("b", Shape::INT),
        ]);
        const UNION: Shape = Shape::any_of(&[SHORT, LONG]);
        assert_eq!(UNION.longest(), LONG.longest());
        for whole in [r#"{"a":true}"#, r#"{"a":false,"b":-7}"#] {
            assert!(UNION.is_whole(whole.as_bytes()), "{whole}");
            for end in 0..whole.len() {
                assert!(
                    UNION.is_cut_short(&whole.as_bytes()[..end]),
                    "{whole}:{end}"
                );
            }
        }
        assert!(!UNION.is_cut_short(br#"{"a":true,"c""#));
        assert!(!UNION.is_whole(br#"{"a":true,"b":}"#));

        // Nested unions with shared opening fields stay bounded at construction (`MAX_FANOUT`).
        // 8 levels of 2-way branching reach exactly 2^8 = 256 alternatives; a 9th level (512)
        // is refused instead of permitting exponential backtracking on shared prefixes.
        let nest_two = |inner: Shape| {
            let a = Shape::record(Vec::leak(Vec::from([
                Field::always("x", inner),
                Field::always("a", Shape::BOOL),
            ])));
            let b = Shape::record(Vec::leak(Vec::from([
                Field::always("x", inner),
                Field::always("b", Shape::BOOL),
            ])));
            Shape::any_of(Vec::leak(Vec::from([a, b])))
        };
        let mut bounded = Shape::BOOL;
        for _ in 0..8 {
            bounded = nest_two(bounded);
        }
        let shared_prefix = "{\"x\":".repeat(8) + "tr";
        assert!(bounded.is_cut_short(shared_prefix.as_bytes()));
        let shared_foreign = "{\"x\":".repeat(8) + "bad";
        assert!(!bounded.is_cut_short(shared_foreign.as_bytes()));
        assert!(!bounded.is_whole(shared_foreign.as_bytes()));
        assert!(is_refused(|| nest_two(bounded)));
    }

    #[test]
    fn of_algebraic_values_exactly_the_starts_are_known() {
        const EMPTY_HEX: Shape = Shape::hex(0);
        const SHORT_REC: Shape = Shape::record(&[Field::always("a", Shape::BOOL)]);
        const LONG_REC: Shape = Shape::record(&[
            Field::always("a", Shape::BOOL),
            Field::always("b", EMPTY_HEX),
        ]);
        const ALGEBRAIC: Shape = Shape::record(&[
            Field::always("ok", Shape::BOOL),
            Field::always("opt", Shape::nullable(&Shape::one_of(&["x", "xy"]))),
            Field::always(
                "val",
                Shape::any_of(&[
                    Shape::nullable(&Shape::BOOL),
                    Shape::one_of(&["x", "xy"]),
                    SHORT_REC,
                    LONG_REC,
                ]),
            ),
        ]);
        let mut wholes = BTreeSet::new();
        for ok in ["true", "false"] {
            for opt in ["null", "\"x\"", "\"xy\""] {
                for val in [
                    "null",
                    "true",
                    "false",
                    "\"x\"",
                    "\"xy\"",
                    "{\"a\":true}",
                    "{\"a\":false}",
                    "{\"a\":true,\"b\":\"\"}",
                    "{\"a\":false,\"b\":\"\"}",
                ] {
                    wholes.insert(
                        format!("{{\"ok\":{ok},\"opt\":{opt},\"val\":{val}}}").into_bytes(),
                    );
                }
            }
        }
        assert_eq!(wholes.iter().map(Vec::len).max(), Some(ALGEBRAIC.longest()));
        let starts: BTreeSet<&[u8]> = wholes
            .iter()
            .flat_map(|whole| (0..whole.len()).map(|end| &whole[..end]))
            .collect();
        for start in &starts {
            assert!(ALGEBRAIC.is_cut_short(start) && !ALGEBRAIC.is_whole(start));
            for next in 0..=u8::MAX {
                let bytes = [start, &[next][..]].concat();
                let text = bytes.escape_ascii();
                assert_eq!(
                    ALGEBRAIC.is_cut_short(&bytes),
                    starts.contains(&bytes[..]),
                    "{text}"
                );
                assert_eq!(
                    ALGEBRAIC.is_whole(&bytes),
                    wholes.contains(&bytes),
                    "{text}"
                );
            }
        }
    }

    const ALGEBRAIC_RECORD: Shape = Shape::record(&[
        Field::always("ok", Shape::BOOL),
        Field::always("delta", Shape::INT),
        Field::always("opt", Shape::nullable(&Shape::INT)),
        Field::always(
            "payload",
            Shape::any_of(&[
                Shape::BOOL,
                Shape::INT,
                Shape::record(&[
                    Field::always("tag", Shape::one_of(&["a"])),
                    Field::always("n", Shape::COUNT),
                ]),
                Shape::record(&[
                    Field::always("tag", Shape::one_of(&["b"])),
                    Field::always("note", Shape::nullable(&Shape::text(16))),
                ]),
            ]),
        ),
    ]);

    fn written_algebraic() -> impl Strategy<Value = String> {
        let opt_int = prop_oneof![
            Just("null".to_string()),
            any::<i64>().prop_map(|n| n.to_string())
        ];
        let text = prop_oneof!["\\PC{0,16}", "[\u{0}-\u{1f}\"\\\\\u{7f}é]{0,4}"]
            .prop_map(|t| Value::from(t).to_string());
        let opt_text = prop_oneof![Just("null".to_string()), text];
        let payload = prop_oneof![
            any::<bool>().prop_map(|b| b.to_string()),
            any::<i64>().prop_map(|n| n.to_string()),
            any::<u64>().prop_map(|n| format!("{{\"tag\":\"a\",\"n\":{n}}}")),
            opt_text.prop_map(|note| format!("{{\"tag\":\"b\",\"note\":{note}}}")),
        ];
        (any::<bool>(), any::<i64>(), opt_int, payload).prop_map(|(ok, delta, opt, payload)| {
            format!("{{\"ok\":{ok},\"delta\":{delta},\"opt\":{opt},\"payload\":{payload}}}")
        })
    }

    proptest! {
        #[test]
        fn whatever_algebraic_value_is_written_is_known_wherever_it_is_cut(
            whole in written_algebraic(),
        ) {
            let whole = whole.as_bytes();
            prop_assert!(ALGEBRAIC_RECORD.is_whole(whole) && !ALGEBRAIC_RECORD.is_cut_short(whole));
            prop_assert!(whole.len() <= ALGEBRAIC_RECORD.longest());
            for end in 0..whole.len() {
                prop_assert!(ALGEBRAIC_RECORD.is_cut_short(&whole[..end]), "cut at {}", end);
                prop_assert!(!ALGEBRAIC_RECORD.is_whole(&whole[..end]), "cut at {}", end);
            }
        }
    }
}
