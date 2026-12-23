//! Strict JSON admission: one bounded pass that builds the tree the firewall inspects.
//!
//! Untrusted bytes never reach serde_json's deserializer, whose results depend on feature
//! unification (with `arbitrary_precision` a literal private-token object reads as a number).
//! This parser builds `serde_json::Value` itself under one policy, identical in every build:
//! - RFC 8259 grammar only: no trailing bytes, no control characters or lone surrogates in
//!   strings, valid UTF-8 throughout;
//! - numbers keep their exact value (the crate always enables `arbitrary_precision`): serde_json
//!   may respell the exponent marker or the sign of zero, never a digit, so nothing is rounded
//!   on the way through; a nonzero number is refused only when its canonical exponent (see
//!   [`crate::canon`]) would need more than [`MAX_EXPONENT_DIGITS`] digits, so admission depends
//!   on the value alone and every admitted number's canonical spelling is admitted too;
//! - duplicate keys (compared after unescaping), keys in serde_json's private namespace,
//!   nesting deeper than the depth limit (never more than [`MAX_DEPTH`], whatever the caller
//!   asks), and more values than the node budget are refused, so a line's tree and the
//!   parser's stack are bounded before the line is complete.

use core::fmt;

use serde_json::{Map, Number, Value};

/// Hard ceiling on nesting, whatever [`JsonLimits::max_depth`] says: keeps recursion within
/// the stack of any thread that parses.
pub const MAX_DEPTH: usize = 128;
/// Most digits a number's canonical exponent may have, so it fits the `i32` most decimal readers
/// parse exponents into.
pub const MAX_EXPONENT_DIGITS: usize = 9;

/// Bounds applied to every JSON document the firewall admits.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct JsonLimits {
    /// Deepest permitted container nesting (the top-level value is depth 1).
    pub max_depth: usize,
    /// Most values (scalars and containers) permitted in one document.
    pub max_nodes: usize,
}

impl JsonLimits {
    /// Depth matching beowulf's JSON sanitizer and a node budget that keeps one parsed frame
    /// within tens of megabytes.
    pub const DEFAULT: Self = Self {
        max_depth: 64,
        max_nodes: 1 << 20,
    };
}

/// Why a document was refused. Carries no input bytes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StrictError {
    /// Not valid JSON: grammar, UTF-8, string escapes, or trailing bytes.
    Malformed,
    /// An object repeated a key.
    DuplicateKey,
    /// An object used a key in serde_json's private `$serde_json::private::` namespace.
    ReservedKey,
    /// A nonzero number whose canonical exponent has more than [`MAX_EXPONENT_DIGITS`] digits.
    NumberOutOfRange,
    /// Nesting exceeded [`JsonLimits::max_depth`].
    TooDeep,
    /// The document began more than [`JsonLimits::max_nodes`] values.
    TooManyNodes,
}

impl fmt::Display for StrictError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Malformed => "not valid JSON",
            Self::DuplicateKey => "an object repeats a key",
            Self::ReservedKey => "an object uses a reserved key",
            Self::NumberOutOfRange => "a number's exponent is too large",
            Self::TooDeep => "nesting exceeds the depth limit",
            Self::TooManyNodes => "the document exceeds the node budget",
        })
    }
}

impl core::error::Error for StrictError {}

/// Prefix serde_json reserves for its private in-band representations.
const RESERVED_KEY_PREFIX: &str = "$serde_json::private::";

/// Parses `bytes` as one JSON document under `limits`.
pub fn parse(bytes: &[u8], limits: JsonLimits) -> Result<Value, StrictError> {
    let mut parser = Parser {
        bytes,
        pos: 0,
        nodes: 0,
        limits: JsonLimits {
            max_depth: limits.max_depth.min(MAX_DEPTH),
            ..limits
        },
    };
    parser.skip_whitespace();
    let value = parser.value(1)?;
    parser.skip_whitespace();
    if parser.pos == bytes.len() {
        Ok(value)
    } else {
        Err(StrictError::Malformed)
    }
}

struct Parser<'b> {
    bytes: &'b [u8],
    pos: usize,
    nodes: usize,
    limits: JsonLimits,
}

impl Parser<'_> {
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn skip_whitespace(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\n' | b'\r')) {
            self.pos += 1;
        }
    }

    fn expect(&mut self, byte: u8) -> Result<(), StrictError> {
        if self.peek() == Some(byte) {
            self.pos += 1;
            Ok(())
        } else {
            Err(StrictError::Malformed)
        }
    }

    fn value(&mut self, depth: usize) -> Result<Value, StrictError> {
        let read: fn(&mut Self, usize) -> Result<Value, StrictError> = match self.peek() {
            Some(b'{') => Self::object,
            Some(b'[') => Self::array,
            Some(b'"') => |parser, _| parser.string().map(Value::String),
            Some(b't') => |parser, _| parser.literal(b"true", Value::Bool(true)),
            Some(b'f') => |parser, _| parser.literal(b"false", Value::Bool(false)),
            Some(b'n') => |parser, _| parser.literal(b"null", Value::Null),
            Some(b'-' | b'0'..=b'9') => |parser, _| parser.number(),
            _ => return Err(StrictError::Malformed),
        };
        // Charged only once a value starts here, so a byte that cannot begin a value is malformed,
        // not over budget.
        self.nodes += 1;
        if self.nodes > self.limits.max_nodes {
            return Err(StrictError::TooManyNodes);
        }
        read(self, depth)
    }

    fn literal(&mut self, word: &[u8], value: Value) -> Result<Value, StrictError> {
        if self.bytes[self.pos..].starts_with(word) {
            self.pos += word.len();
            Ok(value)
        } else {
            Err(StrictError::Malformed)
        }
    }

    fn object(&mut self, depth: usize) -> Result<Value, StrictError> {
        if depth > self.limits.max_depth {
            return Err(StrictError::TooDeep);
        }
        self.pos += 1;
        let mut map = Map::new();
        self.skip_whitespace();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(Value::Object(map));
        }
        loop {
            self.skip_whitespace();
            if self.peek() != Some(b'"') {
                return Err(StrictError::Malformed);
            }
            let key = self.string()?;
            if key.starts_with(RESERVED_KEY_PREFIX) {
                return Err(StrictError::ReservedKey);
            }
            if map.contains_key(&key) {
                return Err(StrictError::DuplicateKey);
            }
            self.skip_whitespace();
            self.expect(b':')?;
            self.skip_whitespace();
            let value = self.value(depth + 1)?;
            map.insert(key, value);
            self.skip_whitespace();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(Value::Object(map));
                }
                _ => return Err(StrictError::Malformed),
            }
        }
    }

    fn array(&mut self, depth: usize) -> Result<Value, StrictError> {
        if depth > self.limits.max_depth {
            return Err(StrictError::TooDeep);
        }
        self.pos += 1;
        let mut items = Vec::new();
        self.skip_whitespace();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(Value::Array(items));
        }
        loop {
            self.skip_whitespace();
            items.push(self.value(depth + 1)?);
            self.skip_whitespace();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(Value::Array(items));
                }
                _ => return Err(StrictError::Malformed),
            }
        }
    }

    /// Parses a string starting at its opening quote; decodes escapes and validates UTF-8.
    fn string(&mut self) -> Result<String, StrictError> {
        self.pos += 1;
        let mut out = Vec::new();
        loop {
            let start = self.pos;
            while let Some(b) = self.peek() {
                if b == b'"' || b == b'\\' || b < 0x20 {
                    break;
                }
                self.pos += 1;
            }
            out.extend_from_slice(&self.bytes[start..self.pos]);
            match self.peek().ok_or(StrictError::Malformed)? {
                b'"' => {
                    self.pos += 1;
                    return String::from_utf8(out).map_err(|_| StrictError::Malformed);
                }
                b'\\' => {
                    self.pos += 1;
                    let escaped = self.peek().ok_or(StrictError::Malformed)?;
                    self.pos += 1;
                    let decoded = match escaped {
                        b'"' => '"',
                        b'\\' => '\\',
                        b'/' => '/',
                        b'b' => '\u{8}',
                        b'f' => '\u{c}',
                        b'n' => '\n',
                        b'r' => '\r',
                        b't' => '\t',
                        b'u' => self.unicode_escape()?,
                        _ => return Err(StrictError::Malformed),
                    };
                    let mut buffer = [0u8; 4];
                    out.extend_from_slice(decoded.encode_utf8(&mut buffer).as_bytes());
                }
                _ => return Err(StrictError::Malformed),
            }
        }
    }

    /// Decodes the code point after `\u`, joining surrogate pairs; lone surrogates are refused.
    fn unicode_escape(&mut self) -> Result<char, StrictError> {
        let first = self.hex4()?;
        let code = match first {
            0xD800..=0xDBFF => {
                if !self.bytes[self.pos..].starts_with(b"\\u") {
                    return Err(StrictError::Malformed);
                }
                self.pos += 2;
                let second = self.hex4()?;
                if !(0xDC00..=0xDFFF).contains(&second) {
                    return Err(StrictError::Malformed);
                }
                0x10000 + ((first - 0xD800) << 10) + (second - 0xDC00)
            }
            0xDC00..=0xDFFF => return Err(StrictError::Malformed),
            _ => first,
        };
        char::from_u32(code).ok_or(StrictError::Malformed)
    }

    fn hex4(&mut self) -> Result<u32, StrictError> {
        let digits = self
            .bytes
            .get(self.pos..self.pos + 4)
            .ok_or(StrictError::Malformed)?;
        let mut code = 0u32;
        for &digit in digits {
            let nibble = char::from(digit)
                .to_digit(16)
                .ok_or(StrictError::Malformed)?;
            code = (code << 4) | nibble;
        }
        self.pos += 4;
        Ok(code)
    }

    fn number(&mut self) -> Result<Value, StrictError> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        let whole = self.pos;
        match self.peek() {
            Some(b'0') => self.pos += 1,
            Some(b'1'..=b'9') => self.digits(),
            _ => return Err(StrictError::Malformed),
        }
        let whole = whole..self.pos;
        let mut fraction = self.pos..self.pos;
        if self.peek() == Some(b'.') {
            self.pos += 1;
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(StrictError::Malformed);
            }
            fraction.start = self.pos;
            self.digits();
            fraction.end = self.pos;
        }
        let mut exponent = self.pos..self.pos;
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.pos += 1;
            exponent.start = self.pos;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(StrictError::Malformed);
            }
            self.digits();
            exponent.end = self.pos;
        }
        if !canonical_exponent_fits(
            &self.bytes[whole],
            &self.bytes[fraction],
            &self.bytes[exponent],
        ) {
            return Err(StrictError::NumberOutOfRange);
        }
        // The grammar above admits only ASCII, and under `arbitrary_precision` serde_json keeps
        // every digit.
        let text = core::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| StrictError::Malformed)?;
        text.parse::<Number>()
            .map(Value::Number)
            .map_err(|_| StrictError::Malformed)
    }

    fn digits(&mut self) {
        while matches!(self.peek(), Some(b'0'..=b'9')) {
            self.pos += 1;
        }
    }
}

/// Whether the number with these digit runs (`exponent` signed, empty if absent) is zero or has a
/// canonical exponent of at most [`MAX_EXPONENT_DIGITS`] digits: the power of ten left once its
/// significand has no fraction and no trailing zeros, as [`crate::canon`] writes it.
fn canonical_exponent_fits(whole: &[u8], fraction: &[u8], exponent: &[u8]) -> bool {
    // No text is long enough to shift an exponent of 10^30 back within bounds.
    const MAX_SIGNIFICANT: usize = 30;
    let significand = || whole.iter().chain(fraction);
    if significand().all(|&d| d == b'0') {
        return true;
    }
    let trailing = significand().rev().take_while(|&&d| d == b'0').count();
    let (negative, digits) = match exponent.split_first() {
        Some((b'-', digits)) => (true, digits),
        Some((b'+', digits)) => (false, digits),
        _ => (false, exponent),
    };
    let digits = &digits[digits.iter().take_while(|&&d| d == b'0').count()..];
    if digits.len() > MAX_SIGNIFICANT {
        return false;
    }
    let magnitude = digits
        .iter()
        .fold(0i128, |acc, &d| acc * 10 + i128::from(d - b'0'));
    // Lengths of text in memory fit `i128` with room to spare.
    let power =
        if negative { -magnitude } else { magnitude } - fraction.len() as i128 + trailing as i128;
    power.unsigned_abs() < 10u128.pow(MAX_EXPONENT_DIGITS as u32)
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;
    use serde_json::json;

    use super::*;

    fn check(text: &str) -> Result<Value, StrictError> {
        parse(text.as_bytes(), JsonLimits::DEFAULT)
    }

    #[test]
    fn duplicate_and_reserved_keys_are_refused_after_unescaping_at_any_depth() {
        assert_eq!(check(r#"{"a":1,"a":2}"#), Err(StrictError::DuplicateKey));
        assert_eq!(
            check(r#"{"a":1,"\u0061":2}"#),
            Err(StrictError::DuplicateKey)
        );
        assert_eq!(
            check(r#"{"x":[{"type":"text","text":"ok","text":"evil"}]}"#),
            Err(StrictError::DuplicateKey)
        );
        assert_eq!(
            check(r#"{"a":1,"A":2,"b":{"a":3}}"#),
            Ok(json!({"a":1,"A":2,"b":{"a":3}}))
        );
        for literal in [
            r#"{"$serde_json::private::Number":"7"}"#,
            r#"{"id":{"$serde_json::private::RawValue":"[1]"}}"#,
            r#"{"\u0024serde_json::private::Number":"7"}"#,
        ] {
            assert_eq!(check(literal), Err(StrictError::ReservedKey), "{literal}");
        }
    }

    #[test]
    fn depth_and_node_budgets_bound_the_tree() {
        let limits = JsonLimits {
            max_depth: 3,
            max_nodes: 6,
        };
        assert!(parse(b"[[[1]]]", limits).is_ok());
        assert_eq!(parse(b"[[[[1]]]]", limits), Err(StrictError::TooDeep));
        assert!(parse(br#"{"a":{"b":{}}}"#, limits).is_ok());
        assert_eq!(
            parse(br#"{"a":{"b":{"c":{}}}}"#, limits),
            Err(StrictError::TooDeep)
        );
        assert!(parse(b"[1,2,3,4,5]", limits).is_ok());
        assert_eq!(
            parse(b"[1,2,3,4,5,6]", limits),
            Err(StrictError::TooManyNodes)
        );
    }

    #[test]
    fn numbers_keep_their_exact_value() {
        let spelled = "[-0,900719925474099.5,0.10,1e2,1.0,2.5E-3,18446744073709551617,1e400]";
        let parsed = check(spelled).unwrap();
        // serde_json releases differ on the sign of zero; the digits are what must not move.
        let zero = serde_json::to_string(&"-0".parse::<Number>().unwrap()).unwrap();
        assert_eq!(
            serde_json::to_string(&parsed).unwrap(),
            format!("[{zero},900719925474099.5,0.10,1e+2,1.0,2.5e-3,18446744073709551617,1e+400]")
        );
        assert_eq!(parsed[0].as_i64(), Some(0));
        for bad in [
            "01", "-", "1.", ".5", "1e", "+1", "0x10", "NaN", "Infinity", "1e+",
        ] {
            assert_eq!(check(bad), Err(StrictError::Malformed), "{bad}");
        }
    }

    #[test]
    fn magnitude_is_bounded_by_the_canonical_exponent_not_the_spelling() {
        for out in [
            "1e1000000000",
            "10e999999999",
            "1e0001000000000",
            "0.1e-999999999",
            "-1e-1000000000",
            "1e9999999999999999999999999999999",
        ] {
            assert_eq!(check(out), Err(StrictError::NumberOutOfRange), "{out}");
        }
        for within in [
            "1e999999999",
            "0.1e1000000000",
            "10e999999998",
            "100e-1000000001",
            "1e0000000000000000000000000000000000000000001",
            "0e99999999999999999999999999999999999999999",
            "-0.000e-1234567890123",
        ] {
            let number = check(within).unwrap_or_else(|e| panic!("{within}: {e}"));
            let canonical = crate::canon::canonical_number(number.as_number().unwrap());
            assert_eq!(
                check(&canonical).map(|v| crate::canon::canonical_value(&v)),
                Ok(crate::canon::canonical_value(&number)),
                "{within} canonicalizes to {canonical}, which must be admitted as the same value"
            );
        }
    }

    #[test]
    fn a_byte_that_cannot_start_a_value_is_malformed_whatever_the_node_budget() {
        let tight = JsonLimits {
            max_depth: MAX_DEPTH,
            max_nodes: 2,
        };
        assert_eq!(parse(b"[1,]", tight), Err(StrictError::Malformed));
        assert_eq!(parse(b"[1,2]", tight), Err(StrictError::TooManyNodes));
        let none = JsonLimits {
            max_depth: MAX_DEPTH,
            max_nodes: 0,
        };
        assert_eq!(parse(b"", none), Err(StrictError::Malformed));
        assert_eq!(parse(b"0", none), Err(StrictError::TooManyNodes));
    }

    #[test]
    fn the_depth_ceiling_holds_whatever_the_caller_asks() {
        let limits = JsonLimits {
            max_depth: usize::MAX,
            max_nodes: usize::MAX,
        };
        let deep = format!("{}{}", "[".repeat(200_000), "]".repeat(200_000));
        assert_eq!(parse(deep.as_bytes(), limits), Err(StrictError::TooDeep));
        let ok = format!("{}{}", "[".repeat(MAX_DEPTH), "]".repeat(MAX_DEPTH));
        assert!(parse(ok.as_bytes(), limits).is_ok());
    }

    #[test]
    fn strings_refuse_lone_surrogates_control_bytes_and_invalid_utf8() {
        assert_eq!(check(r#""\ud83d\ude00""#), Ok(json!("😀")));
        assert_eq!(check(r#""a\/b\n\u00e9""#), Ok(json!("a/b\né")));
        for bad in [
            r#""\ud83d""#,
            r#""\ude00""#,
            r#""\ud83d\u0041""#,
            r#""\x""#,
            "\"a\nb\"",
            "\"open",
        ] {
            assert_eq!(check(bad), Err(StrictError::Malformed), "{bad:?}");
        }
        assert_eq!(
            parse(b"\"\xff\"", JsonLimits::DEFAULT),
            Err(StrictError::Malformed)
        );
    }

    #[test]
    fn malformed_and_trailing_input_is_refused() {
        for bad in [
            "{",
            "{} {}",
            r#"{"a":1,}"#,
            "[1,]",
            r#"{"a" 1}"#,
            "tru",
            "",
            "  ",
        ] {
            assert_eq!(check(bad), Err(StrictError::Malformed), "{bad:?}");
        }
        assert_eq!(
            check(" {\"k\":[true,null]} \n"),
            Ok(json!({"k":[true,null]}))
        );
    }

    fn arb_json() -> impl Strategy<Value = Value> {
        let leaf = prop_oneof![
            Just(Value::Null),
            any::<bool>().prop_map(Value::Bool),
            any::<i64>().prop_map(Value::from),
            any::<u64>().prop_map(Value::from),
            any::<f64>()
                .prop_filter("finite, non-integral", |f| f.is_finite()
                    && f.fract() != 0.0)
                .prop_map(Value::from),
            any::<String>().prop_map(Value::String),
        ];
        leaf.prop_recursive(5, 48, 6, |inner| {
            prop_oneof![
                proptest::collection::vec(inner.clone(), 0..6).prop_map(Value::Array),
                proptest::collection::btree_map("[a-z]{0,4}", inner, 0..6)
                    .prop_map(|map| Value::Object(map.into_iter().collect())),
            ]
        })
    }

    proptest! {
        #[test]
        fn every_serialized_tree_parses_back_to_the_same_bytes(value in arb_json()) {
            let bytes = serde_json::to_vec(&value).unwrap();
            let parsed = parse(&bytes, JsonLimits::DEFAULT).unwrap();
            prop_assert_eq!(serde_json::to_vec(&parsed).unwrap(), bytes);
        }

        #[test]
        fn arbitrary_bytes_never_panic(bytes in proptest::collection::vec(any::<u8>(), 0..256)) {
            let _ = parse(&bytes, JsonLimits { max_depth: 4, max_nodes: 32 });
        }

        #[test]
        fn agrees_with_serde_json_on_every_document_it_accepts(
            bytes in proptest::collection::vec(prop_oneof![
                Just(b'{'), Just(b'}'), Just(b'['), Just(b']'), Just(b'"'), Just(b':'),
                Just(b','), Just(b'1'), Just(b'0'), Just(b'a'), Just(b' '), Just(b'-'),
                Just(b'.'), Just(b'e')
            ], 0..24)
        ) {
            if let Ok(value) = parse(&bytes, JsonLimits::DEFAULT) {
                let theirs: Value = serde_json::from_slice(&bytes).unwrap();
                prop_assert_eq!(value, theirs);
            }
        }
    }
}
