//! Canonical JSON bytes and SHA-256 digests for pinning and receipts.
//!
//! Invariants:
//! - Canonical bytes depend only on the JSON value, never on serde_json feature unification:
//!   object keys are sorted by their UTF-8 bytes regardless of `preserve_order`, and numbers
//!   (exact, since the crate always enables `arbitrary_precision`) are normalized as decimals:
//!   equal values share one spelling, distinct values never do.
//! - Output is compact (no insignificant whitespace) and contains no raw newline.
//! - No number passes through `f64`, so nothing collides by rounding.

use core::{fmt, str::FromStr};

use serde_json::{Number, Value};
use sha2::{Digest as _, Sha256};

/// Writes `value` in canonical form.
pub fn canonical_bytes(value: &Value) -> Vec<u8> {
    let mut out = Vec::new();
    write_value(value, &mut out);
    out
}

fn write_value(value: &Value, out: &mut Vec<u8>) {
    match value {
        Value::Null => out.extend_from_slice(b"null"),
        Value::Bool(true) => out.extend_from_slice(b"true"),
        Value::Bool(false) => out.extend_from_slice(b"false"),
        Value::Number(number) => write_number(number, out),
        Value::String(text) => write_string(text, out),
        Value::Array(items) => {
            out.push(b'[');
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push(b',');
                }
                write_value(item, out);
            }
            out.push(b']');
        }
        Value::Object(map) => {
            let mut entries: Vec<(&String, &Value)> = map.iter().collect();
            entries.sort_unstable_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
            out.push(b'{');
            for (i, (key, item)) in entries.into_iter().enumerate() {
                if i > 0 {
                    out.push(b',');
                }
                write_string(key, out);
                out.push(b':');
                write_value(item, out);
            }
            out.push(b'}');
        }
    }
}

/// Longest integer whose trailing zeros are written out; longer ones carry them as an exponent.
const MAX_PLAIN_DIGITS: usize = 40;

fn write_number(number: &Number, out: &mut Vec<u8>) {
    out.extend_from_slice(canonical_number(number).as_bytes());
}

/// The exact canonical spelling of `number` (see [`canonical_bytes`]): integers up to 40
/// digits are written out plainly whatever their original spelling, so `4111111111111111.0`
/// and `4.111111111111111e15` both read `4111111111111111`.
pub fn canonical_number(number: &Number) -> String {
    // The crate always enables `arbitrary_precision`, so this is the number's exact spelling.
    let text = number.to_string();
    // `None` is not reachable for JSON grammar; keeping the spelling is still deterministic.
    canonical_decimal(&text).unwrap_or(text)
}

/// Exact canonical spelling of a JSON number: the sign, the significant digits without leading
/// or trailing zeros, and a power of ten. An integer is written out in full when it has no
/// trailing zeros or at most [`MAX_PLAIN_DIGITS`] digits; everything else as
/// `<digits>e<signed exponent>`. Equal values give equal text
/// (`100`, `1e2`, `100.0`, `1.00E+2`); distinct values never do. Zero has no sign and no
/// exponent. Exponents of any length are handled exactly, as decimal strings.
fn canonical_decimal(text: &str) -> Option<String> {
    let (negative, unsigned) = match text.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, text),
    };
    let (mantissa, exponent) = match unsigned.find(['e', 'E']) {
        Some(at) => (&unsigned[..at], Some(&unsigned[at + 1..])),
        None => (unsigned, None),
    };
    let (whole, fraction) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    if !(whole.bytes().chain(fraction.bytes())).all(|b| b.is_ascii_digit()) {
        return None;
    }
    let digits = format!("{whole}{fraction}");
    let significant = digits.trim_start_matches('0');
    if significant.is_empty() {
        // Zero, whatever its sign or exponent.
        return Some("0".into());
    }
    let trimmed = significant.trim_end_matches('0');
    // power = exponent - |fraction| + |trailing zeros|; the correction fits i128 easily.
    let correction = i128::try_from(significant.len() - trimmed.len()).ok()?
        - i128::try_from(fraction.len()).ok()?;
    let power = BigInteger::parse(exponent.unwrap_or("0"))?.plus(correction);

    let mut out = String::with_capacity(trimmed.len() + 8);
    if negative {
        out.push('-');
    }
    out.push_str(trimmed);
    let plain_zeros = power
        .to_i128()
        .filter(|&p| p > 0)
        .and_then(|p| usize::try_from(p).ok())
        .filter(|&p| p <= MAX_PLAIN_DIGITS.saturating_sub(trimmed.len()));
    match plain_zeros {
        Some(zeros) => out.extend(core::iter::repeat_n('0', zeros)),
        None if power.is_zero() => {}
        None => {
            // serde_json spells positive exponents with `+`; matching it makes a canonical
            // tree serialize to exactly its canonical bytes.
            out.push('e');
            if !power.negative {
                out.push('+');
            }
            out.push_str(&power.to_string());
        }
    }
    Some(out)
}

/// Signed decimal integer of any length: just enough arithmetic to shift exponents exactly.
#[derive(Debug, Eq, PartialEq)]
struct BigInteger {
    negative: bool,
    /// Most significant digit first, no leading zeros; empty means zero.
    digits: Vec<u8>,
}

impl BigInteger {
    /// Parses `[+-]?[0-9]+`.
    fn parse(text: &str) -> Option<Self> {
        let (negative, unsigned) = match text.as_bytes().first() {
            Some(b'-') => (true, &text[1..]),
            Some(b'+') => (false, &text[1..]),
            _ => (false, text),
        };
        if unsigned.is_empty() || !unsigned.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        let digits: Vec<u8> = unsigned
            .trim_start_matches('0')
            .bytes()
            .map(|b| b - b'0')
            .collect();
        Some(Self::normalized(negative, digits))
    }

    fn normalized(negative: bool, digits: Vec<u8>) -> Self {
        Self {
            negative: negative && !digits.is_empty(),
            digits,
        }
    }

    fn is_zero(&self) -> bool {
        self.digits.is_empty()
    }

    fn to_i128(&self) -> Option<i128> {
        if self.digits.len() > 38 {
            return None;
        }
        let magnitude = self
            .digits
            .iter()
            .fold(0i128, |acc, &d| acc * 10 + i128::from(d));
        Some(if self.negative { -magnitude } else { magnitude })
    }

    #[must_use]
    fn plus(self, delta: i128) -> Self {
        let other = Self::normalized(
            delta < 0,
            delta
                .unsigned_abs()
                .to_string()
                .bytes()
                .map(|b| b - b'0')
                .filter(|_| delta != 0)
                .collect(),
        );
        if self.negative == other.negative {
            return Self::normalized(self.negative, add_magnitudes(&self.digits, &other.digits));
        }
        match compare_magnitudes(&self.digits, &other.digits) {
            core::cmp::Ordering::Less => Self::normalized(
                other.negative,
                subtract_magnitudes(&other.digits, &self.digits),
            ),
            _ => Self::normalized(
                self.negative,
                subtract_magnitudes(&self.digits, &other.digits),
            ),
        }
    }
}

impl fmt::Display for BigInteger {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.digits.is_empty() {
            return f.write_str("0");
        }
        if self.negative {
            f.write_str("-")?;
        }
        for digit in &self.digits {
            write!(f, "{digit}")?;
        }
        Ok(())
    }
}

fn compare_magnitudes(a: &[u8], b: &[u8]) -> core::cmp::Ordering {
    a.len().cmp(&b.len()).then_with(|| a.cmp(b))
}

fn add_magnitudes(a: &[u8], b: &[u8]) -> Vec<u8> {
    let mut sum = Vec::with_capacity(a.len().max(b.len()) + 1);
    let (mut i, mut j, mut carry) = (a.len(), b.len(), 0u8);
    while i > 0 || j > 0 || carry > 0 {
        let mut column = carry;
        if i > 0 {
            i -= 1;
            column += a[i];
        }
        if j > 0 {
            j -= 1;
            column += b[j];
        }
        sum.push(column % 10);
        carry = column / 10;
    }
    sum.reverse();
    sum
}

/// `a - b` for `a >= b`, without leading zeros.
fn subtract_magnitudes(a: &[u8], b: &[u8]) -> Vec<u8> {
    let mut difference = Vec::with_capacity(a.len());
    let (mut i, mut j, mut borrow) = (a.len(), b.len(), 0u8);
    while i > 0 {
        i -= 1;
        let mut minuend = a[i];
        let subtrahend = if j > 0 {
            j -= 1;
            b[j] + borrow
        } else {
            borrow
        };
        if minuend < subtrahend {
            minuend += 10;
            borrow = 1;
        } else {
            borrow = 0;
        }
        difference.push(minuend - subtrahend);
    }
    while difference.last() == Some(&0) {
        difference.pop();
    }
    difference.reverse();
    difference
}

/// The canonical tree of `value`: keys in byte order and numbers in their canonical spelling.
///
/// Infallible, and a function of the canonical bytes alone: two values with the same
/// [`Digest`] yield trees that serialize identically, in every serde_json configuration.
pub fn canonical_value(value: &Value) -> Value {
    match value {
        Value::Number(number) => {
            let canonical = canonical_number(number);
            // A canonical spelling is valid JSON grammar; keep the original if not.
            canonical
                .parse::<Number>()
                .map_or_else(|_| value.clone(), Value::Number)
        }
        Value::Array(items) => Value::Array(items.iter().map(canonical_value).collect()),
        Value::Object(map) => {
            let mut entries: Vec<(&String, &Value)> = map.iter().collect();
            entries.sort_unstable_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
            Value::Object(
                entries
                    .into_iter()
                    .map(|(key, item)| (key.clone(), canonical_value(item)))
                    .collect(),
            )
        }
        Value::Null | Value::Bool(_) | Value::String(_) => value.clone(),
    }
}

fn write_string(text: &str, out: &mut Vec<u8>) {
    // serde_json escapes quotes, backslashes, and control bytes (newline included) and
    // emits everything else as raw UTF-8: deterministic for a given string.
    let _ = serde_json::to_writer(&mut *out, text);
}

/// SHA-256 digest, written `sha256:<64 lowercase hex>`.
#[derive(Clone, Copy, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Digest([u8; 32]);

impl Digest {
    /// Digest of the canonical bytes of `value`.
    pub fn of_value(value: &Value) -> Self {
        Self::of_bytes(&canonical_bytes(value))
    }

    /// Digest of raw bytes.
    pub fn of_bytes(bytes: &[u8]) -> Self {
        Self(Sha256::digest(bytes).into())
    }

    /// Digest of `self` followed by `next`: one link of a hash chain.
    #[must_use]
    pub fn chain(self, next: &[u8]) -> Self {
        let mut hasher = Sha256::new();
        hasher.update(self.0);
        hasher.update(next);
        Self(hasher.finalize().into())
    }

    /// The all-zero digest that anchors a chain.
    pub const ZERO: Self = Self([0; 32]);

    /// Raw digest bytes.
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

const PREFIX: &str = "sha256:";

impl fmt::Display for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(PREFIX)?;
        for byte in self.0 {
            write!(f, "{byte:02x}")?;
        }
        Ok(())
    }
}

impl fmt::Debug for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl FromStr for Digest {
    type Err = DigestParseError;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        let hex = text.strip_prefix(PREFIX).ok_or(DigestParseError)?;
        let hex = hex.as_bytes();
        if hex.len() != 64 {
            return Err(DigestParseError);
        }
        let mut bytes = [0u8; 32];
        let (pairs, _) = hex.as_chunks::<2>();
        for (byte, &[high, low]) in bytes.iter_mut().zip(pairs) {
            *byte = (nibble(high)? << 4) | nibble(low)?;
        }
        Ok(Self(bytes))
    }
}

fn nibble(digit: u8) -> Result<u8, DigestParseError> {
    match digit {
        b'0'..=b'9' => Ok(digit - b'0'),
        b'a'..=b'f' => Ok(digit - b'a' + 10),
        _ => Err(DigestParseError),
    }
}

impl serde::Serialize for Digest {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_str(self)
    }
}

impl<'de> serde::Deserialize<'de> for Digest {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let text = String::deserialize(deserializer)?;
        text.parse().map_err(serde::de::Error::custom)
    }
}

/// A digest string was not `sha256:` followed by 64 lowercase hex digits.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DigestParseError;

impl fmt::Display for DigestParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("digest must be \"sha256:\" followed by 64 lowercase hex digits")
    }
}

impl core::error::Error for DigestParseError {}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;
    use serde_json::json;

    use super::*;

    fn canon(text: &str) -> String {
        let value = crate::strict::parse(text.as_bytes(), crate::strict::JsonLimits::DEFAULT);
        String::from_utf8(canonical_bytes(&value.unwrap())).unwrap()
    }

    #[test]
    fn keys_sort_by_bytes_and_whitespace_vanishes() {
        assert_eq!(
            canon(r#"{ "b": [1, {"z": null, "a": true}], "a": "x", "B": false }"#),
            r#"{"B":false,"a":"x","b":[1,{"a":true,"z":null}]}"#
        );
    }

    #[test]
    fn equal_numbers_share_one_spelling_and_distinct_numbers_never_do() {
        assert_eq!(
            canon("[100, 1e2, 1.00E+2, 100.0, -0, 0.0e5, 0.10, 1e-1, 1e39, 1e40, -2.50e-3]"),
            "[100,100,100,100,0,0,1e-1,1e-1,1000000000000000000000000000000000000000,1e+40,-25e-4]"
        );
        assert_eq!(canon("9007199254740993.0"), canon("9007199254740993"));
        assert_ne!(canon("9007199254740993.0"), canon("9007199254740992"));
        assert_ne!(canon("18446744073709551616"), canon("18446744073709551617"));
        assert_ne!(canon("1"), canon("1.5"));
        // Exponents of any length are exact, and zero is zero whatever its exponent.
        let huge = "99999999999999999999999999999999999999999999";
        assert_eq!(
            canonical_decimal(&format!("1e{huge}")),
            canonical_decimal(&format!(
                "10e{}",
                "99999999999999999999999999999999999999999998"
            ))
        );
        assert_eq!(
            canonical_decimal(&format!("1e{huge}")).unwrap(),
            format!("1e+{huge}")
        );
        assert_eq!(
            canonical_decimal(&format!("1.5e-{huge}")).unwrap(),
            "15e-100000000000000000000000000000000000000000000"
        );
        assert_eq!(
            canonical_decimal("0e9223372036854775808").as_deref(),
            Some("0")
        );
        assert_eq!(
            canonical_decimal("-0.000e-99999999999999999999").as_deref(),
            Some("0")
        );
        assert_eq!(
            canonical_decimal("1e4294967295").as_deref(),
            Some("1e+4294967295")
        );
        assert_eq!(canonical_decimal("12e-2").as_deref(), Some("12e-2"));
        assert_eq!(canonical_decimal("1200e-2").as_deref(), Some("12"));
        // Trailing zeros are written out only within forty digits; other integers stay whole.
        let long = "12345678901234567890123456789012345678901";
        assert_eq!(canonical_decimal(long).as_deref(), Some(long));
        assert_eq!(
            canonical_decimal(&format!("{long}0")),
            Some(format!("{long}e+1"))
        );
        // The public API is exact for values built outside strict admission too.
        let zeros: Value =
            serde_json::from_str("[0, 0e9223372036854775808, -0.0e-99999999999999999999]").unwrap();
        assert_eq!(
            String::from_utf8(canonical_bytes(&zeros)).unwrap(),
            "[0,0,0]"
        );
        let big: Value =
            serde_json::from_str("[18446744073709551616, 18446744073709551617]").unwrap();
        assert_eq!(
            String::from_utf8(canonical_bytes(&big)).unwrap(),
            "[18446744073709551616,18446744073709551617]"
        );
    }

    #[test]
    fn strings_escape_control_bytes_and_keep_unicode() {
        assert_eq!(
            canon(r#""line\nbreak \u00e9 \"q\"""#),
            r#""line\nbreak é \"q\"""#
        );
    }

    #[test]
    fn digests_display_parse_and_chain() {
        let digest = Digest::of_value(&json!({"name": "fetch"}));
        let text = digest.to_string();
        assert!(text.starts_with("sha256:") && text.len() == 71);
        assert_eq!(text.parse::<Digest>(), Ok(digest));
        assert_eq!("sha256:XYZ".parse::<Digest>(), Err(DigestParseError));
        assert_eq!(
            text.to_uppercase()
                .replace("SHA256", "sha256")
                .parse::<Digest>(),
            Err(DigestParseError)
        );
        assert_ne!(Digest::ZERO.chain(b"a"), Digest::ZERO.chain(b"b"));
        assert_eq!(Digest::ZERO.chain(b"a"), Digest::ZERO.chain(b"a"));
    }

    fn arb_json() -> impl Strategy<Value = Value> {
        let leaf = prop_oneof![
            Just(Value::Null),
            any::<bool>().prop_map(Value::Bool),
            any::<i64>().prop_map(Value::from),
            any::<String>().prop_map(Value::String),
        ];
        leaf.prop_recursive(4, 32, 6, |inner| {
            prop_oneof![
                proptest::collection::vec(inner.clone(), 0..6).prop_map(Value::Array),
                proptest::collection::btree_map(any::<String>(), inner, 0..6)
                    .prop_map(|map| Value::Object(map.into_iter().collect())),
            ]
        })
    }

    fn arb_number_spelling() -> impl Strategy<Value = (String, String)> {
        // The same value spelled two ways: as an integer, and as a scaled decimal.
        // Zero is excluded: `0` followed by zeros would not be valid JSON.
        (any::<i64>().prop_filter("nonzero", |n| *n != 0), 0u32..6).prop_map(|(n, shift)| {
            let scaled = format!("{n}{}e-{shift}", "0".repeat(shift as usize));
            (n.to_string(), scaled)
        })
    }

    #[test]
    fn canonical_trees_need_no_reparse_and_serialize_like_their_digest() {
        let value: Value =
            serde_json::from_str(r#"{"z":10e999999999,"a":[1.000,{"y":1,"b":2}]}"#).unwrap();
        let tree = canonical_value(&value);
        assert_eq!(
            serde_json::to_string(&tree).unwrap(),
            r#"{"a":[1,{"b":2,"y":1}],"z":1e+1000000000}"#
        );
        assert_eq!(Digest::of_value(&tree), Digest::of_value(&value));
    }

    proptest! {
        #[test]
        fn canonical_trees_serialize_to_their_canonical_bytes(value in arb_json()) {
            let tree = canonical_value(&value);
            prop_assert_eq!(serde_json::to_vec(&tree).unwrap(), canonical_bytes(&value));
        }

        #[test]
        fn spellings_of_one_value_canonicalize_together((plain, scaled) in arb_number_spelling()) {
            prop_assert_eq!(canon(&plain), canon(&scaled));
        }

        #[test]
        fn exponent_shifts_are_exact_at_any_size(
            mantissa in 1u64..1_000_000,
            exponent in proptest::collection::vec(0u8..10, 1..60),
            shift in 0usize..30,
        ) {
            let exponent: String = exponent.iter().map(|d| char::from(b'0' + d)).collect();
            let plain = format!("{mantissa}e{exponent}");
            let shifted = format!("{mantissa}{}e{exponent}", "0".repeat(shift));
            let unshifted = BigInteger::parse(&exponent).unwrap().plus(i128::try_from(shift).unwrap());
            prop_assert_eq!(
                canonical_decimal(&shifted),
                canonical_decimal(&format!("{mantissa}e{unshifted}"))
            );
            prop_assert!(canonical_decimal(&plain).is_some());
        }

        #[test]
        fn big_integer_addition_agrees_with_i128(a in -10i128.pow(30)..10i128.pow(30), b in -10i128.pow(30)..10i128.pow(30)) {
            let sum = BigInteger::parse(&a.to_string()).unwrap().plus(b);
            prop_assert_eq!(sum.to_i128(), Some(a + b));
            prop_assert_eq!(sum.to_string(), (a + b).to_string());
        }

        #[test]
        fn distinct_integers_never_collide(a in any::<i128>(), b in any::<i128>()) {
            prop_assume!(a != b);
            prop_assert_ne!(canon(&a.to_string()), canon(&b.to_string()));
        }

        #[test]
        fn canonical_bytes_are_valid_json_and_a_fixed_point(value in arb_json()) {
            let bytes = canonical_bytes(&value);
            prop_assert!(!bytes.contains(&b'\n'));
            let reparsed: Value = serde_json::from_slice(&bytes).unwrap();
            prop_assert_eq!(canonical_bytes(&reparsed), bytes);
        }

        #[test]
        fn key_insertion_order_never_changes_the_digest(
            entries in proptest::collection::btree_map(any::<String>(), any::<i64>(), 0..8)
        ) {
            let forward: serde_json::Map<String, Value> =
                entries.iter().map(|(k, v)| (k.clone(), Value::from(*v))).collect();
            let backward: serde_json::Map<String, Value> =
                entries.iter().rev().map(|(k, v)| (k.clone(), Value::from(*v))).collect();
            prop_assert_eq!(
                Digest::of_value(&Value::Object(forward)),
                Digest::of_value(&Value::Object(backward))
            );
        }
    }
}
