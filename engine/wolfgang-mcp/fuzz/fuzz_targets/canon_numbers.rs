#![cfg_attr(fuzzing, no_main)]

//! Fuzzing of `canon::canonical_number`, the exact decimal normalizer under canonical bytes,
//! digests, and the payment-card check on bare numbers. serde_json's `Number` (with
//! `arbitrary_precision`) bounds no exponent, so this reaches exponent lengths strict
//! admission never passes on.
//!
//! The first byte picks the arm:
//! * `-` or a digit: the bytes are a number spelling, normalized by a reference that shares
//!   no arithmetic with the crate (`i128` up to 30 digits, past that the last 20 digits with
//!   one carry or borrow); agreement also means serde_json's respelling kept the value;
//! * anything else: a value `+-T * 10^P` built normalized (`T` without leading or trailing
//!   zeros, `|P|` up to 80 digits) and spelled with padding zeros, a moved decimal point, and
//!   a compensated, zero-padded exponent.
//!
//! Invariants asserted on every number serde_json reads:
//! * the canonical spelling is exactly the reference: `0` for zero, else the sign and `T`
//!   followed by `P` zeros when `0 < P <= 40 - len(T)`, by nothing when `P = 0`, and by `e+P`
//!   or `e-|P|` otherwise;
//! * it is at most 24 bytes longer than the spelling, or at most 41 bytes;
//! * serde_json keeps it verbatim, it is a fixed point, and `canonical_bytes` and
//!   `canonical_value` of the bare number agree with it;
//! * `strict::parse` admits the spelling exactly when the number is zero or its power of ten
//!   has at most nine digits, whatever the spelling, and then builds the number serde_json
//!   reads.

use std::iter::repeat_n;

use arbitrary::Unstructured;
use serde_json::{Number, Value};
use wolfgang_mcp::canon::{canonical_bytes, canonical_number, canonical_value};
use wolfgang_mcp::strict::{self, JsonLimits, MAX_EXPONENT_DIGITS, StrictError};

fn increment(digits: &str) -> String {
    let mut out: Vec<u8> = digits.bytes().collect();
    for digit in out.iter_mut().rev() {
        if *digit == b'9' {
            *digit = b'0';
        } else {
            *digit += 1;
            return String::from_utf8(out).expect("ASCII digits");
        }
    }
    out.insert(0, b'1');
    String::from_utf8(out).expect("ASCII digits")
}

/// `digits - 1` for positive `digits`, without leading zeros.
fn decrement(digits: &str) -> String {
    let mut out: Vec<u8> = digits.bytes().collect();
    for digit in out.iter_mut().rev() {
        if *digit == b'0' {
            *digit = b'9';
        } else {
            *digit -= 1;
            break;
        }
    }
    String::from_utf8(out)
        .expect("ASCII digits")
        .trim_start_matches('0')
        .to_string()
}

/// `value + delta` for a signed decimal of any length (`magnitude` without leading zeros,
/// empty for zero). Up to 30 digits in `i128`; past that `delta` cannot reach the sign, so
/// only the last 20 digits move, with at most one carry or borrow into the rest.
fn add_small(negative: bool, magnitude: &str, delta: i64) -> (bool, String) {
    if magnitude.len() <= 30 {
        let sign = if negative { -1 } else { 1 };
        let value = magnitude.parse::<i128>().unwrap_or(0) * sign + i128::from(delta);
        let text = if value == 0 {
            String::new()
        } else {
            value.unsigned_abs().to_string()
        };
        return (value < 0, text);
    }
    const BASE: i128 = 10_i128.pow(20);
    let (high, low) = magnitude.split_at(magnitude.len() - 20);
    let step = if negative {
        -i128::from(delta)
    } else {
        i128::from(delta)
    };
    let mut low = low.parse::<i128>().expect("twenty digits") + step;
    let high = if low >= BASE {
        low -= BASE;
        increment(high)
    } else if low < 0 {
        low += BASE;
        decrement(high)
    } else {
        high.to_string()
    };
    (negative, format!("{high}{low:020}"))
}

/// The canonical spelling of `+-digits * 10^power` (`digits` without leading or trailing
/// zeros, empty for zero; `power` a magnitude without leading zeros, empty for zero).
fn reference(negative: bool, digits: &str, power_negative: bool, power: &str) -> String {
    if digits.is_empty() {
        return "0".into();
    }
    let mut out = String::new();
    if negative {
        out.push('-');
    }
    out.push_str(digits);
    if power.is_empty() {
        return out;
    }
    let zeros = if power_negative {
        None
    } else {
        power
            .parse::<usize>()
            .ok()
            .filter(|&zeros| zeros <= 40 && digits.len() <= 40 - zeros)
    };
    match zeros {
        Some(zeros) => out.extend(repeat_n('0', zeros)),
        None => {
            out.push('e');
            out.push(if power_negative { '-' } else { '+' });
            out.push_str(power);
        }
    }
    out
}

/// Reference normalization of a JSON number spelling: `(negative, T, P negative, |P|)`.
fn normalize(text: &str) -> (bool, String, bool, String) {
    let (negative, unsigned) = match text.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, text),
    };
    let (mantissa, exponent) = unsigned.split_once(['e', 'E']).unwrap_or((unsigned, "0"));
    let (whole, fraction) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let (exponent_negative, exponent) = match exponent.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, exponent.strip_prefix('+').unwrap_or(exponent)),
    };
    let joined = format!("{whole}{fraction}");
    let significant = joined.trim_start_matches('0');
    let digits = significant.trim_end_matches('0');
    let magnitude = exponent.trim_start_matches('0');
    let shift = i64::try_from(significant.len() - digits.len()).unwrap()
        - i64::try_from(fraction.len()).unwrap();
    let (power_negative, power) =
        add_small(exponent_negative && !magnitude.is_empty(), magnitude, shift);
    (negative, digits.to_string(), power_negative, power)
}

/// Whether strict admits `+-digits * 10^power`: zero, or a power of at most nine digits.
fn admissible(digits: &str, power: &str) -> bool {
    digits.is_empty() || power.len() <= MAX_EXPONENT_DIGITS
}

fn check(text: &str, number: &Number, expected: &str, admissible: bool) {
    let canonical = canonical_number(number);
    assert_eq!(
        canonical, expected,
        "the canonical spelling is the sign, the significant digits, and the exact power of ten (spelling {text})"
    );
    assert!(
        canonical.len() <= (text.len() + 24).max(41),
        "a canonical spelling is at most 24 bytes longer than its spelling, or at most 41"
    );
    let reread: Number = canonical
        .parse()
        .expect("a canonical spelling is JSON number grammar");
    assert_eq!(
        reread.to_string(),
        canonical,
        "serde_json keeps a canonical spelling verbatim"
    );
    assert_eq!(
        canonical_number(&reread),
        canonical,
        "a canonical spelling is a fixed point"
    );
    let value = Value::Number(number.clone());
    assert_eq!(
        canonical_bytes(&value),
        canonical.as_bytes(),
        "a bare number's canonical bytes are its canonical spelling"
    );
    assert_eq!(
        canonical_value(&value),
        Value::Number(reread),
        "a bare number's canonical tree holds its canonical spelling"
    );
    match strict::parse(text.as_bytes(), JsonLimits::DEFAULT) {
        Ok(admitted) => {
            assert!(
                admissible,
                "strict refuses every nonzero power of more than nine digits"
            );
            assert_eq!(admitted, value, "strict builds the number serde_json reads");
        }
        Err(error) => {
            assert!(
                !admissible,
                "strict refuses a number only for its power, not {error:?}"
            );
            assert_eq!(
                error,
                StrictError::NumberOutOfRange,
                "a large power is refused as out of range"
            );
        }
    }
}

fn spelled(data: &[u8]) {
    let Ok(text) = core::str::from_utf8(data) else {
        return;
    };
    let Ok(number) = text.parse::<Number>() else {
        return;
    };
    let (negative, digits, power_negative, power) = normalize(text);
    let admit = admissible(&digits, &power);
    check(
        text,
        &number,
        &reference(negative, &digits, power_negative, &power),
        admit,
    );
}

/// Up to `max` digits, the first nonzero: a magnitude without leading zeros (empty is zero).
fn magnitude(u: &mut Unstructured, max: usize) -> arbitrary::Result<String> {
    let mut out = String::new();
    for at in 0..u.int_in_range(0..=max)? {
        out.push(char::from(b'0' + u.int_in_range(u8::from(at == 0)..=9)?));
    }
    Ok(out)
}

fn model(u: &mut Unstructured) -> arbitrary::Result<()> {
    let negative: bool = u.arbitrary()?;
    let significant = magnitude(u, 48)?;
    let digits = significant.trim_end_matches('0');
    let power_cap = if u.arbitrary::<bool>()? { 2 } else { 80 };
    let power = magnitude(u, power_cap)?;
    let power_negative = u.arbitrary::<bool>()? && !power.is_empty();
    let mut text = String::new();
    if negative {
        text.push('-');
    }
    // How far the spelled exponent sits from `power`.
    let shift = if digits.is_empty() {
        text.push('0');
        let zeros = u.int_in_range(0..=2_usize)?;
        if zeros > 0 {
            text.push('.');
            text.extend(repeat_n('0', zeros));
        }
        0
    } else {
        let padding = u.int_in_range(0..=3_usize)?;
        let padded = format!("{digits}{}", "0".repeat(padding));
        let fraction = u.int_in_range(0..=padded.len() + 2)?;
        if fraction < padded.len() {
            let (whole, part) = padded.split_at(padded.len() - fraction);
            text.push_str(whole);
            if !part.is_empty() {
                text.push('.');
                text.push_str(part);
            }
        } else {
            text.push_str("0.");
            text.extend(repeat_n('0', fraction - padded.len()));
            text.push_str(&padded);
        }
        // padded * 10^-fraction * 10^exponent == digits * 10^power
        i64::try_from(fraction).unwrap() - i64::try_from(padding).unwrap()
    };
    let (exponent_negative, exponent) = add_small(power_negative, &power, shift);
    if !exponent.is_empty() || u.arbitrary::<bool>()? {
        text.push(if u.arbitrary::<bool>()? { 'E' } else { 'e' });
        if exponent_negative {
            text.push('-');
        } else if u.arbitrary::<bool>()? {
            text.push('+');
        }
        text.extend(repeat_n('0', u.int_in_range(0..=2_usize)?));
        text.push_str(if exponent.is_empty() {
            "0"
        } else {
            exponent.as_str()
        });
    }
    let number: Number = text
        .parse()
        .expect("every spelling of the model is JSON number grammar");
    let admit = admissible(digits, &power);
    check(
        &text,
        &number,
        &reference(negative, digits, power_negative, &power),
        admit,
    );
    Ok(())
}

pub fn oracle(data: &[u8]) {
    match data.first() {
        Some(b'-' | b'0'..=b'9') => spelled(data),
        Some(_) => {
            let _ = model(&mut Unstructured::new(&data[1..]));
        }
        None => {}
    }
}

#[cfg(fuzzing)]
libfuzzer_sys::fuzz_target!(|data: &[u8]| oracle(data));
