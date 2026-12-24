#![cfg_attr(fuzzing, no_main)]

//! The receipt log's torn-tail grammar: `could_start_record` and the scanners under it,
//! `string_length` and `number_length`, against serde_json (the log's writer and reader) and
//! against records serialized as the writer serializes them.
//!
//! Invariants asserted:
//! - Soundness: a tail `could_start_record` accepts is the start of JSON serde_json reads: it
//!   parses whole, or fails only for want of input (`is_eof`), with strings decoded as UTF-8
//!   as the reader decodes them. A container nested past serde_json's recursion limit is read
//!   apart, standing as `0` in the container around it.
//! - Accepted tails are prefix-closed and compact: every prefix is accepted too, and no `\n`,
//!   `\r`, or `\t` byte appears.
//! - Completeness: every prefix of a record serialized as `ReceiptLog::append` serializes one
//!   is accepted, and no byte may follow a whole record.
//! - Past 1024 bytes, "every prefix" means a spread of prefixes and the last 64.
//! - The scanners agree with serde_json at each of the first 16 quotes and numerals of the
//!   input. `string_length` takes only the escapes the writer emits (`\u00` and lowercase hex
//!   below `20` among the `\u` forms, except the five it writes as `\b \t \n \f \r`): a
//!   length spans a whole string serde_json reads with no other escape, and is open without
//!   its closing quote; `None` is a string serde_json runs out of input inside; a refusal is
//!   one serde_json refuses or one with an escape the writer never emits (`\/`, a surrogate,
//!   uppercase hex). `number_length`: a length spans a whole number serde_json reads and is
//!   open with nothing after it; `None` is a number serde_json reads or runs out of input
//!   inside; a refusal is a syntax error to serde_json.
//!
//! Every input feeds both legs: its raw bytes are the tail, and the same bytes drive a
//! structured receipt for the completeness leg.

use core::fmt;

use arbitrary::Unstructured;
use serde::de::{self, Deserialize, Deserializer, MapAccess, SeqAccess, Visitor};
use serde_json::{Map, Number, Value, json};
use wolfgang_mcp::{
    canon::Digest,
    fuzz_harness::runtime::{could_start_record, number_length, string_length},
};

/// Containers serde_json reads nested, at most: past this its recursion limit refuses.
const MAX_NESTING: usize = 127;
/// Scanner starts checked per input, per scanner.
const MAX_STARTS: usize = 16;

/// Any JSON value, read with every string and key decoded as UTF-8.
struct Strict;

impl<'de> Deserialize<'de> for Strict {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        deserializer.deserialize_any(StrictVisitor)
    }
}

struct StrictVisitor;

impl<'de> Visitor<'de> for StrictVisitor {
    type Value = Strict;

    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("a JSON value")
    }

    fn visit_bool<E: de::Error>(self, _: bool) -> Result<Strict, E> {
        Ok(Strict)
    }

    fn visit_i64<E: de::Error>(self, _: i64) -> Result<Strict, E> {
        Ok(Strict)
    }

    fn visit_u64<E: de::Error>(self, _: u64) -> Result<Strict, E> {
        Ok(Strict)
    }

    fn visit_f64<E: de::Error>(self, _: f64) -> Result<Strict, E> {
        Ok(Strict)
    }

    fn visit_str<E: de::Error>(self, _: &str) -> Result<Strict, E> {
        Ok(Strict)
    }

    fn visit_unit<E: de::Error>(self) -> Result<Strict, E> {
        Ok(Strict)
    }

    fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Strict, A::Error> {
        while seq.next_element::<Strict>()?.is_some() {}
        Ok(Strict)
    }

    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Strict, A::Error> {
        while map.next_key::<String>()?.is_some() {
            map.next_value::<Strict>()?;
        }
        Ok(Strict)
    }
}

fn serde_reads<'a, T: Deserialize<'a>>(bytes: &'a [u8]) -> Result<(), serde_json::Error> {
    serde_json::from_slice::<T>(bytes).map(drop)
}

/// `tail` cut where it nests past `MAX_NESTING`: each container opened that deep is a piece of
/// its own and stands as `0` in the piece around it. Brackets count only outside strings, so
/// every piece of the start of a JSON value is the start of one nesting at most `MAX_NESTING`.
fn pieces(tail: &[u8]) -> Vec<Vec<u8>> {
    let mut done = Vec::new();
    // Pieces still open, innermost last, each with its depth.
    let mut open: Vec<(Vec<u8>, usize)> = vec![(Vec::new(), 0)];
    let (mut quoted, mut escaped) = (false, false);
    for &b in tail {
        let deep = open.last().is_some_and(|&(_, depth)| depth == MAX_NESTING);
        if !quoted && deep && matches!(b, b'{' | b'[') {
            if let Some((piece, _)) = open.last_mut() {
                piece.push(b'0');
            }
            open.push((Vec::new(), 0));
        }
        let (piece, depth) = open.last_mut().expect("the outermost piece stays open");
        piece.push(b);
        if quoted {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == b'"' {
                quoted = false;
            }
            continue;
        }
        match b {
            b'"' => quoted = true,
            b'{' | b'[' => *depth += 1,
            b'}' | b']' => {
                *depth = depth.saturating_sub(1);
                if *depth == 0 && open.len() > 1 {
                    done.extend(open.pop().map(|(piece, _)| piece));
                }
            }
            _ => {}
        }
    }
    done.extend(open.into_iter().map(|(piece, _)| piece));
    done
}

/// Prefix lengths worth checking: all of a short input, else a spread and the last 64.
fn prefix_lengths(len: usize) -> impl Iterator<Item = usize> {
    let stride = if len <= 1024 { 1 } else { len / 128 };
    (0..=len).filter(move |&k| k % stride == 0 || len - k <= 64)
}

/// Whether the string at `bytes[0] == b'"'` holds, before its closing quote, an escape the
/// writer never emits. An escape cut off by the end of `bytes` counts only once it has strayed.
fn foreign_escape(bytes: &[u8]) -> bool {
    let mut i = 1;
    while let Some(&b) = bytes.get(i) {
        match b {
            b'"' => return false,
            b'\\' => match bytes.get(i + 1) {
                None => return false,
                Some(b'"' | b'\\' | b'b' | b'f' | b'n' | b'r' | b't') => i += 2,
                Some(b'u') => {
                    let digits = &bytes[(i + 2).min(bytes.len())..(i + 6).min(bytes.len())];
                    let written =
                        digits.iter().enumerate().all(|(at, &d)| match at {
                            0 | 1 => d == b'0',
                            2 => matches!(d, b'0' | b'1'),
                            _ => matches!(d, b'0'..=b'9' | b'a'..=b'f'),
                        }) && !matches!(digits, [_, _, b'0', b'8' | b'9' | b'a' | b'c' | b'd']);
                    if !written {
                        return true;
                    }
                    i += 6;
                }
                Some(_) => return true,
            },
            _ => i += 1,
        }
    }
    false
}

fn strings(bytes: &[u8]) {
    let length = string_length(bytes);
    if let Some(Ok(n)) = length {
        assert!(
            n >= 2 && n <= bytes.len() && bytes[n - 1] == b'"',
            "a string length ends on the closing quote"
        );
        assert_eq!(
            string_length(&bytes[..n - 1]),
            None,
            "a closed string cut before its closing quote is open"
        );
    }
    let foreign = foreign_escape(bytes);
    match length {
        Some(Ok(n)) => {
            assert!(
                !foreign,
                "a string string_length closes holds only the writer's escapes"
            );
            if let Err(e) = serde_reads::<String>(&bytes[..n]) {
                panic!("a string string_length closes is one serde_json reads, not: {e}");
            }
        }
        None => match serde_reads::<String>(bytes) {
            _ if foreign => {
                panic!("a string with an escape the writer never emits is refused, not open")
            }
            Ok(()) => panic!("serde_json read a whole string where string_length saw an open one"),
            Err(e) => assert!(
                e.is_eof(),
                "a string string_length calls open is one serde_json runs out of input inside, not: {e}"
            ),
        },
        Some(Err(())) => assert!(
            foreign || serde_reads::<String>(bytes).is_err(),
            "a string string_length refuses is one serde_json refuses or one the writer never wrote"
        ),
    }
}

fn numbers(bytes: &[u8]) {
    match number_length(bytes) {
        Some(Ok(n)) => {
            assert!(
                n >= 1 && n < bytes.len(),
                "a number length stops on the byte that ends the number"
            );
            if let Err(e) = serde_reads::<Number>(&bytes[..n]) {
                panic!("a number number_length ends is one serde_json reads, not: {e}");
            }
            assert_eq!(
                number_length(&bytes[..n]),
                None,
                "a whole number with nothing after it is open"
            );
        }
        None => {
            if let Err(e) = serde_reads::<Number>(bytes) {
                assert!(
                    e.is_eof(),
                    "a number number_length calls open is one serde_json reads or runs out of input inside, not: {e}"
                );
            }
        }
        Some(Err(())) => match serde_reads::<Number>(bytes) {
            Ok(()) => panic!("serde_json read a number number_length refuses"),
            Err(e) => assert!(
                !e.is_eof(),
                "a number number_length refuses is a syntax error to serde_json, not: {e}"
            ),
        },
    }
}

fn tail(bytes: &[u8]) {
    if could_start_record(bytes) {
        assert!(
            !bytes.iter().any(|&b| matches!(b, b'\n' | b'\r' | b'\t')),
            "an accepted tail is compact: no newline, carriage return, or tab"
        );
        for k in prefix_lengths(bytes.len()) {
            assert!(
                could_start_record(&bytes[..k]),
                "every prefix of an accepted tail is accepted (length {k})"
            );
        }
        for piece in pieces(bytes) {
            if let Err(e) = serde_reads::<Strict>(&piece) {
                assert!(
                    e.is_eof(),
                    "an accepted tail is JSON serde_json reads or runs out of input inside, not: {e}"
                );
            }
        }
    }
    let (mut quotes, mut numerals) = (0, 0);
    for (i, &b) in bytes.iter().enumerate() {
        if b == b'"' && quotes < MAX_STARTS {
            quotes += 1;
            strings(&bytes[i..]);
        }
        if (b == b'-' || b.is_ascii_digit()) && numerals < MAX_STARTS {
            numerals += 1;
            numbers(&bytes[i..]);
        }
    }
}

fn value(u: &mut Unstructured<'_>, depth: u32) -> arbitrary::Result<Value> {
    let kinds = if depth == 0 { 4 } else { 6 };
    Ok(match u.choose_index(kinds)? {
        0 => Value::Null,
        1 => Value::Bool(u.arbitrary()?),
        2 => Value::Number(number(u)?),
        3 => Value::String(u.arbitrary()?),
        4 => {
            let mut items = Vec::new();
            for _ in 0..u.int_in_range(0..=4u8)? {
                items.push(value(u, depth - 1)?);
            }
            Value::Array(items)
        }
        _ => Value::Object(object(u, depth - 1)?),
    })
}

fn object(u: &mut Unstructured<'_>, depth: u32) -> arbitrary::Result<Map<String, Value>> {
    let mut map = Map::new();
    for _ in 0..u.int_in_range(0..=4u8)? {
        let key: String = u.arbitrary()?;
        let item = value(u, depth)?;
        map.insert(key, item);
    }
    Ok(map)
}

fn number(u: &mut Unstructured<'_>) -> arbitrary::Result<Number> {
    Ok(match u.choose_index(4)? {
        0 => Number::from(u.arbitrary::<i64>()?),
        1 => Number::from(u.arbitrary::<u64>()?),
        2 => Number::from_f64(u.arbitrary()?).unwrap_or_else(|| Number::from(0u8)),
        _ => {
            // Any spelling the grammar allows, kept by `arbitrary_precision`.
            let mut text = String::new();
            if u.arbitrary()? {
                text.push('-');
            }
            digits(u, &mut text)?;
            if u.arbitrary()? {
                text.push('.');
                digits(u, &mut text)?;
            }
            if u.arbitrary()? {
                text.push(*u.choose(&['e', 'E'])?);
                text.push_str(u.choose(&["", "+", "-"])?);
                digits(u, &mut text)?;
            }
            text.parse().unwrap_or_else(|_| Number::from(0u8))
        }
    })
}

fn digits(u: &mut Unstructured<'_>, text: &mut String) -> arbitrary::Result<()> {
    for _ in 0..u.int_in_range(1..=24u8)? {
        text.push(char::from(b'0' + u.int_in_range(0..=9u8)?));
    }
    Ok(())
}

fn record(data: &[u8]) {
    let mut u = Unstructured::new(data);
    let Ok(seed) = u.arbitrary::<[u8; 32]>() else {
        return;
    };
    let hex: String = seed.iter().map(|b| format!("{b:02x}")).collect();
    let chain: Digest = format!("sha256:{hex}")
        .parse()
        .expect("64 lowercase hex digits are a digest");
    let Ok(receipt) = object(&mut u, 3) else {
        return;
    };
    // Built and serialized as `ReceiptLog::append` builds and serializes a record.
    let line = json!({ "chain": chain.to_string(), "receipt": receipt });
    let bytes = serde_json::to_vec(&line).expect("a JSON value serializes");
    for k in prefix_lengths(bytes.len()) {
        assert!(
            could_start_record(&bytes[..k]),
            "every prefix of a written record could be a torn tail (length {k} of {})",
            bytes.len()
        );
    }
    let mut longer = bytes;
    longer.push(data.last().copied().unwrap_or(b'}'));
    assert!(
        !could_start_record(&longer),
        "no byte may follow a whole record"
    );
}

pub fn oracle(data: &[u8]) {
    tail(data);
    record(data);
}

#[cfg(fuzzing)]
libfuzzer_sys::fuzz_target!(|data: &[u8]| oracle(data));
