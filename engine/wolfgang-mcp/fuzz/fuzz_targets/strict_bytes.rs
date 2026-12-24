#![cfg_attr(fuzzing, no_main)]

//! Raw-bytes fuzzing of `strict::parse`, the firewall's JSON admission, against serde_json
//! (`arbitrary_precision`), against itself under other limits, and through the canonical
//! encoder for every tree it admits.
//!
//! `generous` is depth `MAX_DEPTH` with a node budget of `len + 1`, which never binds: a value
//! is read once at the top and once after each `[`, `,` or `:` byte consumed.
//!
//! Invariants asserted on every input:
//! * the depth ceiling holds whatever the caller asks: unbounded limits give the generous
//!   verdict exactly;
//! * an admitted tree is exactly what serde_json reads, within serde_json's 127 levels;
//! * a `Malformed` refusal is text serde_json cannot read either; when serde_json reads the
//!   text, strict refuses only a duplicate key, a reserved key, or a number out of range, and
//!   an out-of-range refusal names a number whose canonical exponent has more than nine digits;
//!   no admitted number has one;
//! * limits are monotone and tight: a tree of `n` values and container depth `d` is admitted
//!   at `(d, n)`, refused `TooManyNodes` at `(d, n - 1)` and `TooDeep` at `(d - 1, n)`, and
//!   under other limits refused for exactly the limit that binds; a text refused under
//!   generous limits stays refused under tighter ones;
//! * canonical bytes of an admitted tree hold no byte below 0x20, add at most 36 bytes a
//!   number to the text, are idempotent, equal the serde_json serialization of
//!   `canonical_value`, read back through serde_json as `canonical_value`, and are re-admitted
//!   by strict as `canonical_value`;
//! * a digest's text parses back to it, and an admitted string parses as a digest exactly
//!   when it is `sha256:` and 64 lowercase hex digits, then displays as itself.

use serde_json::{Number, Value};
use wolfgang_mcp::canon::{Digest, canonical_bytes, canonical_number, canonical_value};
use wolfgang_mcp::strict::{self, JsonLimits, MAX_DEPTH, MAX_EXPONENT_DIGITS, StrictError};

/// serde_json's recursion limit refuses the 128th nested container.
const SERDE_DEPTH: usize = 127;
/// Most bytes a number's canonical spelling adds to its spelling: `1e39` (4 bytes) becomes 40
/// digits.
const NUMBER_GROWTH: usize = 36;

fn limits(max_depth: usize, max_nodes: usize) -> JsonLimits {
    JsonLimits {
        max_depth,
        max_nodes,
    }
}

/// Container nesting, the least `max_depth` that admits the tree; scalars are never checked.
fn depth(value: &Value) -> usize {
    match value {
        Value::Array(items) => 1 + items.iter().map(depth).max().unwrap_or(0),
        Value::Object(map) => 1 + map.values().map(depth).max().unwrap_or(0),
        _ => 0,
    }
}

/// Values, containers included and keys not: the least `max_nodes` that admits the tree.
fn nodes(value: &Value) -> usize {
    1 + match value {
        Value::Array(items) => items.iter().map(nodes).sum(),
        Value::Object(map) => map.values().map(nodes).sum(),
        _ => 0,
    }
}

fn numbers(value: &Value) -> usize {
    match value {
        Value::Number(_) => 1,
        Value::Array(items) => items.iter().map(numbers).sum(),
        Value::Object(map) => map.values().map(numbers).sum(),
        _ => 0,
    }
}

/// Whether `number`'s canonical exponent has more than nine digits.
fn long_exponent(number: &Number) -> bool {
    canonical_number(number)
        .split_once('e')
        .is_some_and(|(_, exponent)| {
            exponent.trim_start_matches(['+', '-']).len() > MAX_EXPONENT_DIGITS
        })
}

/// Whether a tree holds a number whose canonical exponent has more than nine digits.
fn long_exponent_in_tree(value: &Value) -> bool {
    match value {
        Value::Number(number) => long_exponent(number),
        Value::Array(items) => items.iter().any(long_exponent_in_tree),
        Value::Object(map) => map.values().any(long_exponent_in_tree),
        _ => false,
    }
}

/// Whether the text spells, outside strings, a number whose canonical exponent has more than
/// nine digits. Read from the text, since serde_json keeps only the last of repeated keys.
fn long_exponent_in_text(bytes: &[u8]) -> bool {
    fn digits(bytes: &[u8], mut at: usize) -> usize {
        while bytes.get(at).is_some_and(u8::is_ascii_digit) {
            at += 1;
        }
        at
    }
    let (mut at, mut quoted) = (0, false);
    while let Some(&b) = bytes.get(at) {
        match (quoted, b) {
            (true, b'\\') => at += 2,
            (_, b'"') => {
                quoted = !quoted;
                at += 1;
            }
            (false, b'-' | b'0'..=b'9') => {
                let mut end = digits(bytes, at + usize::from(b == b'-'));
                if bytes.get(end) == Some(&b'.') {
                    end = digits(bytes, end + 1);
                }
                if matches!(bytes.get(end), Some(b'e' | b'E')) {
                    end += 1 + usize::from(matches!(bytes.get(end + 1), Some(b'+' | b'-')));
                    end = digits(bytes, end);
                }
                let token = core::str::from_utf8(&bytes[at..end]).ok();
                if token
                    .and_then(|t| t.parse::<Number>().ok())
                    .is_some_and(|n| long_exponent(&n))
                {
                    return true;
                }
                at = end;
            }
            _ => at += 1,
        }
    }
    false
}

fn is_digest_text(text: &str) -> bool {
    text.strip_prefix("sha256:").is_some_and(|hex| {
        hex.len() == 64 && hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
    })
}

/// Every string in the tree, keys included.
fn texts<'v>(value: &'v Value, out: &mut Vec<&'v str>) {
    match value {
        Value::String(text) => out.push(text.as_str()),
        Value::Array(items) => items.iter().for_each(|item| texts(item, out)),
        Value::Object(map) => {
            for (key, item) in map {
                out.push(key.as_str());
                texts(item, out);
            }
        }
        _ => {}
    }
}

fn refused(data: &[u8], error: StrictError, theirs: serde_json::Result<Value>, probe: JsonLimits) {
    assert!(
        strict::parse(data, probe).is_err(),
        "a text refused under generous limits stays refused under tighter ones"
    );
    assert_ne!(
        error,
        StrictError::TooManyNodes,
        "a node budget of len + 1 never binds"
    );
    if error == StrictError::NumberOutOfRange {
        assert!(
            long_exponent_in_text(data),
            "an out-of-range refusal names a number whose canonical exponent has more than nine digits"
        );
    }
    if error == StrictError::Malformed {
        assert!(
            theirs.is_err(),
            "strict refuses as malformed only text serde_json cannot read either"
        );
    }
    if theirs.is_ok() {
        assert!(
            matches!(
                error,
                StrictError::DuplicateKey
                    | StrictError::ReservedKey
                    | StrictError::NumberOutOfRange
            ),
            "when serde_json reads the text, strict refuses only a duplicate key, a reserved key, or a number out of range, not {error:?}"
        );
    }
}

fn admitted(data: &[u8], value: &Value, theirs: serde_json::Result<Value>, probe: JsonLimits) {
    let (d, n) = (depth(value), nodes(value));
    assert_eq!(
        strict::parse(data, limits(d, n)).as_ref(),
        Ok(value),
        "a text is admitted under exactly its own depth and node count"
    );
    assert_eq!(
        strict::parse(data, limits(d, n - 1)),
        Err(StrictError::TooManyNodes),
        "one value less in the budget refuses the text for its size"
    );
    if d > 0 {
        assert_eq!(
            strict::parse(data, limits(d - 1, n)),
            Err(StrictError::TooDeep),
            "one level less refuses the text for its depth"
        );
    }
    let tight = strict::parse(data, probe);
    match (probe.max_depth >= d, probe.max_nodes >= n) {
        (true, true) => assert_eq!(
            tight.as_ref(),
            Ok(value),
            "limits at or above a text's own admit the same tree"
        ),
        (true, false) => assert_eq!(
            tight,
            Err(StrictError::TooManyNodes),
            "only the node budget binds"
        ),
        (false, true) => assert_eq!(
            tight,
            Err(StrictError::TooDeep),
            "only the depth limit binds"
        ),
        (false, false) => assert!(
            matches!(tight, Err(StrictError::TooDeep | StrictError::TooManyNodes)),
            "below both limits the refusal names one of them"
        ),
    }
    if d <= SERDE_DEPTH {
        match theirs {
            Ok(theirs) => assert_eq!(
                &theirs, value,
                "serde_json reads an admitted text as the same tree"
            ),
            Err(error) => {
                panic!("serde_json reads every text strict admits within its depth limit: {error}")
            }
        }
    }

    assert!(
        !long_exponent_in_tree(value),
        "no admitted number has a canonical exponent of more than nine digits"
    );
    let bytes = canonical_bytes(value);
    let tree = canonical_value(value);
    assert!(
        bytes.iter().all(|&byte| byte >= 0x20),
        "canonical bytes are compact and escape every control byte"
    );
    assert!(
        bytes.len() <= data.len() + NUMBER_GROWTH * numbers(value),
        "canonical bytes outgrow the text by at most 36 bytes a number"
    );
    assert_eq!(
        canonical_bytes(&tree),
        bytes,
        "canonicalization is idempotent"
    );
    assert_eq!(
        serde_json::to_vec(&tree).expect("a tree serializes"),
        bytes,
        "the canonical tree serializes to exactly the canonical bytes"
    );
    if d <= SERDE_DEPTH {
        assert_eq!(
            serde_json::from_slice::<Value>(&bytes).ok().as_ref(),
            Some(&tree),
            "serde_json reads canonical bytes back as the canonical tree"
        );
    }
    let readmitted = strict::parse(&bytes, limits(MAX_DEPTH, bytes.len() + 1));
    assert_eq!(
        readmitted,
        Ok(tree),
        "strict re-admits canonical bytes as the canonical tree"
    );

    let digest = Digest::of_value(value);
    assert_eq!(
        digest.to_string().parse::<Digest>(),
        Ok(digest),
        "a digest's text parses back to it"
    );
    let mut strings = Vec::new();
    texts(value, &mut strings);
    for text in strings {
        let parsed = text.parse::<Digest>();
        assert_eq!(
            parsed.is_ok(),
            is_digest_text(text),
            "a string is a digest exactly when it is sha256: and 64 lowercase hex digits"
        );
        if let Ok(parsed) = parsed {
            assert_eq!(
                parsed.to_string(),
                text,
                "a parsed digest displays as its own text"
            );
        }
    }
}

pub fn oracle(data: &[u8]) {
    let generous = limits(MAX_DEPTH, data.len() + 1);
    let verdict = strict::parse(data, generous);
    assert_eq!(
        strict::parse(data, limits(usize::MAX, usize::MAX)),
        verdict,
        "the depth ceiling holds whatever the caller asks"
    );
    let theirs = serde_json::from_slice::<Value>(data);
    // Tighter limits that move with the input.
    let probe = limits(data.len() % 9, data.len() / 4);
    match verdict {
        Ok(value) => admitted(data, &value, theirs, probe),
        Err(error) => refused(data, error, theirs, probe),
    }
}

#[cfg(fuzzing)]
libfuzzer_sys::fuzz_target!(|data: &[u8]| oracle(data));
