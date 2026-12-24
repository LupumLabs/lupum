#![cfg_attr(fuzzing, no_main)]

//! Fuzz target for the lexers salvage reads names and ids with: `decode_string`, `string_end`,
//! and `id_value`, private to `frame` and reached through the `cfg(fuzzing)` door
//! `wolfgang_mcp::fuzz_harness`, against strict admission and serde_json.
//!
//! Salvage promises to decode names and ids as admission would; these three functions are where
//! that promise is kept, so each is checked alone, over bytes no line would reach.
//!
//! The first byte picks the leg: a quoted string, an id after its name, or a generated value.
//!
//! Invariants asserted on every input:
//! * `string_end` finds the quote closing every string admission reads (only JSON whitespace
//!   follows it), and admission reads no string where `string_end` finds no closing quote;
//! * on the span `string_end` delimits, `decode_string` returns exactly what admission decodes,
//!   which is exactly what serde_json decodes, and `None` where they refuse;
//! * `id_value` equals a model built on admission alone: after whitespace and `:`, the first
//!   JSON value that `,`, `}`, whitespace, or the end of input follows, read as a string or as
//!   an integer within `i64`, where only a string may end the input;
//! * any string, escaped at random, decodes to itself and is recovered as a string id; any `i64`
//!   is recovered when a boundary byte follows it, and not at the end of the input.

use arbitrary::{Result, Unstructured};
use serde_json::Value;
use wolfgang_mcp::frame::RequestId;
use wolfgang_mcp::fuzz_harness::frame::{decode_string, id_value, string_end};
use wolfgang_mcp::strict::{self, JsonLimits, MAX_DEPTH};

/// Admission's grammar with its budgets opened, so only the grammar decides.
const OPEN: JsonLimits = JsonLimits {
    max_depth: MAX_DEPTH,
    max_nodes: usize::MAX,
};
/// The id model parses every candidate prefix, so its input is cut to keep it fast.
const MODEL_LIMIT: usize = 512;
/// Bytes that may follow an id token.
const BOUNDARY: &[u8] = b",} \t\r\n";

pub fn oracle(data: &[u8]) {
    let Some((&leg, rest)) = data.split_first() else {
        return;
    };
    match leg % 3 {
        0 => quoted(rest),
        1 => {
            let rest = &rest[..rest.len().min(MODEL_LIMIT)];
            assert_eq!(
                id_value(rest),
                id_model(rest),
                "id_value reads the id admission would"
            );
        }
        _ => {
            let _ = generated(&mut Unstructured::new(rest));
        }
    }
}

#[cfg(fuzzing)]
libfuzzer_sys::fuzz_target!(|data: &[u8]| oracle(data));

/// Checks `string_end` and `decode_string` on a quote followed by `rest`.
fn quoted(rest: &[u8]) {
    let mut bytes = Vec::with_capacity(rest.len() + 1);
    bytes.push(b'"');
    bytes.extend_from_slice(rest);
    let admitted = strict::parse(&bytes, OPEN);
    let Some(end) = string_end(&bytes, 0) else {
        assert!(
            admitted.is_err(),
            "admission reads no string where string_end finds no closing quote"
        );
        return;
    };
    assert_eq!(bytes[end], b'"', "string_end stops on a quote");
    if admitted.is_ok() {
        assert!(
            bytes[end + 1..]
                .iter()
                .all(|b| matches!(b, b' ' | b'\t' | b'\n' | b'\r')),
            "string_end finds the quote admission closes the string with"
        );
    }
    let span = &bytes[..=end];
    let decoded = match strict::parse(span, OPEN) {
        Ok(Value::String(text)) => Some(text),
        Ok(other) => panic!("a quoted span is a string, not {other:?}"),
        Err(_) => None,
    };
    assert_eq!(
        decode_string(span),
        decoded,
        "decode_string decodes a string as admission does"
    );
    assert_eq!(
        serde_json::from_slice::<String>(span).ok(),
        decoded,
        "admission decodes a string as serde_json does"
    );
}

/// The id after an `"id"` name, with strict admission as the only JSON authority.
fn id_model(rest: &[u8]) -> Option<RequestId> {
    let token = rest
        .trim_ascii_start()
        .strip_prefix(b":")?
        .trim_ascii_start();
    for end in 1..=token.len() {
        let follower = token.get(end);
        if !follower.is_none_or(|b| BOUNDARY.contains(b)) {
            continue;
        }
        let Ok(value) = strict::parse(&token[..end], OPEN) else {
            continue;
        };
        return match value {
            Value::String(text) => Some(RequestId::Text(text)),
            // An integer may have been cut short, so one must be followed by a boundary.
            Value::Number(number) if follower.is_some() => number.as_i64().map(RequestId::Integer),
            _ => None,
        };
    }
    None
}

/// Round trips of a generated string and integer.
fn generated(u: &mut Unstructured<'_>) -> Result<()> {
    let text: String = u.arbitrary()?;
    let spelled = spell(u, &text)?;
    assert_eq!(
        string_end(&spelled, 0),
        Some(spelled.len() - 1),
        "string_end finds the quote closing a well-formed string"
    );
    assert_eq!(
        decode_string(&spelled),
        Some(text.clone()),
        "any escaping decodes back to the string"
    );
    let frames: [(&[u8], &[u8]); 4] = [
        (b":", b""),
        (b" \t: ", b","),
        (b":", b"}"),
        (b"\n:\r", b" x"),
    ];
    for (before, after) in frames {
        let rest = [before, spelled.as_slice(), after].concat();
        assert_eq!(
            id_value(&rest),
            Some(RequestId::Text(text.clone())),
            "a string id is recovered whole"
        );
    }
    let n: i64 = u.arbitrary()?;
    for after in [",", "}", " ", "\t", "\r", "\n"] {
        assert_eq!(
            id_value(format!(":{n}{after}").as_bytes()),
            Some(RequestId::Integer(n)),
            "an integer id a boundary follows is recovered"
        );
    }
    assert_eq!(
        id_value(format!(":{n}").as_bytes()),
        None,
        "an integer at the end of the input may be cut short, so it is not recovered"
    );
    for after in [".0,", "e1,", "E+1}", "x"] {
        assert_eq!(
            id_value(format!(":{n}{after}").as_bytes()),
            None,
            "a number that is not an integer token reads as no id"
        );
    }
    Ok(())
}

/// Writes `text` as a JSON string, escaping each character at random where JSON allows.
fn spell(u: &mut Unstructured<'_>, text: &str) -> Result<Vec<u8>> {
    let mut out = vec![b'"'];
    for c in text.chars() {
        if c == '"' || c == '\\' || c < ' ' || u.ratio(1u8, 3)? {
            let short = match c {
                '"' => Some(b'"'),
                '\\' => Some(b'\\'),
                '/' => Some(b'/'),
                '\u{8}' => Some(b'b'),
                '\u{c}' => Some(b'f'),
                '\n' => Some(b'n'),
                '\r' => Some(b'r'),
                '\t' => Some(b't'),
                _ => None,
            };
            match short {
                Some(letter) if u.arbitrary()? => out.extend_from_slice(&[b'\\', letter]),
                _ => {
                    let upper: bool = u.arbitrary()?;
                    for unit in c.encode_utf16(&mut [0; 2]).iter() {
                        let escaped = if upper {
                            format!("\\u{unit:04X}")
                        } else {
                            format!("\\u{unit:04x}")
                        };
                        out.extend_from_slice(escaped.as_bytes());
                    }
                }
            }
        } else {
            out.extend_from_slice(c.encode_utf8(&mut [0; 4]).as_bytes());
        }
    }
    out.push(b'"');
    Ok(out)
}
