//! Bounded opaque Isar source on a compiler-linked predicate.

use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use serde_json::Value;

use super::{Refusal, attributes, refused};

const MAX_BYTES: usize = 16_384;
const PATH: &str = "charon::issy::isar_v2";

pub(super) struct Annotation {
    pub text: String,
    pub source_range: Option<Range<usize>>,
}

/// Reads the linked predicate's statement. An inert helper predicate may carry one
/// statement of its own; it is neither decoded nor checked in this context.
pub(super) fn statement(
    declarations: &BTreeMap<u64, &Value>,
    predicate: u64,
    inert: &BTreeSet<u64>,
) -> Result<Option<Annotation>, Refusal> {
    let mut statement = None;
    for (id, function) in declarations {
        let mut ignored = false;
        for attribute in attributes(function)? {
            let Some(raw) = attribute.get("Unknown") else {
                continue;
            };
            let path = raw
                .get("path")
                .and_then(Value::as_str)
                .ok_or_else(|| refused("malformed opaque specification metadata"))?;
            if path != "charon::issy" && !path.starts_with("charon::issy::") {
                continue;
            }
            if inert.contains(id) {
                if path != PATH
                    || ignored
                    || attribute.as_object().is_none_or(|object| object.len() != 1)
                    || raw.as_object().is_none_or(|object| object.len() != 2)
                {
                    return Err(refused(
                        "ambiguous or misplaced Isar specification metadata",
                    ));
                }
                ignored = true;
                continue;
            }
            if *id != predicate
                || path != PATH
                || statement.is_some()
                || attribute.as_object().is_none_or(|object| object.len() != 1)
                || raw.as_object().is_none_or(|object| object.len() != 2)
            {
                return Err(refused(
                    "ambiguous or misplaced Isar specification metadata",
                ));
            }
            let encoded = raw
                .get("args")
                .and_then(Value::as_str)
                .and_then(|args| args.strip_prefix('"'))
                .and_then(|args| args.strip_suffix('"'))
                .ok_or_else(|| refused("invalid Isar metadata encoding"))?;
            if encoded.len() > MAX_BYTES * 2 + 42 {
                return Err(refused("invalid Isar metadata length"));
            }
            let mut fields = encoded.splitn(3, ':');
            let mut offset = || {
                let text = fields
                    .next()
                    .ok_or_else(|| refused("missing Isar source range"))?;
                let value = text
                    .parse::<usize>()
                    .map_err(|_| refused("invalid Isar source range"))?;
                if value.to_string() != text {
                    return Err(refused("noncanonical Isar source range"));
                }
                Ok(value)
            };
            let start = offset()?;
            let end = offset()?;
            let source_range = if start == 0 && end == 0 {
                None
            } else if start < end {
                Some(start..end)
            } else {
                return Err(refused("invalid Isar source range"));
            };
            let encoded = fields
                .next()
                .ok_or_else(|| refused("missing Isar statement"))?;
            if encoded.is_empty()
                || encoded.len() > MAX_BYTES * 2
                || !encoded.len().is_multiple_of(2)
            {
                return Err(refused("invalid Isar metadata length"));
            }
            fn digit(byte: u8) -> Result<u8, Refusal> {
                match byte {
                    b'0'..=b'9' => Ok(byte - b'0'),
                    b'a'..=b'f' => Ok(byte - b'a' + 10),
                    _ => Err(refused("invalid Isar metadata encoding")),
                }
            }
            let bytes = encoded
                .as_bytes()
                .as_chunks::<2>()
                .0
                .iter()
                .map(|pair| Ok(digit(pair[0])? * 16 + digit(pair[1])?))
                .collect::<Result<Vec<_>, Refusal>>()?;
            statement = Some(Annotation {
                text: String::from_utf8(bytes)
                    .map_err(|_| refused("Isar metadata is not UTF-8"))?,
                source_range,
            });
        }
    }
    Ok(statement)
}
