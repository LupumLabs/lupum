use serde::ser::{SerializeMap, SerializeSeq};
use serde::{Serialize, Serializer};

use super::*;

fn shared_error(error_value: crate::encoding::Error) -> Error {
    match error_value.reason {
        crate::encoding::Reason::Limit => error(Reason::Limit, error_value.detail),
        crate::encoding::Reason::Encoding
            if error_value.detail.starts_with("recursion limit exceeded") =>
        {
            error(Reason::Limit, "JSON parsing depth bound")
        }
        crate::encoding::Reason::Encoding => error(Reason::Encoding, "invalid or ambiguous JSON"),
    }
}

pub(super) fn parse(input: &str) -> Result<Value> {
    let value = crate::encoding::parse(input, MAX_LLBC_BYTES, MAX_DEPTH, MAX_NODES)
        .map_err(shared_error)?;
    let mut remaining = MAX_NODES;
    validate(&value, 0, &mut remaining)?;
    numeric_tokens(input)?;
    Ok(value)
}

// The arbitrary-precision decoder normalizes -0; check spelling in the validated
// raw stream. Quoted strings, including escaped quotes, are not numeric tokens.
fn numeric_tokens(input: &str) -> Result<()> {
    let bytes = input.as_bytes();
    let mut cursor = 0usize;
    while cursor < bytes.len() {
        if bytes[cursor] == b'"' {
            cursor += 1;
            while cursor < bytes.len() {
                match bytes[cursor] {
                    b'\\' => cursor += 2,
                    b'"' => {
                        cursor += 1;
                        break;
                    }
                    _ => cursor += 1,
                }
            }
        } else if bytes[cursor] == b'-' || bytes[cursor].is_ascii_digit() {
            let start = cursor;
            cursor += 1;
            while cursor < bytes.len()
                && (bytes[cursor].is_ascii_digit() || b".eE+-".contains(&bytes[cursor]))
            {
                cursor += 1;
            }
            let token = &input[start..cursor];
            let canonical = if token.starts_with('-') {
                token
                    .parse::<i64>()
                    .is_ok_and(|number| number.to_string() == token)
            } else {
                token
                    .parse::<u64>()
                    .is_ok_and(|number| number.to_string() == token)
            };
            need(
                canonical,
                Reason::Encoding,
                "noncanonical JSON numeric spelling",
            )?;
        } else {
            cursor += 1;
        }
    }
    Ok(())
}

fn integer(number: &serde_json::Number) -> bool {
    if let Some(value) = number.as_i64() {
        number.to_string() == value.to_string()
    } else if let Some(value) = number.as_u64() {
        number.to_string() == value.to_string()
    } else {
        false
    }
}

fn validate(value: &Value, depth: usize, remaining: &mut usize) -> Result<()> {
    need(depth <= MAX_DEPTH, Reason::Limit, "JSON encoding depth")?;
    *remaining = remaining
        .checked_sub(1)
        .ok_or_else(|| error(Reason::Limit, "JSON encoding node bound"))?;
    match value {
        Value::Number(number) => need(
            integer(number),
            Reason::Encoding,
            "noncanonical JSON integer",
        ),
        Value::Array(values) => {
            for value in values {
                validate(value, depth + 1, remaining)?;
            }
            Ok(())
        }
        Value::Object(values) => {
            need(
                !values.contains_key("$serde_json::private::Number"),
                Reason::Encoding,
                "reserved JSON number marker",
            )?;
            for value in values.values() {
                validate(value, depth + 1, remaining)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

struct Canonical<'a>(&'a Value);
impl Serialize for Canonical<'_> {
    fn serialize<S: Serializer>(&self, serializer: S) -> std::result::Result<S::Ok, S::Error> {
        match self.0 {
            Value::Object(values) => {
                let mut entries = values.iter().collect::<Vec<_>>();
                entries.sort_unstable_by(|a, b| a.0.cmp(b.0));
                let mut map = serializer.serialize_map(Some(entries.len()))?;
                for (key, value) in entries {
                    map.serialize_entry(key, &Canonical(value))?;
                }
                map.end()
            }
            Value::Array(values) => {
                let mut sequence = serializer.serialize_seq(Some(values.len()))?;
                for value in values {
                    sequence.serialize_element(&Canonical(value))?;
                }
                sequence.end()
            }
            value => value.serialize(serializer),
        }
    }
}

pub(super) fn canonical(value: &Value, limit: usize) -> Result<String> {
    let mut remaining = MAX_NODES;
    validate(value, 0, &mut remaining)?;
    crate::encoding::bounded_json(&Canonical(value), false, limit).map_err(shared_error)
}
