//! One closed argument schema supplies both discovery and admission.

use alloc::{string::String, vec::Vec};
use core::fmt;
use serde::de::{DeserializeOwned, IgnoredAny};
use serde_json::{Map, Value, json};

const MAX_PARAMETERS: usize = u32::BITS as usize;
const MAX_LIST_BYTES: usize = 8192;

/// The JSON type checked by the adapter. Component decoding further
/// constrains numerical ranges, strings and nested structures.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ParameterType {
    /// A JSON string.
    String,
    /// A JSON number, preserved as its original token.
    Number,
    /// A boolean.
    Boolean,
    /// An array.
    Array,
    /// A nested object.
    Object,
}

impl ParameterType {
    fn name(self) -> &'static str {
        match self {
            Self::String => "string",
            Self::Number => "number",
            Self::Boolean => "boolean",
            Self::Array => "array",
            Self::Object => "object",
        }
    }
}

/// One named argument.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Parameter {
    /// Exact property name.
    pub name: &'static str,
    /// JSON type.
    pub kind: ParameterType,
    /// Whether omission must be refused.
    pub required: bool,
}

/// Host-owned metadata for one binding. Validation occurs at [`crate::Adapter::bind`].
#[derive(Clone, Copy)]
pub struct Binding {
    /// Public alias, distinct from the internal operation if desired.
    pub name: &'static str,
    /// Expected qualified component operation.
    pub operation: &'static str,
    /// Short host-authored description. Never include user data.
    pub description: &'static str,
    /// At most 32 named properties. Additional properties are denied.
    pub parameters: &'static [Parameter],
}

fn identifier(name: &str) -> bool {
    (1..=64).contains(&name.len())
        && name.as_bytes()[0].is_ascii_alphanumeric()
        && name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.'))
}

impl Binding {
    pub(crate) fn listing(&self) -> Result<String, BindError> {
        if !identifier(self.name) {
            return Err(BindError::Name);
        }
        if !(1..=256).contains(&self.description.len())
            || self.description.trim().is_empty()
            || self.description.chars().any(char::is_control)
        {
            return Err(BindError::Description);
        }
        if self.parameters.len() > MAX_PARAMETERS {
            return Err(BindError::Parameters);
        }
        let mut properties = Map::new();
        let mut required = Vec::new();
        for field in self.parameters {
            if !identifier(field.name) || properties.contains_key(field.name) {
                return Err(BindError::Parameters);
            }
            properties.insert(field.name.into(), json!({"type": field.kind.name()}));
            if field.required {
                required.push(field.name);
            }
        }
        let schema = json!({"type":"object", "properties":Value::Object(properties),
            "required":required, "additionalProperties":false});
        let result = json!({"tools":[{"name":self.name, "description":self.description, "inputSchema":schema}]});
        let json = serde_json::to_string(&result).map_err(|_| BindError::Size)?;
        if json.len() > MAX_LIST_BYTES {
            return Err(BindError::Size);
        }
        Ok(json)
    }

    pub(crate) fn accepts(&self, json: &str) -> bool {
        self.arguments(json).is_some()
    }

    // The host has already bounded depth and refused duplicate keys. Inspect
    // original token boundaries without enabling serde_json's raw_value for
    // unrelated crates or mistaking arbitrary_precision numbers for maps.
    fn arguments(&self, json: &str) -> Option<()> {
        let mut rest = after(json, '{')?;
        let mut seen = 0u32;
        while !rest.starts_with('}') {
            if seen != 0 {
                rest = after(rest, ',')?;
            }
            let (key, tail) = token::<String>(rest)?;
            let index = self.parameters.iter().position(|p| p.name == key)?;
            let bit = 1u32 << index;
            let value = after(tail, ':')?;
            let (_, tail) = token::<IgnoredAny>(value)?;
            let raw = &value[..value.len() - tail.len()];
            if seen & bit != 0 || kind(raw)? != self.parameters[index].kind {
                return None;
            }
            seen |= bit;
            rest = skip_space(tail);
        }
        let complete = self
            .parameters
            .iter()
            .enumerate()
            .all(|(i, p)| !p.required || seen & (1 << i) != 0);
        (complete && after(rest, '}')?.is_empty()).then_some(())
    }
}

fn skip_space(text: &str) -> &str {
    text.trim_start_matches([' ', '\n', '\r', '\t'])
}

fn after(text: &str, punctuation: char) -> Option<&str> {
    Some(skip_space(skip_space(text).strip_prefix(punctuation)?))
}

fn token<T: DeserializeOwned>(json: &str) -> Option<(T, &str)> {
    let mut stream = serde_json::Deserializer::from_str(json).into_iter::<T>();
    let decoded = stream.next()?.ok()?;
    Some((decoded, &json[stream.byte_offset()..]))
}

fn kind(text: &str) -> Option<ParameterType> {
    match text.as_bytes().first()? {
        b'"' => Some(ParameterType::String),
        b't' | b'f' => Some(ParameterType::Boolean),
        b'-' | b'0'..=b'9' => Some(ParameterType::Number),
        b'[' if public_keys(text) => Some(ParameterType::Array),
        b'{' if public_keys(text) => Some(ParameterType::Object),
        _ => None,
    }
}

// In valid JSON, a string followed by a colon is a key. Walk each complete
// string once, including escapes. A literal private key could otherwise change
// how a Value-typed field is decoded when serde_json features are unified.
fn public_keys(mut json: &str) -> bool {
    while let Some(start) = json.find('"') {
        let Some((decoded, tail)) = token::<String>(&json[start..]) else {
            return false;
        };
        json = tail;
        if decoded.starts_with("$serde_json::private::") && skip_space(json).starts_with(':') {
            return false;
        }
    }
    true
}

/// A binding was refused before discovery or dispatch became available.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BindError {
    /// The session belongs to another component operation.
    Operation,
    /// Invalid external name.
    Name,
    /// Missing, oversized or non-printing description.
    Description,
    /// Invalid, duplicate or excessive properties.
    Parameters,
    /// The bounded discovery response could not be produced.
    Size,
}

impl fmt::Display for BindError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Operation => "tool operation mismatch",
            Self::Name => "invalid tool name",
            Self::Description => "invalid tool description",
            Self::Parameters => "invalid tool parameters",
            Self::Size => "tool listing too large",
        })
    }
}

impl core::error::Error for BindError {}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    const fn field(name: &'static str, kind: ParameterType, required: bool) -> Parameter {
        Parameter {
            name,
            kind,
            required,
        }
    }

    const TOOL: Binding = Binding {
        name: "measure",
        operation: "sample.measure",
        description: "Summarize a sample.",
        parameters: &[
            field("id", ParameterType::Number, true),
            field("tags", ParameterType::Array, true),
            field("info", ParameterType::Object, true),
            field("live", ParameterType::Boolean, true),
            field("label", ParameterType::String, false),
        ],
    };

    #[test]
    fn token_types_match_the_advertised_schema_even_with_whitespace_and_escapes() {
        let schema: Value = serde_json::from_str(&TOOL.listing().unwrap()).unwrap();
        let schema = &schema["tools"][0]["inputSchema"];
        assert_eq!(schema["required"], json!(["id", "tags", "info", "live"]));
        assert_eq!(
            schema["properties"],
            json!({
                "id":{"type":"number"}, "tags":{"type":"array"}, "info":{"type":"object"},
                "live":{"type":"boolean"}, "label":{"type":"string"}
            })
        );
        assert!(TOOL.accepts(
            r#" { "tags": [1,{}], "info": {"x":[]}, "l\u0069ve": false, "id": -3.2e-7 } "#
        ));
        for bad in [
            r#"{"tags":[],"info":{},"live":true,"id":"1"}"#,
            r#"{"tags":[],"info":{},"live":true,"id":1,"label":null}"#,
            r#"{"tags":[],"info":{},"live":true,"id":1} {}"#,
            r#"{"tags":[],"info":{},"live":true,"id":1,"\u0069d":2}"#,
            r#"{"tags":[],"info":{},"live":true,"id":1e}"#,
            r#"{"tags":[],"info":{},"id":1}"#,
            r#"{"tags":{},"info":[],"live":true,"id":1}"#,
        ] {
            assert!(!TOOL.accepts(bad));
        }
    }

    #[test]
    fn only_complete_objects_with_json_separators_are_accepted() {
        let empty = Binding {
            parameters: &[],
            ..TOOL
        };
        assert!(empty.accepts("  {\t \r } \n"));
        for bad in [
            "",
            "{",
            "{,}",
            "[]",
            "null",
            "{}{}",
            "{}\u{a0}",
            r#"{"x":1}"#,
        ] {
            assert!(!empty.accepts(bad));
        }
        const SINGLE: Binding = Binding {
            parameters: &[field("a", ParameterType::Boolean, true)],
            ..TOOL
        };
        assert!(SINGLE.accepts(" \n { \"a\" \t :\r false\n} "));
        for bad in [
            r#"{"a":true,}"#,
            r#"{,"a":true}"#,
            r#"{"a":true "a":true}"#,
            r#"{"a" true}"#,
            r#"{"a"::true}"#,
            r#"{"a":true]"#,
            r#"{"a":true}1"#,
        ] {
            assert!(!SINGLE.accepts(bad));
        }
    }

    #[test]
    fn numeric_tokens_remain_numbers_with_arbitrary_precision() {
        for id in [
            "1.5",
            "-3.2E-7",
            "18446744073709551617",
            "-9223372036854775810",
            "1e400",
        ] {
            let args = alloc::format!(
                r#"{{"id":{id},"tags":[{id},{{"n":{id}}}],"info":{{"x":[{id}]}},"live":true}}"#
            );
            assert!(TOOL.accepts(&args));
        }
        for bad in [
            r#"{"id":{"$serde_json::private::Number":"1.5"},"tags":[],"info":{},"live":true}"#,
            r#"{"id":1,"tags":[{"\u0024serde_json::private::Numb\u0065r" : "1"}],"info":{},"live":true}"#,
            r#"{"id":1,"tags":["\""],"info":{"x":"\"","$serde_json::private::Number":"1"},"live":true}"#,
        ] {
            assert!(!TOOL.accepts(bad));
        }
        assert!(TOOL.accepts(
            r#"{"id":1,"tags":["\"$serde_json::private::Number\": "],"info":{"x":"$serde_json::private::RawValue"},"live":true}"#
        ));
    }

    proptest! {
        #[test]
        fn only_keys_in_the_private_namespace_are_reserved(
            value in any::<String>(),
            reserved in any::<bool>(),
        ) {
            let key = if reserved { "$serde_json::private::Number" } else { "value" };
            let payload = json!({
                "id": 1,
                "tags": [value, {key: value}],
                "info": {"data": value},
                "live": true
            });
            prop_assert_eq!(TOOL.accepts(&serde_json::to_string(&payload).unwrap()), !reserved);
        }

        #[test]
        fn numbers_outside_binary64_integer_precision_are_valid_tokens(id in (1u128<<53)..u128::MAX) {
            let input = alloc::format!(r#"{{"id":{id},"tags":[],"info":{{}},"live":true,"label":"ok"}}"#);
            prop_assert!(TOOL.accepts(&input));
            #[derive(serde::Deserialize)]
            struct Request { id: u128 }
            prop_assert_eq!(serde_json::from_str::<Request>(&input).unwrap().id, id);
        }
    }
}
