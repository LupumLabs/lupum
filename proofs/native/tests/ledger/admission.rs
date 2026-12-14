use serde::de::{DeserializeSeed, MapAccess, SeqAccess, Visitor};
use serde_json::{Map, Value};
use std::{error::Error, fmt};
use titania::jcs::JcsInteger;

// Parsing bound; byte acquisition remains the responsibility of each caller.
const MAX_LEDGER_BYTES: usize = 64 * 1024 * 1024;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Refusal {
    DuplicateMemberName,
    InvalidNumber,
}

#[derive(Debug)]
pub(super) enum AdmissionError {
    TooLarge { bytes: usize },
    Malformed(serde_json::Error),
    DuplicateMemberName { line: usize, column: usize },
    InvalidNumber { line: usize, column: usize },
}

impl fmt::Display for AdmissionError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::TooLarge { bytes } => {
                write!(
                    out,
                    "ledger JSON has {bytes} bytes; maximum is {MAX_LEDGER_BYTES}"
                )
            }
            Self::Malformed(error) => write!(out, "malformed ledger JSON: {error}"),
            Self::DuplicateMemberName { line, column } => {
                write!(out, "duplicate JSON object member name at {line}:{column}")
            }
            Self::InvalidNumber { line, column } => {
                write!(
                    out,
                    "JSON number leaves the safe-integer domain at {line}:{column}"
                )
            }
        }
    }
}

impl Error for AdmissionError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Malformed(error) => Some(error),
            _ => None,
        }
    }
}

struct StrictValue<'a>(&'a mut Option<Refusal>);

impl<'de> DeserializeSeed<'de> for StrictValue<'_> {
    type Value = Value;

    fn deserialize<D>(self, deserializer: D) -> Result<Self::Value, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        deserializer.deserialize_any(StrictVisitor(self.0))
    }
}

struct StrictVisitor<'a>(&'a mut Option<Refusal>);

impl StrictVisitor<'_> {
    fn refuse<E: serde::de::Error>(&mut self, reason: Refusal) -> Result<Value, E> {
        *self.0 = Some(reason);
        Err(E::custom("ledger JSON admission refused"))
    }
}

impl<'de> Visitor<'de> for StrictVisitor<'_> {
    type Value = Value;

    fn expecting(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str("an integer-only JSON value")
    }

    fn visit_unit<E: serde::de::Error>(self) -> Result<Self::Value, E> {
        Ok(Value::Null)
    }

    fn visit_bool<E: serde::de::Error>(self, value: bool) -> Result<Self::Value, E> {
        Ok(Value::Bool(value))
    }

    fn visit_i64<E: serde::de::Error>(mut self, value: i64) -> Result<Self::Value, E> {
        if JcsInteger::try_from(value).is_err() {
            return self.refuse(Refusal::InvalidNumber);
        }
        Ok(Value::from(value))
    }

    fn visit_u64<E: serde::de::Error>(mut self, value: u64) -> Result<Self::Value, E> {
        if JcsInteger::try_from(value).is_err() {
            return self.refuse(Refusal::InvalidNumber);
        }
        Ok(Value::from(value))
    }

    fn visit_f64<E: serde::de::Error>(mut self, _: f64) -> Result<Self::Value, E> {
        self.refuse(Refusal::InvalidNumber)
    }

    fn visit_str<E: serde::de::Error>(self, value: &str) -> Result<Self::Value, E> {
        Ok(Value::String(value.to_owned()))
    }

    fn visit_string<E: serde::de::Error>(self, value: String) -> Result<Self::Value, E> {
        Ok(Value::String(value))
    }

    fn visit_seq<A: SeqAccess<'de>>(self, mut sequence: A) -> Result<Self::Value, A::Error> {
        let mut values = Vec::new();
        while let Some(value) = sequence.next_element_seed(StrictValue(&mut *self.0))? {
            values.push(value);
        }
        Ok(Value::Array(values))
    }

    fn visit_map<A: MapAccess<'de>>(mut self, mut object: A) -> Result<Self::Value, A::Error> {
        let mut members = Map::new();
        while let Some(name) = object.next_key::<String>()? {
            // serde_json's arbitrary_precision feature exposes lexical floats and large
            // numbers through this map. The closed ledger schema never permits this key.
            if name == "$serde_json::private::Number" {
                return self.refuse(Refusal::InvalidNumber);
            }
            if members.contains_key(&name) {
                return self.refuse(Refusal::DuplicateMemberName);
            }
            let value = object.next_value_seed(StrictValue(&mut *self.0))?;
            members.insert(name, value);
        }
        Ok(Value::Object(members))
    }
}

pub(super) fn parse(bytes: &[u8]) -> Result<Value, AdmissionError> {
    if bytes.len() > MAX_LEDGER_BYTES {
        return Err(AdmissionError::TooLarge { bytes: bytes.len() });
    }
    let mut refusal = None;
    let mut deserializer = serde_json::Deserializer::from_slice(bytes);
    let result = StrictValue(&mut refusal)
        .deserialize(&mut deserializer)
        .and_then(|value| deserializer.end().map(|()| value));
    result.map_err(|error| match refusal {
        Some(Refusal::DuplicateMemberName) => AdmissionError::DuplicateMemberName {
            line: error.line(),
            column: error.column(),
        },
        Some(Refusal::InvalidNumber) => AdmissionError::InvalidNumber {
            line: error.line(),
            column: error.column(),
        },
        None => AdmissionError::Malformed(error),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn duplicate(raw: &[u8]) {
        assert!(matches!(
            parse(raw),
            Err(AdmissionError::DuplicateMemberName { .. })
        ));
    }

    fn number(raw: &[u8]) {
        assert!(
            matches!(parse(raw), Err(AdmissionError::InvalidNumber { .. })),
            "{raw:?}: {:?}",
            parse(raw)
        );
    }

    #[test]
    fn admits_exact_integer_boundaries_and_decoded_names() {
        let raw = br#"{"min":-9007199254740991,"max":9007199254740991,"\u006eame":[null,true],"text":"1e-999"}"#;
        let value = parse(raw).expect("safe ledger JSON");
        assert_eq!(value["min"], -9007199254740991i64);
        assert_eq!(value["max"], 9007199254740991u64);
        assert_eq!(value["name"], serde_json::json!([null, true]));
        assert_eq!(value["text"], "1e-999");
    }

    #[test]
    fn admits_current_ledger_value() {
        let raw = std::fs::read(super::super::repo(super::super::LEDGER)).expect("current ledger");
        let raw = raw.as_slice();
        assert_eq!(
            parse(raw).unwrap(),
            serde_json::from_slice::<Value>(raw).unwrap()
        );
    }

    #[test]
    fn refuses_plain_duplicate_members() {
        duplicate(br#"{"a":1,"a":2}"#);
    }

    #[test]
    fn refuses_escaped_duplicate_members() {
        duplicate(br#"{"a":1,"\u0061":2}"#);
    }

    #[test]
    fn refuses_nested_duplicate_members() {
        duplicate(br#"{"claim":{"review_seq":1,"review_seq":2}}"#);
    }

    #[test]
    fn refuses_array_nested_duplicate_members() {
        duplicate(br#"[{"a":1,"a":2}]"#);
    }

    #[test]
    fn refuses_decimal_numbers() {
        for raw in [
            b"1.0".as_slice(),
            b"0.0",
            b"-2.5",
            b"0.000000000000000000000000000000000000001",
        ] {
            number(raw);
        }
    }

    #[test]
    fn refuses_exponent_numbers() {
        for raw in [b"1e0".as_slice(), b"0E0", b"1E+2", b"1e-2"] {
            number(raw);
        }
    }

    #[test]
    fn refuses_exponent_underflow() {
        for raw in [b"1e-999".as_slice(), b"-1e-999", b"0e-999"] {
            number(raw);
        }
    }

    #[test]
    fn refuses_float_overflow() {
        for raw in [b"1e999".as_slice(), b"-1e999"] {
            // Default serde_json may reject overflow before invoking the visitor.
            assert!(matches!(
                parse(raw),
                Err(AdmissionError::InvalidNumber { .. } | AdmissionError::Malformed(_))
            ));
        }
    }

    #[test]
    fn refuses_unsafe_positive_integer() {
        number(b"9007199254740992");
    }

    #[test]
    fn refuses_unsafe_negative_integer() {
        number(b"-9007199254740992");
    }

    #[test]
    fn refuses_machine_integer_overflow() {
        for raw in [b"18446744073709551616".as_slice(), b"-9223372036854775809"] {
            number(raw);
        }
    }

    #[test]
    fn refuses_reserved_number_representation_member() {
        number(br#"{"$serde_json::private::Number":"1e-999"}"#);
        number(br#"{"claim":{"$serde_json::private::Number":"1"}}"#);
    }

    #[test]
    fn refuses_trailing_data() {
        for raw in [b"{} {}".as_slice(), b"1x", b"[] null"] {
            assert!(matches!(parse(raw), Err(AdmissionError::Malformed(_))));
        }
    }

    #[test]
    fn refuses_excessive_nesting() {
        let raw = format!("{}0{}", "[".repeat(128), "]".repeat(128));
        let error = parse(raw.as_bytes()).unwrap_err();
        assert!(matches!(error, AdmissionError::Malformed(_)));
        assert!(error.to_string().contains("recursion limit"));
    }

    #[test]
    fn refuses_oversized_input() {
        let oversized = vec![b' '; MAX_LEDGER_BYTES + 1];
        assert!(matches!(
            parse(&oversized),
            Err(AdmissionError::TooLarge { .. })
        ));
    }

    #[test]
    fn accepts_input_at_parse_size_limit() {
        let mut raw = vec![b' '; MAX_LEDGER_BYTES];
        raw[0] = b'0';
        assert_eq!(parse(&raw).unwrap(), Value::from(0));
    }
}
