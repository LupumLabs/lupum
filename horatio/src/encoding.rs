use std::collections::BTreeSet;
use std::fmt;
use std::io::{self, Write};

use serde::Serialize;
use serde::de::{self, DeserializeSeed, MapAccess, SeqAccess, Visitor};
use serde_json::Value;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Reason {
    Encoding,
    Limit,
}

#[derive(Debug)]
pub(crate) struct Error {
    pub(crate) reason: Reason,
    pub(crate) detail: String,
}

impl Error {
    fn new(reason: Reason, detail: impl Into<String>) -> Self {
        Self {
            reason,
            detail: detail.into(),
        }
    }
}

type Result<T> = std::result::Result<T, Error>;

struct Unique<'a> {
    remaining: &'a mut usize,
    depth: usize,
    depth_limit: usize,
}

impl<'de> DeserializeSeed<'de> for Unique<'_> {
    type Value = ();

    fn deserialize<D: de::Deserializer<'de>>(
        self,
        deserializer: D,
    ) -> std::result::Result<(), D::Error> {
        if self.depth > self.depth_limit {
            return Err(de::Error::custom("LLBC exceeds parsing depth bound"));
        }
        *self.remaining = self
            .remaining
            .checked_sub(1)
            .ok_or_else(|| de::Error::custom("LLBC exceeds parsing node bound"))?;
        deserializer.deserialize_any(self)
    }
}

impl<'de> Visitor<'de> for Unique<'_> {
    type Value = ();

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("JSON without duplicate keys")
    }

    fn visit_bool<E: de::Error>(self, _: bool) -> std::result::Result<(), E> {
        Ok(())
    }
    fn visit_i64<E: de::Error>(self, _: i64) -> std::result::Result<(), E> {
        Ok(())
    }
    fn visit_u64<E: de::Error>(self, _: u64) -> std::result::Result<(), E> {
        Ok(())
    }
    fn visit_f64<E: de::Error>(self, _: f64) -> std::result::Result<(), E> {
        Ok(())
    }
    fn visit_str<E: de::Error>(self, _: &str) -> std::result::Result<(), E> {
        Ok(())
    }
    fn visit_string<E: de::Error>(self, _: String) -> std::result::Result<(), E> {
        Ok(())
    }
    fn visit_unit<E: de::Error>(self) -> std::result::Result<(), E> {
        Ok(())
    }
    fn visit_none<E: de::Error>(self) -> std::result::Result<(), E> {
        Ok(())
    }

    fn visit_seq<A: SeqAccess<'de>>(self, mut sequence: A) -> std::result::Result<(), A::Error> {
        while sequence
            .next_element_seed(Unique {
                remaining: self.remaining,
                depth: self.depth + 1,
                depth_limit: self.depth_limit,
            })?
            .is_some()
        {}
        Ok(())
    }

    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> std::result::Result<(), A::Error> {
        let mut keys = BTreeSet::new();
        while let Some(key) = map.next_key::<String>()? {
            // serde_json's arbitrary-precision Value decoder recognizes this
            // private map key as a number. It is not a Charon object field.
            // Refuse it before an object can masquerade as an identifier.
            if key == "$serde_json::private::Number" {
                return Err(de::Error::custom("reserved JSON number marker"));
            }
            if !keys.insert(key.clone()) {
                return Err(de::Error::custom("duplicate JSON key"));
            }
            map.next_value_seed(Unique {
                remaining: self.remaining,
                depth: self.depth + 1,
                depth_limit: self.depth_limit,
            })?;
        }
        Ok(())
    }
}

pub(crate) fn parse(
    input: &str,
    byte_limit: usize,
    depth_limit: usize,
    node_limit: usize,
) -> Result<Value> {
    if input.len() > byte_limit {
        return Err(Error::new(Reason::Limit, "LLBC exceeds input bound"));
    }
    // Value by itself replaces duplicate object fields. Validate the raw stream
    // first, retaining whitespace acceptance and requiring EOF.
    let mut deserializer = serde_json::Deserializer::from_str(input);
    let mut remaining = node_limit;
    Unique {
        remaining: &mut remaining,
        depth: 0,
        depth_limit,
    }
    .deserialize(&mut deserializer)
    .map_err(parse_error)?;
    deserializer
        .end()
        .map_err(|error| Error::new(Reason::Encoding, error.to_string()))?;
    serde_json::from_str(input).map_err(|error| Error::new(Reason::Encoding, error.to_string()))
}

fn parse_error(error: serde_json::Error) -> Error {
    let detail = error.to_string();
    let reason = if detail.starts_with("LLBC exceeds parsing depth bound")
        || detail.starts_with("LLBC exceeds parsing node bound")
    {
        Reason::Limit
    } else {
        Reason::Encoding
    };
    Error::new(reason, detail)
}

pub(crate) fn bounded_json(value: &impl Serialize, pretty: bool, limit: usize) -> Result<String> {
    struct Output {
        bytes: Vec<u8>,
        limit: usize,
    }
    impl Write for Output {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            if self.bytes.len().saturating_add(bytes.len()) > self.limit {
                return Err(io::Error::other("JSON output byte bound exceeded"));
            }
            self.bytes.extend_from_slice(bytes);
            Ok(bytes.len())
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }
    let mut output = Output {
        bytes: Vec::new(),
        limit,
    };
    let result = if pretty {
        serde_json::to_writer_pretty(&mut output, value)
    } else {
        serde_json::to_writer(&mut output, value)
    };
    result.map_err(|error| {
        Error::new(
            if error.is_io() {
                Reason::Limit
            } else {
                Reason::Encoding
            },
            error.to_string(),
        )
    })?;
    String::from_utf8(output.bytes).map_err(|error| Error::new(Reason::Encoding, error.to_string()))
}
