use crate::proof_tooling::ErrorCode;
use std::str::FromStr;

use serde_json::{Map, Number, Value};

use super::{Error, MAX_BYTES, MAX_NODES, Result};

/// Explicit historical input language and resource boundary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JsonProfile {
    /// Intuitif's exact integers, automatic Unicode encoding, and scalar keys.
    Intuitif,
    /// Closed causal JSON: UTF-8, canonical safe integers, insertion-order data.
    CausalMerge,
}

/// Explicit serialization domain; profiles must not be substituted in hashes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JsonFormat {
    /// Compact JSON with object keys ordered by Unicode scalar value.
    CanonicalSorted,
    /// JavaScript JSON.stringify compact object enumeration order.
    InsertionCompact,
    /// JavaScript JSON.stringify two-space pretty representation.
    InsertionPretty,
    /// Sorted two-space manifests with non-ASCII UTF-16 escape spellings.
    SortedAsciiPretty,
}

impl JsonProfile {
    fn limits(self) -> (usize, usize) {
        match self {
            Self::Intuitif => (MAX_BYTES, 384),
            Self::CausalMerge => (32 * 1024 * 1024, 512),
        }
    }
}

fn text(bytes: &[u8], profile: JsonProfile) -> Result<String> {
    if profile == JsonProfile::CausalMerge {
        return String::from_utf8(bytes.to_vec())
            .map_err(|_| Error::new(ErrorCode::Json, "$", "invalid UTF-8 JSON"));
    }
    #[derive(Clone, Copy)]
    enum Encoding {
        Utf8,
        Utf16(bool),
        Utf32(bool),
    }
    let (encoding, start) = if bytes.starts_with(&[0, 0, 254, 255]) {
        (Encoding::Utf32(false), 4)
    } else if bytes.starts_with(&[255, 254, 0, 0]) {
        (Encoding::Utf32(true), 4)
    } else if bytes.starts_with(&[254, 255]) {
        (Encoding::Utf16(false), 2)
    } else if bytes.starts_with(&[255, 254]) {
        (Encoding::Utf16(true), 2)
    } else if bytes.starts_with(&[239, 187, 191]) {
        (Encoding::Utf8, 3)
    } else if bytes.len() >= 4 && bytes[0] == 0 {
        (
            if bytes[1] != 0 {
                Encoding::Utf16(false)
            } else {
                Encoding::Utf32(false)
            },
            0,
        )
    } else if bytes.len() >= 4 && bytes[1] == 0 {
        (
            if bytes[2] != 0 || bytes[3] != 0 {
                Encoding::Utf16(true)
            } else {
                Encoding::Utf32(true)
            },
            0,
        )
    } else if bytes.len() == 2 && bytes[0] == 0 {
        (Encoding::Utf16(false), 0)
    } else if bytes.len() == 2 && bytes[1] == 0 {
        (Encoding::Utf16(true), 0)
    } else {
        (Encoding::Utf8, 0)
    };
    let bytes = &bytes[start..];
    match encoding {
        Encoding::Utf8 => String::from_utf8(bytes.to_vec())
            .map_err(|_| Error::new(ErrorCode::Json, "$", "invalid UTF-8 JSON")),
        Encoding::Utf16(little) => {
            if !bytes.len().is_multiple_of(2) {
                return Err(Error::new(ErrorCode::Json, "$", "truncated UTF-16 JSON"));
            }
            let units = bytes.as_chunks::<2>().0.iter().map(|b| {
                if little {
                    u16::from_le_bytes([b[0], b[1]])
                } else {
                    u16::from_be_bytes([b[0], b[1]])
                }
            });
            std::char::decode_utf16(units)
                .collect::<std::result::Result<String, _>>()
                .map_err(|_| Error::new(ErrorCode::Json, "$", "invalid UTF-16 JSON"))
        }
        Encoding::Utf32(little) => {
            if !bytes.len().is_multiple_of(4) {
                return Err(Error::new(ErrorCode::Json, "$", "truncated UTF-32 JSON"));
            }
            bytes
                .as_chunks::<4>()
                .0
                .iter()
                .map(|b| {
                    let b = [b[0], b[1], b[2], b[3]];
                    char::from_u32(if little {
                        u32::from_le_bytes(b)
                    } else {
                        u32::from_be_bytes(b)
                    })
                    .ok_or_else(|| Error::new(ErrorCode::Json, "$", "invalid UTF-32 scalar"))
                })
                .collect()
        }
    }
}

/// Decodes the selected bounded JSON language without losing duplicate keys,
/// number precision, or input object order.
pub fn decode_json(bytes: &[u8], profile: JsonProfile) -> Result<Value> {
    let (byte_limit, depth_limit) = profile.limits();
    if bytes.len() > byte_limit {
        return Err(Error::new(
            ErrorCode::ResourceLimit,
            "$",
            "capture exceeds byte bound",
        ));
    }
    let source = text(bytes, profile)?;
    let mut reader = Reader {
        source: &source,
        at: 0,
        nodes: 0,
        depth_limit,
        profile,
    };
    let result = reader.document()?;
    reader.ws();
    if reader.at != source.len() {
        return Err(Error::new(ErrorCode::Json, "$", "trailing JSON text"));
    }
    Ok(result)
}

struct Reader<'a> {
    source: &'a str,
    at: usize,
    nodes: usize,
    depth_limit: usize,
    profile: JsonProfile,
}

enum Container {
    Array(Vec<Value>, ArrayState),
    Object(Map<String, Value>, ObjectState),
}
#[derive(Clone, Copy)]
enum ArrayState {
    Value(bool),
    Separator,
}
enum ObjectState {
    Key(bool),
    Colon(String),
    Value(String),
    Separator,
}

impl Reader<'_> {
    fn document(&mut self) -> Result<Value> {
        let mut stack = Vec::<Container>::new();
        let mut pending = None;
        loop {
            if let Some(value) = pending.take() {
                match stack.last_mut() {
                    Some(Container::Array(values, state)) => {
                        values.push(value);
                        *state = ArrayState::Separator;
                    }
                    Some(Container::Object(values, state)) => {
                        let ObjectState::Value(key) =
                            std::mem::replace(state, ObjectState::Separator)
                        else {
                            return Err(Error::new(ErrorCode::Internal, "$", "JSON object state"));
                        };
                        values.insert(key, value);
                    }
                    None => return Ok(value),
                }
                continue;
            }
            self.ws();
            match stack.last_mut() {
                Some(Container::Array(_, ArrayState::Separator)) => {
                    if self.peek() == Some(b']') {
                        self.at += 1;
                        let Container::Array(values, _) = stack.pop().expect("open array") else {
                            unreachable!()
                        };
                        pending = Some(Value::Array(values));
                    } else {
                        self.take(b',', "expected array separator")?;
                        if let Some(Container::Array(_, state)) = stack.last_mut() {
                            *state = ArrayState::Value(false);
                        }
                    }
                    continue;
                }
                Some(Container::Array(_, ArrayState::Value(true))) if self.peek() == Some(b']') => {
                    self.at += 1;
                    let Container::Array(values, _) = stack.pop().expect("open array") else {
                        unreachable!()
                    };
                    pending = Some(Value::Array(values));
                    continue;
                }
                Some(Container::Object(_, ObjectState::Separator)) => {
                    if self.peek() == Some(b'}') {
                        self.at += 1;
                        let Container::Object(values, _) = stack.pop().expect("open object") else {
                            unreachable!()
                        };
                        pending = Some(Value::Object(values));
                    } else {
                        self.take(b',', "expected object separator")?;
                        if let Some(Container::Object(_, state)) = stack.last_mut() {
                            *state = ObjectState::Key(false);
                        }
                    }
                    continue;
                }
                Some(Container::Object(_, ObjectState::Key(allow_end))) => {
                    if *allow_end && self.peek() == Some(b'}') {
                        self.at += 1;
                        let Container::Object(values, _) = stack.pop().expect("open object") else {
                            unreachable!()
                        };
                        pending = Some(Value::Object(values));
                    } else {
                        let key = self.string()?;
                        if let Some(Container::Object(values, state)) = stack.last_mut() {
                            if values.contains_key(&key) {
                                return Err(Error::new(
                                    ErrorCode::Json,
                                    "$",
                                    format!("duplicate-json-key at $: {key}"),
                                ));
                            }
                            *state = ObjectState::Colon(key);
                        }
                    }
                    continue;
                }
                Some(Container::Object(_, ObjectState::Colon(_))) => {
                    self.take(b':', "expected colon")?;
                    if let Some(Container::Object(_, state)) = stack.last_mut() {
                        let ObjectState::Colon(key) =
                            std::mem::replace(state, ObjectState::Separator)
                        else {
                            unreachable!()
                        };
                        *state = ObjectState::Value(key);
                    }
                    continue;
                }
                _ => {}
            }
            self.nodes += 1;
            if self.nodes > MAX_NODES || stack.len() > self.depth_limit {
                return Err(Error::new(
                    ErrorCode::ResourceLimit,
                    "$",
                    "JSON node/depth bound exceeded",
                ));
            }
            match self.peek() {
                Some(b'{') => {
                    self.at += 1;
                    stack.push(Container::Object(Map::new(), ObjectState::Key(true)));
                }
                Some(b'[') => {
                    self.at += 1;
                    stack.push(Container::Array(Vec::new(), ArrayState::Value(true)));
                }
                Some(b'"') => pending = Some(Value::String(self.string()?)),
                _ => {
                    let mut literal = None;
                    for (word, value) in [
                        ("true", Value::Bool(true)),
                        ("false", Value::Bool(false)),
                        ("null", Value::Null),
                    ] {
                        if self.source[self.at..].starts_with(word) {
                            self.at += word.len();
                            literal = Some(value);
                            break;
                        }
                    }
                    if let Some(value) = literal {
                        pending = Some(value);
                        continue;
                    }
                    for word in ["NaN", "Infinity", "-Infinity"] {
                        if self.source[self.at..].starts_with(word) {
                            return Err(Error::new(
                                ErrorCode::Json,
                                "$",
                                format!("number at $: {word}"),
                            ));
                        }
                    }
                    pending = Some(self.number()?);
                }
            }
        }
    }
    fn ws(&mut self) {
        while self.peek().is_some_and(|b| b" \t\r\n".contains(&b)) {
            self.at += 1;
        }
    }
    fn peek(&self) -> Option<u8> {
        self.source.as_bytes().get(self.at).copied()
    }
    fn take(&mut self, byte: u8, detail: &'static str) -> Result<()> {
        if self.peek() != Some(byte) {
            return Err(Error::new(ErrorCode::Json, "$", detail));
        }
        self.at += 1;
        Ok(())
    }
    fn string(&mut self) -> Result<String> {
        let start = self.at;
        self.take(b'"', "expected string")?;
        let mut escape = false;
        while let Some(byte) = self.peek() {
            self.at += 1;
            if !escape && byte == b'"' {
                let raw = &self.source[start..self.at];
                if string_surrogates(raw) == Some(true) {
                    return Err(Error::new(
                        ErrorCode::Unicode,
                        "$",
                        "unpaired surrogate in capture text",
                    ));
                }
                return serde_json::from_str::<String>(raw)
                    .map_err(|error| Error::new(ErrorCode::Json, "$", error.to_string()));
            }
            escape = !escape && byte == b'\\';
        }
        Err(Error::new(ErrorCode::Json, "$", "unterminated string"))
    }
    fn number(&mut self) -> Result<Value> {
        let start = self.at;
        if self.peek() == Some(b'-') {
            self.at += 1;
        }
        let digits = self.at;
        match self.peek() {
            Some(b'0') => self.at += 1,
            Some(b'1'..=b'9') => {
                while self.peek().is_some_and(|b| b.is_ascii_digit()) {
                    self.at += 1;
                }
            }
            _ => return Err(Error::new(ErrorCode::Json, "$", "invalid JSON value")),
        }
        let integer_end = self.at;
        if self.peek() == Some(b'.')
            && self
                .source
                .as_bytes()
                .get(self.at + 1)
                .is_some_and(u8::is_ascii_digit)
        {
            self.at += 1;
            while self.peek().is_some_and(|b| b.is_ascii_digit()) {
                self.at += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            let mut exponent = self.at + 1;
            if matches!(self.source.as_bytes().get(exponent), Some(b'+' | b'-')) {
                exponent += 1;
            }
            if self
                .source
                .as_bytes()
                .get(exponent)
                .is_some_and(u8::is_ascii_digit)
            {
                self.at = exponent + 1;
                while self.peek().is_some_and(|b| b.is_ascii_digit()) {
                    self.at += 1;
                }
            }
        }
        if self.at != integer_end {
            return Err(Error::new(
                ErrorCode::Number,
                "$",
                "floating JSON values are outside this fragment",
            ));
        }
        if integer_end - digits > 4300 {
            return Err(Error::new(
                ErrorCode::Json,
                "$",
                "JSON integer exceeds decimal digit bound",
            ));
        }
        let token = &self.source[start..self.at];
        if self.profile == JsonProfile::CausalMerge
            && (token == "-0"
                || token.parse::<i64>().map_or(true, |n| {
                    !(-9_007_199_254_740_991..=9_007_199_254_740_991).contains(&n)
                }))
        {
            return Err(Error::new(
                ErrorCode::Number,
                "$",
                "expected canonical safe JSON integer",
            ));
        }
        Number::from_str(if token == "-0" { "0" } else { token })
            .map(Value::Number)
            .map_err(|_| Error::new(ErrorCode::Json, "$", "invalid JSON integer"))
    }
}

fn string_surrogates(raw: &str) -> Option<bool> {
    if !raw.contains("\\u") {
        return Some(false);
    }
    let bytes = raw.as_bytes();
    let mut at = 1;
    let mut units = Vec::new();
    while at + 1 < bytes.len() {
        let byte = bytes[at];
        if byte == b'\\' {
            at += 1;
            match *bytes.get(at)? {
                b'u' => {
                    let digits = std::str::from_utf8(bytes.get(at + 1..at + 5)?).ok()?;
                    if !digits.bytes().all(|b| b.is_ascii_hexdigit()) {
                        return None;
                    }
                    units.push(u16::from_str_radix(digits, 16).ok()?);
                    at += 5;
                }
                b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't' => {
                    units.push(0);
                    at += 1;
                }
                _ => return None,
            }
        } else {
            if byte < 32 || byte == b'"' {
                return None;
            }
            let character = raw[at..].chars().next()?;
            units.extend_from_slice(character.encode_utf16(&mut [0; 2]));
            at += character.len_utf8();
        }
    }
    (at == bytes.len() - 1).then(|| std::char::decode_utf16(units).any(|unit| unit.is_err()))
}

fn array_index(key: &str) -> Option<u32> {
    let value = key.parse::<u32>().ok()?;
    (value != u32::MAX && value.to_string() == key).then_some(value)
}

/// Serializes values in an explicit digest domain, respecting the output bound.
/// Pretty formats return no terminal newline, matching JSON.stringify itself.
pub fn encode_json(value: &Value, format: JsonFormat, limit: usize) -> Result<Vec<u8>> {
    let mut writer = Writer {
        output: Vec::new(),
        format,
        limit,
        nodes: 0,
    };
    writer.value(value, 0)?;
    Ok(writer.output)
}

struct Writer {
    output: Vec<u8>,
    format: JsonFormat,
    limit: usize,
    nodes: usize,
}

enum OutputToken<'a> {
    Value(&'a Value, usize),
    String(&'a str),
    Raw(&'static [u8]),
    Indent(usize),
}

impl Writer {
    fn append(&mut self, bytes: &[u8]) -> Result<()> {
        if bytes.len() > self.limit.saturating_sub(self.output.len()) {
            return Err(Error::new(
                ErrorCode::ResourceLimit,
                "serializer",
                "JSON output byte bound exceeded",
            ));
        }
        self.output.extend_from_slice(bytes);
        Ok(())
    }
    fn pretty(&self) -> bool {
        matches!(
            self.format,
            JsonFormat::InsertionPretty | JsonFormat::SortedAsciiPretty
        )
    }
    fn indent(&mut self, depth: usize) -> Result<()> {
        self.append(b"\n")?;
        for _ in 0..depth {
            self.append(b"  ")?;
        }
        Ok(())
    }
    fn string(&mut self, value: &str) -> Result<()> {
        let quoted = serde_json::to_string(value)
            .map_err(|e| Error::new(ErrorCode::Json, "serializer", e.to_string()))?;
        if self.format != JsonFormat::SortedAsciiPretty {
            return self.append(quoted.as_bytes());
        }
        for character in quoted.chars() {
            if character >= '\u{80}' {
                for unit in character.encode_utf16(&mut [0; 2]) {
                    self.append(format!("\\u{unit:04x}").as_bytes())?;
                }
            } else {
                self.append(&[character as u8])?;
            }
        }
        Ok(())
    }
    fn value(&mut self, value: &Value, depth: usize) -> Result<()> {
        let mut todo = vec![OutputToken::Value(value, depth)];
        while let Some(token) = todo.pop() {
            let (value, depth) = match token {
                OutputToken::Raw(bytes) => {
                    self.append(bytes)?;
                    continue;
                }
                OutputToken::String(text) => {
                    self.string(text)?;
                    continue;
                }
                OutputToken::Indent(depth) => {
                    self.indent(depth)?;
                    continue;
                }
                OutputToken::Value(value, depth) => (value, depth),
            };
            self.nodes += 1;
            if self.nodes > MAX_NODES || depth > 512 {
                return Err(Error::new(
                    ErrorCode::ResourceLimit,
                    "serializer",
                    "JSON node/depth bound exceeded",
                ));
            }
            match value {
                Value::Null => self.append(b"null")?,
                Value::Bool(value) => self.append(if *value { b"true" } else { b"false" })?,
                Value::String(value) => self.string(value)?,
                Value::Number(value) => {
                    let token = value.to_string();
                    if !token
                        .bytes()
                        .enumerate()
                        .all(|(i, b)| b.is_ascii_digit() || (i == 0 && b == b'-'))
                    {
                        return Err(Error::new(
                            ErrorCode::Number,
                            "$",
                            "noninteger or imprecise number",
                        ));
                    }
                    self.append(token.as_bytes())?;
                }
                Value::Array(values) => {
                    self.append(b"[")?;
                    todo.push(OutputToken::Raw(b"]"));
                    if !values.is_empty() && self.pretty() {
                        todo.push(OutputToken::Indent(depth));
                    }
                    for (index, value) in values.iter().enumerate().rev() {
                        todo.push(OutputToken::Value(value, depth + 1));
                        if self.pretty() {
                            todo.push(OutputToken::Indent(depth + 1));
                        }
                        if index != 0 {
                            todo.push(OutputToken::Raw(b","));
                        }
                    }
                }
                Value::Object(values) => {
                    let mut entries = values.iter().collect::<Vec<_>>();
                    if matches!(
                        self.format,
                        JsonFormat::CanonicalSorted | JsonFormat::SortedAsciiPretty
                    ) {
                        entries.sort_by(|a, b| a.0.cmp(b.0));
                    }
                    if self.format != JsonFormat::CanonicalSorted {
                        entries.sort_by(|a, b| match (array_index(a.0), array_index(b.0)) {
                            (Some(a), Some(b)) => a.cmp(&b),
                            (Some(_), None) => std::cmp::Ordering::Less,
                            (None, Some(_)) => std::cmp::Ordering::Greater,
                            _ => std::cmp::Ordering::Equal,
                        });
                    }
                    self.append(b"{")?;
                    todo.push(OutputToken::Raw(b"}"));
                    if !values.is_empty() && self.pretty() {
                        todo.push(OutputToken::Indent(depth));
                    }
                    for (index, (key, value)) in entries.into_iter().enumerate().rev() {
                        todo.push(OutputToken::Value(value, depth + 1));
                        todo.push(OutputToken::Raw(if self.pretty() { b": " } else { b":" }));
                        todo.push(OutputToken::String(key));
                        if self.pretty() {
                            todo.push(OutputToken::Indent(depth + 1));
                        }
                        if index != 0 {
                            todo.push(OutputToken::Raw(b","));
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

/// Validates an object's exact decoded field set.
pub(super) fn exact_fields(value: &Value, fields: &[&str]) -> bool {
    value.as_object().is_some_and(|map| {
        map.len() == fields.len() && fields.iter().all(|key| map.contains_key(*key))
    })
}
