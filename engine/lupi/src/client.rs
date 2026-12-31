//! Bounded HTTP/HTTPS + SSE client connecting `lupi` to a live `lupum` gateway.

use std::fmt;
use std::time::Duration;

use bytes::Bytes;
use http::header::{ACCEPT, AUTHORIZATION, CONTENT_TYPE, HeaderValue};
use http::{StatusCode, Uri};
use serde::Deserialize;
use serde_json::{Value, json};
use tokio::sync::mpsc;

use crate::state::{EpisodesEnvelope, MetricsView, StreamLine, summarize_sse_payload};

/// Maximum JSON response bytes accepted by `lupi` from a gateway endpoint (2 MiB).
pub const MAX_CLIENT_BODY_BYTES: usize = 2 * 1024 * 1024;
/// Maximum buffered bytes for a single unfinished SSE line before disconnecting (64 KiB).
pub const MAX_SSE_LINE_BYTES: usize = 64 * 1024;
/// Maximum number of distinct `wolves::spoor` source indices (`0..128`).
pub const MAX_SPOOR_SOURCES: usize = 128;
const MAX_ERROR_META_CHARS: usize = 64;
const MAX_ERROR_DETAIL_CHARS: usize = 256;

/// Confidentiality level in a `wolves::spoor` information-flow label.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum SpoorConfidentiality {
    /// Publicly shareable content.
    Public,
    /// Internal operational content.
    Internal,
    /// Confidential content that requires local routing unless explicitly masked.
    Confidential,
    /// Restricted content that must never leave the local trust boundary.
    Restricted,
}

impl SpoorConfidentiality {
    /// Canonical lowercase wire string.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Public => "public",
            Self::Internal => "internal",
            Self::Confidential => "confidential",
            Self::Restricted => "restricted",
        }
    }

    /// Parses a canonical lowercase confidentiality string.
    pub fn parse(raw: &str) -> Option<Self> {
        match raw {
            "public" => Some(Self::Public),
            "internal" => Some(Self::Internal),
            "confidential" => Some(Self::Confidential),
            "restricted" => Some(Self::Restricted),
            _ => None,
        }
    }
}

/// Integrity level in a `wolves::spoor` information-flow label.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum SpoorIntegrity {
    /// Content that an adversary may have authored.
    Untrusted,
    /// Content authored only by trusted principals or vetted systems.
    Trusted,
}

impl SpoorIntegrity {
    /// Canonical lowercase wire string.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Untrusted => "untrusted",
            Self::Trusted => "trusted",
        }
    }

    /// Parses a canonical lowercase integrity string.
    pub fn parse(raw: &str) -> Option<Self> {
        match raw {
            "untrusted" => Some(Self::Untrusted),
            "trusted" => Some(Self::Trusted),
            _ => None,
        }
    }
}

/// Validated `wolves::spoor` information-flow floor sent on gateway requests.
///
/// Source indices are kept sorted, deduplicated, and strictly below [`MAX_SPOOR_SOURCES`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SpoorFloor {
    confidentiality: SpoorConfidentiality,
    integrity: SpoorIntegrity,
    sources: Vec<u8>,
}

impl SpoorFloor {
    /// Creates a spoor floor with the given confidentiality and integrity and no sources.
    pub const fn new(confidentiality: SpoorConfidentiality, integrity: SpoorIntegrity) -> Self {
        Self {
            confidentiality,
            integrity,
            sources: Vec::new(),
        }
    }

    /// Adds a registered source index (`0..128`), maintaining sorted unique order.
    pub fn with_source(mut self, source: u8) -> Result<Self, ClientError> {
        if usize::from(source) >= MAX_SPOOR_SOURCES {
            return Err(ClientError::InvalidArgument(format!(
                "spoor source index {source} must be in 0..{MAX_SPOOR_SOURCES}"
            )));
        }
        if let Err(pos) = self.sources.binary_search(&source) {
            self.sources.insert(pos, source);
        }
        Ok(self)
    }

    /// Adds multiple registered source indices (`0..128`), maintaining sorted unique order.
    pub fn with_sources(
        mut self,
        sources: impl IntoIterator<Item = u8>,
    ) -> Result<Self, ClientError> {
        for source in sources {
            self = self.with_source(source)?;
        }
        Ok(self)
    }

    /// Confidentiality floor.
    pub const fn confidentiality(&self) -> SpoorConfidentiality {
        self.confidentiality
    }

    /// Integrity floor.
    pub const fn integrity(&self) -> SpoorIntegrity {
        self.integrity
    }

    /// Sorted unique source indices in `0..128`.
    pub fn sources(&self) -> &[u8] {
        &self.sources
    }

    /// Serializes this floor into the gateway's `spoor_floor` JSON object shape.
    pub fn to_json(&self) -> Value {
        json!({
            "confidentiality": self.confidentiality.as_str(),
            "integrity": self.integrity.as_str(),
            "sources": self.sources,
        })
    }

    fn apply_headers(&self, mut req: reqwest::RequestBuilder) -> reqwest::RequestBuilder {
        req = req
            .header(
                "x-lupum-spoor-confidentiality",
                self.confidentiality.as_str(),
            )
            .header("x-lupum-spoor-integrity", self.integrity.as_str());
        if !self.sources.is_empty() {
            let joined = self
                .sources
                .iter()
                .map(u8::to_string)
                .collect::<Vec<_>>()
                .join(",");
            req = req.header("x-lupum-spoor-sources", joined);
        }
        req
    }
}

/// Validated `wolves::spoor` trail snapshot returned by the gateway on responses and denials.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SpoorTrail {
    /// Final confidentiality level on the trail.
    pub confidentiality: SpoorConfidentiality,
    /// Final integrity level on the trail.
    pub integrity: SpoorIntegrity,
    /// Sorted unique registered source indices (`0..128`).
    pub sources: Vec<u8>,
}

impl SpoorTrail {
    /// Parses and validates a `spoor_trail` JSON object from an untrusted gateway response.
    ///
    /// Requires exact `confidentiality`, `integrity`, and `sources` fields; returns `None` if any
    /// required field is missing, any unknown field is present, any source index is outside
    /// `0..128`, or the array exceeds [`MAX_SPOOR_SOURCES`].
    pub fn from_json(value: &Value) -> Option<Self> {
        let obj = value.as_object()?;
        if obj.len() != 3 {
            return None;
        }
        let confidentiality = SpoorConfidentiality::parse(obj.get("confidentiality")?.as_str()?)?;
        let integrity = SpoorIntegrity::parse(obj.get("integrity")?.as_str()?)?;
        let arr = obj.get("sources")?.as_array()?;
        if arr.len() > MAX_SPOOR_SOURCES {
            return None;
        }
        let mut sources = Vec::with_capacity(arr.len());
        for item in arr {
            let raw = item.as_u64()?;
            let idx = u8::try_from(raw).ok()?;
            if usize::from(idx) >= MAX_SPOOR_SOURCES {
                return None;
            }
            if let Err(pos) = sources.binary_search(&idx) {
                sources.insert(pos, idx);
            }
        }
        Some(Self {
            confidentiality,
            integrity,
            sources,
        })
    }

    /// Compact terminal badge summarizing confidentiality, integrity, rises, and source count
    /// (for example `pub/T`, `cnf/U+2 s1`, or `rst/T+1 s2`).
    pub fn compact_badge(&self, rises: Option<u32>) -> String {
        let conf = match self.confidentiality {
            SpoorConfidentiality::Public => "pub",
            SpoorConfidentiality::Internal => "int",
            SpoorConfidentiality::Confidential => "cnf",
            SpoorConfidentiality::Restricted => "rst",
        };
        let integ = match self.integrity {
            SpoorIntegrity::Trusted => "T",
            SpoorIntegrity::Untrusted => "U",
        };
        let mut out = format!("{conf}/{integ}");
        if let Some(r) = rises
            && r > 0
        {
            out.push('+');
            out.push_str(&r.to_string());
        }
        if !self.sources.is_empty() {
            out.push_str(" s");
            out.push_str(&self.sources.len().to_string());
        }
        out
    }

    /// Verbose single-line badge for live SSE alerts (for example `restricted/trusted src=[4,9]`).
    pub fn stream_badge(&self) -> String {
        let base = format!(
            "{}/{}",
            self.confidentiality.as_str(),
            self.integrity.as_str()
        );
        if self.sources.is_empty() {
            return base;
        }
        const MAX_DISPLAY_SOURCES: usize = 6;
        let shown: Vec<String> = self
            .sources
            .iter()
            .take(MAX_DISPLAY_SOURCES)
            .map(u8::to_string)
            .collect();
        if self.sources.len() > MAX_DISPLAY_SOURCES {
            format!(
                "{base} src=[{},+{}]",
                shown.join(","),
                self.sources.len() - MAX_DISPLAY_SOURCES
            )
        } else {
            format!("{base} src=[{}]", shown.join(","))
        }
    }
}

impl<'de> Deserialize<'de> for SpoorConfidentiality {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        struct ConfidentialityVisitor;

        impl serde::de::Visitor<'_> for ConfidentialityVisitor {
            type Value = SpoorConfidentiality;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a canonical spoor confidentiality string")
            }

            fn visit_str<E>(self, value: &str) -> Result<Self::Value, E>
            where
                E: serde::de::Error,
            {
                SpoorConfidentiality::parse(value)
                    .ok_or_else(|| E::custom("invalid spoor confidentiality"))
            }
        }

        deserializer.deserialize_any(ConfidentialityVisitor)
    }
}

impl<'de> Deserialize<'de> for SpoorIntegrity {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        struct IntegrityVisitor;

        impl serde::de::Visitor<'_> for IntegrityVisitor {
            type Value = SpoorIntegrity;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a canonical spoor integrity string")
            }

            fn visit_str<E>(self, value: &str) -> Result<Self::Value, E>
            where
                E: serde::de::Error,
            {
                SpoorIntegrity::parse(value).ok_or_else(|| E::custom("invalid spoor integrity"))
            }
        }

        deserializer.deserialize_any(IntegrityVisitor)
    }
}

struct BoundedSourceIndex(u8);

impl<'de> Deserialize<'de> for BoundedSourceIndex {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        struct SourceIndexVisitor;

        impl serde::de::Visitor<'_> for SourceIndexVisitor {
            type Value = BoundedSourceIndex;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, "an integer source index in 0..{MAX_SPOOR_SOURCES}")
            }

            fn visit_u64<E>(self, value: u64) -> Result<Self::Value, E>
            where
                E: serde::de::Error,
            {
                let idx = u8::try_from(value)
                    .ok()
                    .filter(|&i| usize::from(i) < MAX_SPOOR_SOURCES)
                    .ok_or_else(|| E::custom("spoor source index must be in 0..128"))?;
                Ok(BoundedSourceIndex(idx))
            }

            fn visit_i64<E>(self, value: i64) -> Result<Self::Value, E>
            where
                E: serde::de::Error,
            {
                let idx = u8::try_from(value)
                    .ok()
                    .filter(|&i| usize::from(i) < MAX_SPOOR_SOURCES)
                    .ok_or_else(|| E::custom("spoor source index must be in 0..128"))?;
                Ok(BoundedSourceIndex(idx))
            }

            fn visit_str<E>(self, _value: &str) -> Result<Self::Value, E>
            where
                E: serde::de::Error,
            {
                Err(E::custom("spoor source index must be an integer in 0..128"))
            }
        }

        deserializer.deserialize_any(SourceIndexVisitor)
    }
}

struct BoundedSpoorSources(Vec<u8>);

impl<'de> Deserialize<'de> for BoundedSpoorSources {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        struct BoundedSourcesVisitor;

        impl<'de> serde::de::Visitor<'de> for BoundedSourcesVisitor {
            type Value = BoundedSpoorSources;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(
                    f,
                    "an array of at most {MAX_SPOOR_SOURCES} source indices in 0..{MAX_SPOOR_SOURCES}"
                )
            }

            fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
            where
                A: serde::de::SeqAccess<'de>,
            {
                let cap = seq.size_hint().unwrap_or(0).min(MAX_SPOOR_SOURCES);
                let mut sources = Vec::with_capacity(cap);
                let mut seen = 0usize;
                while let Some(BoundedSourceIndex(idx)) = seq.next_element()? {
                    seen += 1;
                    if seen > MAX_SPOOR_SOURCES {
                        return Err(serde::de::Error::custom(format!(
                            "spoor sources array exceeds maximum of {MAX_SPOOR_SOURCES} entries"
                        )));
                    }
                    if let Err(pos) = sources.binary_search(&idx) {
                        sources.insert(pos, idx);
                    }
                }
                Ok(BoundedSpoorSources(sources))
            }

            fn visit_str<E>(self, _value: &str) -> Result<Self::Value, E>
            where
                E: serde::de::Error,
            {
                Err(serde::de::Error::custom(
                    "spoor_trail.sources must be an array",
                ))
            }
        }

        deserializer.deserialize_any(BoundedSourcesVisitor)
    }
}

enum SpoorTrailField {
    Confidentiality,
    Integrity,
    Sources,
}

impl<'de> Deserialize<'de> for SpoorTrailField {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        struct FieldVisitor;

        impl serde::de::Visitor<'_> for FieldVisitor {
            type Value = SpoorTrailField;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a spoor_trail field name")
            }

            fn visit_str<E>(self, value: &str) -> Result<Self::Value, E>
            where
                E: serde::de::Error,
            {
                match value {
                    "confidentiality" => Ok(SpoorTrailField::Confidentiality),
                    "integrity" => Ok(SpoorTrailField::Integrity),
                    "sources" => Ok(SpoorTrailField::Sources),
                    _ => Err(E::custom("unknown spoor_trail field")),
                }
            }
        }

        deserializer.deserialize_any(FieldVisitor)
    }
}

impl<'de> Deserialize<'de> for SpoorTrail {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        struct SpoorTrailVisitor;

        impl<'de> serde::de::Visitor<'de> for SpoorTrailVisitor {
            type Value = SpoorTrail;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str(
                    "a spoor_trail JSON object with confidentiality, integrity, and sources",
                )
            }

            fn visit_map<A>(self, mut map: A) -> Result<Self::Value, A::Error>
            where
                A: serde::de::MapAccess<'de>,
            {
                let mut confidentiality: Option<SpoorConfidentiality> = None;
                let mut integrity: Option<SpoorIntegrity> = None;
                let mut sources: Option<Vec<u8>> = None;
                while let Some(field) = map.next_key::<SpoorTrailField>()? {
                    match field {
                        SpoorTrailField::Confidentiality => {
                            if confidentiality.is_some() {
                                return Err(serde::de::Error::custom(
                                    "duplicate spoor_trail field: confidentiality",
                                ));
                            }
                            confidentiality = Some(map.next_value()?);
                        }
                        SpoorTrailField::Integrity => {
                            if integrity.is_some() {
                                return Err(serde::de::Error::custom(
                                    "duplicate spoor_trail field: integrity",
                                ));
                            }
                            integrity = Some(map.next_value()?);
                        }
                        SpoorTrailField::Sources => {
                            if sources.is_some() {
                                return Err(serde::de::Error::custom(
                                    "duplicate spoor_trail field: sources",
                                ));
                            }
                            sources = Some(map.next_value::<BoundedSpoorSources>()?.0);
                        }
                    }
                }
                let confidentiality = confidentiality.ok_or_else(|| {
                    serde::de::Error::custom("missing required spoor_trail field: confidentiality")
                })?;
                let integrity = integrity.ok_or_else(|| {
                    serde::de::Error::custom("missing required spoor_trail field: integrity")
                })?;
                let sources = sources.ok_or_else(|| {
                    serde::de::Error::custom("missing required spoor_trail field: sources")
                })?;
                Ok(SpoorTrail {
                    confidentiality,
                    integrity,
                    sources,
                })
            }

            fn visit_str<E>(self, _value: &str) -> Result<Self::Value, E>
            where
                E: serde::de::Error,
            {
                Err(serde::de::Error::custom(
                    "spoor_trail must be a JSON object",
                ))
            }
        }

        deserializer.deserialize_any(SpoorTrailVisitor)
    }
}

fn looks_like_secret_token(token: &str) -> bool {
    const SECRET_PREFIXES: &[&str] = &[
        "sk-",
        "sk-ant-",
        "sk-proj-",
        "AIza",
        "ghp_",
        "gho_",
        "github_pat_",
        "AKIA",
        "ASIA",
        "xoxb-",
        "xoxp-",
        "lupum_",
        "glpat-",
    ];
    if SECRET_PREFIXES
        .iter()
        .any(|prefix| token.starts_with(prefix) && token.len() > prefix.len() + 3)
    {
        return true;
    }
    if token.starts_with("eyJ") && token.matches('.').count() >= 2 && token.len() >= 20 {
        return true;
    }
    false
}

fn is_auth_scheme(word: &str) -> bool {
    matches!(
        word.to_ascii_lowercase().as_str(),
        "bearer" | "basic" | "token" | "digest" | "apikey"
    )
}

fn is_secret_key_name(key: &str) -> bool {
    matches!(
        key.to_ascii_lowercase().as_str(),
        "api_key"
            | "api-key"
            | "apikey"
            | "token"
            | "id_token"
            | "auth_token"
            | "session_token"
            | "secret"
            | "password"
            | "passwd"
            | "authorization"
            | "x-api-key"
            | "x-goog-api-key"
            | "access_token"
            | "access-token"
            | "refresh_token"
            | "refresh-token"
            | "client_secret"
            | "client-secret"
            | "bearer"
    )
}

fn redact_credentials(raw: &str, configured_secret: Option<&str>) -> String {
    redact_credentials_depth(raw, configured_secret, 0)
}

fn redact_credentials_depth(raw: &str, configured_secret: Option<&str>, depth: usize) -> String {
    const MAX_REDACT_QUOTE_DEPTH: usize = 4;
    let mut text = if let Some(secret) = configured_secret.filter(|s| !s.is_empty()) {
        raw.replace(secret, "[REDACTED]")
    } else {
        raw.to_owned()
    };

    // Redact PEM private key blocks/headers linearly without backtracking.
    if text.contains("-----BEGIN ") && text.contains("PRIVATE KEY-----") {
        let mut scrubbed = String::with_capacity(text.len());
        let mut rest = text.as_str();
        while let Some(start) = rest.find("-----BEGIN ") {
            scrubbed.push_str(&rest[..start]);
            let after_start = &rest[start..];
            if let Some(end_header) = after_start.find("-----") {
                let after_begin_delim = &after_start[end_header + 5..];
                if let Some(close_hdr) = after_begin_delim.find("-----") {
                    let header_label = &after_begin_delim[..close_hdr];
                    if header_label.contains("PRIVATE KEY") {
                        scrubbed.push_str("[REDACTED_PEM]");
                        let body_start = end_header + 5 + close_hdr + 5;
                        let body = &after_start[body_start..];
                        if let Some(end_idx) = body.find("-----END ")
                            && let Some(end_close) = body[end_idx + 9..].find("-----")
                        {
                            rest = &body[end_idx + 9 + end_close + 5..];
                            continue;
                        }
                        rest = "";
                        break;
                    }
                }
            }
            scrubbed.push_str("-----BEGIN ");
            rest = &rest[start + 11..];
        }
        scrubbed.push_str(rest);
        text = scrubbed;
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum RedactState {
        Normal,
        ExpectSeparator,
        ExpectOptionalSeparatorThenValue,
        ExpectValue,
    }

    let is_value_delim = |c: char| -> bool {
        c.is_whitespace()
            || matches!(
                c,
                ',' | ';'
                    | '"'
                    | '\''
                    | '('
                    | ')'
                    | '['
                    | ']'
                    | '{'
                    | '}'
                    | '<'
                    | '>'
                    | '?'
                    | '&'
                    | '#'
            )
    };
    let is_word_delim = |c: char| -> bool { is_value_delim(c) || matches!(c, '=' | ':') };

    let bytes = text.as_bytes();
    let mut out = String::with_capacity(text.len());
    let mut i = 0usize;
    let mut state = RedactState::Normal;

    while i < bytes.len() {
        let ch = text[i..].chars().next().unwrap();

        if ch.is_whitespace() {
            out.push(ch);
            i += ch.len_utf8();
            continue;
        }

        if matches!(ch, '=' | ':') && state != RedactState::ExpectValue {
            out.push(ch);
            i += ch.len_utf8();
            if matches!(
                state,
                RedactState::ExpectSeparator | RedactState::ExpectOptionalSeparatorThenValue
            ) {
                state = RedactState::ExpectValue;
            }
            continue;
        }

        if matches!(ch, '"' | '\'') {
            let quote = ch;
            let quote_start = i;
            i += quote.len_utf8();
            let inner_start = i;
            let mut escaped = false;
            let mut closed = false;
            let mut inner_end = bytes.len();
            while i < bytes.len() {
                let c = text[i..].chars().next().unwrap();
                if escaped {
                    escaped = false;
                    i += c.len_utf8();
                    continue;
                }
                if c == '\\' {
                    escaped = true;
                    i += c.len_utf8();
                    continue;
                }
                if c == quote {
                    inner_end = i;
                    i += c.len_utf8();
                    closed = true;
                    break;
                }
                i += c.len_utf8();
            }
            let inner = &text[inner_start..inner_end];
            if matches!(
                state,
                RedactState::ExpectValue | RedactState::ExpectOptionalSeparatorThenValue
            ) {
                out.push(quote);
                out.push_str("[REDACTED]");
                if closed {
                    out.push(quote);
                }
                state = RedactState::Normal;
            } else if is_secret_key_name(inner.trim()) {
                out.push_str(&text[quote_start..i]);
                state = RedactState::ExpectSeparator;
            } else if looks_like_secret_token(inner.trim()) {
                out.push(quote);
                out.push_str("[REDACTED]");
                if closed {
                    out.push(quote);
                }
                state = RedactState::Normal;
            } else if depth < MAX_REDACT_QUOTE_DEPTH {
                // Scan inside non-key quoted strings too (e.g. prose mentioning `Bearer ...`).
                out.push(quote);
                out.push_str(&redact_credentials_depth(inner, None, depth + 1));
                if closed {
                    out.push(quote);
                }
                state = RedactState::Normal;
            } else {
                out.push(quote);
                out.push_str("[REDACTED]");
                if closed {
                    out.push(quote);
                }
                state = RedactState::Normal;
            }
            continue;
        }

        if is_value_delim(ch) {
            out.push(ch);
            i += ch.len_utf8();
            state = RedactState::Normal;
            continue;
        }

        if matches!(
            state,
            RedactState::ExpectValue | RedactState::ExpectOptionalSeparatorThenValue
        ) {
            // Consume the entire unquoted sensitive value (including embedded `:` and `=` such as
            // `tenant:opaqueSecret` or base64 `==` padding) up to the next structural/query delimiter.
            let start = i;
            while i < bytes.len() {
                let c = text[i..].chars().next().unwrap();
                if is_value_delim(c) {
                    break;
                }
                i += c.len_utf8();
            }
            let value = &text[start..i];
            let followed_by_whitespace = text[i..].chars().next().is_some_and(char::is_whitespace);
            if state == RedactState::ExpectValue && is_auth_scheme(value) && followed_by_whitespace
            {
                out.push_str(value);
            } else {
                out.push_str("[REDACTED]");
                state = RedactState::Normal;
            }
            continue;
        }

        let start = i;
        while i < bytes.len() {
            let c = text[i..].chars().next().unwrap();
            if is_word_delim(c) {
                break;
            }
            i += c.len_utf8();
        }
        let word = &text[start..i];

        if is_auth_scheme(word) {
            out.push_str(word);
            state = RedactState::ExpectOptionalSeparatorThenValue;
        } else if is_secret_key_name(word) {
            out.push_str(word);
            state = RedactState::ExpectSeparator;
        } else if looks_like_secret_token(word) {
            out.push_str("[REDACTED]");
            state = RedactState::Normal;
        } else {
            out.push_str(word);
            state = RedactState::Normal;
        }
    }
    out
}

fn sanitize_diagnostic(raw: &str, max_chars: usize, configured_secret: Option<&str>) -> String {
    let redacted = redact_credentials(raw, configured_secret);
    let mut out = String::new();
    for (count, ch) in redacted.chars().enumerate() {
        if count >= max_chars {
            out.push_str("...");
            break;
        }
        if ch.is_control() {
            out.push(' ');
        } else {
            out.push(ch);
        }
    }
    out.trim().to_owned()
}

fn sanitize_error_code(raw: &str, configured_secret: Option<&str>) -> Option<String> {
    let trimmed = raw.trim();
    if trimmed.is_empty()
        || trimmed.len() > MAX_ERROR_META_CHARS
        || configured_secret
            .filter(|s| !s.is_empty())
            .is_some_and(|s| trimmed.contains(s))
        || looks_like_secret_token(trimmed)
        || !trimmed
            .bytes()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || matches!(b, b'_' | b'-'))
    {
        return None;
    }
    Some(trimmed.to_owned())
}

fn sanitize_request_id(raw: &str, configured_secret: Option<&str>) -> Option<String> {
    let trimmed = raw.trim();
    if trimmed.is_empty()
        || trimmed.len() > MAX_ERROR_META_CHARS
        || configured_secret
            .filter(|s| !s.is_empty())
            .is_some_and(|s| trimmed.contains(s))
        || looks_like_secret_token(trimmed)
        || !trimmed
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.'))
    {
        return None;
    }
    Some(trimmed.to_owned())
}

/// Typed client transport errors.
#[derive(Debug)]
pub enum ClientError {
    /// Invalid or unsupported gateway base URL or configuration.
    InvalidUrl(String),
    /// Invalid caller-supplied request argument caught before network dispatch.
    InvalidArgument(String),
    /// Network or timeout failure reaching `lupum`.
    Transport(String),
    /// Gateway returned a non-2xx HTTP status.
    HttpStatus {
        /// Returned HTTP status code.
        status: StatusCode,
        /// Optional machine-readable error code from Lupum's structured JSON error envelope.
        error_code: Option<String>,
        /// Optional correlation identifier from `X-Lupum-Request-Id` or `ErrorBody.request_id`.
        request_id: Option<String>,
        /// Redacted detail message or body excerpt.
        detail: String,
        /// Validated `wolves::spoor` trail snapshot attached to flow-denial responses, if present.
        spoor_trail: Option<SpoorTrail>,
    },
    /// JSON decoding error.
    Decode(serde_json::Error),
}

impl ClientError {
    /// Returns `true` when the gateway rejected this request with `error == "spoor_flow_denied"`.
    pub fn is_spoor_flow_denied(&self) -> bool {
        matches!(
            self,
            Self::HttpStatus {
                error_code: Some(code),
                ..
            } if code == "spoor_flow_denied"
        )
    }

    /// Returns the validated `wolves::spoor` trail attached to an HTTP error response, if any.
    pub fn spoor_trail(&self) -> Option<&SpoorTrail> {
        match self {
            Self::HttpStatus { spoor_trail, .. } => spoor_trail.as_ref(),
            _ => None,
        }
    }
}

impl fmt::Display for ClientError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidUrl(msg) => write!(f, "invalid gateway url: {msg}"),
            Self::InvalidArgument(msg) => write!(f, "invalid client argument: {msg}"),
            Self::Transport(msg) => write!(f, "gateway transport error: {msg}"),
            Self::HttpStatus {
                status,
                error_code,
                request_id,
                detail,
                ..
            } => match (error_code.as_deref(), request_id.as_deref()) {
                (Some(code), Some(req_id)) => {
                    write!(
                        f,
                        "gateway returned HTTP {status} [{code}, req={req_id}]: {detail}"
                    )
                }
                (Some(code), None) => {
                    write!(f, "gateway returned HTTP {status} [{code}]: {detail}")
                }
                (None, Some(req_id)) => {
                    write!(f, "gateway returned HTTP {status} [req={req_id}]: {detail}")
                }
                (None, None) => write!(f, "gateway returned HTTP {status}: {detail}"),
            },
            Self::Decode(err) => write!(f, "failed to decode gateway JSON: {err}"),
        }
    }
}

impl std::error::Error for ClientError {}

/// Async HTTP/HTTPS + SSE client for querying and controlling a `lupum` gateway.
///
/// Supports both local `http://127.0.0.1:8080` and TLS path-prefixed production
/// endpoints such as `https://lupum.io/api`, with optional `Authorization: Bearer` auth.
#[derive(Clone)]
pub struct LupumClient {
    base_url: String,
    timeout: Duration,
    bearer_token: Option<String>,
    client: reqwest::Client,
}

impl fmt::Debug for LupumClient {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("LupumClient")
            .field("base_url", &self.base_url)
            .field("timeout", &self.timeout)
            .field(
                "bearer_token",
                &self.bearer_token.as_ref().map(|_| "<redacted>"),
            )
            .finish()
    }
}

/// Backward-compatible alias for [`LupumClient`].
pub type LuposClient = LupumClient;

impl LupumClient {
    /// Validates `base_url` (`http://` or `https://`, optional path prefix, no query) and builds a client.
    pub fn new(base_url: impl Into<String>, timeout: Duration) -> Result<Self, ClientError> {
        let trimmed = base_url.into().trim().trim_end_matches('/').to_owned();
        let parsed: Uri = trimmed
            .parse()
            .map_err(|e| ClientError::InvalidUrl(format!("{e}")))?;
        if !matches!(parsed.scheme_str(), Some("http" | "https"))
            || parsed.authority().is_none()
            || parsed.query().is_some()
        {
            return Err(ClientError::InvalidUrl(
                "lupi expects an http:// or https:// gateway base URL without query string".into(),
            ));
        }
        if timeout.is_zero() {
            return Err(ClientError::InvalidUrl(
                "lupi timeout must be non-zero".into(),
            ));
        }
        let client = reqwest::Client::builder()
            .redirect(reqwest::redirect::Policy::none())
            .no_proxy()
            .build()
            .map_err(|e| ClientError::Transport(format!("failed to build HTTP/TLS client: {e}")))?;
        Ok(Self {
            base_url: trimmed,
            timeout,
            bearer_token: None,
            client,
        })
    }

    /// Attaches an `Authorization: Bearer <token>` credential to all outgoing requests.
    pub fn with_bearer_token(mut self, token: impl Into<String>) -> Result<Self, ClientError> {
        let tok = token.into();
        if tok.trim().is_empty() || HeaderValue::from_str(&format!("Bearer {tok}")).is_err() {
            return Err(ClientError::InvalidUrl(
                "bearer token must be non-empty valid HTTP header bytes".into(),
            ));
        }
        self.bearer_token = Some(tok);
        Ok(self)
    }

    /// Returns the normalized base URL.
    pub fn base_url(&self) -> &str {
        &self.base_url
    }

    /// Fetches `GET /v1/metrics`.
    pub async fn fetch_metrics(&self) -> Result<MetricsView, ClientError> {
        let bytes = self.get_bytes("/v1/metrics").await?;
        serde_json::from_slice(&bytes).map_err(ClientError::Decode)
    }

    /// Fetches `GET /v1/episodes?limit=<limit>`.
    pub async fn fetch_episodes(&self, limit: usize) -> Result<EpisodesEnvelope, ClientError> {
        let bytes = self
            .get_bytes(&format!("/v1/episodes?limit={limit}"))
            .await?;
        serde_json::from_slice(&bytes).map_err(ClientError::Decode)
    }

    /// Fetches `GET /v1/episodes/{episode_id}`.
    pub async fn get_episode(&self, episode_id: u64) -> Result<Value, ClientError> {
        let bytes = self
            .get_bytes(&format!("/v1/episodes/{episode_id}"))
            .await?;
        serde_json::from_slice(&bytes).map_err(ClientError::Decode)
    }

    /// Fetches `GET /v1/policy` (active routing policy + `lupo` optimizer settings).
    pub async fn fetch_policy(&self) -> Result<Value, ClientError> {
        let bytes = self.get_bytes("/v1/policy").await?;
        serde_json::from_slice(&bytes).map_err(ClientError::Decode)
    }

    /// Fetches `GET /v1/policy/history`.
    pub async fn fetch_policy_history(&self) -> Result<Value, ClientError> {
        let bytes = self.get_bytes("/v1/policy/history").await?;
        serde_json::from_slice(&bytes).map_err(ClientError::Decode)
    }

    /// Fetches `GET /v1/routes` (active routes annotated with retained telemetry).
    pub async fn fetch_routes(&self) -> Result<Value, ClientError> {
        let bytes = self.get_bytes("/v1/routes").await?;
        serde_json::from_slice(&bytes).map_err(ClientError::Decode)
    }

    /// Updates a route's weight, availability, context cap, or cost via `PATCH /v1/routes/{route_id}`.
    pub async fn update_route(&self, route_id: &str, patch: &Value) -> Result<Value, ClientError> {
        validate_route_id_segment(route_id)?;
        self.patch_json(&format!("/v1/routes/{route_id}"), patch)
            .await
    }

    /// Dynamically registers a new route via `POST /v1/routes`.
    pub async fn add_route(&self, spec: &Value) -> Result<Value, ClientError> {
        self.post_json("/v1/routes", spec).await
    }

    /// Fetches `GET /v1/verifiers` (registered verifiers and inline verifier kinds).
    pub async fn list_verifiers(&self) -> Result<Value, ClientError> {
        let bytes = self.get_bytes("/v1/verifiers").await?;
        serde_json::from_slice(&bytes).map_err(ClientError::Decode)
    }

    /// Runs a concurrent multi-sample RLVR rollout cohort via `POST /v1/rollouts`.
    pub async fn run_rollouts(&self, spec: &Value) -> Result<Value, ClientError> {
        self.post_json("/v1/rollouts", spec).await
    }

    /// Sends a single prompt via `POST /v1/messages` with gateway-managed session/request IDs.
    pub async fn send_turn(
        &self,
        prompt: &str,
        route_hint: Option<&str>,
        task_group: Option<&str>,
    ) -> Result<Value, ClientError> {
        self.send_turn_with_spoor(prompt, route_hint, task_group, None)
            .await
    }

    /// Sends a single prompt via `POST /v1/messages` with an optional [`SpoorFloor`].
    pub async fn send_turn_with_spoor(
        &self,
        prompt: &str,
        route_hint: Option<&str>,
        task_group: Option<&str>,
        spoor_floor: Option<&SpoorFloor>,
    ) -> Result<Value, ClientError> {
        let mut body = serde_json::Map::new();
        body.insert("prompt".to_owned(), Value::String(prompt.to_owned()));
        if let Some(hint) = route_hint {
            body.insert("route_hint".to_owned(), Value::String(hint.to_owned()));
        }
        if let Some(group) = task_group {
            body.insert("task_group".to_owned(), Value::String(group.to_owned()));
        }
        if let Some(floor) = spoor_floor {
            body.insert("spoor_floor".to_owned(), floor.to_json());
        }
        self.post_json("/v1/messages", &Value::Object(body)).await
    }

    /// Sends a non-streaming OpenAI-compatible `POST /v1/chat/completions` request, attaching
    /// `x-lupum-spoor-*` headers when `spoor_floor` is provided.
    ///
    /// Rejects non-object payloads and `stream: true` before network dispatch because this method
    /// decodes a single JSON completion body rather than an SSE event stream.
    pub async fn chat_completions(
        &self,
        payload: &Value,
        spoor_floor: Option<&SpoorFloor>,
    ) -> Result<Value, ClientError> {
        let Some(obj) = payload.as_object() else {
            return Err(ClientError::InvalidArgument(
                "chat_completions payload must be a JSON object".into(),
            ));
        };
        if let Some(stream) = obj.get("stream") {
            match stream.as_bool() {
                Some(false) => {}
                Some(true) => {
                    return Err(ClientError::InvalidArgument(
                        "chat_completions does not support stream=true; use non-streaming requests"
                            .into(),
                    ));
                }
                None => {
                    return Err(ClientError::InvalidArgument(
                        "chat_completions stream field must be a boolean".into(),
                    ));
                }
            }
        }
        self.post_json_with_spoor_headers("/v1/chat/completions", payload, spoor_floor)
            .await
    }

    /// Rolls back the active routing policy to `target_version` via `POST /v1/optimizer/rollback`.
    pub async fn rollback_policy(&self, target_version: u64) -> Result<Value, ClientError> {
        self.rollback_policy_checked(target_version, None).await
    }

    /// Rolls back the active routing policy with an optional optimistic concurrency guard.
    pub async fn rollback_policy_checked(
        &self,
        target_version: u64,
        expected_policy_version: Option<u64>,
    ) -> Result<Value, ClientError> {
        let mut body = serde_json::Map::new();
        body.insert("target_version".to_owned(), Value::from(target_version));
        if let Some(expected) = expected_policy_version {
            body.insert("expected_policy_version".to_owned(), Value::from(expected));
        }
        self.post_json("/v1/optimizer/rollback", &Value::Object(body))
            .await
    }

    /// Cooperatively cancels an actively running autopilot session via `POST /v1/autopilot/runs/{session}/cancel`.
    pub async fn cancel_autopilot(&self, session_id: u64) -> Result<Value, ClientError> {
        self.post_json(
            &format!("/v1/autopilot/runs/{session_id}/cancel"),
            &json!({}),
        )
        .await
    }

    /// Lists retained autopilot sessions awaiting billing reconciliation or delayed resume via
    /// `GET /v1/autopilot/runs/pending`.
    pub async fn list_pending_autopilots(&self) -> Result<Value, ClientError> {
        let bytes = self.get_bytes("/v1/autopilot/runs/pending").await?;
        serde_json::from_slice(&bytes).map_err(ClientError::Decode)
    }

    /// Reconciles provider-measured billing for an unsettled autopilot session via
    /// `POST /v1/autopilot/runs/{session_id}/reconcile`, encoding exact `u128` token totals via
    /// `measured_tokens_str` so totals above `u64::MAX` settle losslessly.
    #[allow(clippy::too_many_arguments)]
    pub async fn reconcile_autopilot(
        &self,
        session_id: u64,
        request_id: u64,
        attempt_id: &str,
        measured_tokens: u128,
        measured_cost_micro_usd: u64,
        resume: bool,
    ) -> Result<Value, ClientError> {
        self.post_json(
            &format!("/v1/autopilot/runs/{session_id}/reconcile"),
            &json!({
                "request_id": request_id,
                "attempt_id": attempt_id,
                "measured_tokens_str": measured_tokens.to_string(),
                "measured_cost_micro_usd": measured_cost_micro_usd,
                "resume": resume,
            }),
        )
        .await
    }

    /// Resumes a settled autopilot session in `Ready` state via
    /// `POST /v1/autopilot/runs/{session_id}/resume`.
    pub async fn resume_autopilot(&self, session_id: u64) -> Result<Value, ClientError> {
        self.post_json(
            &format!("/v1/autopilot/runs/{session_id}/resume"),
            &json!({}),
        )
        .await
    }

    /// Sends a single normalized prompt via `POST /v1/messages`.
    pub async fn send_message(
        &self,
        session_id: u64,
        request_id: u64,
        prompt: &str,
        route_hint: Option<&str>,
        task_group: Option<&str>,
    ) -> Result<Value, ClientError> {
        self.send_message_with_spoor(session_id, request_id, prompt, route_hint, task_group, None)
            .await
    }

    /// Sends a single normalized prompt via `POST /v1/messages` with an optional [`SpoorFloor`].
    pub async fn send_message_with_spoor(
        &self,
        session_id: u64,
        request_id: u64,
        prompt: &str,
        route_hint: Option<&str>,
        task_group: Option<&str>,
        spoor_floor: Option<&SpoorFloor>,
    ) -> Result<Value, ClientError> {
        let mut body = serde_json::Map::new();
        body.insert("session_id".to_owned(), Value::from(session_id));
        body.insert("request_id".to_owned(), Value::from(request_id));
        if let Some(hint) = route_hint {
            body.insert("route_hint".to_owned(), Value::String(hint.to_owned()));
        }
        if let Some(group) = task_group {
            body.insert("task_group".to_owned(), Value::String(group.to_owned()));
        }
        body.insert(
            "messages".to_owned(),
            json!([{"role": "user", "content": prompt}]),
        );
        if let Some(floor) = spoor_floor {
            body.insert("spoor_floor".to_owned(), floor.to_json());
        }
        self.post_json("/v1/messages", &Value::Object(body)).await
    }

    /// Launches a `loopem` closed-loop autopilot run via `POST /v1/autopilot/runs`.
    pub async fn run_autopilot(
        &self,
        session_id: u64,
        first_request_id: u64,
        goal: &str,
        max_turns: u32,
    ) -> Result<Value, ClientError> {
        self.run_autopilot_with_spoor(session_id, first_request_id, goal, max_turns, None)
            .await
    }

    /// Launches a `loopem` closed-loop autopilot run via `POST /v1/autopilot/runs` with an optional
    /// [`SpoorFloor`].
    pub async fn run_autopilot_with_spoor(
        &self,
        session_id: u64,
        first_request_id: u64,
        goal: &str,
        max_turns: u32,
        spoor_floor: Option<&SpoorFloor>,
    ) -> Result<Value, ClientError> {
        let mut body = serde_json::Map::new();
        body.insert("session_id".to_owned(), Value::from(session_id));
        body.insert("first_request_id".to_owned(), Value::from(first_request_id));
        body.insert("goal".to_owned(), Value::String(goal.to_owned()));
        body.insert("max_turns".to_owned(), Value::from(max_turns));
        if let Some(floor) = spoor_floor {
            body.insert("spoor_floor".to_owned(), floor.to_json());
        }
        self.post_json("/v1/autopilot/runs", &Value::Object(body))
            .await
    }

    /// Invokes `POST /v1/optimizer/evaluate` (optionally applying approved updates).
    pub async fn evaluate_optimizer(&self, apply: bool) -> Result<Value, ClientError> {
        self.evaluate_optimizer_checked(apply, None).await
    }

    /// Invokes `POST /v1/optimizer/evaluate` with an optional optimistic concurrency guard.
    pub async fn evaluate_optimizer_checked(
        &self,
        apply: bool,
        expected_policy_version: Option<u64>,
    ) -> Result<Value, ClientError> {
        let mut body = serde_json::Map::new();
        body.insert("apply".to_owned(), Value::from(apply));
        if let Some(expected) = expected_policy_version {
            body.insert("expected_policy_version".to_owned(), Value::from(expected));
        }
        self.post_json("/v1/optimizer/evaluate", &Value::Object(body))
            .await
    }

    /// Queries durable log records via `GET /v1/log?from=<from>&limit=<limit>`.
    pub async fn fetch_log_range(&self, from: u64, limit: usize) -> Result<Value, ClientError> {
        let bytes = self
            .get_bytes(&format!("/v1/log?from={from}&limit={limit}"))
            .await?;
        serde_json::from_slice(&bytes).map_err(ClientError::Decode)
    }

    /// Requests checkpoint-validated storage compaction via `POST /v1/storage/compact`.
    pub async fn compact_storage(&self, up_to_offset: u64) -> Result<Value, ClientError> {
        self.post_json(
            "/v1/storage/compact",
            &json!({"up_to_offset": up_to_offset}),
        )
        .await
    }

    /// Lists all built-in and custom registered agent tools via `GET /v1/tools`.
    pub async fn list_tools(&self) -> Result<Value, ClientError> {
        let bytes = self.get_bytes("/v1/tools").await?;
        serde_json::from_slice(&bytes).map_err(ClientError::Decode)
    }

    /// Lists all registered capability-gated plugins and active host license policy via
    /// `GET /v1/plugins`.
    pub async fn list_plugins(&self) -> Result<Value, ClientError> {
        let bytes = self.get_bytes("/v1/plugins").await?;
        serde_json::from_slice(&bytes).map_err(ClientError::Decode)
    }

    /// Invokes a registered capability-gated plugin via `POST /v1/plugins/{plugin_id}/invoke`
    /// with a verbatim UTF-8 JSON request body, returning the raw UTF-8 JSON response body
    /// without intermediate `serde_json::Value` float normalization or key collapsing.
    ///
    /// Validates `plugin_id` against the authoritative `PluginId` grammar
    /// (`[a-z0-9][a-z0-9._:-]{0,119}`, rejecting `..`, slashes, whitespace, and query/fragment
    /// delimiters) before constructing the request URL.
    pub async fn invoke_plugin_raw(
        &self,
        plugin_id: &str,
        raw_body_json: &str,
    ) -> Result<String, ClientError> {
        validate_plugin_id_segment(plugin_id)?;
        let bytes = self
            .post_raw_json(&format!("/v1/plugins/{plugin_id}/invoke"), raw_body_json)
            .await?;
        String::from_utf8(bytes.to_vec())
            .map_err(|err| ClientError::Transport(format!("non-UTF-8 plugin response: {err}")))
    }

    /// Convenience wrapper over [`Self::invoke_plugin_raw`] accepting and decoding `serde_json::Value`.
    pub async fn invoke_plugin(
        &self,
        plugin_id: &str,
        payload: &Value,
    ) -> Result<Value, ClientError> {
        let raw_req = serde_json::to_string(payload).map_err(ClientError::Decode)?;
        let raw_resp = self.invoke_plugin_raw(plugin_id, &raw_req).await?;
        serde_json::from_str(&raw_resp).map_err(ClientError::Decode)
    }

    /// Executes a bounded, Wolfgang-guarded tool-using agent loop via `POST /v1/agents/run`.
    pub async fn run_agent(&self, payload: &Value) -> Result<Value, ClientError> {
        self.post_json("/v1/agents/run", payload).await
    }

    /// Fetches real-time cost, token, pass-rate, latency, and circuit-health analytics via `GET /v1/analytics`.
    pub async fn fetch_analytics(
        &self,
        task_group: Option<&str>,
        session_id: Option<u64>,
    ) -> Result<Value, ClientError> {
        let mut params = Vec::new();
        if let Some(tg) = task_group {
            let encoded = encode_task_group_query_value(tg)?;
            params.push(format!("task_group={encoded}"));
        }
        if let Some(sid) = session_id {
            params.push(format!("session_id={sid}"));
        }
        let path = if params.is_empty() {
            "/v1/analytics".to_owned()
        } else {
            format!("/v1/analytics?{}", params.join("&"))
        };
        let bytes = self.get_bytes(&path).await?;
        serde_json::from_slice(&bytes).map_err(ClientError::Decode)
    }

    /// Resets a route's adaptive circuit breaker via `POST /v1/routes/{route_id}/circuit/reset`.
    pub async fn reset_route_circuit(&self, route_id: &str) -> Result<Value, ClientError> {
        validate_route_id_segment(route_id)?;
        self.post_json(&format!("/v1/routes/{route_id}/circuit/reset"), &json!({}))
            .await
    }

    /// Runs a multi-route RLVR benchmark suite via `POST /v1/evals/run`.
    pub async fn run_eval(&self, payload: &Value) -> Result<Value, ClientError> {
        self.post_json("/v1/evals/run", payload).await
    }

    /// Sends a JSON-RPC 2.0 Model Context Protocol request via `POST /v1/mcp`.
    pub async fn call_mcp(
        &self,
        method: &str,
        params: Option<&Value>,
        id: u64,
    ) -> Result<Value, ClientError> {
        let mut body = serde_json::Map::new();
        body.insert("jsonrpc".to_owned(), Value::String("2.0".to_owned()));
        body.insert("id".to_owned(), Value::from(id));
        body.insert("method".to_owned(), Value::String(method.to_owned()));
        if let Some(p) = params {
            body.insert("params".to_owned(), p.clone());
        }
        self.post_json("/v1/mcp", &Value::Object(body)).await
    }

    /// Connects to `GET /v1/stream` and forwards parsed SSE events onto `tx` until closed or dropped.
    pub async fn stream_events(&self, tx: mpsc::Sender<StreamLine>) -> Result<(), ClientError> {
        let url = format!("{}/v1/stream", self.base_url);
        let mut req = self.client.get(&url).header(ACCEPT, "text/event-stream");
        if let Some(tok) = &self.bearer_token {
            req = req.header(AUTHORIZATION, format!("Bearer {tok}"));
        }

        let mut resp = tokio::time::timeout(self.timeout, req.send())
            .await
            .map_err(|_| ClientError::Transport("timed out connecting to /v1/stream".into()))?
            .map_err(|e| {
                ClientError::Transport(sanitize_diagnostic(
                    &e.without_url().to_string(),
                    MAX_ERROR_DETAIL_CHARS,
                    self.bearer_token.as_deref(),
                ))
            })?;
        if !resp.status().is_success() {
            let request_id = resp
                .headers()
                .get("x-lupum-request-id")
                .and_then(|v| v.to_str().ok())
                .and_then(|raw| sanitize_request_id(raw, self.bearer_token.as_deref()));
            return Err(ClientError::HttpStatus {
                status: resp.status(),
                error_code: None,
                request_id,
                detail: "failed to open SSE stream".into(),
                spoor_trail: None,
            });
        }

        let mut pending: Vec<u8> = Vec::new();
        let mut current_event = "message".to_owned();
        let mut data_lines: Vec<String> = Vec::new();
        let mut data_bytes: usize = 0;
        while let Some(chunk) = resp.chunk().await.map_err(|e| {
            ClientError::Transport(sanitize_diagnostic(
                &e.without_url().to_string(),
                MAX_ERROR_DETAIL_CHARS,
                self.bearer_token.as_deref(),
            ))
        })? {
            let mut slice = chunk.as_ref();
            while !slice.is_empty() {
                if let Some(nl) = slice.iter().position(|&b| b == b'\n') {
                    let prefix = &slice[..nl];
                    if pending.len().saturating_add(prefix.len()) > MAX_SSE_LINE_BYTES {
                        return Err(ClientError::Transport(
                            "SSE stream line exceeded maximum buffer limit".into(),
                        ));
                    }
                    pending.extend_from_slice(prefix);
                    let trimmed = pending.strip_suffix(b"\r").unwrap_or(&pending);
                    let raw_line = String::from_utf8_lossy(trimmed);
                    if let Some(ev) = raw_line.strip_prefix("event:") {
                        current_event = ev.trim().to_owned();
                    } else if let Some(data) = raw_line.strip_prefix("data:") {
                        let piece = data.strip_prefix(' ').unwrap_or(data);
                        data_bytes = data_bytes.saturating_add(piece.len()).saturating_add(1);
                        if data_bytes > MAX_SSE_LINE_BYTES {
                            return Err(ClientError::Transport(
                                "SSE event data exceeded maximum buffer limit".into(),
                            ));
                        }
                        data_lines.push(piece.to_owned());
                    } else if raw_line.is_empty() {
                        if !data_lines.is_empty() {
                            let joined = data_lines.join("\n");
                            let line = summarize_sse_payload(&current_event, joined.trim());
                            data_lines.clear();
                            data_bytes = 0;
                            if tx.send(line).await.is_err() {
                                return Ok(());
                            }
                        }
                        current_event = "message".to_owned();
                    }
                    pending.clear();
                    slice = &slice[nl + 1..];
                } else {
                    if pending.len().saturating_add(slice.len()) > MAX_SSE_LINE_BYTES {
                        return Err(ClientError::Transport(
                            "SSE stream line exceeded maximum buffer limit".into(),
                        ));
                    }
                    pending.extend_from_slice(slice);
                    break;
                }
            }
        }
        if !data_lines.is_empty() {
            let joined = data_lines.join("\n");
            let line = summarize_sse_payload(&current_event, joined.trim());
            let _ = tx.send(line).await;
        }
        Ok(())
    }

    async fn get_bytes(&self, path: &str) -> Result<Bytes, ClientError> {
        let url = format!("{}{}", self.base_url, path);
        let mut req = self.client.get(&url);
        if let Some(tok) = &self.bearer_token {
            req = req.header(AUTHORIZATION, format!("Bearer {tok}"));
        }
        self.send_bounded(req).await
    }

    async fn post_raw_json(&self, path: &str, raw_json: &str) -> Result<Bytes, ClientError> {
        let url = format!("{}{path}", self.base_url);
        let mut req = self
            .client
            .post(&url)
            .header(reqwest::header::CONTENT_TYPE, "application/json")
            .body(raw_json.to_owned());
        if let Some(tok) = &self.bearer_token {
            req = req.header(AUTHORIZATION, format!("Bearer {tok}"));
        }
        self.send_bounded(req).await
    }

    async fn post_json(&self, path: &str, payload: &Value) -> Result<Value, ClientError> {
        self.post_json_with_spoor_headers(path, payload, None).await
    }

    async fn post_json_with_spoor_headers(
        &self,
        path: &str,
        payload: &Value,
        spoor_floor: Option<&SpoorFloor>,
    ) -> Result<Value, ClientError> {
        let url = format!("{}{}", self.base_url, path);
        let bytes = serde_json::to_vec(payload).map_err(ClientError::Decode)?;
        let mut req = self
            .client
            .post(&url)
            .header(CONTENT_TYPE, "application/json")
            .body(bytes);
        if let Some(tok) = &self.bearer_token {
            req = req.header(AUTHORIZATION, format!("Bearer {tok}"));
        }
        if let Some(floor) = spoor_floor {
            req = floor.apply_headers(req);
        }
        let resp_bytes = self.send_bounded(req).await?;
        serde_json::from_slice(&resp_bytes).map_err(ClientError::Decode)
    }

    async fn patch_json(&self, path: &str, payload: &Value) -> Result<Value, ClientError> {
        let url = format!("{}{}", self.base_url, path);
        let bytes = serde_json::to_vec(payload).map_err(ClientError::Decode)?;
        let mut req = self
            .client
            .patch(&url)
            .header(CONTENT_TYPE, "application/json")
            .body(bytes);
        if let Some(tok) = &self.bearer_token {
            req = req.header(AUTHORIZATION, format!("Bearer {tok}"));
        }
        let resp_bytes = self.send_bounded(req).await?;
        serde_json::from_slice(&resp_bytes).map_err(ClientError::Decode)
    }

    async fn send_bounded(&self, req: reqwest::RequestBuilder) -> Result<Bytes, ClientError> {
        let deadline = tokio::time::Instant::now() + self.timeout;
        let secret = self.bearer_token.as_deref();
        let mut resp = tokio::time::timeout_at(deadline, req.send())
            .await
            .map_err(|_| ClientError::Transport("gateway request timed out".into()))?
            .map_err(|e| {
                ClientError::Transport(sanitize_diagnostic(
                    &e.without_url().to_string(),
                    MAX_ERROR_DETAIL_CHARS,
                    secret,
                ))
            })?;
        let status = resp.status();
        let header_request_id = resp
            .headers()
            .get("x-lupum-request-id")
            .and_then(|v| v.to_str().ok())
            .and_then(|raw| sanitize_request_id(raw, secret));
        if let Some(content_len) = resp.content_length()
            && content_len > MAX_CLIENT_BODY_BYTES as u64
        {
            return Err(ClientError::Transport(format!(
                "gateway response content-length {content_len} exceeds {MAX_CLIENT_BODY_BYTES} bytes"
            )));
        }
        let mut out = Vec::new();
        loop {
            let next_chunk = tokio::time::timeout_at(deadline, resp.chunk())
                .await
                .map_err(|_| ClientError::Transport("timed out reading gateway body".into()))?
                .map_err(|e| {
                    ClientError::Transport(format!(
                        "body read error: {}",
                        sanitize_diagnostic(
                            &e.without_url().to_string(),
                            MAX_ERROR_DETAIL_CHARS,
                            secret
                        )
                    ))
                })?;
            let Some(chunk) = next_chunk else {
                break;
            };
            if out.len().saturating_add(chunk.len()) > MAX_CLIENT_BODY_BYTES {
                return Err(ClientError::Transport(format!(
                    "gateway response exceeded {MAX_CLIENT_BODY_BYTES} byte limit"
                )));
            }
            out.extend_from_slice(&chunk);
        }
        let bytes = Bytes::from(out);
        if !status.is_success() {
            if let Ok(parsed) = serde_json::from_slice::<Value>(&bytes) {
                let error_code = parsed
                    .get("error")
                    .and_then(Value::as_str)
                    .and_then(|raw| sanitize_error_code(raw, secret));
                let request_id = parsed
                    .get("request_id")
                    .and_then(Value::as_str)
                    .and_then(|raw| sanitize_request_id(raw, secret))
                    .or(header_request_id);
                let detail = parsed
                    .get("detail")
                    .and_then(Value::as_str)
                    .map(|s| sanitize_diagnostic(s, MAX_ERROR_DETAIL_CHARS, secret))
                    .filter(|s| !s.is_empty())
                    .unwrap_or_else(|| {
                        format!("gateway returned HTTP {status} JSON error (no detail field)")
                    });
                let spoor_trail = parsed.get("spoor_trail").and_then(SpoorTrail::from_json);
                return Err(ClientError::HttpStatus {
                    status,
                    error_code,
                    request_id,
                    detail,
                    spoor_trail,
                });
            }
            return Err(ClientError::HttpStatus {
                status,
                error_code: None,
                request_id: header_request_id,
                detail: format!("gateway returned non-JSON HTTP {status} error (body omitted)"),
                spoor_trail: None,
            });
        }
        Ok(bytes)
    }
}

fn validate_plugin_id_segment(plugin_id: &str) -> Result<(), ClientError> {
    let bytes = plugin_id.as_bytes();
    if bytes.is_empty()
        || bytes.len() > 120
        || !(bytes[0].is_ascii_lowercase() || bytes[0].is_ascii_digit())
        || plugin_id.contains("..")
        || !bytes.iter().all(|&b| {
            b.is_ascii_lowercase() || b.is_ascii_digit() || matches!(b, b'.' | b'_' | b':' | b'-')
        })
    {
        return Err(ClientError::InvalidUrl(
            "invalid plugin_id path segment (must match [a-z0-9][a-z0-9._:-]{0,119} without '..')"
                .to_owned(),
        ));
    }
    Ok(())
}

fn validate_route_id_segment(route_id: &str) -> Result<(), ClientError> {
    let bytes = route_id.as_bytes();
    if bytes.is_empty()
        || bytes.len() > 128
        || route_id == "."
        || route_id == ".."
        || route_id.contains("..")
        || route_id
            .chars()
            .any(|c| c.is_control() || c.is_whitespace() || matches!(c, '/' | '\\' | '?' | '#'))
    {
        return Err(ClientError::InvalidUrl(
            "invalid route_id path segment (must be 1..=128 chars without '/', '?', '#', '..', or whitespace)"
                .to_owned(),
        ));
    }
    Ok(())
}

fn encode_task_group_query_value(raw: &str) -> Result<String, ClientError> {
    if raw.is_empty() || raw.len() > 128 || raw.chars().any(char::is_control) {
        return Err(ClientError::InvalidArgument(
            "task_group must be 1..=128 bytes without control characters".to_owned(),
        ));
    }
    let mut out = String::with_capacity(raw.len());
    for b in raw.bytes() {
        if b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'~') {
            out.push(b as char);
        } else {
            use std::fmt::Write as _;
            let _ = write!(&mut out, "%{b:02X}");
        }
    }
    Ok(out)
}

#[cfg(test)]
mod route_and_query_tests {
    use super::*;

    #[test]
    fn route_id_validation_rejects_traversal_and_delimiters() {
        for ok in ["local-fast", "openai:gpt-4.1", "route_1"] {
            assert!(validate_route_id_segment(ok).is_ok(), "{ok}");
        }
        for bad in [
            "", ".", "..", "../other", "a/b", "a?b=1", "a#frag", "a b", "a\nb",
        ] {
            assert!(validate_route_id_segment(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn task_group_query_encoding_escapes_delimiters_and_rejects_control_chars() {
        assert_eq!(
            encode_task_group_query_value("prove-lemma").unwrap(),
            "prove-lemma"
        );
        assert_eq!(
            encode_task_group_query_value("a&session_id=99#x").unwrap(),
            "a%26session_id%3D99%23x"
        );
        assert!(encode_task_group_query_value("").is_err());
        assert!(encode_task_group_query_value("bad\nline").is_err());
    }
}
