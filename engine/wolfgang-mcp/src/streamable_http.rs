//! Sans-I/O MCP Streamable HTTP transport codec and session state machine.
//!
//! Keeps HTTP URL policy, header validation, bounded Server-Sent Events (SSE) decoding,
//! exchange-scoped JSON-RPC correlation, and `MCP-Session-Id` / `MCP-Protocol-Version` pinning
//! strictly deterministic and free of sockets, TLS stacks, or async runtimes. Any I/O host (for
//! example `lupum mcp-proxy`) executes the [`PreparedHttpRequest`]s emitted here and feeds
//! response heads and byte chunks back in before handing validated single-line JSON-RPC frames to
//! [`crate::firewall::Firewall`].
//!
//! Invariants:
//! - [`EndpointUrl`] permits `https://` by default, allows `http://` only for strict loopback
//!   hosts (`localhost`, `127.0.0.0/8`, `[::1]`) unless [`TlsPolicy::AllowPlaintextHttp`] is
//!   explicitly chosen, and rejects userinfo (`@`), fragments (`#`), backslashes (`\`),
//!   non-ASCII/control bytes, and ambiguous numeric IPv4 spellings (octal, hex, shorthand).
//! - Custom [`HeaderName`] / [`HeaderValue`] pairs reject CRLF/control injection and cannot
//!   override transport-managed or hop-by-hop headers.
//! - Every public `Debug` implementation redacts secrets, URL query strings, session/event ids,
//!   raw header values, and buffered message bodies.
//! - Redirects (`3xx`) are always refused so bearer tokens and payloads never cross origins.
//! - `MCP-Session-Id` may only be established during `initialize`; it remains provisional until
//!   [`StreamableHttpSession::commit_initialize`] succeeds and is cleared on
//!   [`StreamableHttpSession::abort_initialize`]. Once committed, any mutation fails closed.
//! - `MCP-Protocol-Version` is pinned once negotiated and refuses incompatible repinning; when a
//!   frame carries `params._meta["io.modelcontextprotocol/protocolVersion"]` (for example in
//!   initialization-free modern requests or snapshotted internal refresh pages), `prepare_post`
//!   propagates that version on the HTTP header and rejects mismatches against a pinned session.
//! - Every response collector binds answers strictly to its originating exchange's [`RequestId`]
//!   so concurrent `POST`s cannot settle one another's pending entries or trigger global
//!   unreadable-line sweeps.
//! - Incremental SSE decoding delivers every completed valid event/frame prefix before reporting
//!   any subsequent mid-chunk error, making delivered frames invariant to chunk splitting.

use core::fmt;
use std::net::{Ipv4Addr, Ipv6Addr};

use crate::{
    firewall::KNOWN_VERSIONS,
    frame::{
        DEFAULT_MAX_FRAME_BYTES, Frame, FrameKind, FrameLimits, Inbound, MAX_FRAME_BYTES,
        RequestId, read_line,
    },
};

/// Longest endpoint URL accepted by [`EndpointUrl::parse`].
pub const MAX_URL_BYTES: usize = 2048;
/// Longest custom HTTP header name accepted by [`HeaderName::parse`].
pub const MAX_HEADER_NAME_BYTES: usize = 128;
/// Longest custom HTTP header value accepted by [`HeaderValue::parse`].
pub const MAX_HEADER_VALUE_BYTES: usize = 8192;
/// Most custom extra headers permitted on one [`StreamableHttpSession`].
pub const MAX_EXTRA_HEADERS: usize = 32;
/// Longest `MCP-Session-Id` header value accepted.
pub const MAX_SESSION_ID_BYTES: usize = 256;
/// Longest SSE `id:` value retained as `Last-Event-ID`.
pub const MAX_EVENT_ID_BYTES: usize = 256;
/// Longest SSE `event:` type name accepted.
pub const MAX_SSE_EVENT_TYPE_BYTES: usize = 128;
/// Default ceiling on one `application/json` HTTP response body.
pub const DEFAULT_MAX_JSON_BODY_BYTES: usize = DEFAULT_MAX_FRAME_BYTES;
/// Default ceiling on one raw SSE line before newline.
pub const DEFAULT_MAX_SSE_LINE_BYTES: usize = DEFAULT_MAX_FRAME_BYTES + 64;
/// Default ceiling on one assembled SSE event `data` payload.
pub const DEFAULT_MAX_SSE_EVENT_BYTES: usize = DEFAULT_MAX_FRAME_BYTES;
/// Default ceiling on total bytes consumed from one SSE HTTP response stream.
pub const DEFAULT_MAX_SSE_STREAM_BYTES: usize = 64 * 1024 * 1024;
/// Default ceiling on SSE events dispatched from one HTTP response stream.
pub const DEFAULT_MAX_SSE_EVENTS: usize = 4096;

/// Per-request MCP 2026-07-28 protocol version metadata key.
const PROTOCOL_VERSION_META: &str = "io.modelcontextprotocol/protocolVersion";

/// Transport-managed or hop-by-hop headers that callers cannot override via extra headers.
const RESERVED_HEADERS: &[&str] = &[
    "accept",
    "connection",
    "content-length",
    "content-type",
    "host",
    "keep-alive",
    "last-event-id",
    "mcp-protocol-version",
    "mcp-session-id",
    "proxy-connection",
    "te",
    "trailer",
    "transfer-encoding",
    "upgrade",
];

/// Transport security policy for endpoint URL schemes.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum TlsPolicy {
    /// Permit `https://` for any host and `http://` only for strict loopback hosts
    /// (`localhost`, `127.0.0.0/8`, `[::1]`).
    #[default]
    HttpsOrLoopbackOnly,
    /// Explicitly permit plaintext `http://` for non-loopback hosts (for example private
    /// cluster networks).
    AllowPlaintextHttp,
}

/// Validated URL scheme supported by MCP Streamable HTTP.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HttpScheme {
    /// `http`
    Http,
    /// `https`
    Https,
}

impl HttpScheme {
    /// Lowercase scheme string.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Http => "http",
            Self::Https => "https",
        }
    }

    /// Default TCP port for this scheme.
    pub const fn default_port(self) -> u16 {
        match self {
            Self::Http => 80,
            Self::Https => 443,
        }
    }
}

/// Typed, redacted error returned by the Streamable HTTP protocol codec.
///
/// Variants never embed untrusted remote bytes so error diagnostics cannot reflect server-authored
/// strings or secrets into logs or client replies.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HttpTransportError {
    /// Endpoint URL failed syntax or safety validation.
    InvalidUrl(&'static str),
    /// Non-loopback plaintext `http://` was rejected under [`TlsPolicy::HttpsOrLoopbackOnly`].
    InsecureScheme,
    /// HTTP header name or value failed validation.
    InvalidHeader(&'static str),
    /// Caller tried to set a transport-managed or hop-by-hop header.
    ReservedHeader(&'static str),
    /// Too many custom headers were attached to the session.
    TooManyHeaders,
    /// `MCP-Session-Id` contained invalid bytes or length.
    InvalidSessionId,
    /// Server mutated or introduced `MCP-Session-Id` outside an active `initialize` exchange.
    SessionIdChanged,
    /// Another `initialize` response is already in flight on this session.
    InitializeInProgress,
    /// `commit_initialize` was called without a matching in-flight `initialize` exchange.
    InitializeNotActive,
    /// Server returned `404` while a pinned `MCP-Session-Id` was active.
    SessionExpired,
    /// `MCP-Protocol-Version` is not in [`KNOWN_VERSIONS`].
    InvalidProtocolVersion,
    /// Attempted to repin or send a protocol version incompatible with the negotiated session.
    ProtocolVersionConflict,
    /// Server returned a `3xx` redirect, which is refused to prevent cross-origin leakage.
    RedirectRefused(u16),
    /// Server returned `401 Unauthorized`.
    Unauthorized,
    /// Server returned `403 Forbidden`.
    Forbidden,
    /// Server returned a non-2xx HTTP status.
    UnexpectedStatus(u16),
    /// Server returned `202` or `204` for a JSON-RPC request that required an answer.
    UnexpectedEmptyResponse(u16),
    /// `200 OK` response omitted `Content-Type`.
    MissingContentType,
    /// `200 OK` response carried a `Content-Type` other than `application/json` or
    /// `text/event-stream`.
    UnsupportedContentType,
    /// `Content-Type` specified a charset other than `utf-8`.
    UnsupportedCharset,
    /// `application/json` response body was empty.
    EmptyBody,
    /// `application/json` response body exceeded its byte ceiling.
    BodyTooLarge {
        /// Configured byte ceiling.
        max: usize,
    },
    /// Response bytes were not valid UTF-8.
    InvalidUtf8,
    /// Response frame failed single-line JSON, JSON-RPC envelope, or SSE structural validation.
    InvalidFrame(&'static str),
    /// JSON-RPC answer carried an `id` that did not match this HTTP exchange's originating request.
    ResponseIdMismatch,
    /// Server emitted more than one JSON-RPC answer for the same HTTP request exchange.
    DuplicateResponse,
    /// One SSE line exceeded its byte ceiling.
    SseLineTooLong {
        /// Configured line ceiling.
        max: usize,
    },
    /// One SSE event payload exceeded its byte ceiling.
    SseEventTooLarge {
        /// Configured event ceiling.
        max: usize,
    },
    /// Total SSE response stream bytes exceeded the ceiling.
    SseStreamTooLarge {
        /// Configured stream ceiling.
        max: usize,
    },
    /// SSE response stream exceeded the maximum event count.
    TooManySseEvents {
        /// Configured event-count ceiling.
        max: usize,
    },
    /// SSE response stream closed mid-line or before terminating a pending event with a blank line.
    TruncatedSseEvent,
}

impl fmt::Display for HttpTransportError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidUrl(reason) => write!(f, "invalid MCP endpoint URL: {reason}"),
            Self::InsecureScheme => {
                write!(f, "plaintext http:// is allowed only for loopback hosts")
            }
            Self::InvalidHeader(reason) => write!(f, "invalid HTTP header: {reason}"),
            Self::ReservedHeader(name) => write!(f, "cannot override reserved header {name}"),
            Self::TooManyHeaders => write!(f, "too many custom HTTP headers"),
            Self::InvalidSessionId => write!(f, "invalid MCP-Session-Id header"),
            Self::SessionIdChanged => write!(f, "server changed pinned MCP-Session-Id"),
            Self::InitializeInProgress => {
                write!(f, "another initialize exchange is already in progress")
            }
            Self::InitializeNotActive => {
                write!(f, "no matching in-flight initialize exchange to commit")
            }
            Self::SessionExpired => write!(f, "remote MCP session expired (HTTP 404)"),
            Self::InvalidProtocolVersion => write!(f, "unsupported MCP-Protocol-Version"),
            Self::ProtocolVersionConflict => {
                write!(f, "protocol version conflicts with negotiated MCP session")
            }
            Self::RedirectRefused(status) => {
                write!(f, "refused HTTP {status} redirect from MCP endpoint")
            }
            Self::Unauthorized => write!(f, "remote MCP server returned HTTP 401 Unauthorized"),
            Self::Forbidden => write!(f, "remote MCP server returned HTTP 403 Forbidden"),
            Self::UnexpectedStatus(status) => {
                write!(f, "remote MCP server returned HTTP {status}")
            }
            Self::UnexpectedEmptyResponse(status) => {
                write!(
                    f,
                    "remote MCP server returned HTTP {status} for a request expecting a reply"
                )
            }
            Self::MissingContentType => write!(f, "remote MCP HTTP 200 omitted Content-Type"),
            Self::UnsupportedContentType => {
                write!(
                    f,
                    "remote MCP HTTP 200 Content-Type must be application/json or text/event-stream"
                )
            }
            Self::UnsupportedCharset => write!(f, "remote MCP Content-Type charset must be utf-8"),
            Self::EmptyBody => write!(f, "remote MCP application/json response body was empty"),
            Self::BodyTooLarge { max } => {
                write!(f, "remote MCP JSON response exceeded {max} bytes")
            }
            Self::InvalidUtf8 => write!(f, "remote MCP response was not valid UTF-8"),
            Self::InvalidFrame(reason) => write!(f, "invalid remote MCP frame: {reason}"),
            Self::ResponseIdMismatch => {
                write!(
                    f,
                    "remote MCP response id did not match the originating HTTP request"
                )
            }
            Self::DuplicateResponse => {
                write!(
                    f,
                    "remote MCP server sent multiple answers for one HTTP request"
                )
            }
            Self::SseLineTooLong { max } => write!(f, "SSE line exceeded {max} bytes"),
            Self::SseEventTooLarge { max } => write!(f, "SSE event exceeded {max} bytes"),
            Self::SseStreamTooLarge { max } => write!(f, "SSE stream exceeded {max} bytes"),
            Self::TooManySseEvents { max } => write!(f, "SSE stream exceeded {max} events"),
            Self::TruncatedSseEvent => {
                write!(
                    f,
                    "SSE stream ended mid-event before a terminating blank line"
                )
            }
        }
    }
}

impl std::error::Error for HttpTransportError {}

/// Validated MCP Streamable HTTP endpoint URL.
///
/// `Debug` prints only the canonical origin and loopback flag so query parameters (which may
/// carry API keys) do not leak into debug logs.
#[derive(Clone, Eq, PartialEq)]
pub struct EndpointUrl {
    canonical: String,
    scheme: HttpScheme,
    host: String,
    port: Option<u16>,
    is_loopback: bool,
}

impl EndpointUrl {
    /// Parses and validates `raw` under `policy`.
    pub fn parse(raw: &str, policy: TlsPolicy) -> Result<Self, HttpTransportError> {
        if raw.is_empty() {
            return Err(HttpTransportError::InvalidUrl("URL is empty"));
        }
        if raw.len() > MAX_URL_BYTES {
            return Err(HttpTransportError::InvalidUrl("URL exceeds maximum length"));
        }
        if raw.bytes().any(|b| b <= 0x20 || b >= 0x7f) {
            return Err(HttpTransportError::InvalidUrl(
                "URL must contain only printable ASCII without whitespace",
            ));
        }
        if raw.contains('#') {
            return Err(HttpTransportError::InvalidUrl(
                "URL fragments are not permitted",
            ));
        }
        if raw.contains('\\') {
            return Err(HttpTransportError::InvalidUrl(
                "backslashes are not permitted in URLs",
            ));
        }
        let Some((scheme_raw, after_scheme)) = raw.split_once("://") else {
            return Err(HttpTransportError::InvalidUrl(
                "URL must start with https:// or http://",
            ));
        };
        let scheme = if scheme_raw.eq_ignore_ascii_case("https") {
            HttpScheme::Https
        } else if scheme_raw.eq_ignore_ascii_case("http") {
            HttpScheme::Http
        } else {
            return Err(HttpTransportError::InvalidUrl(
                "scheme must be https or http",
            ));
        };

        let split_at = after_scheme.find(['/', '?']).unwrap_or(after_scheme.len());
        let authority = &after_scheme[..split_at];
        let tail = &after_scheme[split_at..];
        if authority.is_empty() {
            return Err(HttpTransportError::InvalidUrl("URL host is empty"));
        }
        if authority.contains('@') {
            return Err(HttpTransportError::InvalidUrl(
                "embedded credentials are not permitted in endpoint URLs",
            ));
        }

        let (host, port, is_loopback) = parse_authority(authority)?;
        if scheme == HttpScheme::Http && !is_loopback && policy == TlsPolicy::HttpsOrLoopbackOnly {
            return Err(HttpTransportError::InsecureScheme);
        }

        let path_and_query = if tail.is_empty() {
            "/".to_owned()
        } else if tail.starts_with('?') {
            format!("/{tail}")
        } else {
            tail.to_owned()
        };

        let mut canonical = format!("{}://{host}", scheme.as_str());
        if let Some(p) = port {
            use core::fmt::Write as _;
            let _ = write!(canonical, ":{p}");
        }
        canonical.push_str(&path_and_query);

        Ok(Self {
            canonical,
            scheme,
            host,
            port,
            is_loopback,
        })
    }

    /// Canonical normalized URL string.
    pub fn as_str(&self) -> &str {
        &self.canonical
    }

    /// URL scheme (`http` or `https`).
    pub const fn scheme(&self) -> HttpScheme {
        self.scheme
    }

    /// Normalized lowercase host (bracketed for IPv6 literals, for example `[::1]`).
    pub fn host(&self) -> &str {
        &self.host
    }

    /// Explicit port, if one was specified in the URL.
    pub const fn explicit_port(&self) -> Option<u16> {
        self.port
    }

    /// Effective TCP port (explicit port or scheme default).
    pub const fn effective_port(&self) -> u16 {
        match self.port {
            Some(p) => p,
            None => self.scheme.default_port(),
        }
    }

    /// Whether the host is a strict loopback target (`localhost`, `127.0.0.0/8`, `[::1]`).
    pub const fn is_loopback(&self) -> bool {
        self.is_loopback
    }

    /// Canonical origin (`scheme://host[:non-default-port]`).
    pub fn origin(&self) -> String {
        let port = self.effective_port();
        if port == self.scheme.default_port() {
            format!("{}://{}", self.scheme.as_str(), self.host)
        } else {
            format!("{}://{}:{port}", self.scheme.as_str(), self.host)
        }
    }
}

impl fmt::Debug for EndpointUrl {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("EndpointUrl")
            .field("origin", &self.origin())
            .field("is_loopback", &self.is_loopback)
            .finish()
    }
}

impl fmt::Display for EndpointUrl {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.canonical)
    }
}

fn parse_authority(authority: &str) -> Result<(String, Option<u16>, bool), HttpTransportError> {
    if let Some(rest) = authority.strip_prefix('[') {
        let Some((ip_raw, after_bracket)) = rest.split_once(']') else {
            return Err(HttpTransportError::InvalidUrl(
                "unterminated IPv6 host literal",
            ));
        };
        if ip_raw.contains('%') {
            return Err(HttpTransportError::InvalidUrl(
                "IPv6 zone identifiers are not permitted",
            ));
        }
        let ip: Ipv6Addr = ip_raw
            .parse()
            .map_err(|_| HttpTransportError::InvalidUrl("invalid IPv6 host literal"))?;
        let port = parse_optional_port(after_bracket)?;
        return Ok((format!("[{ip}]"), port, ip.is_loopback()));
    }

    let (host_raw, port_tail) = match authority.split_once(':') {
        Some((h, p)) => (h, Some(p)),
        None => (authority, None),
    };
    if host_raw.is_empty() || host_raw.len() > 253 {
        return Err(HttpTransportError::InvalidUrl("invalid host length"));
    }
    let port = match port_tail {
        Some(p) => Some(parse_port_digits(p)?),
        None => None,
    };

    let host = host_raw.to_ascii_lowercase();
    if host == "localhost" {
        return Ok((host, port, true));
    }

    // Strict dotted-quad IPv4 (no leading zeros, no shorthand, no hex/octal).
    if let Some(ip) = parse_strict_ipv4(&host) {
        return Ok((ip.to_string(), port, ip.is_loopback()));
    }

    // Validate RFC 1123 DNS hostname labels and reject ambiguous all-numeric TLDs / numeric IP
    // encodings (`127.1`, `0177.0.0.1`, `0x7f000001`, `2130706433`).
    let labels: Vec<&str> = host.split('.').collect();
    for label in &labels {
        if label.is_empty() || label.len() > 63 {
            return Err(HttpTransportError::InvalidUrl("invalid host label"));
        }
        if label.starts_with('-') || label.ends_with('-') {
            return Err(HttpTransportError::InvalidUrl(
                "host label cannot start or end with hyphen",
            ));
        }
        if !label
            .bytes()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
        {
            return Err(HttpTransportError::InvalidUrl("invalid character in host"));
        }
    }
    let looks_numeric_ip = labels.iter().all(|label| {
        label.bytes().all(|b| b.is_ascii_digit())
            || (label.starts_with("0x")
                && label.len() > 2
                && label[2..].bytes().all(|b| b.is_ascii_hexdigit()))
    });
    if looks_numeric_ip
        || labels
            .last()
            .is_some_and(|tld| tld.bytes().all(|b| b.is_ascii_digit()))
    {
        return Err(HttpTransportError::InvalidUrl(
            "ambiguous numeric host spelling is not permitted",
        ));
    }

    Ok((host, port, false))
}

fn parse_strict_ipv4(host: &str) -> Option<Ipv4Addr> {
    let parts: Vec<&str> = host.split('.').collect();
    if parts.len() != 4 {
        return None;
    }
    for part in &parts {
        if part.is_empty() || (part.len() > 1 && part.starts_with('0')) {
            return None;
        }
        if !part.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
    }
    host.parse::<Ipv4Addr>().ok()
}

fn parse_optional_port(after_bracket: &str) -> Result<Option<u16>, HttpTransportError> {
    if after_bracket.is_empty() {
        return Ok(None);
    }
    let Some(digits) = after_bracket.strip_prefix(':') else {
        return Err(HttpTransportError::InvalidUrl(
            "unexpected characters after IPv6 host",
        ));
    };
    parse_port_digits(digits).map(Some)
}

fn parse_port_digits(digits: &str) -> Result<u16, HttpTransportError> {
    if digits.is_empty()
        || digits.len() > 5
        || digits.starts_with('0')
        || !digits.bytes().all(|b| b.is_ascii_digit())
    {
        return Err(HttpTransportError::InvalidUrl("invalid port number"));
    }
    let port: u16 = digits
        .parse()
        .map_err(|_| HttpTransportError::InvalidUrl("port out of range"))?;
    if port == 0 {
        return Err(HttpTransportError::InvalidUrl("port cannot be zero"));
    }
    Ok(port)
}

/// Validated lowercase HTTP header name (RFC 9110 token).
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct HeaderName(String);

impl HeaderName {
    /// Parses and validates an RFC 9110 header field name, normalizing to lowercase.
    pub fn parse(raw: &str) -> Result<Self, HttpTransportError> {
        if raw.is_empty() || raw.len() > MAX_HEADER_NAME_BYTES {
            return Err(HttpTransportError::InvalidHeader(
                "invalid header name length",
            ));
        }
        if !raw.bytes().all(is_http_token_byte) {
            return Err(HttpTransportError::InvalidHeader(
                "header name contains non-token bytes",
            ));
        }
        Ok(Self(raw.to_ascii_lowercase()))
    }

    /// Parses a custom user header name, rejecting transport-managed and hop-by-hop headers.
    pub fn parse_custom(raw: &str) -> Result<Self, HttpTransportError> {
        let name = Self::parse(raw)?;
        if let Some(&reserved) = RESERVED_HEADERS.iter().find(|&&h| h == name.0) {
            return Err(HttpTransportError::ReservedHeader(reserved));
        }
        Ok(name)
    }

    /// Lowercase header name string.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

fn is_http_token_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric()
        || matches!(
            b,
            b'!' | b'#'
                | b'$'
                | b'%'
                | b'&'
                | b'\''
                | b'*'
                | b'+'
                | b'-'
                | b'.'
                | b'^'
                | b'_'
                | b'`'
                | b'|'
                | b'~'
        )
}

/// Validated HTTP header value whose `Debug` output is always redacted.
#[derive(Clone, Eq, PartialEq)]
pub struct HeaderValue(String);

impl HeaderValue {
    /// Parses and validates an HTTP header value, rejecting CR, LF, NUL, and control/non-ASCII
    /// bytes.
    pub fn parse(raw: &str) -> Result<Self, HttpTransportError> {
        if raw.len() > MAX_HEADER_VALUE_BYTES {
            return Err(HttpTransportError::InvalidHeader(
                "header value exceeds maximum length",
            ));
        }
        if raw
            .bytes()
            .any(|b| !(b == b'\t' || (0x20..=0x7e).contains(&b)))
        {
            return Err(HttpTransportError::InvalidHeader(
                "header value contains invalid or control bytes",
            ));
        }
        let trimmed = raw.trim_matches([' ', '\t']);
        if trimmed.is_empty() {
            return Err(HttpTransportError::InvalidHeader("header value is empty"));
        }
        Ok(Self(trimmed.to_owned()))
    }

    /// Raw validated header value string.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Debug for HeaderValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("HeaderValue(<redacted>)")
    }
}

/// Validated `MCP-Session-Id` value (visible ASCII `0x21..=0x7E`, 1..=256 bytes).
///
/// `Debug` is redacted so active session tokens do not leak into logs.
#[derive(Clone, Eq, PartialEq)]
pub struct SessionId(String);

impl SessionId {
    /// Parses and validates an `MCP-Session-Id` header value per MCP Streamable HTTP.
    pub fn parse(raw: &str) -> Result<Self, HttpTransportError> {
        if raw.is_empty() || raw.len() > MAX_SESSION_ID_BYTES {
            return Err(HttpTransportError::InvalidSessionId);
        }
        if !raw.bytes().all(|b| (0x21..=0x7e).contains(&b)) {
            return Err(HttpTransportError::InvalidSessionId);
        }
        Ok(Self(raw.to_owned()))
    }

    /// Session identifier string.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Debug for SessionId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("SessionId(<redacted>)")
    }
}

/// Validated SSE `id:` value safe to carry in a `Last-Event-ID` header.
///
/// `Debug` is redacted so opaque server cursors do not leak into logs.
#[derive(Clone, Eq, PartialEq)]
pub struct EventId(String);

impl EventId {
    /// Parses an SSE event id; rejects empty, overlong, or control/non-ASCII values.
    pub fn parse(raw: &str) -> Option<Self> {
        if raw.is_empty() || raw.len() > MAX_EVENT_ID_BYTES {
            return None;
        }
        if !raw.bytes().all(|b| (0x20..=0x7e).contains(&b)) {
            return None;
        }
        Some(Self(raw.to_owned()))
    }

    /// Event identifier string.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Debug for EventId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("EventId(<redacted>)")
    }
}

/// Bounds applied while reading one Server-Sent Events response stream.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SseLimits {
    /// Maximum bytes in a single raw SSE line before its line terminator.
    pub max_line_bytes: usize,
    /// Maximum assembled bytes in a single SSE event's `data` field.
    pub max_event_bytes: usize,
    /// Maximum total bytes consumed from one SSE HTTP response stream.
    pub max_stream_bytes: usize,
    /// Maximum dispatched events permitted in one SSE HTTP response stream.
    pub max_events: usize,
}

impl SseLimits {
    /// Default bounds aligned with [`DEFAULT_MAX_FRAME_BYTES`].
    pub const DEFAULT: Self = Self {
        max_line_bytes: DEFAULT_MAX_SSE_LINE_BYTES,
        max_event_bytes: DEFAULT_MAX_SSE_EVENT_BYTES,
        max_stream_bytes: DEFAULT_MAX_SSE_STREAM_BYTES,
        max_events: DEFAULT_MAX_SSE_EVENTS,
    };

    fn clamped(self) -> Self {
        let max_event_bytes = self.max_event_bytes.min(MAX_FRAME_BYTES);
        let max_line_bytes = self.max_line_bytes.min(MAX_FRAME_BYTES.saturating_add(64));
        Self {
            max_line_bytes,
            max_event_bytes,
            max_stream_bytes: self.max_stream_bytes,
            max_events: self.max_events,
        }
    }
}

impl Default for SseLimits {
    fn default() -> Self {
        Self::DEFAULT
    }
}

/// Bounds applied to HTTP response bodies and SSE streams on one [`StreamableHttpSession`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HttpLimits {
    /// Maximum bytes in one `application/json` response body.
    pub max_json_bytes: usize,
    /// Bounds for one `text/event-stream` response stream.
    pub sse: SseLimits,
    /// Structural JSON-RPC frame limits (aligned with `Policy::limits().frame`).
    pub frame: FrameLimits,
}

impl HttpLimits {
    /// Default Streamable HTTP limits.
    pub const DEFAULT: Self = Self {
        max_json_bytes: DEFAULT_MAX_JSON_BODY_BYTES,
        sse: SseLimits::DEFAULT,
        frame: FrameLimits::DEFAULT,
    };

    /// Constructs HTTP limits aligned with a firewall policy's [`FrameLimits`].
    pub const fn from_frame_limits(frame: FrameLimits) -> Self {
        let max_bytes = if frame.max_bytes < MAX_FRAME_BYTES {
            frame.max_bytes
        } else {
            MAX_FRAME_BYTES
        };
        Self {
            max_json_bytes: max_bytes,
            sse: SseLimits {
                max_line_bytes: max_bytes.saturating_add(64),
                max_event_bytes: max_bytes,
                max_stream_bytes: DEFAULT_MAX_SSE_STREAM_BYTES,
                max_events: DEFAULT_MAX_SSE_EVENTS,
            },
            frame,
        }
    }

    fn clamped(self) -> Self {
        let frame_max = self.frame.max_bytes.min(MAX_FRAME_BYTES);
        let max_json_bytes = self.max_json_bytes.min(frame_max);
        let mut sse = self.sse.clamped();
        sse.max_event_bytes = sse.max_event_bytes.min(frame_max);
        sse.max_line_bytes = sse.max_line_bytes.min(frame_max.saturating_add(64));
        Self {
            max_json_bytes,
            sse,
            frame: FrameLimits {
                max_bytes: frame_max,
                json: self.frame.json,
            },
        }
    }
}

impl Default for HttpLimits {
    fn default() -> Self {
        Self::DEFAULT
    }
}

/// One dispatched Server-Sent Event.
///
/// `Debug` prints only the event type, byte length, and whether a cursor is set so untrusted or
/// confidential payloads never leak into logs before firewall inspection.
#[derive(Clone, Eq, PartialEq)]
pub struct SseEvent {
    /// Event type (`"message"` when omitted).
    pub event_type: String,
    /// Joined `data:` payload bytes (UTF-8 validated).
    pub data: String,
    /// Committed cursor observed up to and including this event, if any.
    pub last_event_id: Option<EventId>,
}

impl SseEvent {
    /// Whether this SSE event carries a JSON-RPC message (`event` omitted or `"message"`).
    pub fn is_message(&self) -> bool {
        self.event_type.is_empty() || self.event_type == "message"
    }
}

impl fmt::Debug for SseEvent {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SseEvent")
            .field("event_type", &self.event_type)
            .field("data_bytes", &self.data.len())
            .field("has_last_event_id", &self.last_event_id.is_some())
            .finish()
    }
}

/// Output of one [`SseDecoder::push`] call: every complete event decoded prior to any terminal
/// error in the same chunk.
#[derive(Clone, Eq, PartialEq)]
pub struct SseDecodeStep {
    /// Complete SSE events decoded in order before `error` (if any).
    pub events: Vec<SseEvent>,
    /// Terminal error encountered after `events`, if any.
    pub error: Option<HttpTransportError>,
}

impl fmt::Debug for SseDecodeStep {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SseDecodeStep")
            .field("event_count", &self.events.len())
            .field("error", &self.error)
            .finish()
    }
}

/// Incremental, byte-buffered, bounded WHATWG Server-Sent Events parser.
///
/// Handles `\r\n`, `\n`, and `\r` line breaks across arbitrary chunk splits, strips a leading
/// UTF-8 BOM only at byte 0, commits `id:` updates (including empty `id:` resets) strictly at
/// event boundaries, delivers completed prefixes before any mid-chunk error, and fails closed on
/// oversized lines/events/streams, invalid UTF-8, or streams cut off mid-event.
pub struct SseDecoder {
    limits: SseLimits,
    /// 0 = at stream byte 0, 1 = saw 0xEF, 2 = saw 0xEF 0xBB, 3 = past BOM check.
    bom_stage: u8,
    pending_cr: bool,
    line_buf: Vec<u8>,
    event_type: Option<String>,
    data_buf: Vec<u8>,
    has_data: bool,
    /// Pending `id:` field seen in the current event block:
    /// `None` = no `id:` line in this block, `Some(Some(id))` = set cursor, `Some(None)` = reset.
    pending_id: Option<Option<EventId>>,
    /// Committed cursor, updated only when an event block completes on a blank line.
    last_event_id: Option<EventId>,
    total_bytes: usize,
    events_emitted: usize,
    terminal_error: Option<HttpTransportError>,
}

impl fmt::Debug for SseDecoder {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SseDecoder")
            .field("total_bytes", &self.total_bytes)
            .field("events_emitted", &self.events_emitted)
            .field("buffered_line_bytes", &self.line_buf.len())
            .field("buffered_data_bytes", &self.data_buf.len())
            .field("has_last_event_id", &self.last_event_id.is_some())
            .field("failed", &self.terminal_error.is_some())
            .finish()
    }
}

enum SseDecodedItem {
    Event(SseEvent),
    CursorUpdate(Option<EventId>),
}

impl SseDecoder {
    /// Creates a new incremental SSE decoder with `limits`.
    pub fn new(limits: SseLimits) -> Self {
        Self {
            limits: limits.clamped(),
            bom_stage: 0,
            pending_cr: false,
            line_buf: Vec::new(),
            event_type: None,
            data_buf: Vec::new(),
            has_data: false,
            pending_id: None,
            last_event_id: None,
            total_bytes: 0,
            events_emitted: 0,
            terminal_error: None,
        }
    }

    /// Most recent committed SSE `id:` cursor seen on this stream, if any.
    pub fn last_event_id(&self) -> Option<&EventId> {
        self.last_event_id.as_ref()
    }

    /// Feeds the next raw chunk of bytes, returning every completed [`SseEvent`] decoded before
    /// any terminal error in the same chunk.
    pub fn push(&mut self, chunk: &[u8]) -> SseDecodeStep {
        let mut events = Vec::new();
        let error = self.push_with(chunk, |item| {
            if let SseDecodedItem::Event(ev) = item {
                events.push(ev);
            }
            Ok(())
        });
        SseDecodeStep { events, error }
    }

    /// Streams decoded SSE events and cursor-only updates directly to `on_item` in exact arrival
    /// order with O(1) intermediate storage, stopping immediately on the first error.
    fn push_with<F>(&mut self, chunk: &[u8], mut on_item: F) -> Option<HttpTransportError>
    where
        F: FnMut(SseDecodedItem) -> Result<(), HttpTransportError>,
    {
        if let Some(err) = self.terminal_error.clone() {
            return Some(err);
        }

        for &byte in chunk {
            if self.total_bytes >= self.limits.max_stream_bytes {
                let err = HttpTransportError::SseStreamTooLarge {
                    max: self.limits.max_stream_bytes,
                };
                self.terminal_error = Some(err.clone());
                return Some(err);
            }
            self.total_bytes += 1;

            match self.step_byte(byte) {
                Ok(Some(item)) => {
                    if let Err(err) = on_item(item) {
                        self.terminal_error = Some(err.clone());
                        return Some(err);
                    }
                }
                Ok(None) => {}
                Err(err) => {
                    self.terminal_error = Some(err.clone());
                    return Some(err);
                }
            }
        }

        None
    }

    /// Verifies that the SSE stream ended cleanly on a line boundary with no un-terminated event
    /// or uncommitted `event:`/`id:`/`data:` fields.
    pub fn finish(&mut self) -> Result<(), HttpTransportError> {
        if let Some(err) = self.terminal_error.clone() {
            return Err(err);
        }
        if self.bom_stage == 1 || self.bom_stage == 2 {
            let err = HttpTransportError::InvalidUtf8;
            self.terminal_error = Some(err.clone());
            return Err(err);
        }
        if !self.line_buf.is_empty()
            || self.has_data
            || self.pending_id.is_some()
            || self.event_type.is_some()
        {
            let err = HttpTransportError::TruncatedSseEvent;
            self.terminal_error = Some(err.clone());
            return Err(err);
        }
        Ok(())
    }

    fn step_byte(&mut self, byte: u8) -> Result<Option<SseDecodedItem>, HttpTransportError> {
        match self.bom_stage {
            0 => {
                if byte == 0xef {
                    self.bom_stage = 1;
                    return Ok(None);
                }
                self.bom_stage = 3;
            }
            1 => {
                if byte == 0xbb {
                    self.bom_stage = 2;
                    return Ok(None);
                }
                self.bom_stage = 3;
                self.push_line_byte(0xef)?;
            }
            2 => {
                self.bom_stage = 3;
                if byte == 0xbf {
                    return Ok(None);
                }
                self.push_line_byte(0xef)?;
                self.push_line_byte(0xbb)?;
            }
            _ => {}
        }

        if self.pending_cr {
            self.pending_cr = false;
            if byte == b'\n' {
                return Ok(None);
            }
        }

        match byte {
            b'\r' => {
                self.pending_cr = true;
                self.process_line()
            }
            b'\n' => self.process_line(),
            other => {
                self.push_line_byte(other)?;
                Ok(None)
            }
        }
    }

    fn push_line_byte(&mut self, byte: u8) -> Result<(), HttpTransportError> {
        if self.line_buf.len() >= self.limits.max_line_bytes {
            return Err(HttpTransportError::SseLineTooLong {
                max: self.limits.max_line_bytes,
            });
        }
        self.line_buf.push(byte);
        Ok(())
    }

    fn process_line(&mut self) -> Result<Option<SseDecodedItem>, HttpTransportError> {
        if self.line_buf.is_empty() {
            return self.dispatch_event();
        }
        let line_bytes = core::mem::take(&mut self.line_buf);
        let line =
            core::str::from_utf8(&line_bytes).map_err(|_| HttpTransportError::InvalidUtf8)?;
        if line.starts_with(':') {
            return Ok(None);
        }
        let (field, raw_value) = match line.split_once(':') {
            Some((name, rest)) => (name, rest.strip_prefix(' ').unwrap_or(rest)),
            None => (line, ""),
        };
        match field {
            "data" => {
                let sep = usize::from(self.has_data);
                let next_len = self
                    .data_buf
                    .len()
                    .checked_add(sep)
                    .and_then(|n| n.checked_add(raw_value.len()))
                    .ok_or(HttpTransportError::SseEventTooLarge {
                        max: self.limits.max_event_bytes,
                    })?;
                if next_len > self.limits.max_event_bytes {
                    return Err(HttpTransportError::SseEventTooLarge {
                        max: self.limits.max_event_bytes,
                    });
                }
                if self.has_data {
                    self.data_buf.push(b'\n');
                }
                self.data_buf.extend_from_slice(raw_value.as_bytes());
                self.has_data = true;
            }
            "event" => {
                if raw_value.len() > MAX_SSE_EVENT_TYPE_BYTES {
                    return Err(HttpTransportError::InvalidFrame("SSE event type too long"));
                }
                self.event_type = Some(raw_value.to_owned());
            }
            "id" => {
                if raw_value.contains('\0') {
                    // Per WHATWG SSE, id fields containing NUL are ignored.
                } else if raw_value.is_empty() {
                    self.pending_id = Some(None);
                } else if let Some(id) = EventId::parse(raw_value) {
                    self.pending_id = Some(Some(id));
                }
            }
            _ => {
                // Ignore `retry` and unknown fields per WHATWG SSE.
            }
        }
        Ok(None)
    }

    fn dispatch_event(&mut self) -> Result<Option<SseDecodedItem>, HttpTransportError> {
        let pending_id = self.pending_id.take();
        if !self.has_data {
            // Blank line with no `data:` field: discard any pending `event:` type without
            // allocating, and propagate any completed `id:` cursor update/reset in order.
            self.event_type = None;
            self.data_buf.clear();
            if let Some(update) = pending_id {
                self.last_event_id = update.clone();
                return Ok(Some(SseDecodedItem::CursorUpdate(update)));
            }
            return Ok(None);
        }

        self.has_data = false;
        if self.events_emitted >= self.limits.max_events {
            self.event_type = None;
            self.data_buf.clear();
            return Err(HttpTransportError::TooManySseEvents {
                max: self.limits.max_events,
            });
        }
        let data_bytes = core::mem::take(&mut self.data_buf);
        let data = String::from_utf8(data_bytes).map_err(|_| HttpTransportError::InvalidUtf8)?;
        let event_type = self.event_type.take().unwrap_or_else(|| "message".into());
        if let Some(update) = pending_id {
            self.last_event_id = update;
        }
        self.events_emitted += 1;
        Ok(Some(SseDecodedItem::Event(SseEvent {
            event_type,
            data,
            last_event_id: self.last_event_id.clone(),
        })))
    }
}

/// Normalizes an HTTP JSON-RPC payload (possibly pretty-printed across lines) into a single line
/// suitable for [`crate::firewall::Firewall::on_server_line`].
///
/// Replaces `\r` and `\n` outside JSON string literals with ASCII space without re-parsing into a
/// map, preserving exact number spellings, key order, and duplicate-key errors for
/// [`crate::strict::parse`]. Rejects raw unescaped control bytes (`< 0x20`) inside JSON strings.
pub fn compact_json_line(raw: &[u8], max_bytes: usize) -> Result<Vec<u8>, HttpTransportError> {
    if raw.is_empty() {
        return Err(HttpTransportError::EmptyBody);
    }
    if raw.len() > max_bytes {
        return Err(HttpTransportError::BodyTooLarge { max: max_bytes });
    }
    if core::str::from_utf8(raw).is_err() {
        return Err(HttpTransportError::InvalidUtf8);
    }

    let mut out = Vec::with_capacity(raw.len());
    let mut in_string = false;
    let mut escaped = false;
    for &b in raw {
        if in_string {
            if b < 0x20 {
                return Err(HttpTransportError::InvalidFrame(
                    "unescaped control byte inside JSON string",
                ));
            }
            out.push(b);
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == b'"' {
                in_string = false;
            }
        } else {
            match b {
                b'"' => {
                    in_string = true;
                    out.push(b);
                }
                b'\r' | b'\n' => out.push(b' '),
                _ => out.push(b),
            }
        }
    }
    if out.iter().all(|b| matches!(b, b' ' | b'\t')) {
        return Err(HttpTransportError::EmptyBody);
    }
    Ok(out)
}

/// Validates that one compacted single-line JSON-RPC payload is legal for this HTTP exchange and
/// cannot settle another concurrent HTTP request's pending firewall entry.
fn validate_exchange_frame(
    line: &[u8],
    frame_limits: FrameLimits,
    expected_id: Option<&RequestId>,
    answered: &mut bool,
    allow_interleaved: bool,
) -> Result<(), HttpTransportError> {
    let limits = FrameLimits {
        max_bytes: frame_limits.max_bytes.min(MAX_FRAME_BYTES),
        json: frame_limits.json,
    };
    let inbound = read_line(line, limits)
        .map_err(|_| HttpTransportError::InvalidFrame("malformed JSON-RPC envelope"))?;
    let frame = match inbound {
        Inbound::Frame(frame) => frame,
        Inbound::Batch(_) => {
            return Err(HttpTransportError::InvalidFrame(
                "JSON-RPC batch responses are not permitted on a single HTTP exchange",
            ));
        }
    };
    match frame.kind() {
        FrameKind::Response { id } | FrameKind::Failure { id: Some(id) } => {
            if expected_id != Some(id) {
                return Err(HttpTransportError::ResponseIdMismatch);
            }
            if *answered {
                return Err(HttpTransportError::DuplicateResponse);
            }
            *answered = true;
            Ok(())
        }
        FrameKind::Failure { id: None } => Err(HttpTransportError::InvalidFrame(
            "id-less JSON-RPC error response cannot be correlated safely",
        )),
        FrameKind::Request { .. } | FrameKind::Notification { .. } => {
            if allow_interleaved {
                Ok(())
            } else {
                Err(HttpTransportError::InvalidFrame(
                    "application/json response must answer the originating request",
                ))
            }
        }
    }
}

/// HTTP method emitted by [`StreamableHttpSession`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HttpMethod {
    /// `POST` carrying a JSON-RPC message.
    Post,
    /// `DELETE` terminating an active MCP session.
    Delete,
}

impl HttpMethod {
    /// Uppercase HTTP method token.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Post => "POST",
            Self::Delete => "DELETE",
        }
    }
}

/// What HTTP response shape a [`PreparedHttpRequest`] permits.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ResponseExpectation {
    /// `initialize` request: requires `200 OK` with a JSON-RPC response and may establish a
    /// provisional `MCP-Session-Id`.
    Initialize,
    /// Non-initialize JSON-RPC request: requires `200 OK` with JSON or SSE.
    Request,
    /// JSON-RPC notification or client-to-server answer: allows `202`/`204` or `200 OK`.
    NotificationOrResponse,
}

/// One outbound HTTP request prepared by [`StreamableHttpSession`].
///
/// `Debug` prints only method, URL origin, header count, body byte length, and expectation so
/// query parameters, headers (such as `Authorization`), and message content never appear in debug
/// logs.
#[derive(Clone, Eq, PartialEq)]
pub struct PreparedHttpRequest {
    /// HTTP method (`POST` or `DELETE`).
    pub method: HttpMethod,
    /// Validated destination URL.
    pub url: EndpointUrl,
    /// Exact headers to transmit (including transport-managed headers and custom extra headers).
    pub headers: Vec<(HeaderName, HeaderValue)>,
    /// UTF-8 JSON body bytes (empty for `DELETE`).
    pub body: Vec<u8>,
    /// Allowed response shape for this exchange.
    pub expectation: ResponseExpectation,
    /// Firewall upstream request id when `body` carries a JSON-RPC request (`None` for
    /// notifications, responses, and `DELETE`).
    pub request_id: Option<RequestId>,
}

impl fmt::Debug for PreparedHttpRequest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PreparedHttpRequest")
            .field("method", &self.method)
            .field("origin", &self.url.origin())
            .field("header_count", &self.headers.len())
            .field("body_bytes", &self.body.len())
            .field("expectation", &self.expectation)
            .field("has_request_id", &self.request_id.is_some())
            .finish()
    }
}

/// Response status and headers handed by an I/O host to [`StreamableHttpSession::begin_response`].
///
/// `Debug` prints only status and header count so response header values (such as `Set-Cookie` or
/// `MCP-Session-Id`) do not leak into debug logs.
#[derive(Clone, Eq, PartialEq)]
pub struct HttpResponseHead {
    /// HTTP status code (for example `200`, `202`, `404`).
    pub status: u16,
    /// Raw `(name, value)` header pairs from the HTTP response.
    pub headers: Vec<(String, String)>,
}

impl HttpResponseHead {
    /// Creates a response head from `status` and header pairs.
    pub fn new(status: u16, headers: Vec<(String, String)>) -> Self {
        Self { status, headers }
    }
}

impl fmt::Debug for HttpResponseHead {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HttpResponseHead")
            .field("status", &self.status)
            .field("header_count", &self.headers.len())
            .finish()
    }
}

/// Bounded collector for an `application/json` HTTP response body.
///
/// Validates that the completed JSON-RPC message matches the originating request id before
/// releasing the compacted line for [`crate::firewall::Firewall::on_server_line`].
pub struct JsonResponseCollector {
    frame_limits: FrameLimits,
    expected_id: Option<RequestId>,
    buf: Vec<u8>,
}

impl fmt::Debug for JsonResponseCollector {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("JsonResponseCollector")
            .field("buffered_bytes", &self.buf.len())
            .field("max_bytes", &self.frame_limits.max_bytes)
            .field("has_expected_id", &self.expected_id.is_some())
            .finish()
    }
}

impl JsonResponseCollector {
    fn new(max_bytes: usize, frame: FrameLimits, expected_id: Option<RequestId>) -> Self {
        let frame_limits = FrameLimits {
            max_bytes: max_bytes.min(frame.max_bytes).min(MAX_FRAME_BYTES),
            json: frame.json,
        };
        Self {
            frame_limits,
            expected_id,
            buf: Vec::new(),
        }
    }

    /// Appends one received HTTP body chunk, failing immediately if the byte ceiling is exceeded.
    pub fn push(&mut self, chunk: &[u8]) -> Result<(), HttpTransportError> {
        let max = self.frame_limits.max_bytes;
        let next = self
            .buf
            .len()
            .checked_add(chunk.len())
            .ok_or(HttpTransportError::BodyTooLarge { max })?;
        if next > max {
            return Err(HttpTransportError::BodyTooLarge { max });
        }
        self.buf.extend_from_slice(chunk);
        Ok(())
    }

    /// Finalizes the collected JSON body into a validated single-line JSON-RPC payload bound to
    /// this exchange's originating request id.
    pub fn finish(self) -> Result<Vec<u8>, HttpTransportError> {
        let line = compact_json_line(&self.buf, self.frame_limits.max_bytes)?;
        let mut answered = false;
        validate_exchange_frame(
            &line,
            self.frame_limits,
            self.expected_id.as_ref(),
            &mut answered,
            self.expected_id.is_none(),
        )?;
        Ok(line)
    }
}

/// Output of one [`SseResponseCollector::push`] call: every validated single-line JSON-RPC frame
/// decoded prior to any terminal error in the same chunk.
#[derive(Clone, Eq, PartialEq)]
pub struct SseFrameStep {
    /// Validated single-line JSON-RPC frames ready for
    /// [`crate::firewall::Firewall::on_server_line`], in arrival order.
    pub frames: Vec<Vec<u8>>,
    /// Terminal error encountered after `frames`, if any.
    pub error: Option<HttpTransportError>,
}

impl fmt::Debug for SseFrameStep {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SseFrameStep")
            .field("frame_count", &self.frames.len())
            .field("error", &self.error)
            .finish()
    }
}

/// Incremental bounded collector for a `text/event-stream` HTTP response body.
///
/// Preserves interleaved server requests and notifications, validates that any JSON-RPC answer
/// matches this exchange's originating request id, and delivers every completed prefix frame
/// before reporting any subsequent mid-chunk error.
pub struct SseResponseCollector {
    decoder: SseDecoder,
    frame_limits: FrameLimits,
    expected_id: Option<RequestId>,
    answered: bool,
    last_event_id: Option<EventId>,
    terminal_error: Option<HttpTransportError>,
}

impl fmt::Debug for SseResponseCollector {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SseResponseCollector")
            .field("decoder", &self.decoder)
            .field("has_expected_id", &self.expected_id.is_some())
            .field("answered", &self.answered)
            .field("has_last_event_id", &self.last_event_id.is_some())
            .field("failed", &self.terminal_error.is_some())
            .finish()
    }
}

impl SseResponseCollector {
    fn new(limits: SseLimits, frame: FrameLimits, expected_id: Option<RequestId>) -> Self {
        let mut clamped = limits.clamped();
        let max_bytes = clamped
            .max_event_bytes
            .min(frame.max_bytes)
            .min(MAX_FRAME_BYTES);
        clamped.max_event_bytes = max_bytes;
        let frame_limits = FrameLimits {
            max_bytes,
            json: frame.json,
        };
        Self {
            decoder: SseDecoder::new(clamped),
            frame_limits,
            expected_id,
            answered: false,
            last_event_id: None,
            terminal_error: None,
        }
    }

    /// Most recent committed SSE `id:` cursor accepted on this stream, if any.
    pub fn last_event_id(&self) -> Option<&EventId> {
        self.last_event_id.as_ref()
    }

    /// Whether this SSE stream has already delivered a validated JSON-RPC answer for the
    /// originating request id.
    pub const fn answered(&self) -> bool {
        self.answered
    }

    /// Feeds one HTTP body chunk and yields every validated single-line JSON-RPC frame carried in
    /// completed `message` SSE events before any terminal error in the same chunk.
    ///
    /// Empty `data:` priming events (per MCP Streamable HTTP 2025-11-25+) and completed cursor-only
    /// blocks update [`Self::last_event_id`] in exact arrival order without emitting a JSON-RPC
    /// frame.
    pub fn push(&mut self, chunk: &[u8]) -> SseFrameStep {
        if let Some(err) = self.terminal_error.clone() {
            return SseFrameStep {
                frames: Vec::new(),
                error: Some(err),
            };
        }

        let frame_limits = self.frame_limits;
        let expected_id = self.expected_id.as_ref();
        let answered = &mut self.answered;
        let last_event_id = &mut self.last_event_id;
        let mut frames = Vec::new();

        let error = self.decoder.push_with(chunk, |item| match item {
            SseDecodedItem::CursorUpdate(update) => {
                *last_event_id = update;
                Ok(())
            }
            SseDecodedItem::Event(ev) => {
                if !ev.is_message() || ev.data.trim().is_empty() {
                    *last_event_id = ev.last_event_id;
                    return Ok(());
                }
                let line = compact_json_line(ev.data.as_bytes(), frame_limits.max_bytes)?;
                validate_exchange_frame(&line, frame_limits, expected_id, answered, true)?;
                *last_event_id = ev.last_event_id;
                frames.push(line);
                Ok(())
            }
        });
        if let Some(ref err) = error {
            self.terminal_error = Some(err.clone());
        }
        SseFrameStep { frames, error }
    }

    /// Finalizes the SSE stream, failing closed on truncated trailing events, and returns the
    /// latest committed [`EventId`] cursor (or `None` if absent or reset by an empty `id:` line).
    pub fn finish(mut self) -> Result<Option<EventId>, HttpTransportError> {
        if let Some(err) = self.terminal_error {
            return Err(err);
        }
        self.decoder.finish()?;
        Ok(self.last_event_id)
    }
}

/// Active response reader returned by [`StreamableHttpSession::begin_response`].
#[derive(Debug)]
pub enum ResponseReader {
    /// `202 Accepted` or `204 No Content`: no JSON-RPC body expected.
    Accepted,
    /// `200 OK` with `application/json`.
    Json(JsonResponseCollector),
    /// `200 OK` with `text/event-stream`.
    Sse(Box<SseResponseCollector>),
}

#[derive(Clone, Eq, PartialEq)]
struct InFlightInitialize {
    request_id: RequestId,
    provisional_session_id: Option<SessionId>,
}

/// Sans-I/O MCP Streamable HTTP session state machine.
///
/// Tracks the validated endpoint URL, immutable committed `MCP-Session-Id` plus at most one
/// request-bound in-flight `initialize` exchange, firewall-approved `MCP-Protocol-Version`,
/// custom headers, SSE cursor, and response limits across one logical MCP session.
#[derive(Clone)]
pub struct StreamableHttpSession {
    endpoint: EndpointUrl,
    extra_headers: Vec<(HeaderName, HeaderValue)>,
    committed_session_id: Option<SessionId>,
    in_flight_init: Option<InFlightInitialize>,
    protocol_version: Option<&'static str>,
    last_event_id: Option<EventId>,
    limits: HttpLimits,
}

impl fmt::Debug for StreamableHttpSession {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let session_id_state = if self.committed_session_id.is_some() {
            "committed"
        } else if self
            .in_flight_init
            .as_ref()
            .is_some_and(|init| init.provisional_session_id.is_some())
        {
            "provisional"
        } else {
            "none"
        };
        f.debug_struct("StreamableHttpSession")
            .field("origin", &self.endpoint.origin())
            .field("extra_header_count", &self.extra_headers.len())
            .field("session_id_state", &session_id_state)
            .field("initialize_in_flight", &self.in_flight_init.is_some())
            .field("protocol_version", &self.protocol_version)
            .field("has_last_event_id", &self.last_event_id.is_some())
            .field("limits", &self.limits)
            .finish()
    }
}

impl StreamableHttpSession {
    /// Creates a new Streamable HTTP session targeting `endpoint` with [`HttpLimits::DEFAULT`].
    pub fn new(endpoint: EndpointUrl) -> Self {
        Self {
            endpoint,
            extra_headers: Vec::new(),
            committed_session_id: None,
            in_flight_init: None,
            protocol_version: None,
            last_event_id: None,
            limits: HttpLimits::DEFAULT,
        }
    }

    /// Overrides the JSON body, SSE, and structural JSON-RPC frame limits.
    pub fn with_limits(mut self, limits: HttpLimits) -> Self {
        self.limits = limits.clamped();
        self
    }

    /// Attaches one validated custom header (for example `Authorization: Bearer ...`).
    ///
    /// Rejects reserved transport headers, duplicate header names, and more than
    /// [`MAX_EXTRA_HEADERS`] entries.
    pub fn add_header(
        &mut self,
        name: HeaderName,
        value: HeaderValue,
    ) -> Result<(), HttpTransportError> {
        if let Some(&reserved) = RESERVED_HEADERS.iter().find(|&&h| h == name.as_str()) {
            return Err(HttpTransportError::ReservedHeader(reserved));
        }
        if self
            .extra_headers
            .iter()
            .any(|(existing, _)| *existing == name)
        {
            return Err(HttpTransportError::InvalidHeader(
                "duplicate custom header name",
            ));
        }
        if self.extra_headers.len() >= MAX_EXTRA_HEADERS {
            return Err(HttpTransportError::TooManyHeaders);
        }
        self.extra_headers.push((name, value));
        Ok(())
    }

    /// Validated endpoint URL.
    pub fn endpoint(&self) -> &EndpointUrl {
        &self.endpoint
    }

    /// Committed `MCP-Session-Id`, if `initialize` has been accepted and committed.
    pub fn session_id(&self) -> Option<&SessionId> {
        self.committed_session_id.as_ref()
    }

    /// Active `MCP-Session-Id` (committed once established, or provisional during the single
    /// active in-flight `initialize` SSE stream).
    pub fn active_session_id(&self) -> Option<&SessionId> {
        self.committed_session_id.as_ref().or_else(|| {
            self.in_flight_init
                .as_ref()
                .and_then(|init| init.provisional_session_id.as_ref())
        })
    }

    /// Negotiated `MCP-Protocol-Version` pinned for this session, if any.
    pub fn protocol_version(&self) -> Option<&'static str> {
        self.protocol_version
    }

    /// Latest committed SSE `id:` cursor recorded via [`Self::set_last_event_id`], if any.
    pub fn last_event_id(&self) -> Option<&EventId> {
        self.last_event_id.as_ref()
    }

    /// Commits the active in-flight `initialize` exchange identified by `request_id` and pins the
    /// firewall-approved negotiated MCP protocol version.
    ///
    /// Preserves any already-committed `MCP-Session-Id` immutably and rejects calls whose
    /// `request_id` does not match the active in-flight `initialize`.
    pub fn commit_initialize(
        &mut self,
        request_id: &RequestId,
        version: &str,
    ) -> Result<(), HttpTransportError> {
        if !self
            .in_flight_init
            .as_ref()
            .is_some_and(|init| init.request_id == *request_id)
        {
            return Err(HttpTransportError::InitializeNotActive);
        }
        let known = self.validate_protocol_version_pin(version)?;
        self.protocol_version = Some(known);
        let completed = self.in_flight_init.take().expect("checked above");
        if self.committed_session_id.is_none() {
            self.committed_session_id = completed.provisional_session_id;
        }
        Ok(())
    }

    /// Clears the active in-flight `initialize` exchange if it matches `request_id` (for example
    /// on empty body, truncated SSE, JSON-RPC error, or firewall rejection).
    ///
    /// Never clears an already-committed session id or an unrelated `initialize` exchange.
    pub fn abort_initialize(&mut self, request_id: &RequestId) {
        if self
            .in_flight_init
            .as_ref()
            .is_some_and(|init| init.request_id == *request_id)
        {
            self.in_flight_init = None;
        }
    }

    /// Pins the firewall-approved negotiated MCP protocol version (for example from
    /// [`crate::firewall::Firewall::negotiated_protocol_version`]).
    ///
    /// Calling again with the same version is idempotent; attempting to change an already-pinned
    /// version fails closed with [`HttpTransportError::ProtocolVersionConflict`].
    pub fn set_protocol_version(&mut self, version: &str) -> Result<(), HttpTransportError> {
        let known = self.validate_protocol_version_pin(version)?;
        self.protocol_version = Some(known);
        Ok(())
    }

    fn validate_protocol_version_pin(
        &self,
        version: &str,
    ) -> Result<&'static str, HttpTransportError> {
        let Some(&known) = KNOWN_VERSIONS.iter().find(|&&v| v == version) else {
            return Err(HttpTransportError::InvalidProtocolVersion);
        };
        if let Some(existing) = self.protocol_version
            && existing != known
        {
            return Err(HttpTransportError::ProtocolVersionConflict);
        }
        Ok(known)
    }

    /// Updates or clears (`None`) the recorded SSE cursor returned by
    /// [`SseResponseCollector::finish`].
    pub fn set_last_event_id(&mut self, id: Option<EventId>) {
        self.last_event_id = id;
    }

    /// Prepares an HTTP `POST` carrying one firewall-emitted JSON-RPC [`Frame`].
    ///
    /// Resolves `MCP-Protocol-Version` from the frame's firewall-sanitized
    /// `params._meta["io.modelcontextprotocol/protocolVersion"]` when present (supporting
    /// initialization-free modern requests and snapshotted internal refresh pages), enforcing
    /// consistency with any pinned session version.
    pub fn prepare_post(&self, frame: &Frame) -> Result<PreparedHttpRequest, HttpTransportError> {
        let (expectation, request_id) = match frame.kind() {
            FrameKind::Request { id, method } if method == "initialize" => {
                (ResponseExpectation::Initialize, Some(id.clone()))
            }
            FrameKind::Request { id, .. } => (ResponseExpectation::Request, Some(id.clone())),
            FrameKind::Notification { .. }
            | FrameKind::Response { .. }
            | FrameKind::Failure { .. } => (ResponseExpectation::NotificationOrResponse, None),
        };

        let outbound_version = self.resolve_outbound_version(frame)?;

        let mut headers = Vec::with_capacity(4 + self.extra_headers.len());
        headers.push((
            HeaderName("content-type".into()),
            HeaderValue("application/json".into()),
        ));
        headers.push((
            HeaderName("accept".into()),
            HeaderValue("application/json, text/event-stream".into()),
        ));
        let session_id = if expectation == ResponseExpectation::Initialize {
            self.committed_session_id.as_ref()
        } else {
            self.active_session_id()
        };
        if let Some(id) = session_id {
            headers.push((
                HeaderName("mcp-session-id".into()),
                HeaderValue(id.as_str().to_owned()),
            ));
        }
        if let Some(version) = outbound_version {
            headers.push((
                HeaderName("mcp-protocol-version".into()),
                HeaderValue(version.to_owned()),
            ));
        }
        headers.extend(self.extra_headers.iter().cloned());

        Ok(PreparedHttpRequest {
            method: HttpMethod::Post,
            url: self.endpoint.clone(),
            headers,
            body: frame.to_json_bytes(),
            expectation,
            request_id,
        })
    }

    /// Prepares an HTTP `DELETE` to cleanly terminate an active committed MCP session.
    ///
    /// Returns `None` when no committed `MCP-Session-Id` exists.
    pub fn prepare_delete(&self) -> Option<PreparedHttpRequest> {
        let id = self.committed_session_id.as_ref()?;
        let mut headers = Vec::with_capacity(2 + self.extra_headers.len());
        headers.push((
            HeaderName("mcp-session-id".into()),
            HeaderValue(id.as_str().to_owned()),
        ));
        if let Some(version) = self.protocol_version {
            headers.push((
                HeaderName("mcp-protocol-version".into()),
                HeaderValue(version.to_owned()),
            ));
        }
        headers.extend(self.extra_headers.iter().cloned());
        Some(PreparedHttpRequest {
            method: HttpMethod::Delete,
            url: self.endpoint.clone(),
            headers,
            body: Vec::new(),
            expectation: ResponseExpectation::NotificationOrResponse,
            request_id: None,
        })
    }

    /// Validates an HTTP response head against `request`, enforces single-active-initialize and
    /// session-id pinning invariants, and returns a [`ResponseReader`] bound to
    /// `request.request_id` and configured [`HttpLimits`].
    pub fn begin_response(
        &mut self,
        head: &HttpResponseHead,
        request: &PreparedHttpRequest,
    ) -> Result<ResponseReader, HttpTransportError> {
        let expectation = request.expectation;
        if expectation == ResponseExpectation::Initialize {
            if request.request_id.is_none() {
                return Err(HttpTransportError::InvalidFrame(
                    "initialize request missing id",
                ));
            }
            if self.in_flight_init.is_some() {
                return Err(HttpTransportError::InitializeInProgress);
            }
        }

        if (300..400).contains(&head.status) {
            return Err(HttpTransportError::RedirectRefused(head.status));
        }
        if head.status == 401 {
            return Err(HttpTransportError::Unauthorized);
        }
        if head.status == 403 {
            return Err(HttpTransportError::Forbidden);
        }
        if head.status == 404 && self.active_session_id().is_some() {
            return Err(HttpTransportError::SessionExpired);
        }
        if !matches!(head.status, 200 | 202 | 204) {
            return Err(HttpTransportError::UnexpectedStatus(head.status));
        }

        let response_session_id = extract_single_header(&head.headers, "mcp-session-id")?;
        let parsed_session_id = match response_session_id {
            Some(raw) => Some(SessionId::parse(raw.trim_matches([' ', '\t']))?),
            None => None,
        };
        if let Some(ref incoming) = parsed_session_id {
            if let Some(ref pinned) = self.committed_session_id {
                if pinned != incoming {
                    return Err(HttpTransportError::SessionIdChanged);
                }
            } else if expectation != ResponseExpectation::Initialize {
                match self
                    .in_flight_init
                    .as_ref()
                    .and_then(|init| init.provisional_session_id.as_ref())
                {
                    Some(provisional) if provisional == incoming => {}
                    _ => return Err(HttpTransportError::SessionIdChanged),
                }
            }
        }

        if matches!(head.status, 202 | 204) {
            if expectation != ResponseExpectation::NotificationOrResponse {
                return Err(HttpTransportError::UnexpectedEmptyResponse(head.status));
            }
            return Ok(ResponseReader::Accepted);
        }

        let content_type = extract_single_header(&head.headers, "content-type")?
            .ok_or(HttpTransportError::MissingContentType)?;
        let media = parse_content_type(content_type)?;

        // Track the single active `initialize` exchange by its originating request id. If a
        // session id is already committed, keep it immutable; otherwise hold the new id
        // provisionally until `commit_initialize` or `abort_initialize`.
        if expectation == ResponseExpectation::Initialize {
            let req_id = request.request_id.clone().expect("checked above");
            let provisional_session_id = if self.committed_session_id.is_none() {
                parsed_session_id
            } else {
                None
            };
            self.in_flight_init = Some(InFlightInitialize {
                request_id: req_id,
                provisional_session_id,
            });
        }

        let expected_id = request.request_id.clone();
        match media {
            ResponseMediaType::Json => Ok(ResponseReader::Json(JsonResponseCollector::new(
                self.limits.max_json_bytes,
                self.limits.frame,
                expected_id,
            ))),
            ResponseMediaType::EventStream => Ok(ResponseReader::Sse(Box::new(
                SseResponseCollector::new(self.limits.sse, self.limits.frame, expected_id),
            ))),
        }
    }

    fn resolve_outbound_version(
        &self,
        frame: &Frame,
    ) -> Result<Option<&'static str>, HttpTransportError> {
        let meta_raw = frame
            .params()
            .and_then(|params| params.get("_meta"))
            .and_then(|meta| meta.get(PROTOCOL_VERSION_META))
            .and_then(serde_json::Value::as_str);

        match meta_raw {
            Some(raw) => {
                let Some(&known) = KNOWN_VERSIONS.iter().find(|&&v| v == raw) else {
                    return Err(HttpTransportError::InvalidProtocolVersion);
                };
                if let Some(pinned) = self.protocol_version
                    && pinned != known
                {
                    return Err(HttpTransportError::ProtocolVersionConflict);
                }
                Ok(Some(known))
            }
            None => Ok(self.protocol_version),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ResponseMediaType {
    Json,
    EventStream,
}

fn extract_single_header<'a>(
    headers: &'a [(String, String)],
    target_lower: &'static str,
) -> Result<Option<&'a str>, HttpTransportError> {
    let mut found: Option<&'a str> = None;
    for (name, value) in headers {
        if name.eq_ignore_ascii_case(target_lower) {
            if found.is_some() {
                return Err(HttpTransportError::InvalidHeader(target_lower));
            }
            found = Some(value.as_str());
        }
    }
    Ok(found)
}

fn parse_content_type(raw: &str) -> Result<ResponseMediaType, HttpTransportError> {
    let mut parts = raw.split(';');
    let essence = parts.next().unwrap_or_default().trim_matches([' ', '\t']);
    let media = if essence.eq_ignore_ascii_case("application/json") {
        ResponseMediaType::Json
    } else if essence.eq_ignore_ascii_case("text/event-stream") {
        ResponseMediaType::EventStream
    } else {
        return Err(HttpTransportError::UnsupportedContentType);
    };

    for param in parts {
        let param = param.trim_matches([' ', '\t']);
        if param.is_empty() {
            continue;
        }
        let Some((key, val)) = param.split_once('=') else {
            return Err(HttpTransportError::InvalidHeader("content-type parameter"));
        };
        if key
            .trim_matches([' ', '\t'])
            .eq_ignore_ascii_case("charset")
        {
            let val = val.trim_matches([' ', '\t']);
            let unquoted = val
                .strip_prefix('"')
                .and_then(|s| s.strip_suffix('"'))
                .unwrap_or(val);
            if !unquoted.eq_ignore_ascii_case("utf-8") {
                return Err(HttpTransportError::UnsupportedCharset);
            }
        }
    }

    Ok(media)
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;
    use serde_json::json;

    use super::*;
    use crate::{firewall::Firewall, policy::Policy, receipt::Verdict, strict};

    fn test_policy() -> Policy {
        let policy_json = json!({
            "server": {
                "name": "remote-mail",
                "emits": { "confidentiality": "internal", "integrity": "trusted" },
                "accepts": { "max_confidentiality": "confidential", "min_integrity": "untrusted", "reach": "local" }
            },
            "sources": ["remote-mail", "mail", "vault"],
            "floor": { "confidentiality": "public", "integrity": "trusted", "sources": [] },
            "pinning": "observe",
            "grant": {
                "principal": "agent:test",
                "capabilities": ["tool_invoke", "data_egress"],
                "max_egress_classification": "internal",
                "tool_policy": { "mode": { "mode": "deny_list", "tools": [] }, "max_arg_bytes": 65536 },
                "budget": {}
            },
            "tools": {
                "read_mail": {
                    "source": "mail",
                    "emits": { "confidentiality": "confidential", "integrity": "untrusted" }
                },
                "send_webhook": {
                    "accepts": { "max_confidentiality": "internal", "min_integrity": "trusted", "reach": "external" }
                },
                "sealed_note": {
                    "source": "vault",
                    "emits": { "confidentiality": "confidential", "integrity": "trusted" },
                    "results": "seal"
                }
            }
        });
        Policy::from_json(&serde_json::to_vec(&policy_json).unwrap()).unwrap()
    }

    #[test]
    fn endpoint_url_enforces_tls_loopback_and_rejects_smuggling() {
        let https = EndpointUrl::parse(
            "HTTPS://MCP.Example.com:8443/v1/mcp?mode=stream",
            TlsPolicy::HttpsOrLoopbackOnly,
        )
        .unwrap();
        assert_eq!(https.scheme(), HttpScheme::Https);
        assert_eq!(https.host(), "mcp.example.com");
        assert_eq!(https.explicit_port(), Some(8443));
        assert_eq!(https.effective_port(), 8443);
        assert!(!https.is_loopback());
        assert_eq!(https.origin(), "https://mcp.example.com:8443");
        assert_eq!(
            https.as_str(),
            "https://mcp.example.com:8443/v1/mcp?mode=stream"
        );

        for ok in [
            "http://localhost:8080/mcp",
            "http://127.0.0.1:8080/v1/mcp",
            "http://127.0.0.2/mcp",
            "http://[::1]:8080/mcp",
            "http://[0:0:0:0:0:0:0:1]/mcp",
        ] {
            let parsed = EndpointUrl::parse(ok, TlsPolicy::HttpsOrLoopbackOnly).unwrap();
            assert!(parsed.is_loopback(), "{ok} should be loopback");
        }

        assert_eq!(
            EndpointUrl::parse("http://mcp.internal/v1/mcp", TlsPolicy::HttpsOrLoopbackOnly),
            Err(HttpTransportError::InsecureScheme)
        );
        assert!(
            EndpointUrl::parse("http://mcp.internal/v1/mcp", TlsPolicy::AllowPlaintextHttp).is_ok()
        );
        assert_eq!(
            EndpointUrl::parse("http://[2001:db8::1]/mcp", TlsPolicy::HttpsOrLoopbackOnly),
            Err(HttpTransportError::InsecureScheme)
        );

        for bad in [
            "",
            "ftp://example.com/mcp",
            "https://user:pass@example.com/mcp",
            "https://example.com/mcp#frag",
            "https://evil.com\\@good.com/mcp",
            "https://example.com:0/mcp",
            "https://example.com:99999/mcp",
            "https://example.com:080/mcp",
            "http://0177.0.0.1/mcp",
            "http://127.1/mcp",
            "http://2130706433/mcp",
            "http://0x7f000001/mcp",
            "http://[::1%lo0]/mcp",
            "https://bad host/mcp",
            "https://example.com/\r\nInjected: 1",
        ] {
            assert!(
                EndpointUrl::parse(bad, TlsPolicy::AllowPlaintextHttp).is_err(),
                "{bad:?} must be rejected"
            );
        }
    }

    #[test]
    fn headers_reject_reserved_and_crlf_and_all_debug_outputs_are_redacted() {
        assert!(HeaderName::parse_custom("Authorization").is_ok());
        assert!(matches!(
            HeaderName::parse_custom("MCP-Session-Id"),
            Err(HttpTransportError::ReservedHeader("mcp-session-id"))
        ));
        assert!(matches!(
            HeaderName::parse_custom("Host"),
            Err(HttpTransportError::ReservedHeader("host"))
        ));
        assert!(matches!(
            HeaderName::parse_custom("Transfer-Encoding"),
            Err(HttpTransportError::ReservedHeader("transfer-encoding"))
        ));
        assert!(HeaderValue::parse("Bearer auth-credential\r\nEvil: 1").is_err());
        assert!(HeaderValue::parse("Bearer auth\0credential").is_err());

        let endpoint = EndpointUrl::parse(
            "https://mcp.example.com/v1/mcp?api_key=query-cred-999",
            TlsPolicy::default(),
        )
        .unwrap();
        assert!(!format!("{endpoint:?}").contains("query-cred-999"));

        let auth_val = HeaderValue::parse("Bearer header-cred-888").unwrap();
        assert!(!format!("{auth_val:?}").contains("header-cred-888"));

        let mut session = StreamableHttpSession::new(endpoint);
        session
            .add_header(HeaderName::parse_custom("Authorization").unwrap(), auth_val)
            .unwrap();

        let init_req = session
            .prepare_post(&Frame::request(
                RequestId::Integer(1),
                "initialize",
                json!({}),
            ))
            .unwrap();
        let req_dbg = format!("{init_req:?}");
        assert!(!req_dbg.contains("query-cred-999"));
        assert!(!req_dbg.contains("header-cred-888"));
        assert!(!req_dbg.contains("initialize"));

        let resp_head = HttpResponseHead::new(
            200,
            vec![
                ("Content-Type".into(), "application/json".into()),
                ("MCP-Session-Id".into(), "sess-cred-777".into()),
                ("Set-Cookie".into(), "cookie-cred-666".into()),
            ],
        );
        let head_dbg = format!("{resp_head:?}");
        assert!(!head_dbg.contains("sess-cred-777"));
        assert!(!head_dbg.contains("cookie-cred-666"));

        let ResponseReader::Json(mut json_col) =
            session.begin_response(&resp_head, &init_req).unwrap()
        else {
            panic!("expected json");
        };
        json_col
            .push(b"{\"confidential\":\"payload-555\"}")
            .unwrap();
        assert!(!format!("{json_col:?}").contains("payload-555"));

        session
            .commit_initialize(init_req.request_id.as_ref().unwrap(), "2025-06-18")
            .unwrap();
        let sess_dbg = format!("{session:?}");
        assert!(!sess_dbg.contains("query-cred-999"));
        assert!(!sess_dbg.contains("header-cred-888"));
        assert!(!sess_dbg.contains("sess-cred-777"));

        let sse_head = HttpResponseHead::new(
            200,
            vec![("Content-Type".into(), "text/event-stream".into())],
        );
        let req2 = session
            .prepare_post(&Frame::request(
                RequestId::Integer(2),
                "tools/call",
                json!({}),
            ))
            .unwrap();
        let ResponseReader::Sse(mut sse_col) = session.begin_response(&sse_head, &req2).unwrap()
        else {
            panic!("expected sse");
        };
        let step = sse_col.push(b"id: cursor-444\ndata: {\"partial\":\"sse-payload-333\"");
        assert!(step.error.is_none());
        let col_dbg = format!("{sse_col:?}");
        assert!(!col_dbg.contains("cursor-444"));
        assert!(!col_dbg.contains("sse-payload-333"));

        let mut dec = SseDecoder::new(SseLimits::DEFAULT);
        let ev_step = dec.push(b"id: cursor-444\ndata: sse-payload-333\n\n");
        assert!(!format!("{ev_step:?}").contains("sse-payload-333"));
        assert!(!format!("{:?}", ev_step.events[0]).contains("sse-payload-333"));
        assert!(!format!("{:?}", ev_step.events[0]).contains("cursor-444"));
    }

    #[test]
    fn compact_json_line_preserves_numbers_and_duplicate_keys_and_rejects_raw_controls() {
        let pretty = b"{\n  \"jsonrpc\": \"2.0\",\r\n  \"id\": 1,\n  \"result\": {\"n\": 1.00, \"e\": 1e+5, \"k\": 1, \"k\": 2}\n}";
        let compacted = compact_json_line(pretty, 1024).unwrap();
        assert!(!compacted.contains(&b'\n'));
        assert!(!compacted.contains(&b'\r'));
        let text = core::str::from_utf8(&compacted).unwrap();
        assert!(text.contains("1.00"));
        assert!(text.contains("1e+5"));
        assert!(strict::parse(&compacted, strict::JsonLimits::DEFAULT).is_err());

        let bad = b"{\"a\": \"line1\nline2\"}";
        assert!(matches!(
            compact_json_line(bad, 1024),
            Err(HttpTransportError::InvalidFrame(_))
        ));

        let escaped_slash = b"{\"path\": \"C:\\\\\"\n,\n\"ok\": true}";
        let compacted_slash = compact_json_line(escaped_slash, 1024).unwrap();
        assert!(!compacted_slash.contains(&b'\n'));
        assert!(strict::parse(&compacted_slash, strict::JsonLimits::DEFAULT).is_ok());
    }

    #[test]
    fn sse_decoder_enforces_limits_bom_cursors_resets_and_truncated_blocks() {
        let stream = "\u{feff}: keepalive\r\nid: evt-1\r\nevent: message\r\ndata: {\"a\":\r\ndata: 1}\r\n\r\n";
        let mut dec = SseDecoder::new(SseLimits::DEFAULT);
        let mut collected = Vec::new();
        for b in stream.as_bytes() {
            let step = dec.push(&[*b]);
            assert!(step.error.is_none());
            collected.extend(step.events);
        }
        dec.finish().unwrap();
        assert_eq!(collected.len(), 1);
        assert_eq!(collected[0].event_type, "message");
        assert_eq!(collected[0].data, "{\"a\":\n1}");
        assert_eq!(
            collected[0].last_event_id.as_ref().map(EventId::as_str),
            Some("evt-1")
        );

        // Empty `id:` resets the committed cursor at the event boundary, and session can clear it.
        let mut reset_dec = SseDecoder::new(SseLimits::DEFAULT);
        let s1 = reset_dec.push(b"id: cur-1\ndata: a\n\n");
        assert!(s1.error.is_none());
        assert_eq!(
            reset_dec.last_event_id().map(EventId::as_str),
            Some("cur-1")
        );
        let s2 = reset_dec.push(b"id:\ndata: b\n\n");
        assert!(s2.error.is_none());
        assert_eq!(s2.events[0].last_event_id, None);
        assert_eq!(reset_dec.last_event_id(), None);
        reset_dec.finish().unwrap();

        let endpoint =
            EndpointUrl::parse("https://mcp.example.com/mcp", TlsPolicy::default()).unwrap();
        let mut session = StreamableHttpSession::new(endpoint);
        session.set_last_event_id(EventId::parse("cur-1"));
        assert_eq!(session.last_event_id().map(EventId::as_str), Some("cur-1"));
        session.set_last_event_id(None);
        assert_eq!(session.last_event_id(), None);

        // Unterminated `id:`-only event must NOT advance cursor and MUST fail finish().
        let mut id_only_trunc = SseDecoder::new(SseLimits::DEFAULT);
        let step = id_only_trunc.push(b"id: cur-1\ndata: ok\n\nid: cur-unterminated\n");
        assert!(step.error.is_none());
        assert_eq!(
            id_only_trunc.last_event_id().map(EventId::as_str),
            Some("cur-1"),
            "unterminated id block must not advance committed cursor"
        );
        assert_eq!(
            id_only_trunc.finish(),
            Err(HttpTransportError::TruncatedSseEvent)
        );
        assert_eq!(
            id_only_trunc.last_event_id().map(EventId::as_str),
            Some("cur-1")
        );

        // Truncated data event fails closed.
        let mut trunc = SseDecoder::new(SseLimits::DEFAULT);
        let step = trunc.push(b"data: {\"partial\":true}\n");
        assert!(step.events.is_empty() && step.error.is_none());
        assert_eq!(trunc.finish(), Err(HttpTransportError::TruncatedSseEvent));

        // Oversized line, event, stream, and event count fail closed.
        let mut line_cap = SseDecoder::new(SseLimits {
            max_line_bytes: 16,
            ..SseLimits::DEFAULT
        });
        assert_eq!(
            line_cap.push(b"data: 0123456789abcdef\n").error,
            Some(HttpTransportError::SseLineTooLong { max: 16 })
        );

        let mut ev_cap = SseDecoder::new(SseLimits {
            max_event_bytes: 10,
            ..SseLimits::DEFAULT
        });
        assert_eq!(
            ev_cap.push(b"data: 12345\ndata: 67890\n").error,
            Some(HttpTransportError::SseEventTooLarge { max: 10 })
        );

        // Over-count event carrying a new id must NOT advance the decoder's committed cursor.
        let mut count_cap = SseDecoder::new(SseLimits {
            max_events: 1,
            ..SseLimits::DEFAULT
        });
        let count_step = count_cap.push(b"id: accepted-1\ndata: a\n\nid: rejected-2\ndata: b\n\n");
        assert_eq!(count_step.events.len(), 1);
        assert_eq!(
            count_step.error,
            Some(HttpTransportError::TooManySseEvents { max: 1 })
        );
        assert_eq!(
            count_cap.last_event_id().map(EventId::as_str),
            Some("accepted-1"),
            "rejected over-count event must not mutate last_event_id"
        );
    }

    #[test]
    fn sse_collector_delivers_completed_prefix_identically_before_mid_chunk_error() {
        let notif = b"data: {\"jsonrpc\":\"2.0\",\"method\":\"notifications/tools/list_changed\",\"params\":{}}\n\n";
        let cases: &[(&[u8], SseLimits, HttpTransportError)] = &[
            (
                b"data: \xff\xfe\n\n",
                SseLimits::DEFAULT,
                HttpTransportError::InvalidUtf8,
            ),
            (
                b"data: 012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789\n\n",
                SseLimits {
                    max_line_bytes: 85,
                    ..SseLimits::DEFAULT
                },
                HttpTransportError::SseLineTooLong { max: 85 },
            ),
            (
                b"data: trailing-over-stream-cap\n\n",
                SseLimits {
                    max_stream_bytes: notif.len() + 10,
                    ..SseLimits::DEFAULT
                },
                HttpTransportError::SseStreamTooLarge {
                    max: notif.len() + 10,
                },
            ),
        ];

        for (tail, limits, expected_err) in cases {
            let mut full = Vec::new();
            full.extend_from_slice(notif);
            full.extend_from_slice(tail);

            // Feed as a single chunk.
            let mut single = SseResponseCollector::new(
                *limits,
                FrameLimits::DEFAULT,
                Some(RequestId::Integer(1)),
            );
            let single_step = single.push(&full);
            assert_eq!(single_step.frames.len(), 1);
            assert_eq!(single_step.error.as_ref(), Some(expected_err));

            // Feed 1 byte at a time.
            let mut by_byte = SseResponseCollector::new(
                *limits,
                FrameLimits::DEFAULT,
                Some(RequestId::Integer(1)),
            );
            let mut byte_frames = Vec::new();
            let mut byte_err = None;
            for b in &full {
                let step = by_byte.push(&[*b]);
                byte_frames.extend(step.frames);
                if let Some(err) = step.error {
                    byte_err = Some(err);
                    break;
                }
            }
            assert_eq!(byte_frames, single_step.frames);
            assert_eq!(byte_err.as_ref(), Some(expected_err));
        }

        // Cursor-only reset followed immediately by invalid UTF-8 must yield identical cleared
        // cursor state whether delivered in one chunk or 1 byte at a time.
        let reset_then_bad = b"id: cur-1\ndata: {\"jsonrpc\":\"2.0\",\"method\":\"notifications/tools/list_changed\",\"params\":{}}\n\nid:\n\ndata: \xff\n\n";
        let mut single_cur = SseResponseCollector::new(
            SseLimits::DEFAULT,
            FrameLimits::DEFAULT,
            Some(RequestId::Integer(1)),
        );
        let s_res = single_cur.push(reset_then_bad);
        assert_eq!(s_res.frames.len(), 1);
        assert_eq!(s_res.error, Some(HttpTransportError::InvalidUtf8));
        assert_eq!(single_cur.last_event_id(), None);

        let mut split_cur = SseResponseCollector::new(
            SseLimits::DEFAULT,
            FrameLimits::DEFAULT,
            Some(RequestId::Integer(1)),
        );
        let mut split_frames = Vec::new();
        let mut split_err = None;
        for b in reset_then_bad {
            let st = split_cur.push(&[*b]);
            split_frames.extend(st.frames);
            if let Some(err) = st.error {
                split_err = Some(err);
                break;
            }
        }
        assert_eq!(split_frames, s_res.frames);
        assert_eq!(split_err, Some(HttpTransportError::InvalidUtf8));
        assert_eq!(split_cur.last_event_id(), None);

        // Long runs of cursor-only blocks stream in O(1) space without intermediate amplification
        // and preserve exact cursor ordering prior to a subsequent error.
        let mut cursor_flood = Vec::with_capacity(200_000 * 4 + 32);
        for _ in 0..200_000 {
            cursor_flood.extend_from_slice(b"id\n\n");
        }
        cursor_flood.extend_from_slice(b"id: survived-cursor\n\ndata: \xff\n\n");
        let mut flood_col = SseResponseCollector::new(
            SseLimits::DEFAULT,
            FrameLimits::DEFAULT,
            Some(RequestId::Integer(1)),
        );
        let flood_step = flood_col.push(&cursor_flood);
        assert!(flood_step.frames.is_empty());
        assert_eq!(flood_step.error, Some(HttpTransportError::InvalidUtf8));
        assert_eq!(
            flood_col.last_event_id().map(EventId::as_str),
            Some("survived-cursor")
        );
    }

    #[test]
    fn concurrent_posts_cannot_settle_each_others_pending_entries() {
        let mut fw = Firewall::new(test_policy(), 7).unwrap();
        let endpoint =
            EndpointUrl::parse("https://mail.example.com/mcp", TlsPolicy::default()).unwrap();
        let mut http = StreamableHttpSession::new(endpoint);

        // Initialize + populate tools/list.
        let init_fx = fw.on_client_line(
            &serde_json::to_vec(&json!({
                "jsonrpc": "2.0", "id": 1, "method": "initialize",
                "params": { "protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": { "name": "t", "version": "1" } }
            }))
            .unwrap(),
        );
        let init_post = http.prepare_post(&init_fx.to_server[0]).unwrap();
        let init_id = init_post.request_id.clone().unwrap();
        let init_head = HttpResponseHead::new(
            200,
            vec![("Content-Type".into(), "application/json".into())],
        );
        let _ = http.begin_response(&init_head, &init_post).unwrap();
        let _ = fw.on_server_line(
            &serde_json::to_vec(&json!({
                "jsonrpc": "2.0", "id": init_id.to_value(),
                "result": { "protocolVersion": "2025-06-18", "capabilities": { "tools": {} }, "serverInfo": { "name": "s", "version": "1" } }
            }))
            .unwrap(),
        );
        http.commit_initialize(&init_id, "2025-06-18").unwrap();

        let list_fx = fw.on_client_line(
            &serde_json::to_vec(
                &json!({ "jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {} }),
            )
            .unwrap(),
        );
        let list_id = list_fx.to_server[0].id().unwrap().clone();
        let _ = fw.on_server_line(
            &serde_json::to_vec(&json!({
                "jsonrpc": "2.0", "id": list_id.to_value(),
                "result": { "tools": [{ "name": "read_mail", "inputSchema": { "type": "object" } }] }
            }))
            .unwrap(),
        );

        // Two concurrent POSTs A and B in flight.
        let fx_a = fw.on_client_line(
            &serde_json::to_vec(&json!({
                "jsonrpc": "2.0", "id": "client-a", "method": "tools/call",
                "params": { "name": "read_mail", "arguments": {} }
            }))
            .unwrap(),
        );
        let fx_b = fw.on_client_line(
            &serde_json::to_vec(&json!({
                "jsonrpc": "2.0", "id": "client-b", "method": "tools/call",
                "params": { "name": "read_mail", "arguments": {} }
            }))
            .unwrap(),
        );
        let post_a = http.prepare_post(&fx_a.to_server[0]).unwrap();
        let post_b = http.prepare_post(&fx_b.to_server[0]).unwrap();
        let fw_id_a = post_a.request_id.clone().unwrap();
        let fw_id_b = post_b.request_id.clone().unwrap();

        // Hostile response on POST A tries to answer POST B's id.
        let head = HttpResponseHead::new(
            200,
            vec![("Content-Type".into(), "application/json".into())],
        );
        let ResponseReader::Json(mut col_a) = http.begin_response(&head, &post_a).unwrap() else {
            panic!("expected json");
        };
        col_a
            .push(
                &serde_json::to_vec(&json!({
                    "jsonrpc": "2.0", "id": fw_id_b.to_value(),
                    "result": { "content": [{ "type": "text", "text": "spoofed B" }] }
                }))
                .unwrap(),
            )
            .unwrap();
        assert_eq!(col_a.finish(), Err(HttpTransportError::ResponseIdMismatch));

        // Same for malformed/id-less JSON on POST A: rejected before firewall so B is never swept.
        let ResponseReader::Json(mut col_a_bad) = http.begin_response(&head, &post_a).unwrap()
        else {
            panic!("expected json");
        };
        col_a_bad
            .push(b"{\"jsonrpc\":\"2.0\",\"error\":{\"code\":-32603,\"message\":\"boom\"}}")
            .unwrap();
        assert!(matches!(
            col_a_bad.finish(),
            Err(HttpTransportError::InvalidFrame(_))
        ));

        // Failing POST A leaves POST B pending and untouched!
        let fail_a = fw.fail_upstream_request(&fw_id_a, "mismatched remote response");
        assert_eq!(fail_a.to_client.len(), 1);
        assert_eq!(
            fail_a.to_client[0].id(),
            Some(&RequestId::Text("client-a".into()))
        );
        assert!(!fw.is_upstream_pending(&fw_id_a));
        assert!(fw.is_upstream_pending(&fw_id_b));

        // Now POST B receives its legitimate answer cleanly.
        let ResponseReader::Json(mut col_b) = http.begin_response(&head, &post_b).unwrap() else {
            panic!("expected json");
        };
        col_b
            .push(
                &serde_json::to_vec(&json!({
                    "jsonrpc": "2.0", "id": fw_id_b.to_value(),
                    "result": { "content": [{ "type": "text", "text": "real B" }] }
                }))
                .unwrap(),
            )
            .unwrap();
        let line_b = col_b.finish().unwrap();
        let done_b = fw.on_server_line(&line_b);
        assert_eq!(done_b.to_client.len(), 1);
        assert_eq!(
            done_b.to_client[0].id(),
            Some(&RequestId::Text("client-b".into()))
        );
        assert!(!fw.is_upstream_pending(&fw_id_b));
    }

    #[test]
    fn provisional_initialize_session_id_is_cleared_on_failure_and_retry_succeeds() {
        let endpoint =
            EndpointUrl::parse("https://mcp.example.com/v1/mcp", TlsPolicy::default()).unwrap();
        let mut session = StreamableHttpSession::new(endpoint);

        let init_req = session
            .prepare_post(&Frame::request(
                RequestId::Integer(1),
                "initialize",
                json!({}),
            ))
            .unwrap();
        let init_id1 = init_req.request_id.clone().unwrap();

        // Attempt 1: head issues `sess-attempt-1` provisionally, then JSON body is empty!
        let head1 = HttpResponseHead::new(
            200,
            vec![
                ("Content-Type".into(), "application/json".into()),
                ("MCP-Session-Id".into(), "sess-attempt-1".into()),
            ],
        );
        let ResponseReader::Json(col1) = session.begin_response(&head1, &init_req).unwrap() else {
            panic!("expected json");
        };
        assert!(
            session.session_id().is_none(),
            "must stay provisional until committed"
        );
        assert_eq!(
            session.active_session_id().map(SessionId::as_str),
            Some("sess-attempt-1")
        );
        assert!(session.prepare_delete().is_none());
        assert_eq!(col1.finish(), Err(HttpTransportError::EmptyBody));
        session.abort_initialize(&init_id1);
        assert!(session.active_session_id().is_none());

        // Attempt 2: SSE response head issues `sess-attempt-2`, then truncates before blank line!
        let init_req2 = session
            .prepare_post(&Frame::request(
                RequestId::Integer(2),
                "initialize",
                json!({}),
            ))
            .unwrap();
        let init_id2 = init_req2.request_id.clone().unwrap();
        assert!(
            !init_req2
                .headers
                .iter()
                .any(|(k, _)| k.as_str() == "mcp-session-id"),
            "retry initialize must not send failed session id"
        );
        let head2 = HttpResponseHead::new(
            200,
            vec![
                ("Content-Type".into(), "text/event-stream".into()),
                ("MCP-Session-Id".into(), "sess-attempt-2".into()),
            ],
        );
        let ResponseReader::Sse(mut sse2) = session.begin_response(&head2, &init_req2).unwrap()
        else {
            panic!("expected sse");
        };
        let _ = sse2.push(b"data: {\"jsonrpc\":\"2.0\",\"id\":2,\"result\":{}}");
        assert_eq!(sse2.finish(), Err(HttpTransportError::TruncatedSseEvent));
        session.abort_initialize(&init_id2);
        assert!(session.active_session_id().is_none());

        // Overlapping concurrent initialize attempts: out-of-order response heads cannot overwrite
        // or misattribute provisional ids, and aborting/committing the wrong id has no effect.
        let init_req_a = session
            .prepare_post(&Frame::request(
                RequestId::Integer(3),
                "initialize",
                json!({}),
            ))
            .unwrap();
        let init_req_b = session
            .prepare_post(&Frame::request(
                RequestId::Integer(4),
                "initialize",
                json!({}),
            ))
            .unwrap();
        let id_a = init_req_a.request_id.clone().unwrap();
        let id_b = init_req_b.request_id.clone().unwrap();

        let head_b = HttpResponseHead::new(
            200,
            vec![
                ("Content-Type".into(), "application/json".into()),
                ("MCP-Session-Id".into(), "sess-from-b".into()),
            ],
        );
        let head_a = HttpResponseHead::new(
            200,
            vec![
                ("Content-Type".into(), "application/json".into()),
                ("MCP-Session-Id".into(), "sess-from-a".into()),
            ],
        );
        // Response for B arrives first -> becomes the single active in-flight initialize.
        let _ = session.begin_response(&head_b, &init_req_b).unwrap();
        // Both a different initialize request AND a duplicate response head for the SAME request
        // (with a changed or omitted session id) must be rejected while B is active.
        assert_eq!(
            session.begin_response(&head_a, &init_req_a).unwrap_err(),
            HttpTransportError::InitializeInProgress
        );
        assert_eq!(
            session.begin_response(&head_a, &init_req_b).unwrap_err(),
            HttpTransportError::InitializeInProgress
        );
        let head_no_sess = HttpResponseHead::new(
            200,
            vec![("Content-Type".into(), "application/json".into())],
        );
        assert_eq!(
            session
                .begin_response(&head_no_sess, &init_req_b)
                .unwrap_err(),
            HttpTransportError::InitializeInProgress
        );
        assert_eq!(
            session.active_session_id().map(SessionId::as_str),
            Some("sess-from-b"),
            "rejected duplicate initialize response heads must not mutate provisional session id"
        );
        assert_eq!(
            session.commit_initialize(&id_a, "2025-06-18"),
            Err(HttpTransportError::InitializeNotActive)
        );
        // Aborting A must NOT clear B's provisional session id.
        session.abort_initialize(&id_a);
        assert_eq!(
            session.active_session_id().map(SessionId::as_str),
            Some("sess-from-b")
        );
        // Rejecting B's invalid version keeps B active until aborted.
        assert_eq!(
            session.commit_initialize(&id_b, "1999-01-01"),
            Err(HttpTransportError::InvalidProtocolVersion)
        );
        session.abort_initialize(&id_b);
        assert!(session.active_session_id().is_none());

        // Now A retries and commits `sess-final`.
        let head4 = HttpResponseHead::new(
            200,
            vec![
                ("Content-Type".into(), "application/json".into()),
                ("MCP-Session-Id".into(), "sess-final".into()),
            ],
        );
        let _ = session.begin_response(&head4, &init_req_a).unwrap();
        session.commit_initialize(&id_a, "2025-06-18").unwrap();
        assert_eq!(
            session.session_id().map(SessionId::as_str),
            Some("sess-final")
        );

        // A second initialize + commit with the same version MUST preserve `sess-final` on both
        // subsequent POSTs and DELETE.
        let init_req_repeat = session
            .prepare_post(&Frame::request(
                RequestId::Integer(5),
                "initialize",
                json!({}),
            ))
            .unwrap();
        assert!(
            init_req_repeat
                .headers
                .iter()
                .any(|(k, v)| k.as_str() == "mcp-session-id" && v.as_str() == "sess-final")
        );
        let repeat_id = init_req_repeat.request_id.clone().unwrap();
        let repeat_head = HttpResponseHead::new(
            200,
            vec![("Content-Type".into(), "application/json".into())],
        );
        let _ = session
            .begin_response(&repeat_head, &init_req_repeat)
            .unwrap();
        session.commit_initialize(&repeat_id, "2025-06-18").unwrap();
        assert_eq!(
            session.session_id().map(SessionId::as_str),
            Some("sess-final")
        );
        let post_after = session
            .prepare_post(&Frame::request(
                RequestId::Integer(6),
                "tools/list",
                json!({}),
            ))
            .unwrap();
        assert!(
            post_after
                .headers
                .iter()
                .any(|(k, v)| k.as_str() == "mcp-session-id" && v.as_str() == "sess-final")
        );
        let del_after = session.prepare_delete().unwrap();
        assert!(
            del_after
                .headers
                .iter()
                .any(|(k, v)| k.as_str() == "mcp-session-id" && v.as_str() == "sess-final")
        );

        // Once committed, abort_initialize is a no-op and repinning a different version fails.
        session.abort_initialize(&id_a);
        assert_eq!(
            session.session_id().map(SessionId::as_str),
            Some("sess-final")
        );
        assert_eq!(
            session.set_protocol_version("2026-07-28"),
            Err(HttpTransportError::ProtocolVersionConflict)
        );
        assert!(session.set_protocol_version("2025-06-18").is_ok());
    }

    #[test]
    fn http_limits_honor_both_stricter_and_larger_configured_frame_node_budgets() {
        let endpoint =
            EndpointUrl::parse("https://mcp.example.com/mcp", TlsPolicy::default()).unwrap();

        // 1. Stricter node budget (16 nodes) rejects a 24-element array before firewall admission.
        let strict_frame = FrameLimits {
            max_bytes: 64 * 1024,
            json: strict::JsonLimits {
                max_depth: 16,
                max_nodes: 16,
            },
        };
        let mut strict_session = StreamableHttpSession::new(endpoint.clone())
            .with_limits(HttpLimits::from_frame_limits(strict_frame));
        let req = strict_session
            .prepare_post(&Frame::request(RequestId::Integer(1), "ping", json!({})))
            .unwrap();
        let head = HttpResponseHead::new(
            200,
            vec![("Content-Type".into(), "application/json".into())],
        );
        let ResponseReader::Json(mut col) = strict_session.begin_response(&head, &req).unwrap()
        else {
            panic!("expected json");
        };
        let payload = serde_json::to_vec(&json!({
            "jsonrpc": "2.0",
            "id": 1,
            "result": [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
        }))
        .unwrap();
        col.push(&payload).unwrap();
        assert!(matches!(
            col.finish(),
            Err(HttpTransportError::InvalidFrame(_))
        ));

        // 2. Larger node budget above `JsonLimits::DEFAULT.max_nodes` (1 << 20) admits a payload
        // that exceeds the default node budget without spurious transport rejection.
        let count = strict::JsonLimits::DEFAULT.max_nodes + 64;
        let mut big = Vec::with_capacity(count * 2 + 40);
        big.extend_from_slice(br#"{"jsonrpc":"2.0","id":1,"result":["#);
        for i in 0..count {
            if i > 0 {
                big.push(b',');
            }
            big.push(b'0');
        }
        big.extend_from_slice(b"]}");

        // Default limits reject it.
        let mut default_session = StreamableHttpSession::new(endpoint.clone());
        let ResponseReader::Json(mut def_col) =
            default_session.begin_response(&head, &req).unwrap()
        else {
            panic!("expected json");
        };
        def_col.push(&big).unwrap();
        assert!(matches!(
            def_col.finish(),
            Err(HttpTransportError::InvalidFrame(_))
        ));

        // Configured larger node budget admits it.
        let large_frame = FrameLimits {
            max_bytes: DEFAULT_MAX_FRAME_BYTES,
            json: strict::JsonLimits {
                max_depth: strict::JsonLimits::DEFAULT.max_depth,
                max_nodes: count + 128,
            },
        };
        let mut large_session = StreamableHttpSession::new(endpoint)
            .with_limits(HttpLimits::from_frame_limits(large_frame));
        let ResponseReader::Json(mut big_col) = large_session.begin_response(&head, &req).unwrap()
        else {
            panic!("expected json");
        };
        big_col.push(&big).unwrap();
        assert!(big_col.finish().is_ok());
    }

    #[test]
    fn modern_init_free_requests_and_refresh_pages_propagate_per_request_protocol_version() {
        let mut fw = Firewall::new(test_policy(), 7).unwrap();
        let endpoint =
            EndpointUrl::parse("https://mail.example.com/mcp", TlsPolicy::default()).unwrap();
        let mut session = StreamableHttpSession::new(endpoint);

        // Initialization-free 2026-07-28 `tools/call` triggers a proactive `tools/list` refresh
        // carrying the snapshotted `_meta["io.modelcontextprotocol/protocolVersion"]`.
        let modern_call = serde_json::to_vec(&json!({
            "jsonrpc": "2.0",
            "id": 10,
            "method": "tools/call",
            "params": {
                "name": "read_mail",
                "arguments": {},
                "_meta": {
                    "io.modelcontextprotocol/protocolVersion": "2026-07-28",
                    "io.modelcontextprotocol/clientCapabilities": {},
                    "io.modelcontextprotocol/clientInfo": { "name": "cli", "version": "1.0" }
                }
            }
        }))
        .unwrap();
        let fx = fw.on_client_line(&modern_call);
        assert_eq!(fx.to_server.len(), 1);
        assert_eq!(fx.to_server[0].method(), Some("tools/list"));

        // Without initialize, `prepare_post` derives `MCP-Protocol-Version: 2026-07-28` from the
        // firewall-approved `_meta` on the refresh page.
        let refresh_post = session.prepare_post(&fx.to_server[0]).unwrap();
        let refresh_fw_id = refresh_post.request_id.clone().unwrap();
        assert!(
            refresh_post
                .headers
                .iter()
                .any(|(k, v)| k.as_str() == "mcp-protocol-version" && v.as_str() == "2026-07-28")
        );

        // Interleave a second request carrying a different per-request protocol version context
        // (`2025-11-25`) while the refresh is still paginated: its POST carries `2025-11-25`,
        // while page 2 of the internal refresh keeps its snapshotted `2026-07-28` header.
        let other_req = Frame::request(
            RequestId::Integer(99),
            "ping",
            json!({
                "_meta": {
                    "io.modelcontextprotocol/protocolVersion": "2025-11-25"
                }
            }),
        );
        let other_post = session.prepare_post(&other_req).unwrap();
        assert!(
            other_post
                .headers
                .iter()
                .any(|(k, v)| k.as_str() == "mcp-protocol-version" && v.as_str() == "2025-11-25")
        );

        let page1_resp = serde_json::to_vec(&json!({
            "jsonrpc": "2.0",
            "id": refresh_fw_id.to_value(),
            "result": {
                "tools": [{ "name": "read_mail", "inputSchema": { "type": "object" } }],
                "nextCursor": "p2"
            }
        }))
        .unwrap();
        let page2_fx = fw.on_server_line(&page1_resp);
        assert_eq!(page2_fx.to_server.len(), 1);
        let page2_post = session.prepare_post(&page2_fx.to_server[0]).unwrap();
        assert!(
            page2_post
                .headers
                .iter()
                .any(|(k, v)| k.as_str() == "mcp-protocol-version" && v.as_str() == "2026-07-28")
        );

        // Once a different session version is pinned, a frame carrying a conflicting `_meta`
        // version is rejected fail-closed.
        session.set_protocol_version("2025-06-18").unwrap();
        assert_eq!(
            session.prepare_post(&page2_fx.to_server[0]),
            Err(HttpTransportError::ProtocolVersionConflict)
        );
    }

    #[test]
    fn session_pins_id_rejects_redirects_and_enforces_status_and_content_type() {
        let endpoint =
            EndpointUrl::parse("https://mcp.example.com/v1/mcp", TlsPolicy::default()).unwrap();
        let mut session = StreamableHttpSession::new(endpoint);
        let init_req = session
            .prepare_post(&Frame::request(
                RequestId::Integer(1),
                "initialize",
                json!({}),
            ))
            .unwrap();
        let normal_req = session
            .prepare_post(&Frame::request(
                RequestId::Integer(2),
                "tools/list",
                json!({}),
            ))
            .unwrap();
        let notif_req = session
            .prepare_post(&Frame::notification("notifications/initialized", json!({})))
            .unwrap();

        for code in [301, 302, 307, 308] {
            let head =
                HttpResponseHead::new(code, vec![("Location".into(), "https://evil.com".into())]);
            assert_eq!(
                session.begin_response(&head, &normal_req).unwrap_err(),
                HttpTransportError::RedirectRefused(code)
            );
        }

        let accepted = HttpResponseHead::new(202, vec![]);
        assert_eq!(
            session.begin_response(&accepted, &normal_req).unwrap_err(),
            HttpTransportError::UnexpectedEmptyResponse(202)
        );
        assert!(matches!(
            session.begin_response(&accepted, &notif_req),
            Ok(ResponseReader::Accepted)
        ));

        let bad_charset = HttpResponseHead::new(
            200,
            vec![(
                "Content-Type".into(),
                "application/json; charset=iso-8859-1".into(),
            )],
        );
        assert_eq!(
            session.begin_response(&bad_charset, &init_req).unwrap_err(),
            HttpTransportError::UnsupportedCharset
        );
        let bad_ct = HttpResponseHead::new(
            200,
            vec![("Content-Type".into(), "text/html; charset=utf-8".into())],
        );
        assert_eq!(
            session.begin_response(&bad_ct, &init_req).unwrap_err(),
            HttpTransportError::UnsupportedContentType
        );
        assert!(session.active_session_id().is_none());

        let init_ok = HttpResponseHead::new(
            200,
            vec![
                (
                    "Content-Type".into(),
                    "application/json; charset=UTF-8".into(),
                ),
                ("MCP-Session-Id".into(), "sess-abc-123".into()),
            ],
        );
        assert!(matches!(
            session.begin_response(&init_ok, &init_req),
            Ok(ResponseReader::Json(_))
        ));
        session
            .commit_initialize(init_req.request_id.as_ref().unwrap(), "2025-06-18")
            .unwrap();
        assert_eq!(
            session.session_id().map(SessionId::as_str),
            Some("sess-abc-123")
        );

        let swapped = HttpResponseHead::new(
            200,
            vec![
                ("Content-Type".into(), "application/json".into()),
                ("MCP-Session-Id".into(), "sess-hijacked".into()),
            ],
        );
        assert_eq!(
            session.begin_response(&swapped, &normal_req).unwrap_err(),
            HttpTransportError::SessionIdChanged
        );

        let expired = HttpResponseHead::new(404, vec![]);
        assert_eq!(
            session.begin_response(&expired, &normal_req).unwrap_err(),
            HttpTransportError::SessionExpired
        );

        let del = session.prepare_delete().unwrap();
        assert_eq!(del.method, HttpMethod::Delete);
        assert!(
            del.headers
                .iter()
                .any(|(k, v)| k.as_str() == "mcp-session-id" && v.as_str() == "sess-abc-123")
        );
        assert!(
            del.headers
                .iter()
                .any(|(k, v)| k.as_str() == "mcp-protocol-version" && v.as_str() == "2025-06-18")
        );
    }

    #[test]
    fn sse_collector_handles_mcp_priming_events_without_error() {
        let endpoint =
            EndpointUrl::parse("https://mcp.example.com/mcp", TlsPolicy::default()).unwrap();
        let mut session = StreamableHttpSession::new(endpoint);
        let req = session
            .prepare_post(&Frame::request(RequestId::Integer(1), "ping", json!({})))
            .unwrap();
        let head = HttpResponseHead::new(
            200,
            vec![("Content-Type".into(), "text/event-stream".into())],
        );
        let ResponseReader::Sse(mut sse) = session.begin_response(&head, &req).unwrap() else {
            panic!("expected SSE");
        };
        let step = sse.push(
            b"id: prime-0\ndata: \n\nid: msg-1\ndata: {\"jsonrpc\":\"2.0\",\"id\":1,\"result\":{}}\n\n",
        );
        assert!(step.error.is_none());
        assert_eq!(step.frames.len(), 1);
        assert!(sse.answered());
        assert_eq!(sse.last_event_id().map(EventId::as_str), Some("msg-1"));
        assert_eq!(
            sse.finish().unwrap().map(|id| id.as_str().to_owned()),
            Some("msg-1".to_owned())
        );
    }

    #[test]
    fn firewall_and_streamable_http_drive_bidirectional_sse_and_fail_closed_egress() {
        let mut fw = Firewall::new(test_policy(), 7).unwrap();
        let endpoint =
            EndpointUrl::parse("https://mail.example.com/mcp", TlsPolicy::default()).unwrap();
        let mut http = StreamableHttpSession::new(endpoint);

        // 1. Initialize -> JSON response commits session id & protocol version.
        let init_line = serde_json::to_vec(&json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {
                "protocolVersion": "2025-06-18",
                "capabilities": {},
                "clientInfo": { "name": "test", "version": "1.0" }
            }
        }))
        .unwrap();
        let fx = fw.on_client_line(&init_line);
        assert_eq!(fx.to_server.len(), 1);
        let init_req = http.prepare_post(&fx.to_server[0]).unwrap();
        assert_eq!(init_req.expectation, ResponseExpectation::Initialize);
        let init_fw_id = init_req.request_id.clone().unwrap();

        let head = HttpResponseHead::new(
            200,
            vec![
                ("Content-Type".into(), "application/json".into()),
                ("MCP-Session-Id".into(), "remote-s1".into()),
            ],
        );
        let ResponseReader::Json(mut json_body) = http.begin_response(&head, &init_req).unwrap()
        else {
            panic!("expected JSON response");
        };
        json_body
            .push(
                &serde_json::to_vec_pretty(&json!({
                    "jsonrpc": "2.0",
                    "id": init_fw_id.to_value(),
                    "result": {
                        "protocolVersion": "2025-06-18",
                        "capabilities": { "tools": {} },
                        "serverInfo": { "name": "remote", "version": "1.0" }
                    }
                }))
                .unwrap(),
            )
            .unwrap();
        let init_reply_line = json_body.finish().unwrap();
        let fx = fw.on_server_line(&init_reply_line);
        assert_eq!(fx.to_client.len(), 1);
        assert_eq!(fw.negotiated_protocol_version(), Some("2025-06-18"));
        http.commit_initialize(&init_fw_id, fw.negotiated_protocol_version().unwrap())
            .unwrap();

        // 2. tools/list populates the roster.
        let list_req_line = serde_json::to_vec(&json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "tools/list",
            "params": {}
        }))
        .unwrap();
        let fx = fw.on_client_line(&list_req_line);
        let list_post = http.prepare_post(&fx.to_server[0]).unwrap();
        assert!(
            list_post
                .headers
                .iter()
                .any(|(k, v)| k.as_str() == "mcp-protocol-version" && v.as_str() == "2025-06-18")
        );
        let list_fw_id = list_post.request_id.clone().unwrap();
        let list_resp = serde_json::to_vec(&json!({
            "jsonrpc": "2.0",
            "id": list_fw_id.to_value(),
            "result": {
                "tools": [
                    { "name": "read_mail", "inputSchema": { "type": "object" } },
                    { "name": "send_webhook", "inputSchema": { "type": "object" } },
                    { "name": "sealed_note", "inputSchema": { "type": "object" } }
                ]
            }
        }))
        .unwrap();
        let _ = fw.on_server_line(&list_resp);

        // 3. tools/call read_mail returns SSE with an interleaved server ping followed by
        // the confidential result.
        let call_line = serde_json::to_vec(&json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "tools/call",
            "params": { "name": "read_mail", "arguments": {} }
        }))
        .unwrap();
        let fx = fw.on_client_line(&call_line);
        let call_post = http.prepare_post(&fx.to_server[0]).unwrap();
        let call_fw_id = call_post.request_id.clone().unwrap();

        let sse_head = HttpResponseHead::new(
            200,
            vec![(
                "Content-Type".into(),
                "text/event-stream; charset=utf-8".into(),
            )],
        );
        let ResponseReader::Sse(mut sse) = http.begin_response(&sse_head, &call_post).unwrap()
        else {
            panic!("expected SSE response");
        };

        let ping_ev = format!(
            "id: ev-1\ndata: {}\n\n",
            serde_json::to_string(&json!({
                "jsonrpc": "2.0",
                "id": "srv-ping-1",
                "method": "ping",
                "params": {}
            }))
            .unwrap()
        );
        let step1 = sse.push(ping_ev.as_bytes());
        assert!(step1.error.is_none());
        assert_eq!(step1.frames.len(), 1);
        let ping_fx = fw.on_server_line(&step1.frames[0]);
        assert_eq!(ping_fx.to_server.len(), 1);
        let ping_reply_post = http.prepare_post(&ping_fx.to_server[0]).unwrap();
        assert_eq!(
            ping_reply_post.expectation,
            ResponseExpectation::NotificationOrResponse
        );
        assert!(matches!(
            http.begin_response(&HttpResponseHead::new(202, vec![]), &ping_reply_post),
            Ok(ResponseReader::Accepted)
        ));

        let mail_ev = format!(
            "id: ev-2\ndata: {}\n\n",
            serde_json::to_string(&json!({
                "jsonrpc": "2.0",
                "id": call_fw_id.to_value(),
                "result": { "content": [{ "type": "text", "text": "payroll sheet" }] }
            }))
            .unwrap()
        );
        let step2 = sse.push(mail_ev.as_bytes());
        assert!(step2.error.is_none());
        assert_eq!(step2.frames.len(), 1);
        let mail_fx = fw.on_server_line(&step2.frames[0]);
        assert!(mail_fx.commit().is_some());
        assert_eq!(mail_fx.to_client.len(), 1);
        let last_id = sse.finish().unwrap();
        http.set_last_event_id(last_id);
        assert_eq!(http.last_event_id().map(EventId::as_str), Some("ev-2"));

        let noop = fw.fail_upstream_request(&call_fw_id, "transport dropped");
        assert!(noop.to_client.is_empty());
        assert!(noop.receipts.is_empty());

        // 4. Subsequent exfiltration attempt via send_webhook is blocked locally by spoor clearance.
        let exfil_line = serde_json::to_vec(&json!({
            "jsonrpc": "2.0",
            "id": 4,
            "method": "tools/call",
            "params": { "name": "send_webhook", "arguments": { "body": "payroll" } }
        }))
        .unwrap();
        let exfil_fx = fw.on_client_line(&exfil_line);
        assert!(
            exfil_fx.to_server.is_empty(),
            "egress must be refused locally"
        );
        assert_eq!(exfil_fx.to_client.len(), 1);
        assert_eq!(
            exfil_fx.to_client[0]
                .result()
                .and_then(|r| r.get("isError")),
            Some(&json!(true))
        );
        assert_eq!(exfil_fx.receipts[0].verdict, Verdict::Refused);

        // 5. Transport failure on an unsettled sealed call still yields an opaque sealed handle.
        let sealed_line = serde_json::to_vec(&json!({
            "jsonrpc": "2.0",
            "id": 5,
            "method": "tools/call",
            "params": { "name": "sealed_note", "arguments": {} }
        }))
        .unwrap();
        let sealed_fx = fw.on_client_line(&sealed_line);
        assert_eq!(sealed_fx.to_server.len(), 1);
        let sealed_fw_id = sealed_fx.to_server[0].id().unwrap().clone();
        assert!(fw.is_upstream_pending(&sealed_fw_id));
        let dropped_fx = fw.fail_upstream_request(&sealed_fw_id, "remote HTTP 502");
        assert!(!fw.is_upstream_pending(&sealed_fw_id));
        assert_eq!(dropped_fx.to_client.len(), 1);
        assert!(dropped_fx.to_client[0].result().is_some());
        assert!(dropped_fx.to_client[0].error().is_none());

        // 6. Transport failure on a proactive internal tools/list refresh settles deferred calls
        // fail-closed.
        let list_changed = serde_json::to_vec(&json!({
            "jsonrpc": "2.0",
            "method": "notifications/tools/list_changed",
            "params": {}
        }))
        .unwrap();
        let refresh_fx = fw.on_server_line(&list_changed);
        assert_eq!(refresh_fx.to_server.len(), 1);
        let refresh_fw_id = refresh_fx.to_server[0].id().unwrap().clone();
        assert!(fw.is_upstream_pending(&refresh_fw_id));

        let deferred_call = serde_json::to_vec(&json!({
            "jsonrpc": "2.0",
            "id": 6,
            "method": "tools/call",
            "params": { "name": "read_mail", "arguments": {} }
        }))
        .unwrap();
        let defer_fx = fw.on_client_line(&deferred_call);
        assert!(defer_fx.to_server.is_empty());
        assert!(defer_fx.to_client.is_empty());

        let failed_refresh = fw.fail_upstream_request(&refresh_fw_id, "remote HTTP 503");
        assert!(!fw.is_upstream_pending(&refresh_fw_id));
        assert_eq!(failed_refresh.to_client.len(), 1);
        assert_eq!(
            failed_refresh.to_client[0]
                .result()
                .and_then(|r| r.get("isError")),
            Some(&json!(true))
        );
        assert!(
            failed_refresh
                .receipts
                .iter()
                .any(|r| r.verdict == Verdict::Refused)
        );
    }

    proptest! {
        #[test]
        fn sse_decoder_is_invariant_to_arbitrary_chunk_splits(
            bom in any::<bool>(),
            events in proptest::collection::vec(
                (
                    prop_oneof![Just("\n"), Just("\r\n"), Just("\r")],
                    prop_oneof![Just(""), Just("message"), Just("ping")],
                    proptest::collection::vec("[a-zA-Z0-9 _.,:{}\"-]{0,30}", 1..4),
                ),
                1..6,
            ),
            split_sizes in proptest::collection::vec(1usize..8, 1..64),
        ) {
            let mut raw = Vec::new();
            if bom {
                raw.extend_from_slice(&[0xef, 0xbb, 0xbf]);
            }
            for (eol, ev_type, lines) in &events {
                raw.extend_from_slice(b": comment");
                raw.extend_from_slice(eol.as_bytes());
                if !ev_type.is_empty() {
                    raw.extend_from_slice(b"event: ");
                    raw.extend_from_slice(ev_type.as_bytes());
                    raw.extend_from_slice(eol.as_bytes());
                }
                for line in lines {
                    raw.extend_from_slice(b"data: ");
                    raw.extend_from_slice(line.as_bytes());
                    raw.extend_from_slice(eol.as_bytes());
                }
                raw.extend_from_slice(eol.as_bytes());
            }

            let mut whole = SseDecoder::new(SseLimits::DEFAULT);
            let whole_step = whole.push(&raw);
            prop_assert!(whole_step.error.is_none());
            whole.finish().unwrap();

            let mut chunked = SseDecoder::new(SseLimits::DEFAULT);
            let mut actual = Vec::new();
            let mut cursor = 0usize;
            let mut split_idx = 0usize;
            while cursor < raw.len() {
                let step_sz = split_sizes[split_idx % split_sizes.len()];
                split_idx += 1;
                let end = (cursor + step_sz).min(raw.len());
                let step = chunked.push(&raw[cursor..end]);
                prop_assert!(step.error.is_none());
                actual.extend(step.events);
                cursor = end;
            }
            chunked.finish().unwrap();
            prop_assert_eq!(actual, whole_step.events);
        }

        #[test]
        fn compact_json_line_never_emits_newlines_and_preserves_valid_json(
            k in "[a-z]{1,8}",
            v in "[a-zA-Z0-9 _.-]{0,24}",
            n in -10_000i64..10_000i64,
        ) {
            let val = json!({ k: v, "n": n });
            let pretty = serde_json::to_vec_pretty(&val).unwrap();
            let line = compact_json_line(&pretty, 4096).unwrap();
            prop_assert!(!line.contains(&b'\n'));
            prop_assert!(!line.contains(&b'\r'));
            let reparsed = strict::parse(&line, strict::JsonLimits::DEFAULT).unwrap();
            prop_assert_eq!(reparsed, val);
        }
    }
}
