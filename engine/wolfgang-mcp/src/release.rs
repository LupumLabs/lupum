//! Human-release elicitation: single-use approval tokens for policy-opted-in flow denials.
//!
//! Invariants:
//! - A [`ReleaseToken`] is `release:<32 lowercase hex>:<decimal>`, carrying a 128-bit tag
//!   derived via domain-separated SHA-256 from a dedicated per-process secret seed and a
//!   monotonic serial that is never reused. Knowing a sealed `spoor:` reference or an earlier
//!   release token reveals nothing about any other release token.
//! - Human release may only be offered when the operator explicitly enables `release: "elicit"`
//!   and only for clearance denials that do not cross the hard restricted-data boundary
//!   ([`wolves::FlowViolation::RestrictedBeyondBoundary`]). Hard `beowulf` rejections (allowlist,
//!   argument limits, call budgets, blocked security findings, grant egress ceiling) are never
//!   eligible for release.
//! - Elicitation prompts are built exclusively from redacted, validated identifiers (tool name,
//!   static violation ids, spoor axes, validated source names, canonical SHA-256 argument digest,
//!   and the single-use release token), never from raw arguments, sealed content, or server text.
//! - Approval requires an explicit non-task MCP form response with `action: "accept"`,
//!   `content.approve == true`, and exact constant-time match on the single-use token.

use core::fmt;
#[cfg(not(any(unix, test)))]
use std::io;
#[cfg(any(unix, test))]
use std::{
    fs::File,
    io::{self, Read as _},
    path::Path,
};

use serde_json::{Value, json};
use sha2::{Digest as _, Sha256};
use wolves::{FlowDenial, FlowViolation, Spoor};

use crate::{canon::Digest, policy::SourceRegistry};

const PREFIX: &str = "release:";
const TOKEN_DOMAIN: &[u8] = b"wolfgang-mcp:release-token:v1";

/// Fills `out` with cryptographically secure bytes from the operating system, failing closed
/// when OS entropy is unavailable instead of degrading to a non-cryptographic fallback.
pub fn fill_os_random(out: &mut [u8]) -> io::Result<()> {
    #[cfg(unix)]
    {
        fill_os_random_from(Path::new("/dev/urandom"), out)
    }
    #[cfg(not(unix))]
    {
        let _ = out;
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "operating system CSPRNG requires /dev/urandom on this target",
        ))
    }
}

#[cfg(any(unix, test))]
fn fill_os_random_from(path: &Path, out: &mut [u8]) -> io::Result<()> {
    if out.is_empty() {
        return Ok(());
    }
    let mut file = File::open(path)?;
    file.read_exact(out)
}

/// Single-use operator approval token for one held `tools/call`.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ReleaseToken {
    tag: [u8; 16],
    serial: u64,
}

impl ReleaseToken {
    /// Derives a single-use token from a secret 256-bit `seed` and a fresh `serial`.
    pub fn derive(seed: &[u8; 32], serial: u64) -> Self {
        let mut hasher = Sha256::new();
        hasher.update(TOKEN_DOMAIN);
        hasher.update(seed);
        hasher.update(serial.to_be_bytes());
        let hash = hasher.finalize();
        let mut tag = [0u8; 16];
        tag.copy_from_slice(&hash[..16]);
        Self { tag, serial }
    }

    /// Parses canonical `release:<32 lowercase hex>:<decimal>`; anything else returns `None`.
    pub fn parse(text: &str) -> Option<Self> {
        let rest = text.strip_prefix(PREFIX)?;
        let (hex_tag, serial) = rest.split_once(':')?;
        let canonical_tag = hex_tag.len() == 32
            && hex_tag
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b));
        let canonical_serial = !serial.is_empty()
            && serial.bytes().all(|b| b.is_ascii_digit())
            && (serial == "0" || !serial.starts_with('0'));
        if !(canonical_tag && canonical_serial) {
            return None;
        }
        let mut tag = [0u8; 16];
        for (i, slot) in tag.iter_mut().enumerate() {
            *slot = u8::from_str_radix(&hex_tag[i * 2..i * 2 + 2], 16).ok()?;
        }
        Some(Self {
            tag,
            serial: serial.parse().ok()?,
        })
    }

    /// Constant-time equality across both tag bytes and serial.
    pub fn ct_eq(self, other: Self) -> bool {
        let mut diff = 0u8;
        for (a, b) in self.tag.iter().zip(other.tag.iter()) {
            diff |= a ^ b;
        }
        for (a, b) in self
            .serial
            .to_be_bytes()
            .iter()
            .zip(other.serial.to_be_bytes().iter())
        {
            diff |= a ^ b;
        }
        diff == 0
    }
}

impl fmt::Display for ReleaseToken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(PREFIX)?;
        for byte in self.tag {
            write!(f, "{byte:02x}")?;
        }
        write!(f, ":{}", self.serial)
    }
}

/// Returns `true` when `denial` contains no hard boundary violation that human release is
/// forbidden to override ([`FlowViolation::RestrictedBeyondBoundary`]).
pub fn is_releaseable_flow(denial: &FlowDenial) -> bool {
    !denial
        .violations()
        .any(|violation| matches!(violation, FlowViolation::RestrictedBeyondBoundary))
}

/// Builds MCP form `elicitation/create` parameters for one held `tools/call`.
///
/// Only validated metadata is rendered into `message`: never raw argument values, sealed
/// payloads, or unverified server strings.
pub fn build_elicitation_params(
    tool: &str,
    reasons: &[&'static str],
    call_label: Spoor,
    registry: &SourceRegistry,
    args_digest: Digest,
    token: ReleaseToken,
) -> Value {
    let sources: Vec<&str> = registry
        .names(call_label.sources())
        .map(|name| name.as_str())
        .collect();
    let sources_text = if sources.is_empty() {
        "none".to_owned()
    } else {
        sources.join(", ")
    };
    let confidentiality = format!("{:?}", call_label.confidentiality()).to_lowercase();
    let integrity = call_label.integrity().as_str();
    let reasons_text = reasons.join(", ");
    let message = format!(
        "wolfgang-mcp: approve single-use release for tool \"{tool}\"?\n\
         reasons: {reasons_text}\n\
         call spoor: {confidentiality} / {integrity} / sources=[{sources_text}]\n\
         arguments digest: {args_digest}\n\
         session trail will not be lowered; copy this single-use token to approve: {token}"
    );
    json!({
        "mode": "form",
        "message": message,
        "requestedSchema": {
            "type": "object",
            "properties": {
                "approve": {
                    "type": "boolean",
                    "title": "Approve this single tool call",
                    "default": false
                },
                "token": {
                    "type": "string",
                    "title": "Single-use release token"
                }
            },
            "required": ["approve", "token"]
        }
    })
}

/// Classification of a client's answer to a firewall-initiated release elicitation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReleaseAnswer {
    /// Explicit form acceptance with `approve == true` and exact matching single-use token.
    Accepted,
    /// Form acceptance with `approve == true` but a missing, malformed, or mismatched token.
    InvalidToken,
    /// Declined, cancelled, `approve != true`, task-shaped, or malformed response.
    Declined,
}

/// Evaluates an MCP `elicitation/create` response against `expected`.
pub fn parse_release_answer(result: &Value, expected: ReleaseToken) -> ReleaseAnswer {
    if result.get("task").is_some() {
        return ReleaseAnswer::Declined;
    }
    match result.get("resultType") {
        None => {}
        Some(Value::String(kind)) if kind == "complete" => {}
        Some(_) => return ReleaseAnswer::Declined,
    }
    if result.get("action").and_then(Value::as_str) != Some("accept") {
        return ReleaseAnswer::Declined;
    }
    let Some(content) = result.get("content").and_then(Value::as_object) else {
        return ReleaseAnswer::Declined;
    };
    if content.get("approve") != Some(&Value::Bool(true)) {
        return ReleaseAnswer::Declined;
    }
    match content
        .get("token")
        .and_then(Value::as_str)
        .and_then(ReleaseToken::parse)
    {
        Some(token) if token.ct_eq(expected) => ReleaseAnswer::Accepted,
        _ => ReleaseAnswer::InvalidToken,
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;
    use serde_json::json;
    use wolves::{Clearance, DataClassification, Integrity, Reach, SourceId, SourceSet, Spoor};

    use super::*;

    #[test]
    fn release_token_parses_canonical_form_only() {
        let seed = [0x42u8; 32];
        let token0 = ReleaseToken::derive(&seed, 0);
        let token1 = ReleaseToken::derive(&seed, 1);
        assert_ne!(
            token0.tag, token1.tag,
            "distinct serials must derive independent tags"
        );
        let rendered = token0.to_string();
        assert_eq!(rendered.len(), PREFIX.len() + 32 + 1 + 1);
        assert_eq!(ReleaseToken::parse(&rendered), Some(token0));
        assert!(token0.ct_eq(token0));
        assert!(!token0.ct_eq(token1));

        for bad in [
            "",
            "spoor:0000000000c0ffee:0",
            "release:0000000000c0ffee:0",
            &rendered.to_uppercase(),
            &format!("{rendered}0"),
            "release:00000000000000000000000000000000:00",
            "release:00000000000000000000000000000000:01",
            "release:00000000000000000000000000000000:",
            "release:00000000000000000000000000000000:0 ",
            " release:00000000000000000000000000000000:0",
            "release:00000000000000000000000000000000:-1",
        ] {
            assert_eq!(ReleaseToken::parse(bad), None, "{bad:?}");
        }
    }

    #[test]
    fn restricted_beyond_boundary_is_never_releaseable() {
        let external = Clearance::new(
            DataClassification::Public,
            Integrity::Trusted,
            SourceSet::EMPTY,
            Reach::External,
        );
        let restricted = Spoor::new(
            DataClassification::Restricted,
            Integrity::Untrusted,
            SourceSet::EMPTY,
        );
        let denial = external.admit(restricted).unwrap_err();
        assert!(!is_releaseable_flow(&denial));

        let local = Clearance::new(
            DataClassification::Internal,
            Integrity::Trusted,
            SourceSet::single(SourceId::new(0).unwrap()),
            Reach::Local,
        );
        let confidential_untrusted = Spoor::new(
            DataClassification::Confidential,
            Integrity::Untrusted,
            SourceSet::single(SourceId::new(0).unwrap()),
        );
        let releaseable = local.admit(confidential_untrusted).unwrap_err();
        assert!(is_releaseable_flow(&releaseable));
    }

    #[test]
    fn parse_release_answer_enforces_exact_accept_approve_and_token() {
        let seed_a = [0x11u8; 32];
        let seed_b = [0x22u8; 32];
        let expected = ReleaseToken::derive(&seed_a, 7);
        let wrong_serial = ReleaseToken::derive(&seed_a, 8);
        let wrong_seed = ReleaseToken::derive(&seed_b, 7);

        assert_eq!(
            parse_release_answer(
                &json!({
                    "action": "accept",
                    "content": {"approve": true, "token": expected.to_string()}
                }),
                expected
            ),
            ReleaseAnswer::Accepted
        );
        assert_eq!(
            parse_release_answer(
                &json!({
                    "resultType": "complete",
                    "action": "accept",
                    "content": {"approve": true, "token": expected.to_string()}
                }),
                expected
            ),
            ReleaseAnswer::Accepted
        );
        for invalid in [
            json!({"action": "accept", "content": {"approve": true, "token": wrong_serial.to_string()}}),
            json!({"action": "accept", "content": {"approve": true, "token": wrong_seed.to_string()}}),
            json!({"action": "accept", "content": {"approve": true, "token": ""}}),
            json!({"action": "accept", "content": {"approve": true}}),
        ] {
            assert_eq!(
                parse_release_answer(&invalid, expected),
                ReleaseAnswer::InvalidToken,
                "{invalid}"
            );
        }
        for declined in [
            json!({"action": "decline"}),
            json!({"action": "cancel"}),
            json!({"action": "accept", "content": {"approve": false, "token": expected.to_string()}}),
            json!({"action": "accept", "content": {"approve": "true", "token": expected.to_string()}}),
            json!({"action": "accept", "task": {"taskId": "t"}, "content": {"approve": true, "token": expected.to_string()}}),
            json!({"resultType": "input_required", "action": "accept", "content": {"approve": true, "token": expected.to_string()}}),
            json!({}),
        ] {
            assert_eq!(
                parse_release_answer(&declined, expected),
                ReleaseAnswer::Declined,
                "{declined}"
            );
        }
    }

    proptest! {
        #[test]
        fn release_token_round_trips_and_distinguishes_seed_and_serial(
            seed in any::<[u8; 32]>(),
            serial in any::<u64>(),
            other_serial in any::<u64>(),
        ) {
            let token = ReleaseToken::derive(&seed, serial);
            let rendered = token.to_string();
            prop_assert_eq!(ReleaseToken::parse(&rendered), Some(token));
            let other = ReleaseToken::derive(&seed, other_serial);
            prop_assert_eq!(token.ct_eq(other), serial == other_serial);
        }

        #[test]
        fn arbitrary_token_strings_never_panic(raw in ".*") {
            if let Some(parsed) = ReleaseToken::parse(&raw) {
                prop_assert_eq!(parsed.to_string(), raw);
            }
        }
    }

    #[test]
    fn fill_os_random_reads_entropy_and_fails_closed_when_source_missing_or_short() {
        let mut buf = [0u8; 32];
        #[cfg(unix)]
        {
            fill_os_random(&mut buf).unwrap();
            let mut other = [0u8; 32];
            fill_os_random(&mut other).unwrap();
            assert_ne!(buf, other);
        }

        let dir =
            std::env::temp_dir().join(format!("wolfgang-mcp-release-rng-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let missing = dir.join("missing");
        assert!(fill_os_random_from(&missing, &mut buf).is_err());

        let short = dir.join("short");
        std::fs::write(&short, [1u8; 4]).unwrap();
        assert!(fill_os_random_from(&short, &mut buf).is_err());
        let _ = std::fs::remove_dir_all(&dir);
    }
}
