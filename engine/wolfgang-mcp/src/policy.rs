//! Operator policy for one wrapped server, parsed from JSON and compiled into labels.
//!
//! Invariants:
//! - Nothing that decides a label has a default. The server's emission and clearance, the
//!   session floor, and the source universe must be written down; an omitted field is a
//!   refusal, never `Public`/`Trusted`.
//! - Source ids are positions in the sorted, deduplicated `sources` list, so two processes
//!   that load the same list agree on ids. Every source name a policy mentions must be in it.
//! - Tool profiles only override; an unlisted tool takes the server profile and has no pin.
//! - The document passes strict JSON admission first, so a repeated key (including one spelled
//!   with escapes) is a refusal rather than a silent override of an earlier pin or clearance.
//! - Validation errors name the offending field, except in `grant`: wolves validates it as it is
//!   read, so a bad grant is a [`PolicyError::Syntax`] at its position. Tool names appear in
//!   errors only after they pass the tool-name grammar, so a malformed name is never echoed.

use std::collections::BTreeMap;

use core::fmt;

use serde::Deserialize;
use wolves::{
    Clearance, DataClassification, Integrity, MAX_SOURCES, PolicyGrant, Reach, SourceId, SourceSet,
    Spoor, ToolPolicyError, WolfgangConfig, WolfgangConfigError, capability::is_valid_tool_name,
};

use crate::{
    canon::Digest,
    den::{DEFAULT_DEN_BYTES, DEFAULT_DEN_ENTRIES, MIN_ENTRY_BYTES},
    frame::{FrameLimits, MAX_FRAME_BYTES},
    strict::{self, JsonLimits, StrictError},
    tasks::{DEFAULT_MAX_TASKS, MAX_ALLOWED_TASKS},
};

/// Longest source or server name.
pub const MAX_SOURCE_NAME_BYTES: usize = 64;
/// Default bound on requests awaiting an answer in each direction.
pub const DEFAULT_MAX_PENDING: usize = 256;

/// Whether unpinned tool definitions may reach the client.
#[derive(Clone, Copy, Debug, Default, Deserialize, Eq, PartialEq)]
#[serde(rename_all = "snake_case")]
pub enum Pinning {
    /// Only definitions matching an operator pin are listed; others are quarantined.
    #[default]
    Enforce,
    /// Unpinned definitions are listed as content (they raise the trail), and any change
    /// within the session still quarantines the tool.
    Observe,
}

/// What the client receives from a tool call.
#[derive(Clone, Copy, Debug, Default, Deserialize, Eq, PartialEq)]
#[serde(rename_all = "snake_case")]
pub enum ResultMode {
    /// The result reaches the client and raises the trail by its label.
    #[default]
    Reveal,
    /// The result is held by the firewall; the client receives a reference.
    Seal,
}

/// Whether a clearance denial may ask the human operator for a single-use release via MCP
/// form elicitation.
#[derive(Clone, Copy, Debug, Default, Deserialize, Eq, PartialEq)]
#[serde(rename_all = "snake_case")]
pub enum ReleaseMode {
    /// Clearance denials are refused immediately (fail-closed default).
    #[default]
    Deny,
    /// Eligible clearance denials (never `RestrictedBeyondBoundary` and never `beowulf`
    /// rejections) ask the operator for a single-use release token when the client supports
    /// form elicitation.
    Elicit,
}

/// A validated server or source name: `[a-z0-9_.-]{1,64}`.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct SourceName(String);

/// Returns `true` when `raw` matches the source-name grammar `[a-z0-9_.-]{1,64}`.
pub(crate) fn is_valid_source_name(raw: &str) -> bool {
    !raw.is_empty()
        && raw.len() <= MAX_SOURCE_NAME_BYTES
        && raw
            .bytes()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b"_.-".contains(&b))
}

impl SourceName {
    fn new(raw: &str) -> Option<Self> {
        is_valid_source_name(raw).then(|| Self(raw.to_owned()))
    }

    /// The name.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for SourceName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// The closed universe of source names and their ids.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SourceRegistry {
    names: Vec<SourceName>,
}

impl SourceRegistry {
    fn new(raw: &[String]) -> Result<Self, PolicyError> {
        let mut names = Vec::with_capacity(raw.len());
        for (index, name) in raw.iter().enumerate() {
            names.push(SourceName::new(name).ok_or(PolicyError::InvalidSourceName { index })?);
        }
        names.sort();
        names.dedup();
        if names.len() > MAX_SOURCES {
            return Err(PolicyError::TooManySources { count: names.len() });
        }
        Ok(Self { names })
    }

    /// Returns the id of `name`, if registered.
    pub fn id(&self, name: &str) -> Option<SourceId> {
        let index = self.names.binary_search_by(|n| n.as_str().cmp(name)).ok()?;
        SourceId::new(u8::try_from(index).ok()?)
    }

    /// Returns the name of `id`, if registered.
    pub fn name(&self, id: SourceId) -> Option<&SourceName> {
        self.names.get(usize::from(id.index()))
    }

    /// Names of every member of `set`, in id order; unregistered ids are skipped.
    pub fn names(&self, set: SourceSet) -> impl Iterator<Item = &SourceName> {
        set.iter().filter_map(|id| self.name(id))
    }

    /// Number of registered sources.
    pub fn len(&self) -> usize {
        self.names.len()
    }

    /// Returns `true` when no source is registered.
    pub fn is_empty(&self) -> bool {
        self.names.is_empty()
    }

    fn set(&self, names: &[String], field: Field) -> Result<SourceSet, PolicyError> {
        let mut set = SourceSet::EMPTY;
        for name in names {
            match self.id(name) {
                Some(id) => set = set.with(id),
                None => return Err(PolicyError::UnknownSource { field }),
            }
        }
        Ok(set)
    }
}

/// How one tool (or the server as a whole) is labelled and cleared.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Profile {
    /// Label of everything the tool sends toward the client.
    pub emits: Spoor,
    /// Clearance of everything the client sends toward the tool.
    pub accepts: Clearance,
}

/// A tool's compiled profile.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ToolProfile {
    /// Labels and clearance.
    pub profile: Profile,
    /// Operator pin over the tool's canonical definition.
    pub pin: Option<Digest>,
    /// Reveal or seal results.
    pub results: ResultMode,
    /// `false` is an operator vouch that the server neither returns nor keeps what this tool
    /// receives, so sealed references substituted into its calls do not label the server's
    /// later output. Receipts record every use.
    pub echoes_arguments: bool,
    /// Whether eligible flow denials on this tool may ask the operator for a single-use release.
    pub release: ReleaseMode,
}

/// Bounds on what one session may hold.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Limits {
    /// Per-line bounds.
    pub frame: FrameLimits,
    /// Requests awaiting an answer, per direction.
    pub max_pending: usize,
    /// Sealed results kept.
    pub den_entries: usize,
    /// Bytes of sealed results kept.
    pub den_bytes: usize,
    /// Tracked server tasks kept per session when `server.tasks` is enabled.
    pub max_tasks: usize,
}

/// A compiled, validated policy.
#[derive(Clone, Debug)]
pub struct Policy {
    server: SourceName,
    instructions_pin: Option<Digest>,
    sources: SourceRegistry,
    floor: Spoor,
    server_profile: Profile,
    server_release: ReleaseMode,
    tasks: bool,
    grant: PolicyGrant,
    inspection: WolfgangConfig,
    pinning: Pinning,
    tools: BTreeMap<String, ToolProfile>,
    limits: Limits,
}

impl Policy {
    /// Parses and compiles a policy document.
    pub fn from_json(bytes: &[u8]) -> Result<Self, PolicyError> {
        strict::parse(bytes, JsonLimits::DEFAULT).map_err(PolicyError::Json)?;
        let raw: RawPolicy = serde_json::from_slice(bytes).map_err(|e| PolicyError::Syntax {
            line: e.line(),
            column: e.column(),
        })?;
        raw.compile()
    }

    /// The server's name, also its default source.
    pub fn server(&self) -> &SourceName {
        &self.server
    }

    /// Operator pin over the server's `instructions` text; without it they are dropped.
    pub fn instructions_pin(&self) -> Option<Digest> {
        self.instructions_pin
    }

    /// The source registry.
    pub fn sources(&self) -> &SourceRegistry {
        &self.sources
    }

    /// Label of what the session held before any wrapped source spoke.
    pub fn floor(&self) -> Spoor {
        self.floor
    }

    /// Profile of server traffic not attributed to a tool.
    pub fn server_profile(&self) -> Profile {
        self.server_profile
    }

    /// Authority grant enforced through beowulf.
    pub fn grant(&self) -> &PolicyGrant {
        &self.grant
    }

    /// Inspection and masking configuration.
    pub fn inspection(&self) -> &WolfgangConfig {
        &self.inspection
    }

    /// Pinning mode.
    pub fn pinning(&self) -> Pinning {
        self.pinning
    }

    /// Whether provenance-tracked MCP Tasks (`params.task` on `tools/call` and `tasks/*`) are
    /// enabled for this server (fail-closed `false` by default).
    pub fn tasks(&self) -> bool {
        self.tasks
    }

    /// Bounds.
    pub fn limits(&self) -> Limits {
        self.limits
    }

    /// Profile for `tool`: its override, or the server profile with no pin.
    pub fn tool(&self, tool: &str) -> ToolProfile {
        self.tools.get(tool).copied().unwrap_or(ToolProfile {
            profile: self.server_profile,
            pin: None,
            results: ResultMode::Reveal,
            echoes_arguments: true,
            release: self.server_release,
        })
    }

    /// Every tool name carrying an explicit pin in this policy, in sorted order.
    pub fn pinned_tools(&self) -> impl Iterator<Item = (&str, Digest)> {
        self.tools
            .iter()
            .filter_map(|(name, profile)| profile.pin.map(|pin| (name.as_str(), pin)))
    }
}

/// Policy field named in a validation error.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Field {
    /// `server.name`.
    ServerName,
    /// `floor.sources`.
    Floor,
    /// `server.accepts.barred_sources`.
    ServerAccepts,
    /// `tools.<name>.source`.
    ToolSource(String),
    /// `tools.<name>.accepts.barred_sources`.
    ToolAccepts(String),
}

impl fmt::Display for Field {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ServerName => f.write_str("server.name"),
            Self::Floor => f.write_str("floor.sources"),
            Self::ServerAccepts => f.write_str("server.accepts.barred_sources"),
            Self::ToolSource(tool) => write!(f, "tools.{tool}.source"),
            Self::ToolAccepts(tool) => write!(f, "tools.{tool}.accepts.barred_sources"),
        }
    }
}

/// Why a policy was refused.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PolicyError {
    /// The document failed strict JSON admission (repeated keys included).
    Json(StrictError),
    /// The document is not valid JSON for the schema (unknown or missing fields included).
    Syntax {
        /// 1-based line of the error.
        line: usize,
        /// 1-based column of the error.
        column: usize,
    },
    /// `server.name` is not a valid source name.
    InvalidServerName,
    /// `sources[index]` is not a valid source name.
    InvalidSourceName {
        /// Position in `sources`.
        index: usize,
    },
    /// More distinct sources than [`MAX_SOURCES`].
    TooManySources {
        /// Distinct names declared.
        count: usize,
    },
    /// A field names a source missing from `sources`.
    UnknownSource {
        /// The field.
        field: Field,
    },
    /// A key of `tools` is not a valid tool name.
    InvalidToolName,
    /// `grant` failed wolves validation. wolves validates a grant as it reads it, so
    /// [`Policy::from_json`] reports a bad one as [`PolicyError::Syntax`]; compilation checks
    /// again in case that ever changes.
    Grant(ToolPolicyError),
    /// `inspection` failed wolves validation.
    Inspection(WolfgangConfigError),
    /// A limit lies outside its permitted range.
    LimitOutOfRange {
        /// The limit's field name under `limits`.
        limit: &'static str,
    },
}

impl fmt::Display for PolicyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Json(e) => write!(f, "policy is not admissible JSON: {e}"),
            Self::Syntax { line, column } => {
                write!(f, "policy is not valid at line {line}, column {column}")
            }
            Self::InvalidServerName => {
                f.write_str("server.name must be 1..=64 bytes of [a-z0-9_.-]")
            }
            Self::InvalidSourceName { index } => {
                write!(f, "sources[{index}] must be 1..=64 bytes of [a-z0-9_.-]")
            }
            Self::TooManySources { count } => {
                write!(
                    f,
                    "{count} sources declared; at most {MAX_SOURCES} are supported"
                )
            }
            Self::UnknownSource { field } => {
                write!(f, "{field} names a source missing from sources")
            }
            Self::InvalidToolName => f.write_str(
                "a tools key is not a valid tool name (1..=128 bytes of [A-Za-z0-9._:/-])",
            ),
            Self::Grant(e) => write!(f, "grant: {e}"),
            Self::Inspection(e) => write!(f, "inspection: {e}"),
            Self::LimitOutOfRange { limit } => write!(f, "limits.{limit} is out of range"),
        }
    }
}

impl core::error::Error for PolicyError {}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawPolicy {
    server: RawServer,
    sources: Vec<String>,
    floor: RawLabel,
    grant: PolicyGrant,
    #[serde(default = "WolfgangConfig::audit_preset")]
    inspection: WolfgangConfig,
    #[serde(default)]
    pinning: Pinning,
    #[serde(default)]
    tools: BTreeMap<String, RawTool>,
    #[serde(default)]
    limits: RawLimits,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawServer {
    name: String,
    emits: RawEmission,
    accepts: RawClearance,
    #[serde(default)]
    instructions_pin: Option<Digest>,
    #[serde(default)]
    release: ReleaseMode,
    #[serde(default)]
    tasks: bool,
}

#[derive(Clone, Copy, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawEmission {
    confidentiality: DataClassification,
    integrity: Integrity,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawLabel {
    confidentiality: DataClassification,
    integrity: Integrity,
    sources: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawClearance {
    max_confidentiality: DataClassification,
    min_integrity: Integrity,
    reach: Reach,
    #[serde(default)]
    barred_sources: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawTool {
    #[serde(default)]
    pin: Option<Digest>,
    #[serde(default)]
    source: Option<String>,
    #[serde(default)]
    emits: Option<RawEmission>,
    #[serde(default)]
    accepts: Option<RawClearance>,
    #[serde(default)]
    results: ResultMode,
    #[serde(default = "default_true")]
    echoes_arguments: bool,
    #[serde(default)]
    release: Option<ReleaseMode>,
}

const fn default_true() -> bool {
    true
}

#[derive(Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawLimits {
    max_frame_bytes: Option<usize>,
    max_json_depth: Option<usize>,
    max_json_nodes: Option<usize>,
    max_pending: Option<usize>,
    den_entries: Option<usize>,
    den_bytes: Option<usize>,
    max_tasks: Option<usize>,
}

impl RawPolicy {
    fn compile(self) -> Result<Policy, PolicyError> {
        let server = SourceName::new(&self.server.name).ok_or(PolicyError::InvalidServerName)?;
        let sources = SourceRegistry::new(&self.sources)?;
        let server_id = sources
            .id(server.as_str())
            .ok_or(PolicyError::UnknownSource {
                field: Field::ServerName,
            })?;
        let floor = Spoor::new(
            self.floor.confidentiality,
            self.floor.integrity,
            sources.set(&self.floor.sources, Field::Floor)?,
        );
        let server_profile = Profile {
            emits: emission(self.server.emits, server_id),
            accepts: clearance(&self.server.accepts, &sources, Field::ServerAccepts)?,
        };
        self.grant.validate().map_err(PolicyError::Grant)?;
        self.inspection
            .validate()
            .map_err(PolicyError::Inspection)?;

        let mut tools = BTreeMap::new();
        for (name, raw) in self.tools {
            if !is_valid_tool_name(&name) {
                return Err(PolicyError::InvalidToolName);
            }
            let source = match &raw.source {
                None => server_id,
                Some(source) => sources
                    .id(source)
                    .ok_or_else(|| PolicyError::UnknownSource {
                        field: Field::ToolSource(name.clone()),
                    })?,
            };
            let emits = raw.emits.map_or(
                Spoor::new(
                    server_profile.emits.confidentiality(),
                    server_profile.emits.integrity(),
                    SourceSet::single(source),
                ),
                |e| emission(e, source),
            );
            let accepts = match &raw.accepts {
                None => server_profile.accepts,
                Some(c) => clearance(c, &sources, Field::ToolAccepts(name.clone()))?,
            };
            tools.insert(
                name,
                ToolProfile {
                    profile: Profile { emits, accepts },
                    pin: raw.pin,
                    results: raw.results,
                    echoes_arguments: raw.echoes_arguments,
                    release: raw.release.unwrap_or(self.server.release),
                },
            );
        }

        Ok(Policy {
            server,
            instructions_pin: self.server.instructions_pin,
            sources,
            floor,
            server_profile,
            server_release: self.server.release,
            tasks: self.server.tasks,
            grant: self.grant,
            inspection: self.inspection,
            pinning: self.pinning,
            tools,
            limits: self.limits.compile()?,
        })
    }
}

impl RawLimits {
    fn compile(self) -> Result<Limits, PolicyError> {
        fn bounded(
            value: Option<usize>,
            default: usize,
            range: core::ops::RangeInclusive<usize>,
            limit: &'static str,
        ) -> Result<usize, PolicyError> {
            let value = value.unwrap_or(default);
            if range.contains(&value) {
                Ok(value)
            } else {
                Err(PolicyError::LimitOutOfRange { limit })
            }
        }
        Ok(Limits {
            frame: FrameLimits {
                max_bytes: bounded(
                    self.max_frame_bytes,
                    FrameLimits::DEFAULT.max_bytes,
                    64 * 1024..=MAX_FRAME_BYTES,
                    "max_frame_bytes",
                )?,
                json: JsonLimits {
                    max_depth: bounded(
                        self.max_json_depth,
                        JsonLimits::DEFAULT.max_depth,
                        8..=JsonLimits::DEFAULT.max_depth,
                        "max_json_depth",
                    )?,
                    max_nodes: bounded(
                        self.max_json_nodes,
                        JsonLimits::DEFAULT.max_nodes,
                        1024..=1 << 24,
                        "max_json_nodes",
                    )?,
                },
            },
            max_pending: bounded(
                self.max_pending,
                DEFAULT_MAX_PENDING,
                1..=1 << 16,
                "max_pending",
            )?,
            den_entries: bounded(
                self.den_entries,
                DEFAULT_DEN_ENTRIES,
                1..=1 << 16,
                "den_entries",
            )?,
            den_bytes: bounded(
                self.den_bytes,
                DEFAULT_DEN_BYTES,
                1024..=1 << 30,
                "den_bytes",
            )?,
            max_tasks: bounded(
                self.max_tasks,
                DEFAULT_MAX_TASKS,
                1..=MAX_ALLOWED_TASKS,
                "max_tasks",
            )?,
        })
        .and_then(|limits| {
            // Each entry needs room for its bookkeeping even when its outcome is dropped.
            if limits.den_bytes / limits.den_entries < MIN_ENTRY_BYTES {
                Err(PolicyError::LimitOutOfRange { limit: "den_bytes" })
            } else {
                Ok(limits)
            }
        })
    }
}

fn emission(raw: RawEmission, source: SourceId) -> Spoor {
    Spoor::new(
        raw.confidentiality,
        raw.integrity,
        SourceSet::single(source),
    )
}

fn clearance(
    raw: &RawClearance,
    sources: &SourceRegistry,
    field: Field,
) -> Result<Clearance, PolicyError> {
    Ok(Clearance::new(
        raw.max_confidentiality,
        raw.min_integrity,
        sources.set(&raw.barred_sources, field)?,
        raw.reach,
    ))
}

#[cfg(test)]
pub(crate) mod tests {
    use serde_json::{Value, json};
    use wolves::{DataClassification::*, Integrity::*};

    use super::*;

    /// A complete policy: a mail server whose `send` tool reaches outside.
    pub(crate) fn mail_policy() -> Value {
        json!({
            "server": {
                "name": "mail",
                "emits": {"confidentiality": "confidential", "integrity": "untrusted"},
                "accepts": {"max_confidentiality": "confidential", "min_integrity": "untrusted", "reach": "local"}
            },
            "sources": ["mail", "web", "ambient"],
            "floor": {"confidentiality": "internal", "integrity": "trusted", "sources": ["ambient"]},
            "grant": {
                "principal": "agent:test",
                "capabilities": ["tool_invoke", "data_egress"],
                "max_egress_classification": "internal",
                "tool_policy": {"mode": {"mode": "deny_list", "tools": []}, "max_arg_bytes": 65536},
                "budget": {"max_cost_micro_usd": null, "max_tokens": null, "max_tool_calls": null}
            },
            "tools": {
                "send": {
                    "accepts": {"max_confidentiality": "internal", "min_integrity": "trusted", "reach": "external", "barred_sources": ["web"]}
                },
                "fetch_attachment": {"results": "seal", "source": "web", "emits": {"confidentiality": "public", "integrity": "untrusted"}}
            }
        })
    }

    fn compile(value: &Value) -> Result<Policy, PolicyError> {
        Policy::from_json(&serde_json::to_vec(value).unwrap())
    }

    #[test]
    fn compiles_labels_against_a_sorted_source_registry() {
        let policy = compile(&mail_policy()).unwrap();
        let sources = policy.sources();
        let names: Vec<&str> = (0..sources.len() as u8)
            .filter_map(|i| sources.name(SourceId::new(i).unwrap()))
            .map(SourceName::as_str)
            .collect();
        assert_eq!(names, ["ambient", "mail", "web"]);
        let (ambient, mail, web) = (
            sources.id("ambient").unwrap(),
            sources.id("mail").unwrap(),
            sources.id("web").unwrap(),
        );

        assert_eq!(
            policy.floor(),
            Spoor::new(Internal, Trusted, SourceSet::single(ambient))
        );
        assert_eq!(
            policy.server_profile().emits,
            Spoor::new(Confidential, Untrusted, SourceSet::single(mail))
        );

        let send = policy.tool("send");
        assert_eq!(send.profile.emits, policy.server_profile().emits);
        assert_eq!(
            send.profile.accepts,
            Clearance::new(Internal, Trusted, SourceSet::single(web), Reach::External)
        );
        let fetch = policy.tool("fetch_attachment");
        assert_eq!(fetch.results, ResultMode::Seal);
        assert_eq!(
            fetch.profile.emits,
            Spoor::new(Public, Untrusted, SourceSet::single(web))
        );

        let unlisted = policy.tool("search");
        assert_eq!(unlisted.profile, policy.server_profile());
        assert_eq!(unlisted.pin, None);
        assert_eq!(policy.pinning(), Pinning::Enforce);
        assert_eq!(policy.inspection(), &WolfgangConfig::audit_preset());
    }

    #[test]
    fn label_bearing_fields_have_no_defaults() {
        for path in [
            &["server", "emits"][..],
            &["server", "accepts"],
            &["floor"],
            &["sources"],
            &["grant"],
            &["server", "emits", "integrity"],
            &["floor", "sources"],
        ] {
            let mut value = mail_policy();
            let mut cursor = &mut value;
            for key in &path[..path.len() - 1] {
                cursor = cursor.get_mut(*key).unwrap();
            }
            cursor.as_object_mut().unwrap().remove(path[path.len() - 1]);
            assert!(
                matches!(compile(&value), Err(PolicyError::Syntax { .. })),
                "omitting {path:?} must be refused"
            );
        }
        let mut extra = mail_policy();
        extra["server"]["trust"] = json!("high");
        assert!(matches!(compile(&extra), Err(PolicyError::Syntax { .. })));
    }

    #[test]
    fn repeated_keys_are_refused_rather_than_overridden() {
        let one = r#"{"pin": "sha256:0000000000000000000000000000000000000000000000000000000000000000", "results": "seal"}"#;
        let template = serde_json::to_string(&mail_policy()).unwrap();
        // `audit` appears nowhere else in the template, so only the pair can collide.
        for second_key in ["audit", "a\\u0075dit"] {
            let doubled = template.replacen(
                r#""tools":{"#,
                &format!(r#""tools":{{"audit":{one},"{second_key}":{{}},"#),
                1,
            );
            assert_eq!(
                Policy::from_json(doubled.as_bytes()).unwrap_err(),
                PolicyError::Json(StrictError::DuplicateKey),
                "{second_key}"
            );
        }
    }

    #[test]
    fn a_single_new_tool_entry_is_accepted() {
        let template = serde_json::to_string(&mail_policy()).unwrap();
        let single = template.replacen(r#""tools":{"#, r#""tools":{"audit":{},"#, 1);
        assert!(Policy::from_json(single.as_bytes()).is_ok());
    }

    #[test]
    fn every_named_source_must_be_declared() {
        let mut value = mail_policy();
        value["sources"] = json!(["web", "ambient"]);
        assert_eq!(
            compile(&value).unwrap_err(),
            PolicyError::UnknownSource {
                field: Field::ServerName
            }
        );

        let mut value = mail_policy();
        value["tools"]["send"]["accepts"]["barred_sources"] = json!(["dns"]);
        assert_eq!(
            compile(&value).unwrap_err(),
            PolicyError::UnknownSource {
                field: Field::ToolAccepts("send".into())
            }
        );

        let mut value = mail_policy();
        value["floor"]["sources"] = json!(["Ambient"]);
        assert_eq!(
            compile(&value).unwrap_err(),
            PolicyError::UnknownSource {
                field: Field::Floor
            }
        );
    }

    #[test]
    fn names_limits_and_nested_wolves_configs_are_validated() {
        let mut value = mail_policy();
        value["sources"] = json!(["mail", "Web"]);
        assert_eq!(
            compile(&value).unwrap_err(),
            PolicyError::InvalidSourceName { index: 1 }
        );

        let mut value = mail_policy();
        value["sources"] = Value::Array((0..129).map(|i| json!(format!("s{i}"))).collect());
        value["sources"].as_array_mut().unwrap().push(json!("mail"));
        assert!(matches!(
            compile(&value).unwrap_err(),
            PolicyError::TooManySources { .. }
        ));

        let mut value = mail_policy();
        value["tools"]["bad name"] = json!({});
        assert_eq!(compile(&value).unwrap_err(), PolicyError::InvalidToolName);

        let mut value = mail_policy();
        value["limits"] = json!({"den_entries": 64, "den_bytes": 1024});
        assert_eq!(
            compile(&value).unwrap_err(),
            PolicyError::LimitOutOfRange { limit: "den_bytes" }
        );

        let mut value = mail_policy();
        value["limits"] = json!({"max_json_depth": 65});
        assert_eq!(
            compile(&value).unwrap_err(),
            PolicyError::LimitOutOfRange {
                limit: "max_json_depth"
            }
        );

        // wolves validates a grant as it reads it, so a bad one is refused where it is written.
        for (field, bad) in [
            ("max_arg_bytes", json!(0)),
            ("mode", json!({"mode": "allow_list", "tools": ["bad name"]})),
        ] {
            let mut value = mail_policy();
            value["grant"]["tool_policy"][field] = bad;
            assert!(
                matches!(compile(&value).unwrap_err(), PolicyError::Syntax { .. }),
                "{field}"
            );
        }

        let mut value = mail_policy();
        value["inspection"] = json!({"max_scan_bytes": 1});
        assert!(matches!(
            compile(&value).unwrap_err(),
            PolicyError::Inspection(_)
        ));

        let mut value = mail_policy();
        value["tools"]["send"]["pin"] = json!("sha256:nothex");
        assert!(matches!(
            compile(&value).unwrap_err(),
            PolicyError::Syntax { .. }
        ));
    }

    #[test]
    fn release_mode_defaults_to_deny_and_supports_server_and_tool_overrides() {
        let base = compile(&mail_policy()).unwrap();
        assert_eq!(base.tool("send").release, ReleaseMode::Deny);
        assert_eq!(base.tool("unlisted").release, ReleaseMode::Deny);

        let mut per_tool = mail_policy();
        per_tool["tools"]["send"]["release"] = json!("elicit");
        let per_tool = compile(&per_tool).unwrap();
        assert_eq!(per_tool.tool("send").release, ReleaseMode::Elicit);
        assert_eq!(per_tool.tool("read").release, ReleaseMode::Deny);
        assert_eq!(per_tool.tool("unlisted").release, ReleaseMode::Deny);

        let mut server_opt_in = mail_policy();
        server_opt_in["server"]["release"] = json!("elicit");
        server_opt_in["tools"]["read"]["release"] = json!("deny");
        let server_opt_in = compile(&server_opt_in).unwrap();
        assert_eq!(server_opt_in.tool("send").release, ReleaseMode::Elicit);
        assert_eq!(server_opt_in.tool("unlisted").release, ReleaseMode::Elicit);
        assert_eq!(server_opt_in.tool("read").release, ReleaseMode::Deny);
    }

    #[test]
    fn tasks_defaults_false_and_validates_max_tasks_bounds() {
        let base = compile(&mail_policy()).unwrap();
        assert!(!base.tasks());
        assert_eq!(base.limits().max_tasks, DEFAULT_MAX_TASKS);

        let mut enabled = mail_policy();
        enabled["server"]["tasks"] = json!(true);
        enabled["limits"] = json!({"max_tasks": 16});
        let enabled = compile(&enabled).unwrap();
        assert!(enabled.tasks());
        assert_eq!(enabled.limits().max_tasks, 16);

        let mut zero = mail_policy();
        zero["limits"] = json!({"max_tasks": 0});
        assert_eq!(
            compile(&zero).unwrap_err(),
            PolicyError::LimitOutOfRange { limit: "max_tasks" }
        );

        let mut huge = mail_policy();
        huge["limits"] = json!({"max_tasks": MAX_ALLOWED_TASKS + 1});
        assert_eq!(
            compile(&huge).unwrap_err(),
            PolicyError::LimitOutOfRange { limit: "max_tasks" }
        );
    }
}
