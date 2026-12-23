//! Versioned plugin manifest schema, validated identifiers, license classification, and
//! deterministic projection to [`wolves::PolicyGrant`].

use alloc::{
    collections::BTreeSet,
    format,
    string::{String, ToString},
};
use core::fmt;

#[cfg(feature = "serde")]
use serde::{Deserialize, Deserializer, Serialize};
use wolves::{
    BudgetCeiling, Capability, CapabilitySet, DataClassification, MAX_TOOL_ARG_BYTES,
    MAX_TOOL_NAME_BYTES, PolicyGrant, PrincipalId, ToolPolicy,
};

/// Canonical versioned ABI string required in every [`PluginManifest`].
pub const PLUGIN_ABI_VERSION: &str = "lupum:capability/plugin@0.1.2";

/// Maximum length in bytes of a validated [`PluginId`].
///
/// Bounded at 120 bytes so the derived `"plugin:<id>"` [`PrincipalId`] always fits within
/// [`wolves::MAX_PRINCIPAL_ID_BYTES`] (128 bytes).
pub const MAX_PLUGIN_ID_BYTES: usize = 120;

/// Maximum length in bytes of a validated [`OperationName`].
pub const MAX_OPERATION_NAME_BYTES: usize = MAX_TOOL_NAME_BYTES;

/// Maximum length in bytes of a validated [`PluginVersion`].
pub const MAX_PLUGIN_VERSION_BYTES: usize = 64;

/// Maximum distinct operations declared in one [`PluginManifest`].
pub const MAX_DECLARED_OPERATIONS: usize = 64;

/// Maximum JSON payload ceiling in bytes a plugin manifest may declare (1 MiB).
pub const MAX_PLUGIN_PAYLOAD_BYTES: usize = MAX_TOOL_ARG_BYTES;

/// Validated lowercase ASCII plugin identifier (`1..=120` bytes, `[a-z0-9._:-]`,
/// starting with ASCII alphanumeric, no `..` traversal sequence).
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[cfg_attr(feature = "serde", derive(Serialize))]
#[cfg_attr(feature = "serde", serde(transparent))]
pub struct PluginId(String);

impl PluginId {
    /// Validates and constructs a [`PluginId`].
    pub fn new(raw: impl AsRef<str>) -> Result<Self, PluginIdError> {
        let s = raw.as_ref();
        if s.is_empty() {
            return Err(PluginIdError::Empty);
        }
        if s.len() > MAX_PLUGIN_ID_BYTES {
            return Err(PluginIdError::TooLong { len: s.len() });
        }
        let bytes = s.as_bytes();
        if !(bytes[0].is_ascii_lowercase() || bytes[0].is_ascii_digit()) {
            return Err(PluginIdError::InvalidFormat { len: s.len() });
        }
        if !bytes.iter().all(|&b| {
            b.is_ascii_lowercase() || b.is_ascii_digit() || matches!(b, b'.' | b'_' | b':' | b'-')
        }) || s.contains("..")
        {
            return Err(PluginIdError::InvalidFormat { len: s.len() });
        }
        Ok(Self(s.to_string()))
    }

    /// Returns the validated plugin identifier slice.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for PluginId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

#[cfg(feature = "serde")]
impl<'de> Deserialize<'de> for PluginId {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let raw = String::deserialize(deserializer)?;
        Self::new(raw).map_err(serde::de::Error::custom)
    }
}

/// Redacted errors returned while validating [`PluginId`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PluginIdError {
    /// Identifier was empty.
    Empty,
    /// Identifier exceeded [`MAX_PLUGIN_ID_BYTES`].
    TooLong {
        /// Observed byte length.
        len: usize,
    },
    /// Identifier contained disallowed characters or `..` sequences.
    InvalidFormat {
        /// Observed byte length.
        len: usize,
    },
}

impl fmt::Display for PluginIdError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Empty => f.write_str("plugin_id must not be empty"),
            Self::TooLong { len } => write!(
                f,
                "plugin_id length {len} exceeds maximum {MAX_PLUGIN_ID_BYTES}"
            ),
            Self::InvalidFormat { len } => write!(
                f,
                "plugin_id (length {len}) must start with [a-z0-9], contain only [a-z0-9._:-], and omit '..'"
            ),
        }
    }
}

impl core::error::Error for PluginIdError {}

/// Validated plugin operation name matching [`wolves::capability::is_valid_tool_name`].
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[cfg_attr(feature = "serde", derive(Serialize))]
#[cfg_attr(feature = "serde", serde(transparent))]
pub struct OperationName(String);

impl OperationName {
    /// Validates and constructs an [`OperationName`].
    pub fn new(raw: impl AsRef<str>) -> Result<Self, OperationNameError> {
        let s = raw.as_ref();
        if wolves::capability::is_valid_tool_name(s) {
            Ok(Self(s.to_string()))
        } else {
            Err(OperationNameError::Invalid { len: s.len() })
        }
    }

    /// Returns the validated operation identifier slice.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for OperationName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

#[cfg(feature = "serde")]
impl<'de> Deserialize<'de> for OperationName {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let raw = String::deserialize(deserializer)?;
        Self::new(raw).map_err(serde::de::Error::custom)
    }
}

/// Redacted errors returned while validating [`OperationName`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum OperationNameError {
    /// Operation name failed length or charset validation.
    Invalid {
        /// Observed byte length.
        len: usize,
    },
}

impl fmt::Display for OperationNameError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Invalid { len } => write!(
                f,
                "invalid operation name (length {len}; must be 1..={MAX_OPERATION_NAME_BYTES} ASCII [A-Za-z0-9._:/-])"
            ),
        }
    }
}

impl core::error::Error for OperationNameError {}

/// Validated plugin release version (`1..=64` bytes, starts with ASCII digit, `[0-9A-Za-z.+-]`).
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[cfg_attr(feature = "serde", derive(Serialize))]
#[cfg_attr(feature = "serde", serde(transparent))]
pub struct PluginVersion(String);

impl PluginVersion {
    /// Validates and constructs a [`PluginVersion`].
    pub fn new(raw: impl AsRef<str>) -> Result<Self, PluginVersionError> {
        let s = raw.as_ref();
        if s.is_empty() || s.len() > MAX_PLUGIN_VERSION_BYTES {
            return Err(PluginVersionError::Invalid { len: s.len() });
        }
        let bytes = s.as_bytes();
        if !bytes[0].is_ascii_digit()
            || !bytes
                .iter()
                .all(|&b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'+' | b'-'))
        {
            return Err(PluginVersionError::Invalid { len: s.len() });
        }
        Ok(Self(s.to_string()))
    }

    /// Returns the validated version string.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for PluginVersion {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

#[cfg(feature = "serde")]
impl<'de> Deserialize<'de> for PluginVersion {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let raw = String::deserialize(deserializer)?;
        Self::new(raw).map_err(serde::de::Error::custom)
    }
}

/// Redacted error returned while validating [`PluginVersion`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PluginVersionError {
    /// Version string failed length or charset validation.
    Invalid {
        /// Observed byte length.
        len: usize,
    },
}

impl fmt::Display for PluginVersionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Invalid { len } => write!(
                f,
                "invalid plugin version (length {len}; must be 1..={MAX_PLUGIN_VERSION_BYTES} starting with a digit)"
            ),
        }
    }
}

impl core::error::Error for PluginVersionError {}

/// License classification declared by a plugin so hosts can enforce explicit copyleft or
/// permissive embedding boundaries (for example embedding AGPLv3 plugins behind an isolated
/// host boundary vs in-process MIT/Apache-2.0 plugins).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[cfg_attr(feature = "serde", derive(Deserialize, Serialize))]
#[cfg_attr(feature = "serde", serde(rename_all = "snake_case"))]
pub enum PluginLicense {
    /// Dual-licensed under MIT or Apache-2.0.
    MitOrApache2,
    /// Licensed under GNU AGPLv3.
    Agpl3,
    /// Proprietary or source-available commercial license.
    Proprietary,
    /// Any other SPDX license identifier.
    Other,
}

/// Validated declarative manifest describing a capability plugin's identity, ABI version,
/// license tier, requested capabilities, data classification ceiling, operations, and bounds.
#[derive(Clone, Debug, Eq, PartialEq)]
#[cfg_attr(feature = "serde", derive(Serialize))]
pub struct PluginManifest {
    /// Globally unique lowercase plugin identifier.
    pub plugin_id: PluginId,
    /// Required ABI contract identifier (must equal [`PLUGIN_ABI_VERSION`]).
    pub abi_version: String,
    /// Plugin release version.
    pub version: PluginVersion,
    /// Declared license tier.
    pub license: PluginLicense,
    /// Capabilities requested by this plugin (must include `DomainPlugin` and `ToolInvoke`).
    pub requested_capabilities: CapabilitySet,
    /// Maximum [`DataClassification`] this plugin expects to handle across egress boundaries.
    pub max_data_classification: DataClassification,
    /// Closed set of declared operation names (`1..=MAX_DECLARED_OPERATIONS`).
    pub operations: BTreeSet<OperationName>,
    /// Maximum JSON payload byte length for requests and responses (`1..=MAX_PLUGIN_PAYLOAD_BYTES`).
    pub max_payload_bytes: usize,
    /// Optional resource and call ceilings voluntarily requested by the plugin.
    pub budget: BudgetCeiling,
}

#[cfg(feature = "serde")]
fn deserialize_bounded_operations<'de, D: Deserializer<'de>>(
    deserializer: D,
) -> Result<BTreeSet<OperationName>, D::Error> {
    struct BoundedOpsVisitor;

    impl<'de> serde::de::Visitor<'de> for BoundedOpsVisitor {
        type Value = BTreeSet<OperationName>;

        fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(
                formatter,
                "a sequence of 1..={MAX_DECLARED_OPERATIONS} valid operation names"
            )
        }

        fn visit_seq<A: serde::de::SeqAccess<'de>>(
            self,
            mut seq: A,
        ) -> Result<Self::Value, A::Error> {
            let mut set = BTreeSet::new();
            let mut seen = 0usize;
            while let Some(op) = seq.next_element::<OperationName>()? {
                seen += 1;
                if seen > MAX_DECLARED_OPERATIONS {
                    return Err(serde::de::Error::custom(format!(
                        "plugin manifest operations sequence exceeds maximum {MAX_DECLARED_OPERATIONS}"
                    )));
                }
                set.insert(op);
            }
            Ok(set)
        }
    }

    deserializer.deserialize_seq(BoundedOpsVisitor)
}

#[cfg(feature = "serde")]
impl<'de> Deserialize<'de> for PluginManifest {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct RawPluginManifest {
            plugin_id: PluginId,
            abi_version: String,
            version: PluginVersion,
            license: PluginLicense,
            requested_capabilities: CapabilitySet,
            max_data_classification: DataClassification,
            #[serde(deserialize_with = "deserialize_bounded_operations")]
            operations: BTreeSet<OperationName>,
            max_payload_bytes: usize,
            #[serde(default)]
            budget: BudgetCeiling,
        }
        let raw = RawPluginManifest::deserialize(deserializer)?;
        let manifest = Self {
            plugin_id: raw.plugin_id,
            abi_version: raw.abi_version,
            version: raw.version,
            license: raw.license,
            requested_capabilities: raw.requested_capabilities,
            max_data_classification: raw.max_data_classification,
            operations: raw.operations,
            max_payload_bytes: raw.max_payload_bytes,
            budget: raw.budget,
        };
        manifest.validate().map_err(serde::de::Error::custom)?;
        Ok(manifest)
    }
}

impl PluginManifest {
    /// Validates every structural invariant on this manifest.
    pub fn validate(&self) -> Result<(), ManifestError> {
        if self.abi_version != PLUGIN_ABI_VERSION {
            return Err(ManifestError::UnsupportedAbiVersion);
        }
        let mandatory =
            CapabilitySet::from_slice(&[Capability::DomainPlugin, Capability::ToolInvoke]);
        if !self.requested_capabilities.contains_all(mandatory) {
            return Err(ManifestError::MissingMandatoryCapabilities {
                missing: self.requested_capabilities.missing_from(mandatory),
            });
        }
        if self.operations.is_empty() || self.operations.len() > MAX_DECLARED_OPERATIONS {
            return Err(ManifestError::OperationCountOutOfRange {
                count: self.operations.len(),
            });
        }
        if self.max_payload_bytes == 0 || self.max_payload_bytes > MAX_PLUGIN_PAYLOAD_BYTES {
            return Err(ManifestError::PayloadLimitOutOfRange {
                max_payload_bytes: self.max_payload_bytes,
            });
        }
        Ok(())
    }

    /// Projects this validated manifest into a [`wolves::PolicyGrant`] ready to be attenuated
    /// against the host's [`beowulf::PolicyEnforcer`].
    pub fn to_policy_grant(&self) -> Result<PolicyGrant, ManifestError> {
        self.validate()?;
        let principal = PrincipalId::new(format!("plugin:{}", self.plugin_id.as_str()))
            .map_err(|_| ManifestError::PrincipalDerivationFailed)?;
        let tool_policy = ToolPolicy::allow_only(
            self.operations.iter().map(|op| op.as_str().to_string()),
            self.max_payload_bytes,
        )
        .map_err(|_| ManifestError::PayloadLimitOutOfRange {
            max_payload_bytes: self.max_payload_bytes,
        })?;
        Ok(PolicyGrant {
            principal,
            capabilities: self.requested_capabilities,
            max_egress_classification: self.max_data_classification,
            tool_policy,
            budget: self.budget,
        })
    }
}

/// Redacted errors returned while validating or projecting a [`PluginManifest`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ManifestError {
    /// `abi_version` did not match [`PLUGIN_ABI_VERSION`].
    UnsupportedAbiVersion,
    /// Manifest omitted mandatory `domain_plugin` or `tool_invoke` capability atoms.
    MissingMandatoryCapabilities {
        /// Exact missing capability atoms.
        missing: CapabilitySet,
    },
    /// Declared operations set was empty or exceeded [`MAX_DECLARED_OPERATIONS`].
    OperationCountOutOfRange {
        /// Observed operation count.
        count: usize,
    },
    /// `max_payload_bytes` fell outside `1..=MAX_PLUGIN_PAYLOAD_BYTES`.
    PayloadLimitOutOfRange {
        /// Observed limit.
        max_payload_bytes: usize,
    },
    /// Internal principal derivation failed unexpectedly.
    PrincipalDerivationFailed,
}

impl fmt::Display for ManifestError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnsupportedAbiVersion => write!(
                f,
                "plugin manifest abi_version must equal {PLUGIN_ABI_VERSION}"
            ),
            Self::MissingMandatoryCapabilities { missing } => write!(
                f,
                "plugin manifest is missing {} mandatory capability atom(s)",
                missing.len()
            ),
            Self::OperationCountOutOfRange { count } => write!(
                f,
                "plugin manifest operation count {count} must be within 1..={MAX_DECLARED_OPERATIONS}"
            ),
            Self::PayloadLimitOutOfRange { max_payload_bytes } => write!(
                f,
                "plugin manifest max_payload_bytes {max_payload_bytes} must be within 1..={MAX_PLUGIN_PAYLOAD_BYTES}"
            ),
            Self::PrincipalDerivationFailed => {
                f.write_str("failed to derive valid principal identity for plugin manifest")
            }
        }
    }
}

impl core::error::Error for ManifestError {}
