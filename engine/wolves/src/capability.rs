//! Closed capability vocabulary, validated principal identities, data-classification
//! egress lattice, tool authorization rules, and monotonic policy grant attenuation.

#[cfg(feature = "serde")]
use alloc::vec::Vec;
use alloc::{
    collections::BTreeSet,
    string::{String, ToString},
};
use core::fmt;

#[cfg(feature = "serde")]
use serde::{Deserialize, Deserializer, Serialize, Serializer};

/// Maximum length in bytes of a validated [`PrincipalId`].
pub const MAX_PRINCIPAL_ID_BYTES: usize = 128;
/// Maximum length in bytes of a validated tool identifier.
pub const MAX_TOOL_NAME_BYTES: usize = 128;
/// Default ceiling in bytes on serialized arguments passed to a single tool invocation (64 KiB).
pub const DEFAULT_MAX_TOOL_ARG_BYTES: usize = 64 * 1024;
/// Hard ceiling in bytes on serialized tool arguments (1 MiB).
pub const MAX_TOOL_ARG_BYTES: usize = 1024 * 1024;

/// Closed finite vocabulary of gateway and plugin authority atoms.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[cfg_attr(feature = "serde", derive(Deserialize, Serialize))]
#[cfg_attr(feature = "serde", serde(rename_all = "snake_case"))]
#[repr(u8)]
pub enum Capability {
    /// Invoke routed model inference (`/v1/messages`, `/v1/chat/completions`, rollouts).
    ModelRoute = 0,
    /// Invoke sandboxed or MCP tools.
    ToolInvoke = 1,
    /// Transmit payload data across an external upstream egress boundary.
    DataEgress = 2,
    /// Read persisted cache, WAL, or storage objects.
    StorageRead = 3,
    /// Write or delete persisted cache or storage objects.
    StorageWrite = 4,
    /// Mutate routing weights, policy rules, rollback state, or optimizer promotions.
    PolicyMutate = 5,
    /// Run bounded multi-step tool-using agent or autopilot loops.
    AgentLoop = 6,
    /// Invoke registered domain capability plugins.
    DomainPlugin = 7,
}

impl Capability {
    /// Canonical list of all capability atoms in bit order.
    pub const ALL: [Self; 8] = [
        Self::ModelRoute,
        Self::ToolInvoke,
        Self::DataEgress,
        Self::StorageRead,
        Self::StorageWrite,
        Self::PolicyMutate,
        Self::AgentLoop,
        Self::DomainPlugin,
    ];

    const fn bit(self) -> u16 {
        1u16 << (self as u8)
    }

    /// Stable snake_case identifier for diagnostics and manifests.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ModelRoute => "model_route",
            Self::ToolInvoke => "tool_invoke",
            Self::DataEgress => "data_egress",
            Self::StorageRead => "storage_read",
            Self::StorageWrite => "storage_write",
            Self::PolicyMutate => "policy_mutate",
            Self::AgentLoop => "agent_loop",
            Self::DomainPlugin => "domain_plugin",
        }
    }
}

/// Compact bitset of [`Capability`] atoms with fail-closed empty default.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub struct CapabilitySet(u16);

impl CapabilitySet {
    /// Empty authority set (permits nothing).
    pub const EMPTY: Self = Self(0);

    /// Full authority set containing every defined [`Capability`].
    pub const ALL: Self = Self((1u16 << Capability::ALL.len()) - 1);

    /// Constructs a singleton set containing `cap`.
    pub const fn from_atom(cap: Capability) -> Self {
        Self(cap.bit())
    }

    /// Constructs a set from a slice of capability atoms.
    pub fn from_slice(caps: &[Capability]) -> Self {
        let mut bits = 0u16;
        for &cap in caps {
            bits |= cap.bit();
        }
        Self(bits)
    }

    /// Returns a new set with `cap` added.
    #[must_use]
    pub const fn with(self, cap: Capability) -> Self {
        Self(self.0 | cap.bit())
    }

    /// Returns a new set with `cap` removed.
    #[must_use]
    pub const fn without(self, cap: Capability) -> Self {
        Self(self.0 & !cap.bit())
    }

    /// Returns `true` if `cap` is present.
    pub const fn contains(self, cap: Capability) -> bool {
        (self.0 & cap.bit()) != 0
    }

    /// Returns `true` if every atom in `required` is present in `self`.
    pub const fn contains_all(self, required: Self) -> bool {
        (self.0 & required.0) == required.0
    }

    /// Returns `true` when no capabilities are granted.
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// Returns the number of granted capabilities.
    pub const fn len(self) -> usize {
        self.0.count_ones() as usize
    }

    /// Returns the intersection (strictest meet) of two capability sets.
    #[must_use]
    pub const fn intersect(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }

    /// Returns the union of two capability sets.
    #[must_use]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// Returns the subset of `required` that is NOT present in `self`.
    #[must_use]
    pub const fn missing_from(self, required: Self) -> Self {
        Self(required.0 & !self.0)
    }

    /// Iterates over granted capabilities in canonical [`Capability::ALL`] order.
    pub fn iter(self) -> impl Iterator<Item = Capability> {
        Capability::ALL
            .into_iter()
            .filter(move |&cap| self.contains(cap))
    }
}

impl fmt::Display for CapabilitySet {
    /// Writes each atom's [`Capability::as_str`] name, comma-separated, or `none` when empty.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_empty() {
            return f.write_str("none");
        }
        for (index, cap) in self.iter().enumerate() {
            if index > 0 {
                f.write_str(", ")?;
            }
            f.write_str(cap.as_str())?;
        }
        Ok(())
    }
}

#[cfg(feature = "serde")]
impl Serialize for CapabilitySet {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let atoms: Vec<Capability> = self.iter().collect();
        atoms.serialize(serializer)
    }
}

#[cfg(feature = "serde")]
impl<'de> Deserialize<'de> for CapabilitySet {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct BoundedCapabilitySetVisitor;

        impl<'de> serde::de::Visitor<'de> for BoundedCapabilitySetVisitor {
            type Value = CapabilitySet;

            fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(
                    formatter,
                    "a sequence of at most {} capability atoms",
                    Capability::ALL.len()
                )
            }

            fn visit_seq<A: serde::de::SeqAccess<'de>>(
                self,
                mut seq: A,
            ) -> Result<Self::Value, A::Error> {
                let mut set = CapabilitySet::EMPTY;
                let mut count = 0usize;
                while let Some(cap) = seq.next_element::<Capability>()? {
                    count += 1;
                    if count > Capability::ALL.len() {
                        return Err(serde::de::Error::custom(
                            "capability sequence exceeds maximum atom count",
                        ));
                    }
                    set = set.with(cap);
                }
                Ok(set)
            }
        }

        deserializer.deserialize_seq(BoundedCapabilitySetVisitor)
    }
}

/// Ordered data-sensitivity classification lattice aligned with host Polis governance
/// (`Public < Internal < Confidential < Restricted`).
///
/// External egress is unconditionally forbidden for [`Self::Restricted`] regardless of the
/// grant ceiling; all lower tiers require `self <= max_allowed`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[cfg_attr(feature = "serde", derive(Deserialize, Serialize))]
#[cfg_attr(feature = "serde", serde(rename_all = "snake_case"))]
pub enum DataClassification {
    /// Publicly shareable data with no confidentiality constraints.
    Public,
    /// Organization-internal operational data not intended for public disclosure.
    Internal,
    /// Sensitive data requiring local-only routing or approved egress with masking.
    Confidential,
    /// Strictly regulated or sovereign data unconditionally forbidden from external egress.
    Restricted,
}

impl DataClassification {
    /// Returns `true` when data at `self` classification may cross an external egress boundary
    /// capped at `max_allowed`.
    ///
    /// [`Self::Restricted`] is unconditionally denied across external egress boundaries even
    /// when `max_allowed` is [`Self::Restricted`].
    pub const fn egress_permitted(self, max_allowed: Self) -> bool {
        !matches!(self, Self::Restricted) && (self as u8) <= (max_allowed as u8)
    }

    /// Returns the stricter (lower) egress ceiling of two classifications.
    #[must_use]
    pub const fn strictest_ceiling(self, other: Self) -> Self {
        if (self as u8) <= (other as u8) {
            self
        } else {
            other
        }
    }
}

/// Validated non-empty ASCII principal identifier (`1..=128` bytes, `[A-Za-z0-9._:@/-]`).
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[cfg_attr(feature = "serde", derive(Serialize))]
#[cfg_attr(feature = "serde", serde(transparent))]
pub struct PrincipalId(String);

impl PrincipalId {
    /// Validates and constructs a [`PrincipalId`].
    pub fn new(raw: impl AsRef<str>) -> Result<Self, PrincipalIdError> {
        let s = raw.as_ref();
        if s.is_empty() {
            return Err(PrincipalIdError::Empty);
        }
        if s.len() > MAX_PRINCIPAL_ID_BYTES {
            return Err(PrincipalIdError::TooLong { len: s.len() });
        }
        if !s.bytes().all(is_valid_principal_byte) {
            return Err(PrincipalIdError::InvalidCharacters);
        }
        Ok(Self(s.to_string()))
    }

    /// Returns the validated principal identifier slice.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for PrincipalId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

#[cfg(feature = "serde")]
impl<'de> Deserialize<'de> for PrincipalId {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let raw = String::deserialize(deserializer)?;
        Self::new(raw).map_err(serde::de::Error::custom)
    }
}

const fn is_valid_principal_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b':' | b'@' | b'/' | b'-')
}

/// Errors returned while validating a [`PrincipalId`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PrincipalIdError {
    /// Identifier was empty.
    Empty,
    /// Identifier exceeded [`MAX_PRINCIPAL_ID_BYTES`].
    TooLong {
        /// Observed byte length.
        len: usize,
    },
    /// Identifier contained whitespace, control characters, or disallowed punctuation.
    InvalidCharacters,
}

impl fmt::Display for PrincipalIdError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Empty => f.write_str("principal_id must not be empty"),
            Self::TooLong { len } => write!(
                f,
                "principal_id length {len} exceeds maximum {MAX_PRINCIPAL_ID_BYTES}"
            ),
            Self::InvalidCharacters => {
                f.write_str("principal_id must contain only ASCII [A-Za-z0-9._:@/-] characters")
            }
        }
    }
}

impl core::error::Error for PrincipalIdError {}

/// Validates a tool name identifier against the policy boundary charset.
pub fn is_valid_tool_name(name: &str) -> bool {
    !name.is_empty()
        && name.len() <= MAX_TOOL_NAME_BYTES
        && name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-' | b':' | b'/'))
}

/// Fail-closed access mode governing which tools a grant may invoke.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
#[cfg_attr(feature = "serde", derive(Deserialize, Serialize))]
#[cfg_attr(
    feature = "serde",
    serde(
        tag = "mode",
        content = "tools",
        rename_all = "snake_case",
        deny_unknown_fields
    )
)]
pub enum ToolAccessMode {
    /// Fail-closed default: no tool invocations are permitted.
    #[default]
    DenyAll,
    /// Only tools explicitly listed in the allowlist may be invoked.
    AllowList(BTreeSet<String>),
    /// Any valid tool name except those listed in the denylist may be invoked.
    DenyList(BTreeSet<String>),
}

impl ToolAccessMode {
    /// Returns `true` iff `tool_name` is syntactically valid and authorized under `self`.
    pub fn is_tool_allowed(&self, tool_name: &str) -> bool {
        if !is_valid_tool_name(tool_name) {
            return false;
        }
        match self {
            Self::DenyAll => false,
            Self::AllowList(allowed) => allowed.contains(tool_name),
            Self::DenyList(denied) => !denied.contains(tool_name),
        }
    }

    /// Computes the exact intersection (meet) of two tool access modes.
    ///
    /// Invariant: for every tool name `t`,
    /// `a.attenuate(b).is_tool_allowed(t) == (a.is_tool_allowed(t) && b.is_tool_allowed(t))`.
    #[must_use]
    pub fn attenuate(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::DenyAll, _) | (_, Self::DenyAll) => Self::DenyAll,
            (Self::AllowList(a), Self::AllowList(b)) => {
                Self::AllowList(a.intersection(b).cloned().collect())
            }
            (Self::AllowList(allowed), Self::DenyList(denied))
            | (Self::DenyList(denied), Self::AllowList(allowed)) => {
                Self::AllowList(allowed.difference(denied).cloned().collect())
            }
            (Self::DenyList(a), Self::DenyList(b)) => Self::DenyList(a.union(b).cloned().collect()),
        }
    }
}

/// Validated tool invocation authorization and argument-size policy.
#[derive(Clone, Debug, Eq, PartialEq)]
#[cfg_attr(feature = "serde", derive(Serialize))]
pub struct ToolPolicy {
    /// Access control mode governing permitted tool names.
    pub mode: ToolAccessMode,
    /// Hard ceiling in bytes on serialized tool invocation arguments (`1..=MAX_TOOL_ARG_BYTES`).
    pub max_arg_bytes: usize,
}

#[cfg(feature = "serde")]
impl<'de> Deserialize<'de> for ToolPolicy {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct RawToolPolicy {
            mode: ToolAccessMode,
            max_arg_bytes: usize,
        }
        let raw = RawToolPolicy::deserialize(deserializer)?;
        let policy = Self {
            mode: raw.mode,
            max_arg_bytes: raw.max_arg_bytes,
        };
        policy.validate().map_err(serde::de::Error::custom)?;
        Ok(policy)
    }
}

impl Default for ToolPolicy {
    fn default() -> Self {
        Self::deny_all()
    }
}

impl ToolPolicy {
    /// Fail-closed default policy denying all tool invocations.
    pub const fn deny_all() -> Self {
        Self {
            mode: ToolAccessMode::DenyAll,
            max_arg_bytes: DEFAULT_MAX_TOOL_ARG_BYTES,
        }
    }

    /// Validates and constructs an allowlist [`ToolPolicy`].
    pub fn allow_only<I, S>(tools: I, max_arg_bytes: usize) -> Result<Self, ToolPolicyError>
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        let mut set = BTreeSet::new();
        for tool in tools {
            let name = tool.into();
            if !is_valid_tool_name(&name) {
                return Err(ToolPolicyError::InvalidToolName { len: name.len() });
            }
            set.insert(name);
        }
        let policy = Self {
            mode: ToolAccessMode::AllowList(set),
            max_arg_bytes,
        };
        policy.validate()?;
        Ok(policy)
    }

    /// Validates tool names and argument byte ceilings.
    pub fn validate(&self) -> Result<(), ToolPolicyError> {
        if self.max_arg_bytes == 0 || self.max_arg_bytes > MAX_TOOL_ARG_BYTES {
            return Err(ToolPolicyError::ArgLimitOutOfRange {
                max_arg_bytes: self.max_arg_bytes,
            });
        }
        match &self.mode {
            ToolAccessMode::DenyAll => {}
            ToolAccessMode::AllowList(names) | ToolAccessMode::DenyList(names) => {
                for name in names {
                    if !is_valid_tool_name(name) {
                        return Err(ToolPolicyError::InvalidToolName { len: name.len() });
                    }
                }
            }
        }
        Ok(())
    }

    /// Returns `true` when `tool_name` is permitted by `self`.
    pub fn is_tool_allowed(&self, tool_name: &str) -> bool {
        self.mode.is_tool_allowed(tool_name)
    }

    /// Attenuates `self` with `other`, taking the intersection of permitted tools and the
    /// minimum argument byte ceiling.
    ///
    /// Fails closed if either operand fails [`Self::validate`] so malformed tool policies can
    /// never regain validity through attenuation.
    pub fn attenuate(&self, other: &Self) -> Result<Self, ToolPolicyError> {
        self.validate()?;
        other.validate()?;
        Ok(Self {
            mode: self.mode.attenuate(&other.mode),
            max_arg_bytes: self.max_arg_bytes.min(other.max_arg_bytes),
        })
    }
}

/// Errors returned while validating a [`ToolPolicy`].
///
/// Intentionally omits rejected tool name bytes so configuration diagnostics cannot leak
/// credential-shaped or oversized inputs.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ToolPolicyError {
    /// Tool argument byte ceiling fell outside `1..=MAX_TOOL_ARG_BYTES`.
    ArgLimitOutOfRange {
        /// Rejected limit.
        max_arg_bytes: usize,
    },
    /// A tool identifier failed syntax or length validation.
    InvalidToolName {
        /// Observed byte length of the rejected tool name.
        len: usize,
    },
}

impl fmt::Display for ToolPolicyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ArgLimitOutOfRange { max_arg_bytes } => write!(
                f,
                "tool_policy.max_arg_bytes {max_arg_bytes} must be within 1..={MAX_TOOL_ARG_BYTES}"
            ),
            Self::InvalidToolName { len } => write!(
                f,
                "invalid tool name (length {len} bytes; must be 1..={MAX_TOOL_NAME_BYTES} ASCII [A-Za-z0-9._:/-]) in tool_policy"
            ),
        }
    }
}

impl core::error::Error for ToolPolicyError {}

/// Resource and spend ceilings enforced by the policy kernel.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
#[cfg_attr(feature = "serde", derive(Deserialize, Serialize))]
#[cfg_attr(feature = "serde", serde(deny_unknown_fields))]
pub struct BudgetCeiling {
    /// Optional hard ceiling on estimated/metered cost in micro-USD (`1 USD = 1_000_000`).
    pub max_cost_micro_usd: Option<u64>,
    /// Optional hard ceiling on total tokens per turn/session.
    pub max_tokens: Option<u32>,
    /// Optional hard ceiling on tool invocations per loop.
    pub max_tool_calls: Option<u16>,
}

impl BudgetCeiling {
    /// Attenuates `self` with `other` by keeping the strictest (smallest) limit on every axis.
    #[must_use]
    pub const fn attenuate(&self, other: &Self) -> Self {
        Self {
            max_cost_micro_usd: min_opt_u64(self.max_cost_micro_usd, other.max_cost_micro_usd),
            max_tokens: min_opt_u32(self.max_tokens, other.max_tokens),
            max_tool_calls: min_opt_u16(self.max_tool_calls, other.max_tool_calls),
        }
    }
}

const fn min_opt_u64(a: Option<u64>, b: Option<u64>) -> Option<u64> {
    match (a, b) {
        (Some(x), Some(y)) => Some(if x <= y { x } else { y }),
        (Some(x), None) | (None, Some(x)) => Some(x),
        (None, None) => None,
    }
}

const fn min_opt_u32(a: Option<u32>, b: Option<u32>) -> Option<u32> {
    match (a, b) {
        (Some(x), Some(y)) => Some(if x <= y { x } else { y }),
        (Some(x), None) | (None, Some(x)) => Some(x),
        (None, None) => None,
    }
}

const fn min_opt_u16(a: Option<u16>, b: Option<u16>) -> Option<u16> {
    match (a, b) {
        (Some(x), Some(y)) => Some(if x <= y { x } else { y }),
        (Some(x), None) | (None, Some(x)) => Some(x),
        (None, None) => None,
    }
}

/// Immutable authority grant evaluated by [`crate::evaluate_policy`].
#[derive(Clone, Debug, Eq, PartialEq)]
#[cfg_attr(feature = "serde", derive(Serialize))]
pub struct PolicyGrant {
    /// Validated identity of the subject holding this grant.
    pub principal: PrincipalId,
    /// Granted capability atoms.
    pub capabilities: CapabilitySet,
    /// Highest [`DataClassification`] permitted to leave the trust boundary to an external upstream.
    pub max_egress_classification: DataClassification,
    /// Tool authorization and argument size bounds.
    pub tool_policy: ToolPolicy,
    /// Resource and spend ceilings.
    pub budget: BudgetCeiling,
}

#[cfg(feature = "serde")]
impl<'de> Deserialize<'de> for PolicyGrant {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct RawPolicyGrant {
            principal: PrincipalId,
            capabilities: CapabilitySet,
            max_egress_classification: DataClassification,
            tool_policy: ToolPolicy,
            budget: BudgetCeiling,
        }
        let raw = RawPolicyGrant::deserialize(deserializer)?;
        let grant = Self {
            principal: raw.principal,
            capabilities: raw.capabilities,
            max_egress_classification: raw.max_egress_classification,
            tool_policy: raw.tool_policy,
            budget: raw.budget,
        };
        grant.validate().map_err(serde::de::Error::custom)?;
        Ok(grant)
    }
}

impl PolicyGrant {
    /// Constructs a fail-closed minimal grant for `principal` with zero capabilities,
    /// `DataClassification::Public` egress ceiling, and `ToolAccessMode::DenyAll`.
    pub fn deny_all(principal: PrincipalId) -> Self {
        Self {
            principal,
            capabilities: CapabilitySet::EMPTY,
            max_egress_classification: DataClassification::Public,
            tool_policy: ToolPolicy::deny_all(),
            budget: BudgetCeiling::default(),
        }
    }

    /// Validates all nested policy bounds on this grant.
    pub fn validate(&self) -> Result<(), ToolPolicyError> {
        self.tool_policy.validate()
    }

    /// Attenuates `self` against a child or delegated grant `narrower`, producing a grant
    /// whose authority is guaranteed to be a subset of both `self` and `narrower`.
    ///
    /// Validates both operands before attenuating so an invalid grant can never regain
    /// validity or authority through set operations. The resulting grant retains
    /// `narrower.principal` so delegated sub-principals remain attributable while never
    /// exceeding the parent grant's authority.
    pub fn attenuate(&self, narrower: &Self) -> Result<Self, ToolPolicyError> {
        self.validate()?;
        narrower.validate()?;
        Ok(Self {
            principal: narrower.principal.clone(),
            capabilities: self.capabilities.intersect(narrower.capabilities),
            max_egress_classification: self
                .max_egress_classification
                .strictest_ceiling(narrower.max_egress_classification),
            tool_policy: self.tool_policy.attenuate(&narrower.tool_policy)?,
            budget: self.budget.attenuate(&narrower.budget),
        })
    }
}
