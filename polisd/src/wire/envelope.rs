//! The outer contract is independent of how a kernel executes each verb.
//! Payload decoding and authorization must both finish before dispatch.

use alloc::{boxed::Box, string::String, vec::Vec};
use core::fmt;
use serde_json::{Value, json};

use super::{Idempotency, Principal};

#[cfg(test)]
mod tests;

/// The local, versioned JSON envelope.
pub const SCHEMA: &str = "polis.local.v2";
/// Maximum request size, including transport newline and any authentication prefix.
pub const MAX_REQUEST_BYTES: usize = 1 << 20;
/// Maximum answer size, including the newline.
pub const MAX_ANSWER_BYTES: usize = 4 << 20;
const MAX_CAPABILITIES: usize = 64;
const MAX_VERB_BYTES: usize = 64;

/// A redacted error. Untrusted text, key material and payloads stay out of diagnostics.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum ProtocolError {
    /// The document exceeds a size, nesting or container bound.
    Limit,
    /// Expected a canonical JSON object.
    Encoding,
    /// An unsupported protocol version.
    Version,
    /// An invalid actor name.
    Principal,
    /// Missing, extra or ill-typed envelope fields.
    Envelope,
    /// Unknown core verb or unregistered extension.
    Operation,
    /// Effect and operation disagree.
    Effect,
    /// Missing or conflicting request identity.
    Identity,
    /// Malformed, duplicate or out-of-order capability identifiers.
    Capabilities,
    /// The peer has not advertised all required capabilities.
    Unsupported,
    /// The operation cannot interpret this payload.
    Payload,
    /// A reply does not match the request.
    Answer,
}

impl fmt::Display for ProtocolError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Limit => "wire budget exceeded",
            Self::Encoding => "expected a canonical JSON object",
            Self::Version => "unsupported local protocol version",
            Self::Principal => "invalid principal",
            Self::Envelope => "invalid envelope fields",
            Self::Operation => "unknown or ambiguous operation",
            Self::Effect => "unexpected operation effect",
            Self::Identity => "invalid request identity",
            Self::Capabilities => "invalid capability selection",
            Self::Unsupported => "required capability unavailable",
            Self::Payload => "invalid operation payload",
            Self::Answer => "unexpected reply",
        })
    }
}

impl core::error::Error for ProtocolError {}

/// The class of external effect a verb is allowed to have.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Effect {
    /// A single observation without acknowledgement.
    Read,
    /// A mutation with a stable retry identity.
    Write,
    /// A sequence of observations, independently cancellable.
    Stream,
}

impl Effect {
    /// The canonical wire spelling.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Read => "read",
            Self::Write => "write",
            Self::Stream => "stream",
        }
    }
}

/// A versioned service can advertise features unknown to this client.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Capability(Box<str>);

impl Capability {
    /// Parse one dotted identifier.
    ///
    /// # Errors
    ///
    /// Rejects an empty component, a non-ASCII identifier or more than 64 bytes.
    pub fn new(name: &str) -> Result<Self, ProtocolError> {
        if name.len() > 64
            || name.split('.').any(|part| {
                part.is_empty()
                    || !part
                        .bytes()
                        .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit())
            })
        {
            return Err(ProtocolError::Capabilities);
        }
        Ok(Self(name.into()))
    }

    /// The exact identifier.
    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

/// Up to 64 features in strictly increasing byte order.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Capabilities(Box<[Capability]>);

impl Capabilities {
    /// Read an advertised or required sequence without reordering it.
    ///
    /// # Errors
    ///
    /// Rejects oversized, duplicate or out-of-order sequences.
    pub fn new(names: impl IntoIterator<Item = Capability>) -> Result<Self, ProtocolError> {
        let mut accepted = Vec::new();
        for name in names {
            if accepted.len() == MAX_CAPABILITIES
                || accepted.last().is_some_and(|last| last >= &name)
            {
                return Err(ProtocolError::Capabilities);
            }
            accepted.push(name);
        }
        Ok(Self(accepted.into()))
    }

    /// Read a canonical response to `capabilities`. A refusal grants nothing.
    ///
    /// # Errors
    ///
    /// Rejects another profile, noncanonical names or extra reply fields.
    pub fn discover(answer: &[u8]) -> Result<Self, ProtocolError> {
        let value = object(answer, MAX_ANSWER_BYTES)?;
        if value["schema"] != SCHEMA {
            return Err(ProtocolError::Version);
        }
        let names = &value["ok"]["capabilities"];
        if value.as_object().is_none_or(|o| o.len() != 2)
            || value["ok"].as_object().is_none_or(|o| o.len() != 1)
        {
            return Err(ProtocolError::Answer);
        }
        Self::parse(names)
    }

    fn parse(value: &Value) -> Result<Self, ProtocolError> {
        let names = value.as_array().ok_or(ProtocolError::Capabilities)?;
        if names.len() > MAX_CAPABILITIES {
            return Err(ProtocolError::Capabilities);
        }
        let names = names
            .iter()
            .map(|n| Capability::new(n.as_str().ok_or(ProtocolError::Capabilities)?));
        Self::new(names.collect::<Result<Vec<_>, _>>()?)
    }

    /// The canonical list, without granting any execution authority.
    #[must_use]
    pub fn as_slice(&self) -> &[Capability] {
        &self.0
    }

    /// Test that every requirement was advertised, including extension slots.
    ///
    /// # Errors
    ///
    /// Returns [`ProtocolError::Unsupported`] on the first missing feature.
    pub fn supports(&self, request: &Envelope) -> Result<(), ProtocolError> {
        for name in request.requires.as_slice() {
            self.0
                .binary_search(name)
                .map_err(|_| ProtocolError::Unsupported)?;
        }
        Ok(())
    }
}

/// An explicit contract for a registered extension verb. Its effect and
/// required capabilities come from the local registry, never from an
/// incoming frame.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Extension {
    verb: String,
    name: Capability,
    requires: Capabilities,
    effect: Effect,
}

impl Extension {
    /// Declare an extension whose wire verb is also its capability.
    ///
    /// # Errors
    ///
    /// Rejects unqualified names and the reserved `core` namespace.
    pub fn new(name: Capability, effect: Effect) -> Result<Self, ProtocolError> {
        if !name.as_str().contains('.') || name.as_str().starts_with("core.") {
            return Err(ProtocolError::Operation);
        }
        let verb = name.as_str().into();
        let requires = Capabilities::new([name.clone()])?;
        Ok(Self {
            verb,
            name,
            requires,
            effect,
        })
    }

    /// Declare an extension with a distinct wire verb bound to a namespaced
    /// primary capability (for example, verb `"status"` bound to
    /// `"polis.docket.status"`).
    ///
    /// # Errors
    ///
    /// Rejects invalid verbs, core request verbs or response discriminators,
    /// unqualified capabilities, and the reserved `core` capability namespace.
    pub fn for_verb(verb: &str, name: Capability, effect: Effect) -> Result<Self, ProtocolError> {
        if !valid_extension_verb(verb) || Verb::is_reserved_name(verb) {
            return Err(ProtocolError::Operation);
        }
        if !name.as_str().contains('.') || name.as_str().starts_with("core.") {
            return Err(ProtocolError::Operation);
        }
        let requires = Capabilities::new([name.clone()])?;
        Ok(Self {
            verb: verb.into(),
            name,
            requires,
            effect,
        })
    }

    /// Declare an additional `core.*` capability required alongside the primary
    /// extension capability when invoking this slot (for example,
    /// `core.announce.read` on `status` previews).
    ///
    /// Restricting extra requirements to the `core.` namespace preserves a
    /// unique non-`core.` primary capability on the wire, preventing distinct
    /// extension identities from sharing canonical request bytes.
    ///
    /// # Errors
    ///
    /// Rejects non-`core.` capabilities and lists exceeding the protocol
    /// capability limit.
    pub fn with_requirement(mut self, extra: Capability) -> Result<Self, ProtocolError> {
        if !extra.as_str().starts_with("core.") {
            return Err(ProtocolError::Operation);
        }
        let mut all = self.requires.as_slice().to_vec();
        if !all.contains(&extra) {
            all.push(extra);
        }
        all.sort();
        self.requires = Capabilities::new(all)?;
        Ok(self)
    }

    /// The wire verb spelling for this extension.
    #[must_use]
    pub fn verb(&self) -> &str {
        &self.verb
    }

    /// The primary capability of this extension.
    #[must_use]
    pub const fn name(&self) -> &Capability {
        &self.name
    }

    /// All capabilities required when invoking this extension slot.
    #[must_use]
    pub const fn requires(&self) -> &Capabilities {
        &self.requires
    }

    /// The effect allowed for this extension.
    #[must_use]
    pub const fn effect(&self) -> Effect {
        self.effect
    }
}

fn valid_extension_verb(text: &str) -> bool {
    let bytes = text.as_bytes();
    if bytes.is_empty() || bytes.len() > MAX_VERB_BYTES {
        return false;
    }
    if !bytes[0].is_ascii_lowercase() || bytes.ends_with(b".") {
        return false;
    }
    let mut prev_dot = false;
    for &b in bytes {
        let ok = b.is_ascii_lowercase() || b.is_ascii_digit() || matches!(b, b'.' | b'_' | b'-');
        if !ok || (b == b'.' && prev_dot) {
            return false;
        }
        prev_dot = b == b'.';
    }
    true
}

/// Core operations and opaque, explicitly registered extension slots.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Verb {
    /// Discover features without assuming any.
    Capabilities,
    /// A new message or reply.
    Post,
    /// Acknowledgement or heartbeat.
    Ack,
    /// Publish or replace a notice.
    Announce,
    /// Supersede a specific publication.
    Clear,
    /// Resolve the source of a clear before signing it.
    ResolveClear,
    /// Current announcements.
    Board,
    /// Read a page of mail.
    Inbox,
    /// Acknowledge a previously issued receipt.
    Read,
    /// Observe a sequence of changes.
    Watch,
    /// Read startup context.
    Resume,
    /// Look up a thread or source.
    Inspect,
    /// An application-defined capability with a specific effect.
    Extension(Extension),
}

impl Verb {
    /// The operation's wire spelling.
    #[must_use]
    pub fn as_str(&self) -> &str {
        match self {
            Self::Capabilities => "capabilities",
            Self::Post => "post",
            Self::Ack => "ack",
            Self::Announce => "announce",
            Self::Clear => "clear",
            Self::ResolveClear => "resolve_clear",
            Self::Board => "board",
            Self::Inbox => "inbox",
            Self::Read => "read",
            Self::Watch => "watch",
            Self::Resume => "resume",
            Self::Inspect => "inspect",
            Self::Extension(slot) => slot.verb.as_str(),
        }
    }

    fn core_by_name(name: &str) -> Option<Self> {
        match name {
            "capabilities" => Some(Self::Capabilities),
            "post" => Some(Self::Post),
            "ack" => Some(Self::Ack),
            "announce" => Some(Self::Announce),
            "clear" => Some(Self::Clear),
            "resolve_clear" => Some(Self::ResolveClear),
            "board" => Some(Self::Board),
            "inbox" => Some(Self::Inbox),
            "read" => Some(Self::Read),
            "watch" => Some(Self::Watch),
            "resume" => Some(Self::Resume),
            "inspect" => Some(Self::Inspect),
            _ => None,
        }
    }

    fn is_reserved_name(name: &str) -> bool {
        Self::core_by_name(name).is_some()
            || matches!(name, "done" | "clear_target" | "show" | "event")
    }

    /// The only effect accepted for this verb.
    #[must_use]
    pub const fn effect(&self) -> Effect {
        match self {
            Self::Post | Self::Ack | Self::Announce | Self::Clear | Self::Read => Effect::Write,
            Self::Watch => Effect::Stream,
            Self::Extension(slot) => slot.effect,
            Self::Capabilities
            | Self::ResolveClear
            | Self::Board
            | Self::Inbox
            | Self::Resume
            | Self::Inspect => Effect::Read,
        }
    }

    fn resolve(
        name: &str,
        effect: &str,
        advertised: &Capabilities,
        slots: &[Extension],
    ) -> Result<Self, ProtocolError> {
        if slots.len() > MAX_CAPABILITIES {
            return Err(ProtocolError::Limit);
        }
        if let Some(verb) = Self::core_by_name(name) {
            if effect != verb.effect().as_str() {
                return Err(ProtocolError::Effect);
            }
            return Ok(verb);
        }
        let mut matching = Vec::new();
        for slot in slots.iter().filter(|s| s.verb() == name) {
            if matching.iter().any(|existing: &&Extension| {
                existing.effect != slot.effect || existing.requires == slot.requires
            }) {
                return Err(ProtocolError::Operation);
            }
            matching.push(slot);
        }
        let Some(first) = matching.first() else {
            return Err(ProtocolError::Operation);
        };
        if effect != first.effect.as_str() {
            return Err(ProtocolError::Effect);
        }
        let slot = matching
            .into_iter()
            .find(|s| &s.requires == advertised)
            .ok_or(ProtocolError::Capabilities)?;
        Ok(Self::Extension(slot.clone()))
    }

    fn requires(&self, payload: &Payload) -> Result<Capabilities, ProtocolError> {
        let fields = &payload.0;
        let previews = fields.get("notices") == Some(&Value::Bool(true));
        let required: &[&str] = match self {
            Self::Capabilities => {
                if !fields.is_empty() {
                    return Err(ProtocolError::Payload);
                }
                &[]
            }
            Self::Post | Self::Ack => &["core.priority"],
            Self::Announce | Self::Clear | Self::ResolveClear => &["core.announce"],
            Self::Board => &["core.announce.read"],
            Self::Inbox if fields.contains_key("delivery") => {
                if previews {
                    return Err(ProtocolError::Payload);
                }
                &["core.announce.wait", "core.priority.read"]
            }
            Self::Inbox if previews => &["core.announce.read", "core.priority.read"],
            Self::Inspect | Self::Inbox => &["core.priority.read"],
            Self::Read => &["core.inbox.mark"],
            Self::Watch => &["core.watch"],
            Self::Resume => &["core.resume"],
            Self::Extension(slot) => return Ok(slot.requires.clone()),
        };
        Capabilities::new(
            required
                .iter()
                .map(|s| Capability::new(s).expect("fixed identifier")),
        )
    }
}

/// A write has exactly one caller-controlled identity.
#[derive(Clone, PartialEq, Eq)]
pub enum Retry {
    /// Long-lived key scoped to the principal.
    Key(Idempotency),
    /// Opaque identifier from the caller's entropy source.
    Request([u8; 16]),
}

impl fmt::Debug for Retry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Key(_) => "Retry::Key",
            Self::Request(_) => "Retry::Request",
        })
    }
}

/// A bounded JSON object. Only the selected verb knows its fields.
#[derive(Clone, Default, PartialEq, Eq)]
pub struct Payload(pub(super) serde_json::Map<String, Value>);

impl Payload {
    /// Consume canonical bytes, rejecting duplicate keys and trailing data.
    ///
    /// # Errors
    ///
    /// Rejects non-objects and inputs outside the request budget.
    pub fn parse(bytes: &[u8]) -> Result<Self, ProtocolError> {
        Self::from_value(object(bytes, MAX_REQUEST_BYTES)?)
    }

    pub(super) fn from_value(mut value: Value) -> Result<Self, ProtocolError> {
        value.sort_all_objects();
        match value {
            Value::Object(fields) => Ok(Self(fields)),
            _ => Err(ProtocolError::Payload),
        }
    }

    /// Canonical bytes for an extension decoder.
    #[must_use]
    pub fn encode(&self) -> Vec<u8> {
        serde_json::to_vec(&self.0).expect("JSON fields")
    }
}

impl fmt::Debug for Payload {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Payload(..)")
    }
}

/// The checked header of a public v2 request. Transport proof and the
/// kernel's private local-owner proof are outside this SDK profile.
#[derive(Clone, PartialEq, Eq)]
pub struct Envelope {
    caller: Principal,
    verb: Verb,
    identity: Option<Retry>,
    requires: Capabilities,
    payload: Payload,
}

impl fmt::Debug for Envelope {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Envelope")
            .field("verb", &self.verb)
            .field("identity", &self.identity)
            .finish_non_exhaustive()
    }
}

impl Envelope {
    /// Bind a payload to its operation before signing. Payload semantics
    /// still belong to that verb's decoder.
    ///
    /// # Errors
    ///
    /// Rejects an incompatible identity, capability selection or size.
    pub fn new(
        caller: Principal,
        verb: Verb,
        identity: Option<Retry>,
        payload: Payload,
    ) -> Result<Self, ProtocolError> {
        let reuses = matches!(verb, Verb::Post | Verb::Ack)
            && payload.0.get("reuse") == Some(&Value::Bool(true));
        if (verb.effect() == Effect::Write) != identity.is_some()
            || (matches!(verb, Verb::Announce | Verb::Clear) || reuses)
                && !matches!(identity, Some(Retry::Key(_)))
            || matches!(verb, Verb::Read) && !matches!(identity, Some(Retry::Request(_)))
        {
            return Err(ProtocolError::Identity);
        }
        let requires = verb.requires(&payload)?;
        let envelope = Self {
            caller,
            verb,
            identity,
            requires,
            payload,
        };
        let bytes = envelope.encode();
        budget(&bytes, MAX_REQUEST_BYTES)?;
        Ok(envelope)
    }

    /// Decode a public envelope. Only `slots` can enable extension effects.
    ///
    /// # Errors
    ///
    /// Fails closed on unsupported versions, fields or ambiguous identities.
    pub fn decode(bytes: &[u8], slots: &[Extension]) -> Result<Self, ProtocolError> {
        let mut value = object(bytes, MAX_REQUEST_BYTES)?;
        if value["schema"] != SCHEMA {
            return Err(ProtocolError::Version);
        }
        let caller = Principal::new(value["as"].as_str().ok_or(ProtocolError::Principal)?)
            .map_err(|_| ProtocolError::Principal)?;
        let verb_name = value["verb"].as_str().ok_or(ProtocolError::Operation)?;
        let effect_name = value["effect"].as_str().ok_or(ProtocolError::Effect)?;
        let advertised = Capabilities::parse(&value["requires"])?;
        let verb = Verb::resolve(verb_name, effect_name, &advertised, slots)?;
        let identity = match (value.get("key"), value.get("request")) {
            (Some(key), None) => Some(Retry::Key(
                Idempotency::new(key.as_str().ok_or(ProtocolError::Identity)?)
                    .map_err(|_| ProtocolError::Identity)?,
            )),
            (None, Some(id)) => {
                let hex = id.as_str().ok_or(ProtocolError::Identity)?;
                if hex.len() != 32
                    || !hex
                        .bytes()
                        .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
                {
                    return Err(ProtocolError::Identity);
                }
                Some(Retry::Request(
                    u128::from_str_radix(hex, 16)
                        .map_err(|_| ProtocolError::Identity)?
                        .to_be_bytes(),
                ))
            }
            (None, None) => None,
            _ => return Err(ProtocolError::Identity),
        };
        let fields = value.as_object().ok_or(ProtocolError::Envelope)?;
        if fields.len() != 6 + usize::from(identity.is_some()) {
            return Err(ProtocolError::Envelope);
        }
        let payload = Payload::from_value(value["payload"].take())?;
        let envelope = Self::new(caller, verb, identity, payload)?;
        if envelope.requires != advertised {
            return Err(ProtocolError::Capabilities);
        }
        Ok(envelope)
    }

    /// The principal claimed by the request.
    #[must_use]
    pub const fn caller(&self) -> &Principal {
        &self.caller
    }

    /// The operation and its legal effect.
    #[must_use]
    pub const fn verb(&self) -> &Verb {
        &self.verb
    }

    /// A stable identity only for writes.
    #[must_use]
    pub const fn identity(&self) -> Option<&Retry> {
        self.identity.as_ref()
    }

    /// The exact feature selection.
    #[must_use]
    pub const fn required(&self) -> &Capabilities {
        &self.requires
    }

    /// The validated outer object, ready for operation-specific decoding.
    #[must_use]
    pub const fn payload(&self) -> &Payload {
        &self.payload
    }

    /// Canonical bytes to sign, send and reuse for a retry.
    #[must_use]
    pub fn encode(&self) -> Vec<u8> {
        let requires: Vec<_> = self
            .requires
            .as_slice()
            .iter()
            .map(Capability::as_str)
            .collect();
        let mut value = json!({
            "as": self.caller.as_str(), "effect": self.verb.effect().as_str(),
            "payload": self.payload.0, "requires": requires, "schema": SCHEMA,
            "verb": self.verb.as_str(),
        });
        match &self.identity {
            Some(Retry::Key(key)) => value["key"] = key.as_str().into(),
            Some(Retry::Request(id)) => {
                value["request"] = alloc::format!("{:032x}", u128::from_be_bytes(*id)).into();
            }
            None => {}
        }
        canonical(value)
    }
}

// Bound container and element counts before allocating a JSON tree. The
// decoder checks syntax. Delimiters inside escaped strings do not count.
fn budget(bytes: &[u8], limit: usize) -> Result<(), ProtocolError> {
    budget_with(bytes, limit, limit / 32)
}

fn budget_with(bytes: &[u8], limit: usize, max_items: usize) -> Result<(), ProtocolError> {
    if bytes.len() >= limit {
        return Err(ProtocolError::Limit);
    }
    let mut depth = 0_u8;
    let mut items = 0;
    let mut quoted = false;
    let mut escaped = false;
    for &byte in bytes {
        if quoted {
            if !escaped && byte == b'"' {
                quoted = false;
            }
            escaped = !escaped && byte == b'\\';
            continue;
        }
        match byte {
            b'"' => quoted = true,
            b'[' | b'{' => {
                depth += 1;
                if depth > 32 {
                    return Err(ProtocolError::Limit);
                }
                items += 1;
            }
            b']' | b'}' => depth = depth.checked_sub(1).ok_or(ProtocolError::Encoding)?,
            b',' => items += 1,
            _ => {}
        }
        if items > max_items {
            return Err(ProtocolError::Limit);
        }
    }
    Ok(())
}

pub(super) fn canonical(mut value: Value) -> Vec<u8> {
    value.sort_all_objects();
    serde_json::to_vec(&value).expect("JSON value")
}

pub(super) fn object(bytes: &[u8], limit: usize) -> Result<Value, ProtocolError> {
    object_with(bytes, limit, limit / 32)
}

/// Answer structural budget compatible with dense daemon inbox pages (up to
/// 1,024 items with 64 multi-field word records each) within `MAX_ANSWER_BYTES`.
pub(super) const MAX_ANSWER_ITEMS: usize = MAX_ANSWER_BYTES / 8;

pub(super) fn answer_object(bytes: &[u8]) -> Result<Value, ProtocolError> {
    object_with(bytes, MAX_ANSWER_BYTES, MAX_ANSWER_ITEMS)
}

fn object_with(bytes: &[u8], limit: usize, max_items: usize) -> Result<Value, ProtocolError> {
    budget_with(bytes, limit, max_items)?;
    let mut value: Value = serde_json::from_slice(bytes).map_err(|_| ProtocolError::Encoding)?;
    value.sort_all_objects();
    if !value.is_object()
        || serde_json::to_vec(&value).map_err(|_| ProtocolError::Encoding)? != bytes
    {
        return Err(ProtocolError::Encoding);
    }
    Ok(value)
}
