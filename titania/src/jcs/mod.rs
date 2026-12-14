//! Bounded RFC 8785 canonicalization over the ledger's JSON subset.
//!
//! Titania accepts null, booleans, Unicode strings, arrays, objects, and
//! integers in the interoperable safe-integer interval `[-(2^53 - 1), 2^53 - 1]`.
//! Canonical values are opaque and own their canonical UTF-8 representation.

use std::{error::Error, fmt, num::NonZeroUsize};

const SAFE_INTEGER_MAGNITUDE: u64 = (1 << 53) - 1;

/// Resource limits applied while admitting and composing canonical values.
///
/// No unbounded constructor is provided. A depth of zero admits scalars but
/// rejects arrays and objects.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct JcsLimits {
    max_depth: usize,
    max_nodes: NonZeroUsize,
    max_output_bytes: NonZeroUsize,
}

impl JcsLimits {
    /// Creates explicit canonicalization limits.
    pub const fn new(
        max_depth: usize,
        max_nodes: NonZeroUsize,
        max_output_bytes: NonZeroUsize,
    ) -> Self {
        Self {
            max_depth,
            max_nodes,
            max_output_bytes,
        }
    }

    /// Returns the maximum open-container nesting depth.
    pub const fn max_depth(self) -> usize {
        self.max_depth
    }

    /// Returns the maximum number of JSON value nodes.
    pub const fn max_nodes(self) -> NonZeroUsize {
        self.max_nodes
    }

    /// Returns the maximum canonical UTF-8 length.
    pub const fn max_output_bytes(self) -> NonZeroUsize {
        self.max_output_bytes
    }
}

/// A bounded resource controlled by [`JcsLimits`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Resource {
    /// Open array and object nesting.
    NestingDepth,
    /// JSON values, including the root.
    Nodes,
    /// Canonical UTF-8 bytes.
    OutputBytes,
}

impl fmt::Display for Resource {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let name = match self {
            Self::NestingDepth => "nesting depth",
            Self::Nodes => "node count",
            Self::OutputBytes => "output bytes",
        };
        out.write_str(name)
    }
}

/// A configured resource limit was exhausted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LimitExceeded {
    resource: Resource,
    limit: usize,
}

impl LimitExceeded {
    fn new(resource: Resource, limit: usize) -> Self {
        Self { resource, limit }
    }

    /// Returns the exhausted resource.
    pub const fn resource(self) -> Resource {
        self.resource
    }

    /// Returns the configured limit.
    pub const fn limit(self) -> usize {
        self.limit
    }
}

impl fmt::Display for LimitExceeded {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            out,
            "{} exceeds configured limit {}",
            self.resource, self.limit
        )
    }
}

impl Error for LimitExceeded {}

/// An integer outside Titania's interoperable safe-integer domain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IntegerRangeError;

impl fmt::Display for IntegerRangeError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str("JSON integer exceeds the interoperable safe-integer range")
    }
}

impl Error for IntegerRangeError {}

/// Canonical output allocation could not be satisfied.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AllocationFailure;

impl fmt::Display for AllocationFailure {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str("canonical output allocation failed")
    }
}

impl Error for AllocationFailure {}

/// A typed refusal to construct canonical JSON.
#[derive(Debug, PartialEq, Eq)]
pub enum CanonicalizationError {
    /// A resource limit was exhausted.
    Limit(LimitExceeded),
    /// Programmatic object members contain the same name more than once.
    DuplicateMemberName,
    /// A fallible allocation was refused by the allocator.
    Allocation(AllocationFailure),
}

impl fmt::Display for CanonicalizationError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Limit(error) => error.fmt(out),
            Self::DuplicateMemberName => out.write_str("duplicate JSON object member name"),
            Self::Allocation(error) => error.fmt(out),
        }
    }
}

impl Error for CanonicalizationError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Limit(error) => Some(error),
            Self::Allocation(error) => Some(error),
            Self::DuplicateMemberName => None,
        }
    }
}

impl From<LimitExceeded> for CanonicalizationError {
    fn from(error: LimitExceeded) -> Self {
        Self::Limit(error)
    }
}

impl From<AllocationFailure> for CanonicalizationError {
    fn from(error: AllocationFailure) -> Self {
        Self::Allocation(error)
    }
}

/// An integer safe for exact interchange through IEEE 754 binary64 values.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct JcsInteger(i64);

impl JcsInteger {
    /// Returns the validated integer.
    pub const fn get(self) -> i64 {
        self.0
    }
}

impl TryFrom<i64> for JcsInteger {
    type Error = IntegerRangeError;

    fn try_from(value: i64) -> Result<Self, Self::Error> {
        if value.unsigned_abs() <= SAFE_INTEGER_MAGNITUDE {
            Ok(Self(value))
        } else {
            Err(IntegerRangeError)
        }
    }
}

impl TryFrom<u64> for JcsInteger {
    type Error = IntegerRangeError;

    fn try_from(value: u64) -> Result<Self, Self::Error> {
        if value <= SAFE_INTEGER_MAGNITUDE {
            Ok(Self(value as i64))
        } else {
            Err(IntegerRangeError)
        }
    }
}

impl TryFrom<i128> for JcsInteger {
    type Error = IntegerRangeError;

    fn try_from(value: i128) -> Result<Self, Self::Error> {
        let safe = i128::from(SAFE_INTEGER_MAGNITUDE);
        if (-safe..=safe).contains(&value) {
            Ok(Self(value as i64))
        } else {
            Err(IntegerRangeError)
        }
    }
}

impl TryFrom<u128> for JcsInteger {
    type Error = IntegerRangeError;

    fn try_from(value: u128) -> Result<Self, Self::Error> {
        if value <= u128::from(SAFE_INTEGER_MAGNITUDE) {
            Ok(Self(value as i64))
        } else {
            Err(IntegerRangeError)
        }
    }
}

/// Resource usage of an admitted canonical value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct JcsUsage {
    max_depth: usize,
    nodes: usize,
    output_bytes: usize,
}

impl JcsUsage {
    /// Returns the deepest open-container nesting.
    pub const fn max_depth(self) -> usize {
        self.max_depth
    }

    /// Returns the number of JSON value nodes.
    pub const fn nodes(self) -> usize {
        self.nodes
    }

    /// Returns the canonical UTF-8 length.
    pub const fn output_bytes(self) -> usize {
        self.output_bytes
    }
}

/// An admitted JSON value in canonical UTF-8 form.
#[derive(PartialEq, Eq)]
pub struct CanonicalJson {
    text: String,
    usage: JcsUsage,
}

impl CanonicalJson {
    /// Returns the canonical JSON text.
    pub fn as_str(&self) -> &str {
        &self.text
    }

    /// Returns the canonical UTF-8 bytes.
    pub fn as_bytes(&self) -> &[u8] {
        self.text.as_bytes()
    }

    /// Returns the bounded resource usage recorded at admission.
    pub const fn usage(&self) -> JcsUsage {
        self.usage
    }

    /// Consumes the value and returns its canonical JSON text.
    pub fn into_string(self) -> String {
        self.text
    }

    /// Consumes the value and returns its canonical UTF-8 bytes.
    pub fn into_bytes(self) -> Vec<u8> {
        self.text.into_bytes()
    }
}

impl fmt::Debug for CanonicalJson {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.debug_struct("CanonicalJson")
            .field("usage", &self.usage)
            .finish_non_exhaustive()
    }
}

/// Constructs canonical values under one explicit resource policy.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Canonicalizer {
    limits: JcsLimits,
}

impl Canonicalizer {
    /// Creates a canonicalizer with mandatory limits.
    pub const fn new(limits: JcsLimits) -> Self {
        Self { limits }
    }

    /// Returns the active resource policy.
    pub const fn limits(self) -> JcsLimits {
        self.limits
    }

    /// Constructs canonical JSON null.
    pub fn null(self) -> Result<CanonicalJson, CanonicalizationError> {
        self.scalar("null")
    }

    /// Constructs a canonical JSON boolean.
    pub fn boolean(self, value: bool) -> Result<CanonicalJson, CanonicalizationError> {
        self.scalar(if value { "true" } else { "false" })
    }

    /// Constructs a canonical JSON integer.
    pub fn integer(self, value: JcsInteger) -> Result<CanonicalJson, CanonicalizationError> {
        let mut buffer = [0u8; 20];
        let rendered = render_integer(value.get(), &mut buffer);
        self.scalar(rendered)
    }

    /// Constructs a canonical JSON string without Unicode normalization.
    pub fn string(self, value: &str) -> Result<CanonicalJson, CanonicalizationError> {
        self.ensure_nodes(1)?;
        let output_bytes = encoded_string_len(value, self.limits.max_output_bytes.get())
            .ok_or_else(|| self.limit(Resource::OutputBytes))?;
        let mut text = allocate_string(output_bytes)?;
        write_json_string(value, &mut text);
        Ok(CanonicalJson {
            text,
            usage: JcsUsage {
                max_depth: 0,
                nodes: 1,
                output_bytes,
            },
        })
    }

    /// Constructs an array from already admitted values.
    pub fn array(self, values: Vec<CanonicalJson>) -> Result<CanonicalJson, CanonicalizationError> {
        let mut nodes = 1;
        let mut output_bytes = 2;
        output_bytes = self.add_output(output_bytes, values.len().saturating_sub(1))?;
        let mut child_depth = 0;

        for value in &values {
            nodes = self.add_nodes(nodes, value.usage.nodes)?;
            output_bytes = self.add_output(output_bytes, value.usage.output_bytes)?;
            child_depth = child_depth.max(value.usage.max_depth);
        }

        let max_depth = child_depth
            .checked_add(1)
            .filter(|depth| *depth <= self.limits.max_depth)
            .ok_or_else(|| self.limit(Resource::NestingDepth))?;
        let mut text = allocate_string(output_bytes)?;
        text.push('[');
        for (position, value) in values.into_iter().enumerate() {
            if position > 0 {
                text.push(',');
            }
            text.push_str(&value.text);
        }
        text.push(']');

        Ok(CanonicalJson {
            text,
            usage: JcsUsage {
                max_depth,
                nodes,
                output_bytes,
            },
        })
    }

    /// Constructs an object and orders member names by UTF-16 code units.
    pub fn object(
        self,
        mut members: Vec<(String, CanonicalJson)>,
    ) -> Result<CanonicalJson, CanonicalizationError> {
        let mut nodes = 1;
        let mut output_bytes = 2;
        output_bytes = self.add_output(output_bytes, members.len().saturating_sub(1))?;
        output_bytes = self.add_output(output_bytes, members.len())?;
        let mut child_depth = 0;

        for (name, value) in &members {
            nodes = self.add_nodes(nodes, value.usage.nodes)?;
            let remaining = self
                .limits
                .max_output_bytes
                .get()
                .checked_sub(output_bytes)
                .ok_or_else(|| self.limit(Resource::OutputBytes))?;
            let name_len = encoded_string_len(name, remaining)
                .ok_or_else(|| self.limit(Resource::OutputBytes))?;
            output_bytes = self.add_output(output_bytes, name_len)?;
            output_bytes = self.add_output(output_bytes, value.usage.output_bytes)?;
            child_depth = child_depth.max(value.usage.max_depth);
        }

        let max_depth = child_depth
            .checked_add(1)
            .filter(|depth| *depth <= self.limits.max_depth)
            .ok_or_else(|| self.limit(Resource::NestingDepth))?;
        members.sort_unstable_by(|left, right| utf16_cmp(&left.0, &right.0));
        if members.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(CanonicalizationError::DuplicateMemberName);
        }

        let mut text = allocate_string(output_bytes)?;
        text.push('{');
        for (position, (name, value)) in members.into_iter().enumerate() {
            if position > 0 {
                text.push(',');
            }
            write_json_string(&name, &mut text);
            text.push(':');
            text.push_str(&value.text);
        }
        text.push('}');

        Ok(CanonicalJson {
            text,
            usage: JcsUsage {
                max_depth,
                nodes,
                output_bytes,
            },
        })
    }

    fn scalar(self, rendered: &str) -> Result<CanonicalJson, CanonicalizationError> {
        self.ensure_usage(0, 1, rendered.len())?;
        let mut text = allocate_string(rendered.len())?;
        text.push_str(rendered);
        Ok(CanonicalJson {
            text,
            usage: JcsUsage {
                max_depth: 0,
                nodes: 1,
                output_bytes: rendered.len(),
            },
        })
    }

    fn ensure_usage(
        self,
        max_depth: usize,
        nodes: usize,
        output_bytes: usize,
    ) -> Result<(), LimitExceeded> {
        if max_depth > self.limits.max_depth {
            return Err(self.limit(Resource::NestingDepth));
        }
        self.ensure_nodes(nodes)?;
        if output_bytes > self.limits.max_output_bytes.get() {
            return Err(self.limit(Resource::OutputBytes));
        }
        Ok(())
    }

    fn ensure_nodes(self, nodes: usize) -> Result<(), LimitExceeded> {
        if nodes > self.limits.max_nodes.get() {
            Err(self.limit(Resource::Nodes))
        } else {
            Ok(())
        }
    }

    fn add_nodes(self, current: usize, additional: usize) -> Result<usize, LimitExceeded> {
        add_bounded(
            current,
            additional,
            self.limits.max_nodes.get(),
            self.limit(Resource::Nodes),
        )
    }

    fn add_output(self, current: usize, additional: usize) -> Result<usize, LimitExceeded> {
        add_bounded(
            current,
            additional,
            self.limits.max_output_bytes.get(),
            self.limit(Resource::OutputBytes),
        )
    }

    fn limit(self, resource: Resource) -> LimitExceeded {
        let limit = match resource {
            Resource::NestingDepth => self.limits.max_depth,
            Resource::Nodes => self.limits.max_nodes.get(),
            Resource::OutputBytes => self.limits.max_output_bytes.get(),
        };
        LimitExceeded::new(resource, limit)
    }
}

fn add_bounded(
    current: usize,
    additional: usize,
    limit: usize,
    error: LimitExceeded,
) -> Result<usize, LimitExceeded> {
    if current > limit || additional > limit - current {
        Err(error)
    } else {
        Ok(current + additional)
    }
}

fn allocate_string(bytes: usize) -> Result<String, AllocationFailure> {
    let mut output = String::new();
    output
        .try_reserve_exact(bytes)
        .map_err(|_| AllocationFailure)?;
    Ok(output)
}

fn render_integer(value: i64, buffer: &mut [u8; 20]) -> &str {
    let mut magnitude = value.unsigned_abs();
    let mut cursor = buffer.len();
    loop {
        cursor -= 1;
        buffer[cursor] = b'0' + (magnitude % 10) as u8;
        magnitude /= 10;
        if magnitude == 0 {
            break;
        }
    }
    if value.is_negative() {
        cursor -= 1;
        buffer[cursor] = b'-';
    }
    std::str::from_utf8(&buffer[cursor..]).expect("integer renderer emits ASCII")
}

fn encoded_string_len(value: &str, limit: usize) -> Option<usize> {
    let mut bytes = 2usize;
    if bytes > limit {
        return None;
    }
    for symbol in value.chars() {
        let additional = match symbol {
            '"' | '\\' | '\u{8}' | '\t' | '\n' | '\u{c}' | '\r' => 2,
            control if (control as u32) < 0x20 => 6,
            plain => plain.len_utf8(),
        };
        bytes = bytes.checked_add(additional)?;
        if bytes > limit {
            return None;
        }
    }
    Some(bytes)
}

fn write_json_string(value: &str, output: &mut String) {
    const HEX: &[u8; 16] = b"0123456789abcdef";

    output.push('"');
    for symbol in value.chars() {
        match symbol {
            '"' => output.push_str("\\\""),
            '\\' => output.push_str("\\\\"),
            '\u{8}' => output.push_str("\\b"),
            '\t' => output.push_str("\\t"),
            '\n' => output.push_str("\\n"),
            '\u{c}' => output.push_str("\\f"),
            '\r' => output.push_str("\\r"),
            control if (control as u32) < 0x20 => {
                let value = control as usize;
                output.push_str("\\u00");
                output.push(HEX[value >> 4] as char);
                output.push(HEX[value & 0xf] as char);
            }
            plain => output.push(plain),
        }
    }
    output.push('"');
}

fn utf16_cmp(left: &str, right: &str) -> std::cmp::Ordering {
    left.encode_utf16().cmp(right.encode_utf16())
}

#[cfg(test)]
mod tests;
