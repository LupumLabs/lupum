use super::{Error, Result};
use crate::proof_tooling::ErrorCode;
use crate::proof_tooling::{JsonFormat, MAX_BYTES, encode_json};
use serde_json::{Map, Value, json};
use std::{cell::Cell, io::Write, rc::Rc};

// The actual pinned capture is checked against both allowances in core tests.
// Tokens include object keys as well as JSON value/container occurrences.
pub(super) const PROJECTED_BYTES: usize = 4 * MAX_BYTES;
pub(super) const PROJECTED_NODES: usize = 16 * crate::proof_tooling::MAX_NODES;

#[cfg(test)]
pub(super) fn projection_stream_metrics(bytes: &[u8], chunk: usize) -> (usize, usize) {
    let mut counter = ProjectionCounter {
        bytes: 0,
        remaining: usize::MAX,
        nodes: 0,
        remaining_nodes: usize::MAX,
        exhausted: false,
        node_exhausted: false,
        string: false,
        escape: false,
        scalar: false,
    };
    for part in bytes.chunks(chunk) {
        counter.write_all(part).unwrap();
    }
    (counter.bytes, counter.nodes)
}

struct ProjectionCounter {
    bytes: usize,
    remaining: usize,
    nodes: usize,
    remaining_nodes: usize,
    exhausted: bool,
    node_exhausted: bool,
    string: bool,
    escape: bool,
    scalar: bool,
}
impl Write for ProjectionCounter {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.bytes = match self
            .bytes
            .checked_add(bytes.len())
            .filter(|n| *n <= self.remaining)
        {
            Some(n) => n,
            None => {
                self.exhausted = true;
                return Err(std::io::Error::other("projection byte bound"));
            }
        };
        // The serializer emits compact valid JSON. Count token starts
        // in its stream, including keys, without copying or retaining
        // the data. Quoting/escape state survives write boundaries.
        for byte in bytes {
            if self.string {
                if self.escape {
                    self.escape = false;
                } else if *byte == b'\\' {
                    self.escape = true;
                } else if *byte == b'"' {
                    self.string = false;
                }
            } else {
                let node = match byte {
                    b'"' => {
                        self.string = true;
                        self.scalar = false;
                        true
                    }
                    b'[' | b'{' => {
                        self.scalar = false;
                        true
                    }
                    b']' | b'}' | b',' | b':' => {
                        self.scalar = false;
                        false
                    }
                    _ => {
                        let start = !self.scalar;
                        self.scalar = true;
                        start
                    }
                };
                if node {
                    self.nodes = match self
                        .nodes
                        .checked_add(1)
                        .filter(|n| *n <= self.remaining_nodes)
                    {
                        Some(n) => n,
                        None => {
                            self.node_exhausted = true;
                            return Err(std::io::Error::other("projection node bound"));
                        }
                    };
                }
            }
        }
        Ok(bytes.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// One monotonic ledger for owned JSON construction during a projection,
/// including temporary copies. Compact encoded bytes charge keys, strings,
/// decimal numbers and every container/scalar occurrence. This is a logical
/// payload/work bound, not an estimate of allocator overhead or peak RSS.
#[derive(Clone)]
pub(super) struct ProjectionBudget {
    used: Rc<Cell<usize>>,
    nodes: Rc<Cell<usize>>,
    limit: usize,
    node_limit: usize,
}

impl ProjectionBudget {
    pub fn new(limit: usize) -> Self {
        Self::with_limits(limit, PROJECTED_NODES)
    }
    pub fn with_limits(limit: usize, node_limit: usize) -> Self {
        Self {
            used: Rc::new(Cell::new(0)),
            nodes: Rc::new(Cell::new(0)),
            limit,
            node_limit,
        }
    }
    pub fn nodes(&self, count: usize) -> Result<()> {
        let nodes = self
            .nodes
            .get()
            .checked_add(count)
            .filter(|n| *n <= self.node_limit)
            .ok_or_else(|| {
                Error::new(
                    ErrorCode::ResourceLimit,
                    "projection",
                    "projected JSON construction exceeds node bound",
                )
            })?;
        self.nodes.set(nodes);
        Ok(())
    }
    pub fn container(&self) -> Result<()> {
        self.nodes(1)?;
        self.charge(2)
    }
    pub fn charge(&self, bytes: usize) -> Result<()> {
        let used = self
            .used
            .get()
            .checked_add(bytes)
            .filter(|n| *n <= self.limit)
            .ok_or_else(Self::exhausted)?;
        self.used.set(used);
        Ok(())
    }
    fn exhausted() -> Error {
        Error::new(
            ErrorCode::ResourceLimit,
            "projection",
            "projected JSON construction exceeds byte bound",
        )
    }
    pub fn reserve<T: serde::Serialize + ?Sized>(&self, value: &T) -> Result<()> {
        let mut counter = ProjectionCounter {
            bytes: 0,
            remaining: self.limit - self.used.get(),
            nodes: 0,
            remaining_nodes: self.node_limit - self.nodes.get(),
            exhausted: false,
            node_exhausted: false,
            string: false,
            escape: false,
            scalar: false,
        };
        if let Err(error) = serde_json::to_writer(&mut counter, value) {
            return Err(if counter.node_exhausted {
                Error::new(
                    ErrorCode::ResourceLimit,
                    "projection",
                    "projected JSON construction exceeds node bound",
                )
            } else if counter.exhausted {
                Self::exhausted()
            } else {
                Error::new(ErrorCode::MalformedSyntax, "projection", error.to_string())
            });
        }
        self.nodes(counter.nodes)?;
        self.charge(counter.bytes)
    }
    pub fn copy<T: serde::Serialize + ?Sized>(&self, value: &T) -> Result<Value> {
        // Size the borrowed serialization before serde can clone any payload.
        self.reserve(value)?;
        serde_json::to_value(value).map_err(|error| {
            Error::new(ErrorCode::MalformedSyntax, "projection", error.to_string())
        })
    }
    pub fn canonical(&self, value: &Value) -> Result<String> {
        self.reserve(value)?;
        canonical(value)
    }
    pub fn array(&self, values: Vec<Value>) -> Result<Value> {
        self.container()?;
        self.charge(values.len().saturating_sub(1))?;
        Ok(Value::Array(values))
    }
    #[cfg(test)]
    pub fn used(&self) -> usize {
        self.used.get()
    }
    #[cfg(test)]
    pub fn used_nodes(&self) -> usize {
        self.nodes.get()
    }
}

// Projection constructors move their assembled children. Interpolated values
// are sized before copying, unlike json!, whose to_value copies immediately.
// Only literal keys and the JSON forms used by this finite projection belong
// here; this is not an input parser or an alternative serialization format.
macro_rules! projected {
    (@object $b:ident, $map:ident,) => {};
    (@object $b:ident, $map:ident, $key:literal : @move $value:expr $(, $($rest:tt)*)?) => {
        $b.reserve($key)?; $b.charge(2)?;
        $map.insert($key.to_owned(), $value);
        projected!(@object $b, $map, $($($rest)*)?);
    };
    (@object $b:ident, $map:ident, $key:literal : @array $value:expr $(, $($rest:tt)*)?) => {
        $b.reserve($key)?; $b.charge(2)?;
        $map.insert($key.to_owned(), $b.array($value)?);
        projected!(@object $b, $map, $($($rest)*)?);
    };
    (@object $b:ident, $map:ident, $key:literal : null $($rest:tt)*) => {
        projected!(@object $b, $map, $key : (serde_json::Value::Null) $($rest)*);
    };
    (@object $b:ident, $map:ident, $key:literal : {$($value:tt)*} $(, $($rest:tt)*)?) => {
        $b.reserve($key)?; $b.charge(2)?;
        $map.insert($key.to_owned(), projected!($b, {$($value)*}));
        projected!(@object $b, $map, $($($rest)*)?);
    };
    (@object $b:ident, $map:ident, $key:literal : [$($value:tt)*] $(, $($rest:tt)*)?) => {
        $b.reserve($key)?; $b.charge(2)?;
        $map.insert($key.to_owned(), projected!($b, [$($value)*]));
        projected!(@object $b, $map, $($($rest)*)?);
    };
    (@object $b:ident, $map:ident, $key:literal : $value:expr $(, $($rest:tt)*)?) => {
        $b.reserve($key)?; $b.charge(2)?;
        $map.insert($key.to_owned(), $b.copy(&$value)?);
        projected!(@object $b, $map, $($($rest)*)?);
    };
    (@array $b:ident, $values:ident,) => {};
    (@array $b:ident, $values:ident, @move $value:expr $(, $($rest:tt)*)?) => {
        $b.charge(1)?; $values.push($value);
        projected!(@array $b, $values, $($($rest)*)?);
    };
    (@array $b:ident, $values:ident, null $($rest:tt)*) => {
        projected!(@array $b, $values, (serde_json::Value::Null) $($rest)*);
    };
    (@array $b:ident, $values:ident, {$($value:tt)*} $(, $($rest:tt)*)?) => {
        $b.charge(1)?; $values.push(projected!($b, {$($value)*}));
        projected!(@array $b, $values, $($($rest)*)?);
    };
    (@array $b:ident, $values:ident, [$($value:tt)*] $(, $($rest:tt)*)?) => {
        $b.charge(1)?; $values.push(projected!($b, [$($value)*]));
        projected!(@array $b, $values, $($($rest)*)?);
    };
    (@array $b:ident, $values:ident, $value:expr $(, $($rest:tt)*)?) => {
        $b.charge(1)?; $values.push($b.copy(&$value)?);
        projected!(@array $b, $values, $($($rest)*)?);
    };
    ($budget:expr, {$($values:tt)*}) => { (|| -> Result<serde_json::Value> {
        let budget = $budget.clone(); budget.container()?;
        #[allow(unused_mut)] let mut object = serde_json::Map::new();
        projected!(@object budget, object, $($values)*);
        Ok(serde_json::Value::Object(object))
    })()? };
    ($budget:expr, [$($values:tt)*]) => { (|| -> Result<serde_json::Value> {
        let budget = $budget.clone(); budget.container()?;
        #[allow(unused_mut, clippy::vec_init_then_push)] let mut array = Vec::new();
        projected!(@array budget, array, $($values)*);
        Ok(serde_json::Value::Array(array))
    })()? };
    ($budget:expr, $value:expr) => { $budget.copy(&$value)? };
}
pub(super) use projected;

pub(super) fn ecma_line_starts(source: &str) -> impl Iterator<Item = usize> + '_ {
    std::iter::once(0).chain(
        source
            .char_indices()
            .filter(|(_, c)| matches!(c, '\n' | '\r' | '\u{2028}' | '\u{2029}'))
            .map(|(offset, c)| offset + c.len_utf8()),
    )
}

pub(super) fn need(ok: bool, code: ErrorCode, path: &str, detail: impl Into<String>) -> Result<()> {
    if ok {
        Ok(())
    } else {
        Err(Error::new(code, path, detail))
    }
}
pub(super) fn exact(value: &Value, fields: &[&str]) -> bool {
    value.as_object().is_some_and(|map| {
        map.len() == fields.len() && fields.iter().all(|field| map.contains_key(*field))
    })
}
pub(super) fn object<'a>(
    value: &'a Value,
    fields: &[&str],
    path: &str,
) -> Result<&'a Map<String, Value>> {
    need(
        exact(value, fields),
        ErrorCode::Fields,
        path,
        format!("expected fields {}", fields.join(",")),
    )?;
    Ok(value.as_object().expect("checked object"))
}
pub(super) fn array<'a>(
    value: &'a Value,
    len: Option<usize>,
    path: &str,
) -> Result<&'a Vec<Value>> {
    let result = value
        .as_array()
        .filter(|v| len.is_none_or(|n| v.len() == n));
    result.ok_or_else(|| {
        Error::new(
            ErrorCode::Shape,
            path,
            len.map_or_else(
                || "expected array".to_owned(),
                |n| format!("expected array of length {n}"),
            ),
        )
    })
}
pub(super) fn variant<'a>(value: &'a Value, path: &str) -> Result<(&'a str, &'a Value)> {
    let map = value
        .as_object()
        .filter(|map| map.len() == 1)
        .ok_or_else(|| Error::new(ErrorCode::Tag, path, "expected a single variant tag"))?;
    Ok(map
        .iter()
        .next()
        .map(|(k, v)| (k.as_str(), v))
        .expect("one field"))
}
pub(super) fn u64_index(value: &Value, path: &str) -> Result<u64> {
    value
        .as_u64()
        .ok_or_else(|| Error::new(ErrorCode::Index, path, "expected natural number"))
}
pub(super) fn natural_value(value: &Value, path: &str) -> Result<super::DeclarationId> {
    super::DeclarationId::parse(value, path)
}
pub(super) fn membership_index(value: &Value, path: &str) -> Result<Option<usize>> {
    natural_value(value, path)?;
    Ok(value.as_u64().and_then(|v| usize::try_from(v).ok()))
}
pub(super) fn canonical(value: &Value) -> Result<String> {
    String::from_utf8(encode_json(value, JsonFormat::CanonicalSorted, MAX_BYTES)?)
        .map_err(|_| Error::new(ErrorCode::Unicode, "$", "invalid encoded scalar"))
}
pub(super) fn without(value: &Value, omitted: &[&str]) -> Value {
    Value::Object(
        value
            .as_object()
            .map(|m| {
                m.iter()
                    .filter(|(key, _)| !omitted.contains(&key.as_str()))
                    .map(|(k, v)| (k.clone(), v.clone()))
                    .collect()
            })
            .unwrap_or_default(),
    )
}
pub(super) fn empty_args(regions: usize) -> Value {
    json!({"regions":vec!["Erased";regions],"types":[],"const_generics":[],"trait_refs":[]})
}
pub(super) fn unit() -> Value {
    json!({"Adt":{"id":"Tuple","generics":empty_args(0)}})
}
pub(super) fn usize_ty() -> Value {
    json!({"Literal":{"UInt":"Usize"}})
}
pub(super) fn bool_ty() -> Value {
    json!({"Literal":"Bool"})
}
pub(super) fn name(meta: &Value) -> String {
    meta["name"]
        .as_array()
        .map(|parts| {
            parts
                .iter()
                .map(|p| p["Ident"][0].as_str().unwrap_or("{impl}"))
                .collect::<Vec<_>>()
                .join("::")
        })
        .unwrap_or_default()
}
pub(super) fn erase_regions(value: &Value, budget: &ProjectionBudget) -> Result<Value> {
    budget.container()?;
    match value {
        Value::Object(map) => {
            if exact(value, &["Body"]) || (exact(value, &["Var"]) && value["Var"].is_object()) {
                return budget.copy("Erased");
            }
            Ok(Value::Object(
                map.iter()
                    .map(|(key, value)| {
                        budget.reserve(key)?;
                        budget.charge(2)?;
                        Ok((
                            key.clone(),
                            if key == "regions" {
                                budget.container()?;
                                let count = value.as_array().map_or(0, Vec::len);
                                budget.nodes(count)?;
                                budget.charge(
                                    count
                                        .checked_mul(9)
                                        .ok_or_else(ProjectionBudget::exhausted)?,
                                )?;
                                Value::Array(
                                    value
                                        .as_array()
                                        .map(|v| v.iter().map(|_| json!("Erased")).collect())
                                        .unwrap_or_default(),
                                )
                            } else {
                                erase_regions(value, budget)?
                            },
                        ))
                    })
                    .collect::<Result<_>>()?,
            ))
        }
        Value::Array(values) => {
            budget.charge(values.len().saturating_sub(1))?;
            values
                .iter()
                .map(|v| erase_regions(v, budget))
                .collect::<Result<_>>()
                .map(Value::Array)
        }
        value => budget.copy(value),
    }
}
#[cfg(test)]
pub(super) fn substitute(value: &Value, args: &Value) -> Result<Value> {
    substitute_with_budget(value, args, &ProjectionBudget::new(MAX_BYTES))
}
pub(super) fn substitute_with_budget(
    value: &Value,
    args: &Value,
    budget: &ProjectionBudget,
) -> Result<Value> {
    if let Some(map) = value.as_object() {
        let selected = if exact(value, &["TypeVar"]) {
            Some((&value["TypeVar"], "types", ErrorCode::UninstantiatedType))
        } else if exact(value, &["kind", "ty"]) && value["kind"].get("Var").is_some() {
            Some((
                &value["kind"]["Var"],
                "const_generics",
                ErrorCode::UninstantiatedConst,
            ))
        } else if exact(value, &["kind", "trait_decl_ref"]) && value["kind"].get("Clause").is_some()
        {
            Some((
                &value["kind"]["Clause"],
                "trait_refs",
                ErrorCode::UninstantiatedTrait,
            ))
        } else {
            None
        };
        if let Some((variable, category, code)) = selected {
            let context = match category {
                "const_generics" => "const substitution",
                "trait_refs" => "trait substitution",
                _ => "type substitution",
            };
            let (tag, index) = variant(variable, context)?;
            let index = membership_index(index, context)?;
            need(
                tag == "Free"
                    && args[category]
                        .as_array()
                        .is_some_and(|v| index.is_some_and(|i| i < v.len())),
                code,
                context,
                canonical(value)?,
            )?;
            return budget.copy(&args[category][index.expect("checked membership")]);
        }
        budget.container()?;
        return map
            .iter()
            .map(|(key, value)| {
                budget.reserve(key)?;
                budget.charge(2)?;
                Ok((key.clone(), substitute_with_budget(value, args, budget)?))
            })
            .collect::<Result<Map<_, _>>>()
            .map(Value::Object);
    }
    if let Some(values) = value.as_array() {
        budget.container()?;
        return values
            .iter()
            .map(|v| {
                budget.charge(1)?;
                substitute_with_budget(v, args, budget)
            })
            .collect::<Result<Vec<_>>>()
            .map(Value::Array);
    }
    budget.copy(value)
}

#[cfg(test)]
pub(super) fn unbind(value: &Value) -> Result<Value> {
    unbind_with_budget(value, &ProjectionBudget::new(MAX_BYTES))
}
pub(super) fn unbind_with_budget(value: &Value, budget: &ProjectionBudget) -> Result<Value> {
    if let Some(map) = value.as_object() {
        if exact(value, &["Bound"]) {
            let parts = array(&value["Bound"], Some(2), "receiver binder")?;
            natural_value(&parts[0], "receiver binder")?;
            natural_value(&parts[1], "receiver binder")?;
            need(
                parts[0] == json!(0),
                ErrorCode::ReceiverBinder,
                "receiver binder",
                "nested bound receiver unsupported",
            )?;
            return Ok(projected!(budget, {"Free":parts[1]}));
        }
        budget.container()?;
        return map
            .iter()
            .map(|(k, v)| {
                budget.reserve(k)?;
                budget.charge(2)?;
                Ok((k.clone(), unbind_with_budget(v, budget)?))
            })
            .collect::<Result<Map<_, _>>>()
            .map(Value::Object);
    }
    if let Some(values) = value.as_array() {
        budget.container()?;
        return values
            .iter()
            .map(|v| {
                budget.charge(1)?;
                unbind_with_budget(v, budget)
            })
            .collect::<Result<Vec<_>>>()
            .map(Value::Array);
    }
    budget.copy(value)
}
