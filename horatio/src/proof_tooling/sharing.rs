use super::json::exact_fields;
use super::{Error, MAX_EXPANDED_PAYLOAD_BYTES, MAX_NODES, Result};
use crate::proof_tooling::ErrorCode;
use serde_json::{Map, Value};
use std::collections::{BTreeMap, BTreeSet};

/// Resolves Charon sharing after checking all definitions/references, cycles,
/// and independent expanded node/depth/payload budgets before materializing
/// owned payloads. Retained payload fields are not normalized.
pub fn resolve_sharing(value: &Value) -> Result<Value> {
    let mut pool = BTreeMap::new();
    let mut references = BTreeSet::new();
    // Keep one path rather than copying a potentially large key into every
    // pending child's diagnostic context before the expansion is checked.
    let mut path = "$".to_owned();
    let mut todo = vec![Scan::Value(value)];
    while let Some(task) = todo.pop() {
        let node = match task {
            Scan::Value(node) => node,
            Scan::Key(key, node) => {
                todo.push(Scan::Restore(path.len()));
                path.push('.');
                path.push_str(key);
                node
            }
            Scan::Index(index, node) => {
                todo.push(Scan::Restore(path.len()));
                path.push_str(&format!("[{index}]"));
                node
            }
            Scan::Restore(length) => {
                path.truncate(length);
                continue;
            }
        };
        match node {
            Value::Object(map) => {
                if let Some(definition) = map.get("HashConsedValue") {
                    if !exact_fields(node, &["HashConsedValue"]) {
                        return Err(Error::new(
                            ErrorCode::Fields,
                            &path,
                            "expected HashConsedValue wrapper",
                        ));
                    }
                    let parts =
                        definition
                            .as_array()
                            .filter(|v| v.len() == 2)
                            .ok_or_else(|| {
                                Error::new(ErrorCode::Shape, &path, "expected array of length 2")
                            })?;
                    let id = id(&parts[0], &path)?;
                    if pool.insert(id.clone(), &parts[1]).is_some() {
                        return Err(Error::new(ErrorCode::DuplicateSharingId, &path, id));
                    }
                }
                if let Some(reference) = map.get("Deduplicated") {
                    if !exact_fields(node, &["Deduplicated"]) {
                        return Err(Error::new(
                            ErrorCode::Fields,
                            &path,
                            "expected Deduplicated wrapper",
                        ));
                    }
                    references.insert(id(reference, &path)?);
                }
                todo.extend(map.iter().map(|(key, value)| Scan::Key(key, value)));
            }
            Value::Array(values) => todo.extend(
                values
                    .iter()
                    .enumerate()
                    .map(|(i, value)| Scan::Index(i, value)),
            ),
            _ => {}
        }
    }
    let mut missing = references
        .into_iter()
        .filter(|id| !pool.contains_key(id))
        .collect::<Vec<_>>();
    missing.sort_by(|a, b| a.len().cmp(&b.len()).then_with(|| a.cmp(b)));
    if !missing.is_empty() {
        return Err(Error::new(
            ErrorCode::MissingSharingReference,
            "$",
            format!(
                "[{}]",
                missing.into_iter().take(8).collect::<Vec<_>>().join(", ")
            ),
        ));
    }
    Resolver {
        pool,
        cache: BTreeMap::new(),
        active: BTreeSet::new(),
        arena: Vec::new(),
    }
    .resolve(value)
}

fn id(value: &Value, path: &str) -> Result<String> {
    let text = value
        .as_number()
        .map(ToString::to_string)
        .ok_or_else(|| Error::new(ErrorCode::Index, path, "expected natural number"))?;
    if !text.bytes().all(|byte| byte.is_ascii_digit()) {
        return Err(Error::new(
            ErrorCode::Index,
            path,
            "expected natural number",
        ));
    }
    Ok(text)
}

enum Scan<'a> {
    Value(&'a Value),
    Key(&'a str, &'a Value),
    Index(usize, &'a Value),
    Restore(usize),
}

struct Resolver<'a> {
    pool: BTreeMap<String, &'a Value>,
    cache: BTreeMap<String, usize>,
    active: BTreeSet<String>,
    arena: Vec<Entry<'a>>,
}

struct Entry<'a> {
    node: Node<'a>,
    nodes: usize,
    depth: usize,
    payload_bytes: usize,
}

enum Node<'a> {
    Scalar(&'a Value),
    Array(Vec<usize>),
    Object(Vec<(&'a str, usize)>),
}
enum Task<'a> {
    Value(&'a Value),
    Id(String),
    FinishId(String),
    Array(usize),
    Object(Vec<&'a str>),
}
enum Expand {
    Value(usize),
    Array(usize),
    Object(Vec<String>),
}

impl<'a> Resolver<'a> {
    fn resolve(mut self, value: &'a Value) -> Result<Value> {
        let mut tasks = vec![Task::Value(value)];
        let mut results = Vec::new();
        while let Some(task) = tasks.pop() {
            match task {
                Task::Value(value) => match value {
                    Value::Object(map) => {
                        if let Some(value) = map.get("HashConsedValue") {
                            tasks.push(Task::Id(id(&value[0], "$")?));
                        } else if let Some(value) = map.get("Deduplicated") {
                            tasks.push(Task::Id(id(value, "$")?));
                        } else {
                            tasks.push(Task::Object(map.keys().map(String::as_str).collect()));
                            tasks.extend(map.values().rev().map(Task::Value));
                        }
                    }
                    Value::Array(values) => {
                        tasks.push(Task::Array(values.len()));
                        tasks.extend(values.iter().rev().map(Task::Value));
                    }
                    scalar => {
                        let index = self.add(Node::Scalar(scalar))?;
                        results.push(index);
                    }
                },
                Task::Id(id) => {
                    if self.active.contains(&id) {
                        return Err(Error::new(ErrorCode::CyclicSharing, "$", id));
                    }
                    if let Some(index) = self.cache.get(&id) {
                        results.push(*index);
                    } else {
                        self.active.insert(id.clone());
                        tasks.push(Task::FinishId(id.clone()));
                        tasks.push(Task::Value(self.pool[&id]));
                    }
                }
                Task::FinishId(id) => {
                    let index = *results.last().ok_or_else(|| {
                        Error::new(ErrorCode::Internal, "$", "sharing result missing")
                    })?;
                    self.active.remove(&id);
                    self.cache.insert(id, index);
                }
                Task::Array(length) => {
                    let children = results.split_off(results.len() - length);
                    let index = self.add(Node::Array(children))?;
                    results.push(index);
                }
                Task::Object(keys) => {
                    let children = results.split_off(results.len() - keys.len());
                    let index = self.add(Node::Object(keys.into_iter().zip(children).collect()))?;
                    results.push(index);
                }
            }
        }
        let root = results
            .pop()
            .ok_or_else(|| Error::new(ErrorCode::Internal, "$", "sharing root missing"))?;
        let mut tasks = vec![Expand::Value(root)];
        let mut values = Vec::new();
        while let Some(task) = tasks.pop() {
            match task {
                // Every retained occurrence (including keys and numeric text)
                // has been charged to the root before any payload is cloned.
                Expand::Value(index) => match &self.arena[index].node {
                    Node::Scalar(value) => values.push((*value).clone()),
                    Node::Array(children) => {
                        tasks.push(Expand::Array(children.len()));
                        tasks.extend(children.iter().rev().copied().map(Expand::Value));
                    }
                    Node::Object(children) => {
                        tasks.push(Expand::Object(
                            children.iter().map(|(key, _)| (*key).to_owned()).collect(),
                        ));
                        tasks.extend(children.iter().rev().map(|(_, id)| Expand::Value(*id)));
                    }
                },
                Expand::Array(length) => {
                    let children = values.split_off(values.len() - length);
                    values.push(Value::Array(children));
                }
                Expand::Object(keys) => {
                    let children = values.split_off(values.len() - keys.len());
                    values.push(Value::Object(
                        keys.into_iter().zip(children).collect::<Map<_, _>>(),
                    ));
                }
            }
        }
        values
            .pop()
            .ok_or_else(|| Error::new(ErrorCode::Internal, "$", "sharing output missing"))
    }
    fn add(&mut self, node: Node<'a>) -> Result<usize> {
        let children = match &node {
            Node::Scalar(_) => Vec::new(),
            Node::Array(values) => values.clone(),
            Node::Object(values) => values.iter().map(|(_, id)| *id).collect(),
        };
        let size = children
            .iter()
            .try_fold(1usize, |total, id| total.checked_add(self.arena[*id].nodes))
            .unwrap_or(usize::MAX);
        if size > MAX_NODES {
            return Err(Error::new(
                ErrorCode::ResourceLimit,
                "$",
                "sharing expansion exceeds node bound",
            ));
        }
        let depth = children
            .iter()
            .map(|id| self.arena[*id].depth + 1)
            .max()
            .unwrap_or_default();
        // The expansion is still an Intuitif JSON value. Cache an arena rather
        // than recursively cloned prefix trees, then materialize only once.
        if depth > 384 {
            return Err(Error::new(
                ErrorCode::ResourceLimit,
                "$",
                "sharing expansion exceeds depth bound",
            ));
        }
        let own_payload = match &node {
            Node::Scalar(Value::String(text)) => text.len(),
            Node::Scalar(Value::Number(number)) => number.as_str().len(),
            Node::Scalar(_) | Node::Array(_) => 0,
            Node::Object(entries) => entries
                .iter()
                .try_fold(0, |total, (key, _)| add_payload_bytes(total, key.len()))?,
        };
        let payload_bytes = children
            .iter()
            .try_fold(add_payload_bytes(0, own_payload)?, |total, id| {
                add_payload_bytes(total, self.arena[*id].payload_bytes)
            })?;
        let index = self.arena.len();
        self.arena.push(Entry {
            node,
            nodes: size,
            depth,
            payload_bytes,
        });
        Ok(index)
    }
}

fn add_payload_bytes(total: usize, additional: usize) -> Result<usize> {
    total
        .checked_add(additional)
        .filter(|bytes| *bytes <= MAX_EXPANDED_PAYLOAD_BYTES)
        .ok_or_else(|| {
            Error::new(
                ErrorCode::ResourceLimit,
                "$",
                "sharing expansion exceeds payload byte bound",
            )
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn expanded_payload_arithmetic_checks_the_limit_and_overflow() {
        assert_eq!(
            add_payload_bytes(MAX_EXPANDED_PAYLOAD_BYTES - 1, 1).unwrap(),
            MAX_EXPANDED_PAYLOAD_BYTES
        );
        for (total, additional) in [
            (MAX_EXPANDED_PAYLOAD_BYTES, 1),
            (usize::MAX, 1),
            (1, usize::MAX),
        ] {
            let error = add_payload_bytes(total, additional).unwrap_err();
            assert_eq!(error.code, ErrorCode::ResourceLimit);
            assert_eq!(error.path, "$");
            assert_eq!(error.detail, "sharing expansion exceeds payload byte bound");
        }
    }

    #[test]
    fn expanded_payload_units_include_utf8_keys_strings_and_decimal_numbers() {
        let text = Value::String("é".to_owned());
        let number: Value = serde_json::from_str(&"9".repeat(4300)).unwrap();
        let mut resolver = Resolver {
            pool: BTreeMap::new(),
            cache: BTreeMap::new(),
            active: BTreeSet::new(),
            arena: Vec::new(),
        };
        let text = resolver.add(Node::Scalar(&text)).unwrap();
        let number = resolver.add(Node::Scalar(&number)).unwrap();
        let object = resolver
            .add(Node::Object(vec![("😀", text), ("n", number)]))
            .unwrap();
        assert_eq!(resolver.arena[object].payload_bytes, 4 + 2 + 1 + 4300);
        let array = resolver.add(Node::Array(vec![object, object])).unwrap();
        assert_eq!(resolver.arena[array].payload_bytes, 2 * (4 + 2 + 1 + 4300));
    }
}
