//! Bounded control topology for the admitted scalar body, before erasure.

use std::collections::{BTreeMap, BTreeSet};

use serde::Serialize;
use serde_json::Value;

use super::{APPEND, refused};
use crate::Refusal;

const MAX_STATEMENTS: usize = 256;
const MAX_BLOCK_DEPTH: usize = 32;

/// Source control cuts for one scalar invocation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub enum ScalarCut {
    /// Function entry, before initializing the cursor.
    Entry,
    /// Loop condition, including the source-length call.
    Guard,
    /// Source indexing and preparation of the push arguments.
    Read,
    /// The push call, with its arguments already prepared.
    Push,
    /// Push has returned; cleanup precedes checked cursor increment.
    Increment,
    /// The loop has ended; move the result and process remaining cleanup.
    Returning,
}

const CUTS: [(ScalarCut, &str); 6] = [
    (ScalarCut::Entry, "body/0"),
    (ScalarCut::Guard, "body/5/loop/0"),
    (ScalarCut::Read, "body/5/loop/10"),
    (ScalarCut::Push, "body/5/loop/23"),
    (ScalarCut::Increment, "body/5/loop/24"),
    (ScalarCut::Returning, "body/6"),
];

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
enum Exit {
    Return,
    UnwindResume,
    UndefinedBehavior,
    UnwindTerminate,
    CheckedArithmeticFailure,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
enum Endpoint {
    Cut(ScalarCut),
    Exit(Exit),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
enum Target {
    Statement(usize),
    Exit(Exit),
    Unterminated,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
enum EdgeKind {
    Next,
    EnterLoop,
    Break,
    Continue,
    True,
    False,
    Returned,
    Unwind,
    DropSkipped,
    CheckedSuccess,
    CheckedFailure,
    Exit,
}

#[derive(Clone, Debug, Serialize)]
struct Edge {
    kind: EdgeKind,
    target: Target,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
enum Operation {
    StorageLive,
    StorageDead,
    Borrowck,
    Nop,
    Assign,
    Loop,
    Break,
    Continue,
    Switch,
    Call,
    Drop,
    Return,
    UnwindResume,
    Abort,
}

impl Operation {
    fn parse(name: &str) -> Result<Self, Refusal> {
        Ok(match name {
            "StorageLive" => Self::StorageLive,
            "StorageDead" => Self::StorageDead,
            "Borrowck" => Self::Borrowck,
            "Nop" => Self::Nop,
            "Assign" => Self::Assign,
            "Loop" => Self::Loop,
            "Break" => Self::Break,
            "Continue" => Self::Continue,
            "Switch" => Self::Switch,
            "Call" => Self::Call,
            "Drop" => Self::Drop,
            "Return" => Self::Return,
            "UnwindResume" => Self::UnwindResume,
            "Abort" => Self::Abort,
            _ => return Err(refused("unsupported scalar control statement")),
        })
    }
}

#[derive(Clone, Debug, Serialize)]
struct Node {
    site: String,
    operation: Operation,
    edges: Vec<Edge>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
struct Bounds {
    min_statements: usize,
    max_statements: usize,
}

#[derive(Debug, Serialize)]
struct Outcome {
    endpoint: Endpoint,
    bounds: Bounds,
}

#[derive(Debug, Serialize)]
struct Region {
    cut: ScalarCut,
    entry: usize,
    outcomes: Vec<Outcome>,
}

/// Source-derived control coverage, constructed only after the full native audit.
///
/// Each region reaches another cut or a distinct recorded exit without a cycle.
/// Bounds count source statements, including borrow-checking markers. They do
/// not bound primitive execution, machine instructions, or cleanup costs.
/// Branch feasibility, operand validity, and native correspondence remain open.
/// Serialization is an inspection report, not an independently checked proof.
#[derive(Debug, Serialize)]
pub struct ScalarControl {
    schema: u8,
    function: u64,
    nodes: Vec<Node>,
    regions: Vec<Region>,
}

impl ScalarControl {
    /// Number of source statements, including all retained unwind subtrees.
    pub fn source_statements(&self) -> usize {
        self.nodes.len()
    }

    /// Longest source path before the next cut or recorded exit.
    pub fn max_statements(&self, cut: ScalarCut) -> usize {
        self.regions
            .iter()
            .find(|region| region.cut == cut)
            .into_iter()
            .flat_map(|region| &region.outcomes)
            .map(|outcome| outcome.bounds.max_statements)
            .max()
            .expect("every checked cut has an outcome")
    }
}

#[derive(Clone, Copy)]
struct LoopTargets {
    restart: Target,
    after: Target,
}

struct Builder {
    nodes: Vec<Option<Node>>,
}

impl Builder {
    fn finish(self) -> Result<Vec<Node>, Refusal> {
        self.nodes
            .into_iter()
            .collect::<Option<_>>()
            .ok_or_else(|| refused("unfinished scalar control node"))
    }

    fn block(
        &mut self,
        block: &Value,
        site: &str,
        after: Target,
        loops: &[LoopTargets],
        depth: usize,
    ) -> Result<Target, Refusal> {
        if depth > MAX_BLOCK_DEPTH {
            return Err(refused("scalar control block depth exceeded"));
        }
        let statements = block
            .get("statements")
            .and_then(Value::as_array)
            .ok_or_else(|| refused("invalid scalar control block"))?;
        if statements.len() > MAX_STATEMENTS - self.nodes.len() {
            return Err(refused("scalar control statement limit exceeded"));
        }
        let first = self.nodes.len();
        self.nodes.resize(first + statements.len(), None);
        for (index, statement) in statements.iter().enumerate() {
            let id = first + index;
            let next = if index + 1 < statements.len() {
                Target::Statement(id + 1)
            } else {
                after
            };
            let site = format!("{site}/{index}");
            let kind = statement
                .get("kind")
                .ok_or_else(|| refused("missing scalar statement kind"))?;
            let (name, value) = match kind {
                Value::String(name) => (name.as_str(), &Value::Null),
                Value::Object(map) if map.len() == 1 => {
                    let (name, value) = map.iter().next().expect("singleton kind");
                    (name.as_str(), value)
                }
                _ => return Err(refused("invalid scalar statement kind")),
            };
            let operation = Operation::parse(name)?;
            let edge = |kind, target| Edge { kind, target };
            let edges = match operation {
                Operation::StorageLive
                | Operation::StorageDead
                | Operation::Borrowck
                | Operation::Nop => {
                    vec![edge(EdgeKind::Next, next)]
                }
                Operation::Assign => {
                    let assignment = value
                        .as_array()
                        .filter(|parts| parts.len() == 2)
                        .ok_or_else(|| refused("invalid scalar assignment"))?;
                    match assignment[1].get("BinaryOp") {
                        Some(binary)
                            if binary.get(0) == Some(&serde_json::json!({"Add": "Panic"})) =>
                        {
                            vec![
                                edge(EdgeKind::CheckedSuccess, next),
                                edge(
                                    EdgeKind::CheckedFailure,
                                    Target::Exit(Exit::CheckedArithmeticFailure),
                                ),
                            ]
                        }
                        Some(binary) if binary.get(0) != Some(&Value::String("Lt".into())) => {
                            return Err(refused("unsupported scalar arithmetic control"));
                        }
                        _ => vec![edge(EdgeKind::Next, next)],
                    }
                }
                Operation::Loop => {
                    // An empty loop has no source cut and must not become fallthrough.
                    value
                        .get("statements")
                        .and_then(Value::as_array)
                        .filter(|body| !body.is_empty())
                        .ok_or_else(|| refused("empty scalar loop"))?;
                    let restart = Target::Statement(self.nodes.len());
                    let mut nested = loops.to_vec();
                    nested.push(LoopTargets {
                        restart,
                        after: next,
                    });
                    let entry =
                        self.block(value, &format!("{site}/loop"), restart, &nested, depth + 1)?;
                    vec![edge(EdgeKind::EnterLoop, entry)]
                }
                Operation::Break | Operation::Continue => {
                    let level = value
                        .as_u64()
                        .and_then(|level| usize::try_from(level).ok())
                        .ok_or_else(|| refused("invalid scalar loop target"))?;
                    let target = level
                        .checked_add(1)
                        .and_then(|level| loops.len().checked_sub(level))
                        .and_then(|index| loops.get(index))
                        .ok_or_else(|| refused("scalar loop target escapes its scope"))?;
                    if operation == Operation::Break {
                        vec![edge(EdgeKind::Break, target.after)]
                    } else {
                        vec![edge(EdgeKind::Continue, target.restart)]
                    }
                }
                Operation::Switch => {
                    let branches = value
                        .get("If")
                        .and_then(Value::as_array)
                        .filter(|branches| branches.len() == 3)
                        .ok_or_else(|| refused("unsupported scalar switch"))?;
                    let yes = self.block(
                        &branches[1],
                        &format!("{site}/then"),
                        next,
                        loops,
                        depth + 1,
                    )?;
                    let no = self.block(
                        &branches[2],
                        &format!("{site}/else"),
                        next,
                        loops,
                        depth + 1,
                    )?;
                    vec![edge(EdgeKind::True, yes), edge(EdgeKind::False, no)]
                }
                Operation::Call | Operation::Drop => {
                    let unwind = self.block(
                        value
                            .get("on_unwind")
                            .ok_or_else(|| refused("missing scalar unwind block"))?,
                        &format!("{site}/unwind"),
                        Target::Unterminated,
                        loops,
                        depth + 1,
                    )?;
                    let mut edges = vec![
                        edge(EdgeKind::Returned, next),
                        edge(EdgeKind::Unwind, unwind),
                    ];
                    if operation == Operation::Drop {
                        if value.get("kind").and_then(Value::as_str) != Some("Conditional") {
                            return Err(refused("unsupported scalar drop kind"));
                        }
                        edges.push(edge(EdgeKind::DropSkipped, next));
                    }
                    edges
                }
                Operation::Return => vec![edge(EdgeKind::Exit, Target::Exit(Exit::Return))],
                Operation::UnwindResume => {
                    vec![edge(EdgeKind::Exit, Target::Exit(Exit::UnwindResume))]
                }
                Operation::Abort => {
                    let exit = match value.as_str() {
                        Some("UndefinedBehavior") => Exit::UndefinedBehavior,
                        Some("UnwindTerminate") => Exit::UnwindTerminate,
                        _ => return Err(refused("unsupported scalar abort kind")),
                    };
                    vec![edge(EdgeKind::Exit, Target::Exit(exit))]
                }
            };
            self.nodes[id] = Some(Node {
                site,
                operation,
                edges,
            });
        }
        Ok(if statements.is_empty() {
            after
        } else {
            Target::Statement(first)
        })
    }
}

type Outcomes = BTreeMap<Endpoint, Bounds>;

fn reachable(nodes: &[Node], entry: Target) -> Result<BTreeSet<usize>, Refusal> {
    let mut reached = BTreeSet::new();
    let mut pending = vec![entry];
    while let Some(target) = pending.pop() {
        match target {
            Target::Unterminated => return Err(refused("unterminated scalar control path")),
            Target::Exit(_) => {}
            Target::Statement(id) => {
                let node = nodes
                    .get(id)
                    .ok_or_else(|| refused("dangling scalar control target"))?;
                if reached.insert(id) {
                    pending.extend(node.edges.iter().map(|edge| edge.target));
                }
            }
        }
    }
    Ok(reached)
}

fn paths(
    nodes: &[Node],
    cuts: &BTreeMap<usize, ScalarCut>,
    id: usize,
    active: &mut BTreeSet<usize>,
    cache: &mut BTreeMap<usize, Outcomes>,
    covered: &mut BTreeSet<usize>,
) -> Result<Outcomes, Refusal> {
    if let Some(outcomes) = cache.get(&id) {
        return Ok(outcomes.clone());
    }
    if !active.insert(id) {
        return Err(refused("scalar control cycle between cuts"));
    }
    let node = nodes
        .get(id)
        .ok_or_else(|| refused("dangling scalar control target"))?;
    covered.insert(id);
    if node.edges.is_empty() {
        return Err(refused("scalar control dead end"));
    }
    let mut outcomes = Outcomes::new();
    for edge in &node.edges {
        let tail = match edge.target {
            Target::Unterminated => return Err(refused("unterminated scalar control path")),
            Target::Exit(exit) => Outcomes::from([(
                Endpoint::Exit(exit),
                Bounds {
                    min_statements: 0,
                    max_statements: 0,
                },
            )]),
            Target::Statement(target) => match cuts.get(&target) {
                Some(cut) => Outcomes::from([(
                    Endpoint::Cut(*cut),
                    Bounds {
                        min_statements: 0,
                        max_statements: 0,
                    },
                )]),
                None => paths(nodes, cuts, target, active, cache, covered)?,
            },
        };
        for (endpoint, bounds) in tail {
            let extended = Bounds {
                min_statements: bounds.min_statements + 1,
                max_statements: bounds.max_statements + 1,
            };
            outcomes
                .entry(endpoint)
                .and_modify(|previous| {
                    previous.min_statements = previous.min_statements.min(extended.min_statements);
                    previous.max_statements = previous.max_statements.max(extended.max_statements);
                })
                .or_insert(extended);
        }
    }
    active.remove(&id);
    cache.insert(id, outcomes.clone());
    Ok(outcomes)
}

pub(super) fn scalar_control(projection: &Value) -> Result<ScalarControl, Refusal> {
    let body = projection
        .pointer(&format!("/fun_decls/{APPEND}/body/Structured/body"))
        .ok_or_else(|| refused("missing scalar control body"))?;
    let mut builder = Builder { nodes: Vec::new() };
    // Function fallthrough is not a return statement.
    let entry = builder.block(body, "body", Target::Unterminated, &[], 0)?;
    let nodes = builder.finish()?;
    if reachable(&nodes, entry)?.len() != nodes.len() {
        return Err(refused("scalar statements unreachable from entry"));
    }
    let mut cuts = BTreeMap::new();
    for (cut, site) in CUTS {
        let id = nodes
            .iter()
            .position(|node| node.site == site)
            .ok_or_else(|| refused("missing scalar control cut"))?;
        if cuts.insert(id, cut).is_some() {
            return Err(refused("overlapping scalar control cuts"));
        }
    }
    if entry != Target::Statement(0) || cuts.get(&0) != Some(&ScalarCut::Entry) {
        return Err(refused("scalar entry cut differs"));
    }
    let mut covered = BTreeSet::new();
    let mut regions = Vec::new();
    for (cut, _) in CUTS {
        let id = *cuts
            .iter()
            .find(|(_, found)| **found == cut)
            .expect("all cuts checked")
            .0;
        let outcomes = paths(
            &nodes,
            &cuts,
            id,
            &mut BTreeSet::new(),
            &mut BTreeMap::new(),
            &mut covered,
        )?;
        regions.push(Region {
            cut,
            entry: id,
            outcomes: outcomes
                .into_iter()
                .map(|(endpoint, bounds)| Outcome { endpoint, bounds })
                .collect(),
        });
    }
    if covered.len() != nodes.len() {
        return Err(refused("scalar statements outside cut coverage"));
    }
    Ok(ScalarControl {
        schema: 1,
        function: APPEND,
        nodes,
        regions,
    })
}

#[cfg(test)]
mod tests;
