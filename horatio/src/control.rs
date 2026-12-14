//! Lossless source blocks with explicit ULLBC terminator successors.
//!
//! This is an inspection boundary, not an effect interpretation. In particular,
//! a call edge says where a call returns, not whether it can return or block.

use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::{FunctionId, LlbcDocument, Refusal, parse_exact};

pub mod guards;
pub mod locks;
pub mod storage;

const MAX_BLOCKS: usize = 4096;
const MAX_STATEMENTS: usize = 65536;
const MAX_EDGES: usize = 65536;

/// Why a terminator can transfer to its target block.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum EdgeKind {
    /// Unconditional transfer.
    Goto,
    /// Boolean switch branch.
    If(bool),
    /// Integer switch literal, retained in Charon's encoding.
    Case(Value),
    /// Integer switch fallback.
    Otherwise,
    /// Normal successor of a call or destructor.
    Returned,
    /// An assertion succeeded.
    Asserted,
    /// A call, destructor, or assertion unwound.
    Unwind,
}

/// A validated block target in the containing control view.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Edge {
    kind: EdgeKind,
    target: usize,
}

impl Edge {
    /// Branch identity; this does not establish branch feasibility.
    pub fn kind(&self) -> &EdgeKind {
        &self.kind
    }

    /// Zero-based block index in the same function.
    pub const fn target(&self) -> usize {
        self.target
    }
}

/// One source block, including statements and terminator metadata without erasure.
#[derive(Debug, Serialize)]
pub struct Block {
    source: Value,
    edges: Vec<Edge>,
    callee: Option<u64>,
}

impl Block {
    /// Exact parsed source block. Shared type nodes resolve in `Control::document`.
    pub fn source(&self) -> &Value {
        &self.source
    }

    /// Syntactic terminator successors, including unwind targets.
    pub fn edges(&self) -> &[Edge] {
        &self.edges
    }

    /// Checked declaration-slot ID for a direct call or destructor.
    pub fn callee(&self) -> Option<FunctionId> {
        self.callee.map(FunctionId)
    }
}

/// Inspection of one precise-drop ULLBC body, coupled to its unchanged input.
///
/// Block zero is the source entry. All blocks are retained, including unreachable
/// blocks and cleanup. Statements, operands, places, types, and callees have no
/// semantic interpretation here. Serialization is a report whose identifiers and
/// shared nodes require the original document; it is not a standalone certificate.
#[derive(Debug, Serialize)]
pub struct Control<'a> {
    #[serde(skip)]
    input: LlbcDocument<'a>,
    profile: &'static str,
    subject: u64,
    blocks: Vec<Block>,
}

impl<'a> Control<'a> {
    /// Exact bytes supplying declaration identities and shared type nodes.
    pub const fn document(&self) -> LlbcDocument<'a> {
        self.input
    }

    /// Selected source declaration in the same document.
    pub const fn subject(&self) -> FunctionId {
        FunctionId(self.subject)
    }

    /// Complete source block sequence, preserving its original indices.
    pub fn blocks(&self) -> &[Block] {
        &self.blocks
    }
}

// Only control-bearing fields are decoded. Payloads remain exact source values.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
enum Terminator {
    Goto {
        target: usize,
    },
    Switch {
        discr: Value,
        targets: Switch,
    },
    Call {
        call: Call,
        target: usize,
        on_unwind: usize,
    },
    Drop {
        kind: String,
        place: Value,
        fn_ptr: Pointer,
        target: usize,
        on_unwind: usize,
    },
    Assert {
        assert: Value,
        target: usize,
        on_unwind: usize,
    },
    Abort(Value),
    Return,
    UnwindResume,
}

#[derive(Deserialize)]
enum Switch {
    If(usize, usize),
    SwitchInt(Value, Vec<(Value, usize)>, usize),
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Call {
    func: Callee,
    args: Vec<Value>,
    dest: Value,
}

#[derive(Deserialize)]
enum Callee {
    Regular(Pointer),
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Pointer {
    kind: PointerKind,
    generics: Value,
}

#[derive(Deserialize)]
enum PointerKind {
    Fun(Direct),
}

#[derive(Deserialize)]
enum Direct {
    Regular(u64),
}

fn refused(reason: &'static str) -> Refusal {
    Refusal::Control(reason)
}

fn direct(pointer: Pointer, functions: &[Value]) -> Result<u64, Refusal> {
    let Pointer {
        kind: PointerKind::Fun(Direct::Regular(id)),
        generics,
    } = pointer;
    if !generics.is_object()
        || usize::try_from(id)
            .ok()
            .and_then(|id| functions.get(id))
            .is_none_or(|function| !function.is_object())
    {
        return Err(refused("invalid direct callee or generic arguments"));
    }
    Ok(id)
}

fn transfer(value: Value, functions: &[Value]) -> Result<(Vec<Edge>, Option<u64>), Refusal> {
    let terminator: Terminator = serde_json::from_value(value)
        .map_err(|_| refused("unsupported or malformed terminator"))?;
    let edge = |kind, target| Edge { kind, target };
    let returned = |target, on_unwind| {
        vec![
            edge(EdgeKind::Returned, target),
            edge(EdgeKind::Unwind, on_unwind),
        ]
    };
    let mut callee = None;
    let edges = match terminator {
        Terminator::Goto { target } => vec![edge(EdgeKind::Goto, target)],
        Terminator::Switch { discr, targets } => {
            if !discr.is_object() {
                return Err(refused("missing switch operand"));
            }
            match targets {
                Switch::If(yes, no) => {
                    vec![edge(EdgeKind::If(true), yes), edge(EdgeKind::If(false), no)]
                }
                Switch::SwitchInt(ty, cases, otherwise) => {
                    if !ty.is_object() {
                        return Err(refused("missing switch type"));
                    }
                    let mut edges: Vec<_> = cases
                        .into_iter()
                        .map(|(case, target)| edge(EdgeKind::Case(case), target))
                        .collect();
                    edges.push(edge(EdgeKind::Otherwise, otherwise));
                    edges
                }
            }
        }
        Terminator::Call {
            call,
            target,
            on_unwind,
        } => {
            let Call {
                func: Callee::Regular(pointer),
                args,
                dest,
            } = call;
            if !dest.is_object() || args.iter().any(|arg| !arg.is_object()) {
                return Err(refused("missing call operands"));
            }
            callee = Some(direct(pointer, functions)?);
            returned(target, on_unwind)
        }
        Terminator::Drop {
            kind,
            place,
            fn_ptr,
            target,
            on_unwind,
        } => {
            if kind != "Precise" || !place.is_object() {
                return Err(refused("expected a precise drop and its place"));
            }
            callee = Some(direct(fn_ptr, functions)?);
            returned(target, on_unwind)
        }
        Terminator::Assert {
            assert,
            target,
            on_unwind,
        } => {
            if !assert.is_object() {
                return Err(refused("missing assertion"));
            }
            vec![
                edge(EdgeKind::Asserted, target),
                edge(EdgeKind::Unwind, on_unwind),
            ]
        }
        Terminator::Abort(reason) => {
            if reason.is_null() {
                return Err(refused("missing abort reason"));
            }
            vec![]
        }
        Terminator::Return | Terminator::UnwindResume => vec![],
    };
    Ok((edges, callee))
}

/// Reads one local function's terminator graph without rewriting its program.
///
/// The admitted schema is Charon 0.1.232 with precise drops. Calls and destructors
/// must name concrete declarations. Indirect calls, inline assembly, structured
/// bodies, missing successors, and conditional drops are refused. Opaque direct
/// callees remain visible; they are not treated as pure or nonblocking.
///
/// # Errors
/// Refuses unsupported control, invalid declaration/block references, or resource
/// bounds. This validates control structure only, not general ULLBC well-typedness.
pub fn inspect<'a>(input: LlbcDocument<'a>, path: &[&str]) -> Result<Control<'a>, Refusal> {
    if path.is_empty() || path.len() > 128 || path.iter().any(|p| p.is_empty() || p.len() > 1024) {
        return Err(refused("invalid source path"));
    }
    let document = parse_exact(input.as_str())?;
    if document.get("charon_version") != Some(&json!("0.1.232"))
        || document.get("has_errors") != Some(&json!(false))
        || document.pointer("/translated/options/ullbc") != Some(&json!(true))
        || document.pointer("/translated/options/precise_drops") != Some(&json!(true))
    {
        return Err(refused("expected error-free pinned precise-drop ULLBC"));
    }
    let functions = document
        .pointer("/translated/fun_decls")
        .and_then(Value::as_array)
        .ok_or_else(|| refused("missing function declarations"))?;
    let name = json!(
        path.iter()
            .map(|p| json!({"Ident":[p,0]}))
            .collect::<Vec<_>>()
    );
    let mut selected = None;
    for (id, function) in functions.iter().enumerate() {
        if function.is_null() {
            continue;
        }
        if function.get("def_id").and_then(Value::as_u64) != Some(id as u64) {
            return Err(refused("function identifier differs from its slot"));
        }
        if function.pointer("/item_meta/name") == Some(&name) && selected.replace(id).is_some() {
            return Err(refused("ambiguous source path"));
        }
    }
    let subject = selected.ok_or_else(|| refused("missing source function"))?;
    let function = &functions[subject];
    if function.pointer("/item_meta/is_local") != Some(&json!(true)) {
        return Err(refused("source function is not local"));
    }
    let source = function
        .pointer("/body/Unstructured/body")
        .and_then(Value::as_array)
        .ok_or_else(|| refused("missing unstructured body"))?;
    if source.is_empty() || source.len() > MAX_BLOCKS {
        return Err(refused("block bound exceeded"));
    }
    let mut statements = 0;
    let mut edges_count = 0;
    let mut blocks = Vec::with_capacity(source.len());
    for block in source {
        let entries = block
            .get("statements")
            .and_then(Value::as_array)
            .ok_or_else(|| refused("missing source statements"))?;
        statements += entries.len();
        if statements > MAX_STATEMENTS {
            return Err(refused("statement bound exceeded"));
        }
        let kind = block
            .pointer("/terminator/kind")
            .ok_or_else(|| refused("missing terminator"))?;
        let (edges, callee) = transfer(kind.clone(), functions)?;
        edges_count += edges.len();
        if edges_count > MAX_EDGES {
            return Err(refused("edge bound exceeded"));
        }
        if edges.iter().any(|edge| edge.target >= source.len()) {
            return Err(refused("dangling block target"));
        }
        blocks.push(Block {
            source: block.clone(),
            edges,
            callee,
        });
    }
    Ok(Control {
        input,
        profile: "precise-ullbc-control-v1",
        subject: subject as u64,
        blocks,
    })
}
