//! Source-selected ordinary commit moves and its exact preparation/return caller.
//!
//! This profile decodes typed operand origins before functional erasure. It does
//! not interpret native Vec operations, Heap preparation or compiled execution.

use std::collections::{BTreeMap, BTreeSet};

use serde::Serialize;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

use super::{Graph, refused};
use crate::{LlbcDocument, Refusal, parse_exact};

const BINDINGS: &str = include_str!("commit/bindings.json");
const SELECTED: &str = include_str!("commit/fixtures/selected.json");
const FORMAT: &str = "prepared-commit-source/v1";
const MAX_STATEMENTS: usize = 2048;
const MAX_BRANCH_DEPTH: usize = 32;
const MAX_OUTPUT_BYTES: usize = 4 * 1024 * 1024;

/// Complete source files bound to the two actual bodies and their field types.
pub const SOURCE_PATHS: &[&str] = &[
    "affectio/src/lib.rs",
    "affectio/src/desc.rs",
    "affectio/src/desc/prepared.rs",
    "vave/src/lib.rs",
    "vave/src/continuation.rs",
    "vave/src/continuation/protected.rs",
];

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
enum Origin {
    StoreLeases,
    StoreResources,
    StoreTrace,
    RenewedKey,
    RenewedLease,
    Renewed,
    CandidateState,
    CandidateTrace,
    CandidateOutcome,
    CandidateResource,
    DisplacedState,
    DisplacedTrace,
}

impl Origin {
    fn lean(self) -> &'static str {
        match self {
            Self::StoreLeases => ".storeLeases",
            Self::StoreResources => ".storeResources",
            Self::StoreTrace => ".storeTrace",
            Self::RenewedKey => ".renewedKey",
            Self::RenewedLease => ".renewedLease",
            Self::Renewed => ".renewed",
            Self::CandidateState => ".candidateState",
            Self::CandidateTrace => ".candidateTrace",
            Self::CandidateOutcome => ".candidateOutcome",
            Self::CandidateResource => ".candidateResource",
            Self::DisplacedState => ".displacedState",
            Self::DisplacedTrace => ".displacedTrace",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "operation", rename_all = "camelCase")]
enum Operation {
    LeaseWrite {
        table: Origin,
        key: Origin,
        value: Origin,
    },
    StateReplace {
        table: Origin,
        key: Origin,
        incoming: Origin,
        displaced: Origin,
    },
    TraceReplace {
        previous: Origin,
        incoming: Origin,
        displaced: Origin,
    },
}

impl Operation {
    fn lean(&self) -> String {
        match self {
            Self::LeaseWrite { table, key, value } => format!(
                ".leaseWrite {} {} {}",
                table.lean(),
                key.lean(),
                value.lean()
            ),
            Self::StateReplace {
                table,
                key,
                incoming,
                displaced,
            } => format!(
                ".stateReplace {} {} {} {}",
                table.lean(),
                key.lean(),
                incoming.lean(),
                displaced.lean()
            ),
            Self::TraceReplace {
                previous,
                incoming,
                displaced,
            } => format!(
                ".traceReplace {} {} {}",
                previous.lean(),
                incoming.lean(),
                displaced.lean()
            ),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
struct ReceiptArm {
    outcome: Origin,
    owner: Option<Origin>,
    retired_state: Origin,
    retired_trace: Origin,
}

impl ReceiptArm {
    fn lean(&self) -> String {
        let owner = self
            .owner
            .map_or_else(|| "none".into(), |value| format!("some {}", value.lean()));
        format!(
            "⟨{}, {owner}, {}, {}⟩",
            self.outcome.lean(),
            self.retired_state.lean(),
            self.retired_trace.lean()
        )
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
struct Program {
    operations: Vec<Operation>,
    resource_guard: Origin,
    some_resource: ReceiptArm,
    no_resource: ReceiptArm,
}

impl Program {
    fn lean(&self) -> String {
        format!(
            "{{ operations := [{}]\n    resourceGuard := {}\n    someResource := {}\n    noResource := {} }}",
            self.operations
                .iter()
                .map(Operation::lean)
                .collect::<Vec<_>>()
                .join(",\n      "),
            self.resource_guard.lean(),
            self.some_resource.lean(),
            self.no_resource.lean()
        )
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
enum CallerOrigin {
    Store,
    SourceProgram,
    Owner,
    EmptyEnvironment,
    Limits,
    PreparedSuccess,
    PrepareError,
    CommittedReceipt,
}

impl CallerOrigin {
    fn lean(self) -> &'static str {
        match self {
            Self::Store => ".store",
            Self::SourceProgram => ".sourceProgram",
            Self::Owner => ".owner",
            Self::EmptyEnvironment => ".emptyEnvironment",
            Self::Limits => ".limits",
            Self::PreparedSuccess => ".preparedSuccess",
            Self::PrepareError => ".prepareError",
            Self::CommittedReceipt => ".committedReceipt",
        }
    }
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
struct Caller {
    prepare_arguments: Vec<CallerOrigin>,
    commit_argument: CallerOrigin,
    returned_receipt: CallerOrigin,
    propagated_error: CallerOrigin,
}

impl Caller {
    fn lean(&self) -> String {
        format!(
            "⟨[{}], {}, {}, {}⟩",
            self.prepare_arguments
                .iter()
                .map(|value| value.lean())
                .collect::<Vec<_>>()
                .join(", "),
            self.commit_argument.lean(),
            self.returned_receipt.lean(),
            self.propagated_error.lean()
        )
    }
}

/// Actual input bytes with a decoded finite move program, not native adequacy.
#[derive(Debug)]
pub struct PreparedCommitAudit<'a> {
    input: LlbcDocument<'a>,
    profile_digest: String,
    program: Program,
    caller: Caller,
    source: Value,
}

impl<'a> PreparedCommitAudit<'a> {
    /// The same complete compiler document admitted by the source profile.
    pub const fn document(&self) -> LlbcDocument<'a> {
        self.input
    }

    /// Complete typed source/control evidence together with the decoded roles.
    ///
    /// # Errors
    /// Refuses serialization failure or output exceeding the finite bound.
    pub fn report_json(&self) -> Result<String, Refusal> {
        let text = serde_json::to_string_pretty(&json!({
            "format":FORMAT,
            "scope":"Typed source/control projection only; local primitives, entry realization and executable adequacy remain separate.",
            "input_sha256":sha(self.input.as_str().as_bytes()),"normalized_sha256":self.profile_digest,
            "program":self.program,"caller":self.caller,"source":self.source
        })).map_err(|_| refused("cannot render prepared commit evidence"))?;
        bounded_output(text)
    }

    /// Render source-decoded data for the separate Lean contact checker.
    ///
    /// No field is filled from the expected Lean program or from payload equality.
    /// # Errors
    /// Refuses output exceeding the finite bound.
    pub fn lean_program(&self) -> Result<String, Refusal> {
        bounded_output(format!(
            "-- Generated by Horatio from actual pinned typed invoke/commit LLBC.\n\
             -- Admitted normalized source profile SHA256: {}\n\
             -- Native primitive semantics, Heap-to-entry realization and executable adequacy are separate.\n\
             import Minerva.Verification.Desc.PreparedCustody\n\n\
             namespace Desc.PreparedCommitProgram\n\n\
             open Minerva.Verification.Desc.PreparedCustody.Contact\n\n\
             def program : Program :=\n  {}\n\n\
             def caller : Caller :=\n  {}\n\n\
             end Desc.PreparedCommitProgram",
            self.profile_digest,
            self.program.lean(),
            self.caller.lean()
        ))
    }
}

fn bounded_output(text: String) -> Result<String, Refusal> {
    if text.len() > MAX_OUTPUT_BYTES {
        return Err(refused("prepared commit output bound exceeded"));
    }
    Ok(text)
}

fn sha(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}
fn need(condition: bool, reason: &'static str) -> Result<(), Refusal> {
    if condition {
        Ok(())
    } else {
        Err(refused(reason))
    }
}
fn member<'a>(value: &'a Value, key: &str) -> Result<&'a Value, Refusal> {
    value
        .get(key)
        .ok_or_else(|| refused("missing prepared commit source member"))
}
fn array(value: &Value) -> Result<&[Value], Refusal> {
    value
        .as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| refused("invalid prepared commit source array"))
}
fn natural(value: &Value) -> Result<usize, Refusal> {
    value
        .as_u64()
        .and_then(|n| usize::try_from(n).ok())
        .ok_or_else(|| refused("invalid prepared commit source index"))
}
fn pair(value: &Value) -> Result<(&Value, &Value), Refusal> {
    let values = array(value)?;
    need(values.len() == 2, "prepared commit source pair differs")?;
    Ok((&values[0], &values[1]))
}
fn names(value: &Value) -> Result<String, Refusal> {
    Ok(array(value)?
        .iter()
        .filter_map(|part| {
            part.get("Ident")
                .and_then(Value::as_array)
                .and_then(|parts| parts.first())
                .and_then(Value::as_str)
        })
        .collect::<Vec<_>>()
        .join("::"))
}

struct Document<'a> {
    raw: &'a Value,
    graph: Graph<'a>,
}

impl<'a> Document<'a> {
    fn new(raw: &'a Value) -> Result<Self, Refusal> {
        need(
            raw["charon_version"] == "0.1.232" && raw["has_errors"] == false,
            "prepared commit compiler or errors differ",
        )?;
        need(
            raw["translated"]["crate_name"] == "vave",
            "prepared commit caller crate differs",
        )?;
        Ok(Self {
            raw,
            graph: Graph::new(raw)?,
        })
    }
    fn resolve<'b>(&'b self, mut value: &'b Value) -> Result<&'b Value, Refusal> {
        for _ in 0..128 {
            if let Some(parts) = value.get("HashConsedValue") {
                value = pair(parts)?.1;
            } else if let Some(id) = value.get("Deduplicated") {
                value = self
                    .graph
                    .definitions
                    .get(&(natural(id)? as u64))
                    .copied()
                    .ok_or_else(|| refused("dangling prepared commit type"))?;
            } else {
                return Ok(value);
            }
        }
        Err(refused("prepared commit type depth exceeded"))
    }
    fn declaration(&self, table: &str, id: usize) -> Result<&'a Value, Refusal> {
        let declaration = self.raw["translated"][table]
            .as_array()
            .and_then(|xs| xs.get(id))
            .filter(|v| !v.is_null())
            .ok_or_else(|| refused("missing prepared commit declaration"))?;
        need(
            declaration["def_id"].as_u64() == Some(id as u64),
            "prepared commit declaration identity differs",
        )?;
        Ok(declaration)
    }
    fn function_name(&self, id: usize) -> Result<String, Refusal> {
        names(&self.declaration("fun_decls", id)?["item_meta"]["name"])
    }
    fn find_function(&self, name: &str) -> Result<usize, Refusal> {
        let mut found = None;
        for (id, declaration) in array(&self.raw["translated"]["fun_decls"])?
            .iter()
            .enumerate()
        {
            if !declaration.is_null() && names(&declaration["item_meta"]["name"])? == name {
                need(
                    found.replace(id).is_none(),
                    "ambiguous prepared commit function",
                )?;
            }
        }
        found.ok_or_else(|| refused("prepared commit function absent"))
    }
    fn body(&self, id: usize) -> Result<&'a Value, Refusal> {
        member(
            &self.declaration("fun_decls", id)?["body"]["Structured"],
            "body",
        )
    }
    fn type_name(&self, ty: &Value) -> Result<String, Refusal> {
        let ty = self.resolve(ty)?;
        if let Some(reference) = ty.get("Ref") {
            return self.type_name(&array(reference)?[1]);
        }
        if let Some(id) = ty.pointer("/Adt/id/Adt") {
            return names(&self.declaration("type_decls", natural(id)?)?["item_meta"]["name"]);
        }
        if let Some(literal) = ty.get("Literal") {
            return serde_json::to_string(literal).map_err(|_| refused("invalid literal type"));
        }
        Err(refused("unsupported prepared commit place type"))
    }
    fn field(&self, field: &Value) -> Result<(String, String), Refusal> {
        let (owner, index) = pair(member(field, "Field")?)?;
        let (id, variant) = pair(member(owner, "Adt")?)?;
        let declaration = self.declaration("type_decls", natural(id)?)?;
        let name = names(&declaration["item_meta"]["name"])?;
        let field = if variant.is_null() {
            array(member(&declaration["kind"], "Struct")?)?.get(natural(index)?)
        } else {
            let variants = array(member(&declaration["kind"], "Enum")?)?;
            let variant = variants
                .get(natural(variant)?)
                .ok_or_else(|| refused("prepared caller variant absent"))?;
            array(member(variant, "fields")?)?.get(natural(index)?)
        }
        .ok_or_else(|| refused("prepared commit field absent"))?;
        Ok((name, field["name"].as_str().unwrap_or("0").to_owned()))
    }
    fn variant_name(&self, ty: &Value, variant: usize) -> Result<String, Refusal> {
        let ty = self.resolve(ty)?;
        let id = natural(&ty["Adt"]["id"]["Adt"])?;
        let variants = array(&self.declaration("type_decls", id)?["kind"]["Enum"])?;
        let variant = variants
            .get(variant)
            .ok_or_else(|| refused("prepared commit variant absent"))?;
        variant["name"]
            .as_str()
            .map(str::to_owned)
            .ok_or_else(|| refused("prepared commit variant has no name"))
    }
    fn function(&self, call: &Value) -> Result<String, Refusal> {
        if let Some(id) = call.pointer("/func/Regular/kind/Fun/Regular") {
            return self.function_name(natural(id)?);
        }
        if call
            .pointer("/func/Regular/kind/Fun/Builtin")
            .and_then(Value::as_str)
            == Some("ArrayToSliceShared")
        {
            return Ok("builtin::ArrayToSliceShared".into());
        }
        Err(refused("unsupported prepared commit call target"))
    }
}

#[derive(Clone, Debug)]
enum Expr {
    Prepared,
    Store,
    Origin(Origin),
    Index(Origin, Origin),
    Guard(Origin),
    Bool(bool),
    Owner(Option<Origin>),
    Receipt(ReceiptArm),
}
fn origin(value: Expr) -> Result<Origin, Refusal> {
    if let Expr::Origin(value) = value {
        Ok(value)
    } else {
        Err(refused("prepared commit operand has no supported origin"))
    }
}

#[derive(Clone)]
struct Frame {
    locals: BTreeMap<usize, Expr>,
    operations: Vec<Operation>,
    guard: Option<(Origin, bool)>,
    returned: bool,
}

fn place(doc: &Document<'_>, frame: &Frame, value: &Value) -> Result<Expr, Refusal> {
    if let Some(id) = value.pointer("/kind/Local") {
        return frame
            .locals
            .get(&natural(id)?)
            .cloned()
            .ok_or_else(|| refused("unbound prepared commit operand"));
    }
    let (base, projection) = pair(&value["kind"]["Projection"])?;
    let base = place(doc, frame, base)?;
    if projection == "Deref" {
        return Ok(base);
    }
    let (owner, field) = doc.field(projection)?;
    let result = match (base, owner.as_str(), field.as_str()) {
        (Expr::Prepared, "affectio::desc::prepared::Prepared", "store") => Expr::Store,
        (Expr::Prepared, "affectio::desc::prepared::Prepared", "renewed") => {
            Expr::Origin(Origin::Renewed)
        }
        (Expr::Prepared, "affectio::desc::prepared::Prepared", "state") => {
            Expr::Origin(Origin::CandidateState)
        }
        (Expr::Prepared, "affectio::desc::prepared::Prepared", "trace") => {
            Expr::Origin(Origin::CandidateTrace)
        }
        (Expr::Prepared, "affectio::desc::prepared::Prepared", "outcome") => {
            Expr::Origin(Origin::CandidateOutcome)
        }
        (Expr::Store, "affectio::desc::Store", "leases") => Expr::Origin(Origin::StoreLeases),
        (Expr::Store, "affectio::desc::Store", "resources") => Expr::Origin(Origin::StoreResources),
        (Expr::Store, "affectio::desc::Store", "trace") => Expr::Origin(Origin::StoreTrace),
        (Expr::Origin(Origin::Renewed), "affectio::desc::Handle", "key") => {
            Expr::Origin(Origin::RenewedKey)
        }
        (Expr::Origin(Origin::Renewed), "affectio::desc::Handle", "lease") => {
            Expr::Origin(Origin::RenewedLease)
        }
        (Expr::Origin(Origin::CandidateOutcome), "affectio::desc::Outcome", "resource") => {
            Expr::Origin(Origin::CandidateResource)
        }
        _ => return Err(refused("unsupported prepared commit field origin")),
    };
    Ok(result)
}

fn operand(doc: &Document<'_>, frame: &Frame, value: &Value) -> Result<Expr, Refusal> {
    if let Some(value) = value.get("Move") {
        place(doc, frame, value)
    } else if let Some(value) = value.get("Copy") {
        let ty = doc.resolve(&value["ty"])?;
        if let Some(reference) = ty.get("Ref") {
            need(
                array(reference)?[2] == "Shared",
                "copied prepared commit mutable reference",
            )?;
        } else {
            need(
                !matches!(
                    doc.type_name(ty)?.as_str(),
                    "affectio::desc::prepared::Prepared"
                        | "affectio::desc::prepared::Receipt"
                        | "affectio::desc::State"
                        | "affectio::desc::Outcome"
                        | "alloc::vec::Vec"
                ),
                "copied prepared commit owned buffer",
            )?;
        }
        place(doc, frame, value)
    } else if let Some(value) = value.get("Const") {
        let boolean = value
            .pointer("/kind/Literal/Bool")
            .and_then(Value::as_bool)
            .ok_or_else(|| refused("prepared commit constant is not a drop flag"))?;
        need(
            doc.type_name(&value["ty"])? == "\"Bool\"",
            "prepared commit drop flag has another type",
        )?;
        Ok(Expr::Bool(boolean))
    } else {
        Err(refused("unsupported prepared commit operand mode"))
    }
}

fn assign_value(
    doc: &Document<'_>,
    frame: &Frame,
    destination: &Value,
    value: &Value,
) -> Result<Expr, Refusal> {
    if let Some(value) = value.get("Use") {
        let (value, mode) = pair(value)?;
        need(mode == "Yes", "prepared commit use mode differs")?;
        return operand(doc, frame, value);
    }
    if let Some(value) = value.get("Ref") {
        need(
            matches!(
                value["kind"].as_str(),
                Some("Shared" | "Mut" | "TwoPhaseMut")
            ),
            "prepared commit reference kind differs",
        )?;
        return place(doc, frame, member(value, "place")?);
    }
    let (kind, fields) = pair(member(value, "Aggregate")?)?;
    let fields = array(fields)?
        .iter()
        .map(|field| operand(doc, frame, field))
        .collect::<Result<Vec<_>, _>>()?;
    let name = doc.type_name(&destination["ty"])?;
    if name == "affectio::desc::prepared::Receipt" {
        need(fields.len() == 4, "prepared commit receipt arity differs")?;
        let Expr::Owner(owner) = fields[1] else {
            return Err(refused("prepared commit receipt owner differs"));
        };
        return Ok(Expr::Receipt(ReceiptArm {
            outcome: origin(fields[0].clone())?,
            owner,
            retired_state: origin(fields[2].clone())?,
            retired_trace: origin(fields[3].clone())?,
        }));
    }
    need(
        name == "core::option::Option",
        "prepared commit aggregate type differs",
    )?;
    let variant = natural(&array(member(kind, "Adt")?)?[1])?;
    match doc.variant_name(&destination["ty"], variant)?.as_str() {
        "Some" => {
            need(fields.len() == 1, "prepared commit Some arity differs")?;
            Ok(Expr::Owner(Some(origin(fields[0].clone())?)))
        }
        "None" => {
            need(fields.is_empty(), "prepared commit None arity differs")?;
            Ok(Expr::Owner(None))
        }
        _ => Err(refused("prepared commit owner variant differs")),
    }
}

fn execute_commit(
    doc: &Document<'_>,
    block: &Value,
    mut frames: Vec<Frame>,
    depth: usize,
) -> Result<Vec<Frame>, Refusal> {
    need(
        depth <= MAX_BRANCH_DEPTH,
        "prepared commit branch depth exceeded",
    )?;
    for statement in array(member(block, "statements")?)? {
        let kind = member(statement, "kind")?;
        let mut next = Vec::new();
        for mut frame in frames {
            if frame.returned {
                next.push(frame);
                continue;
            }
            if kind == "Return" {
                frame.returned = true;
            } else if let Some(values) = kind.get("Assign") {
                let (destination, value) = pair(values)?;
                let value = assign_value(doc, &frame, destination, value)?;
                if let Some(id) = destination.pointer("/kind/Local") {
                    frame.locals.insert(natural(id)?, value);
                } else {
                    let Expr::Index(table, key) = place(doc, &frame, destination)? else {
                        return Err(refused("prepared commit write is not an indexed place"));
                    };
                    frame.operations.push(Operation::LeaseWrite {
                        table,
                        key,
                        value: origin(value)?,
                    });
                }
            } else if let Some(call) = kind.get("Call") {
                let call = member(call, "call")?;
                let arguments = array(member(call, "args")?)?
                    .iter()
                    .map(|value| operand(doc, &frame, value))
                    .collect::<Result<Vec<_>, _>>()?;
                let name = doc.function(call)?;
                let value = match name.as_str() {
                    "alloc::vec::index_mut" => {
                        need(arguments.len() == 2, "prepared commit index arity differs")?;
                        Expr::Index(origin(arguments[0].clone())?, origin(arguments[1].clone())?)
                    }
                    "core::mem::replace" => {
                        need(
                            arguments.len() == 2,
                            "prepared commit replace arity differs",
                        )?;
                        let incoming = origin(arguments[1].clone())?;
                        match &arguments[0] {
                            Expr::Index(table, key) => {
                                frame.operations.push(Operation::StateReplace {
                                    table: *table,
                                    key: *key,
                                    incoming,
                                    displaced: Origin::DisplacedState,
                                });
                                Expr::Origin(Origin::DisplacedState)
                            }
                            Expr::Origin(previous) => {
                                frame.operations.push(Operation::TraceReplace {
                                    previous: *previous,
                                    incoming,
                                    displaced: Origin::DisplacedTrace,
                                });
                                Expr::Origin(Origin::DisplacedTrace)
                            }
                            _ => return Err(refused("prepared commit replacement place differs")),
                        }
                    }
                    "core::option::is_some" => {
                        need(arguments.len() == 1, "prepared commit guard arity differs")?;
                        Expr::Guard(origin(arguments[0].clone())?)
                    }
                    _ => return Err(refused("unreviewed normal prepared commit callee")),
                };
                frame
                    .locals
                    .insert(natural(&call["dest"]["kind"]["Local"])?, value);
            } else if let Some(branch) = kind.pointer("/Switch/If") {
                let values = array(branch)?;
                need(values.len() == 3, "prepared commit If arity differs")?;
                match operand(doc, &frame, &values[0])? {
                    Expr::Guard(guard) => {
                        need(
                            frame.guard.is_none(),
                            "repeated prepared commit resource branch",
                        )?;
                        for (truth, body) in [(true, &values[1]), (false, &values[2])] {
                            let mut branch = frame.clone();
                            branch.guard = Some((guard, truth));
                            next.extend(execute_commit(doc, body, vec![branch], depth + 1)?);
                        }
                    }
                    Expr::Bool(truth) => next.extend(execute_commit(
                        doc,
                        &values[if truth { 1 } else { 2 }],
                        vec![frame],
                        depth + 1,
                    )?),
                    _ => {
                        return Err(refused(
                            "prepared commit branch has no resource or concrete drop-flag origin",
                        ));
                    }
                }
                continue;
            } else if !(kind.get("StorageLive").is_some()
                || kind.get("StorageDead").is_some()
                || kind.get("Borrowck").is_some()
                || kind.get("Drop").is_some()
                || kind == "Nop")
            {
                return Err(refused("unsupported prepared commit normal statement"));
            }
            next.push(frame);
        }
        need(next.len() <= 2, "prepared commit path bound exceeded")?;
        frames = next;
    }
    Ok(frames)
}

fn project_commit(doc: &Document<'_>, function: usize) -> Result<Program, Refusal> {
    let frame = Frame {
        locals: BTreeMap::from([(1, Expr::Prepared)]),
        operations: Vec::new(),
        guard: None,
        returned: false,
    };
    let paths = execute_commit(doc, doc.body(function)?, vec![frame], 0)?;
    need(
        paths.len() == 2,
        "prepared commit does not retain both resource branches",
    )?;
    let mut some = None;
    let mut none = None;
    let mut operations = None;
    let mut resource_guard = None;
    for path in paths {
        need(path.returned, "prepared commit normal path does not return")?;
        let (guard, truth) = path
            .guard
            .ok_or_else(|| refused("prepared commit guard absent"))?;
        let Expr::Receipt(receipt) = path
            .locals
            .get(&0)
            .cloned()
            .ok_or_else(|| refused("prepared commit receipt absent"))?
        else {
            return Err(refused("prepared commit return is not the actual receipt"));
        };
        if let Some(old) = &operations {
            need(
                old == &path.operations,
                "prepared commit branch operations differ",
            )?;
        } else {
            operations = Some(path.operations);
        }
        if let Some(old) = resource_guard {
            need(old == guard, "prepared commit guard origins differ")?;
        } else {
            resource_guard = Some(guard);
        }
        if truth {
            need(
                some.replace(receipt).is_none(),
                "duplicate prepared commit true branch",
            )?;
        } else {
            need(
                none.replace(receipt).is_none(),
                "duplicate prepared commit false branch",
            )?;
        }
    }
    Ok(Program {
        operations: operations.ok_or_else(|| refused("prepared commit operations absent"))?,
        resource_guard: resource_guard.ok_or_else(|| refused("prepared commit guard absent"))?,
        some_resource: some.ok_or_else(|| refused("prepared commit true receipt absent"))?,
        no_resource: none.ok_or_else(|| refused("prepared commit false receipt absent"))?,
    })
}

#[derive(Clone, Debug)]
enum CallerExpr {
    Origin(CallerOrigin),
    FactoryResult,
    BranchResult,
    Returned(CallerOrigin),
    Denied(CallerOrigin),
}

#[derive(Clone)]
struct CallerFrame {
    locals: BTreeMap<usize, CallerExpr>,
    branch: Option<String>,
    returned: bool,
    prepare_arguments: Option<Vec<CallerOrigin>>,
    commit_argument: Option<CallerOrigin>,
}

fn caller_origin(value: CallerExpr) -> Result<CallerOrigin, Refusal> {
    if let CallerExpr::Origin(value) = value {
        Ok(value)
    } else {
        Err(refused("prepared caller operand has no supported origin"))
    }
}

fn caller_place(
    doc: &Document<'_>,
    frame: &CallerFrame,
    value: &Value,
) -> Result<CallerExpr, Refusal> {
    if let Some(local) = value.pointer("/kind/Local") {
        return frame
            .locals
            .get(&natural(local)?)
            .cloned()
            .ok_or_else(|| refused("unbound prepared caller operand"));
    }
    let (base, projection) = pair(&value["kind"]["Projection"])?;
    let base = caller_place(doc, frame, base)?;
    if projection == "Deref" {
        return Ok(base);
    }
    let CallerExpr::BranchResult = base else {
        return Err(refused("unsupported prepared caller projection"));
    };
    let (owner, field) = pair(&projection["Field"])?;
    let (id, variant) = pair(&owner["Adt"])?;
    need(natural(field)? == 0, "prepared caller branch field differs")?;
    let declaration = doc.declaration("type_decls", natural(id)?)?;
    need(
        names(&declaration["item_meta"]["name"])? == "core::ops::control_flow::ControlFlow",
        "prepared caller branch type differs",
    )?;
    let variants = array(&declaration["kind"]["Enum"])?;
    let variant = variants
        .get(natural(variant)?)
        .ok_or_else(|| refused("prepared caller branch absent"))?;
    let name = variant["name"]
        .as_str()
        .ok_or_else(|| refused("prepared caller branch has no name"))?;
    need(
        frame.branch.as_deref() == Some(name),
        "prepared caller reads another branch payload",
    )?;
    match name {
        "Continue" => Ok(CallerExpr::Origin(CallerOrigin::PreparedSuccess)),
        "Break" => Ok(CallerExpr::Origin(CallerOrigin::PrepareError)),
        _ => Err(refused("unsupported prepared caller branch")),
    }
}

fn caller_operand(
    doc: &Document<'_>,
    frame: &CallerFrame,
    value: &Value,
) -> Result<CallerExpr, Refusal> {
    let place = value
        .get("Move")
        .or_else(|| value.get("Copy"))
        .ok_or_else(|| refused("unsupported prepared caller operand mode"))?;
    caller_place(doc, frame, place)
}

fn caller_value(
    doc: &Document<'_>,
    frame: &CallerFrame,
    destination: &Value,
    value: &Value,
) -> Result<CallerExpr, Refusal> {
    if let Some(value) = value.get("Use") {
        let (value, mode) = pair(value)?;
        need(mode == "Yes", "prepared caller use mode differs")?;
        return caller_operand(doc, frame, value);
    }
    if let Some(value) = value.get("Ref") {
        need(
            matches!(
                value["kind"].as_str(),
                Some("Shared" | "Mut" | "TwoPhaseMut")
            ),
            "prepared caller reference kind differs",
        )?;
        return caller_place(doc, frame, &value["place"]);
    }
    let (kind, fields) = pair(member(value, "Aggregate")?)?;
    let fields = array(fields)?;
    if let Some(parts) = kind.get("Array") {
        let (_, length) = pair(parts)?;
        need(
            length.pointer("/kind/Literal/Scalar/Unsigned") == Some(&json!(["Usize", "0"]))
                && fields.is_empty(),
            "prepared caller environment is not the actual empty array",
        )?;
        return Ok(CallerExpr::Origin(CallerOrigin::EmptyEnvironment));
    }
    need(
        doc.type_name(&destination["ty"])? == "core::result::Result",
        "prepared caller aggregate is not Result",
    )?;
    let variant = natural(&array(member(kind, "Adt")?)?[1])?;
    need(
        doc.variant_name(&destination["ty"], variant)? == "Ok" && fields.len() == 1,
        "prepared caller receipt is not wrapped in Ok",
    )?;
    Ok(CallerExpr::Returned(caller_origin(caller_operand(
        doc, frame, &fields[0],
    )?)?))
}

fn execute_caller(
    doc: &Document<'_>,
    block: &Value,
    mut frames: Vec<CallerFrame>,
    depth: usize,
) -> Result<Vec<CallerFrame>, Refusal> {
    need(
        depth <= MAX_BRANCH_DEPTH,
        "prepared caller branch depth exceeded",
    )?;
    for statement in array(member(block, "statements")?)? {
        let kind = member(statement, "kind")?;
        let mut next = Vec::new();
        for mut frame in frames {
            if frame.returned {
                next.push(frame);
                continue;
            }
            if kind == "Return" {
                frame.returned = true;
            } else if let Some(assignment) = kind.get("Assign") {
                let (destination, value) = pair(assignment)?;
                let value = caller_value(doc, &frame, destination, value)?;
                frame
                    .locals
                    .insert(natural(&destination["kind"]["Local"])?, value);
            } else if let Some(call) = kind.get("Call") {
                let call = member(call, "call")?;
                let name = doc.function(call)?;
                let arguments = array(member(call, "args")?)?
                    .iter()
                    .map(|value| caller_operand(doc, &frame, value))
                    .collect::<Result<Vec<_>, _>>()?;
                let value = match name.as_str() {
                    "builtin::ArrayToSliceShared" => {
                        need(
                            arguments.len() == 1
                                && matches!(
                                    arguments[0],
                                    CallerExpr::Origin(CallerOrigin::EmptyEnvironment)
                                ),
                            "prepared caller slice does not derive from the empty environment",
                        )?;
                        CallerExpr::Origin(CallerOrigin::EmptyEnvironment)
                    }
                    "affectio::desc::prepared::new" => {
                        need(
                            frame.prepare_arguments.is_none(),
                            "repeated prepared caller factory",
                        )?;
                        frame.prepare_arguments = Some(
                            arguments
                                .into_iter()
                                .map(caller_origin)
                                .collect::<Result<_, _>>()?,
                        );
                        CallerExpr::FactoryResult
                    }
                    "core::result::branch" => {
                        need(
                            arguments.len() == 1
                                && matches!(arguments[0], CallerExpr::FactoryResult),
                            "prepared caller try does not inspect the actual factory result",
                        )?;
                        CallerExpr::BranchResult
                    }
                    "core::result::from_residual" => {
                        need(
                            arguments.len() == 1,
                            "prepared caller residual arity differs",
                        )?;
                        CallerExpr::Denied(caller_origin(arguments[0].clone())?)
                    }
                    "affectio::desc::prepared::commit" => {
                        need(
                            frame.commit_argument.is_none()
                                && frame.branch.as_deref() == Some("Continue")
                                && arguments.len() == 1,
                            "prepared caller commit is not on its unique success branch",
                        )?;
                        let argument = caller_origin(arguments[0].clone())?;
                        frame.commit_argument = Some(argument);
                        CallerExpr::Origin(CallerOrigin::CommittedReceipt)
                    }
                    _ => return Err(refused("unreviewed normal prepared caller callee")),
                };
                frame
                    .locals
                    .insert(natural(&call["dest"]["kind"]["Local"])?, value);
            } else if let Some(branch) = kind.pointer("/Switch/Match") {
                let parts = array(branch)?;
                need(
                    parts.len() == 3 && parts[2].is_null(),
                    "prepared caller match fallback differs",
                )?;
                need(
                    matches!(
                        caller_place(doc, &frame, &parts[0])?,
                        CallerExpr::BranchResult
                    ) && frame.branch.is_none(),
                    "prepared caller match is not the factory try result",
                )?;
                let branches = array(&parts[1])?;
                need(
                    branches.len() == 2,
                    "prepared caller omits a preparation result",
                )?;
                let mut variants = BTreeSet::new();
                for branch in branches {
                    let (ids, body) = pair(branch)?;
                    let ids = array(ids)?;
                    need(ids.len() == 1, "prepared caller coalesces result branches")?;
                    let name = doc.variant_name(&parts[0]["ty"], natural(&ids[0])?)?;
                    need(
                        matches!(name.as_str(), "Continue" | "Break")
                            && variants.insert(name.clone()),
                        "prepared caller result branch differs",
                    )?;
                    let mut branch = frame.clone();
                    branch.branch = Some(name);
                    next.extend(execute_caller(doc, body, vec![branch], depth + 1)?);
                }
                continue;
            } else if !(kind.get("StorageLive").is_some()
                || kind.get("StorageDead").is_some()
                || kind.get("Borrowck").is_some()
                || kind.get("Drop").is_some()
                || kind == "Nop")
            {
                return Err(refused("unsupported prepared caller normal statement"));
            }
            next.push(frame);
        }
        need(next.len() <= 2, "prepared caller path bound exceeded")?;
        frames = next;
    }
    Ok(frames)
}

fn project_caller(doc: &Document<'_>, function: usize) -> Result<Caller, Refusal> {
    let frame = CallerFrame {
        locals: BTreeMap::from([
            (1, CallerExpr::Origin(CallerOrigin::Store)),
            (2, CallerExpr::Origin(CallerOrigin::SourceProgram)),
            (3, CallerExpr::Origin(CallerOrigin::Owner)),
            (4, CallerExpr::Origin(CallerOrigin::Limits)),
        ]),
        branch: None,
        returned: false,
        prepare_arguments: None,
        commit_argument: None,
    };
    let paths = execute_caller(doc, doc.body(function)?, vec![frame], 0)?;
    need(
        paths.len() == 2,
        "prepared caller does not retain both factory outcomes",
    )?;
    let mut prepare_arguments = None;
    let mut commit_argument = None;
    let mut returned_receipt = None;
    let mut propagated_error = None;
    for path in paths {
        need(path.returned, "prepared caller normal path does not return")?;
        let arguments = path
            .prepare_arguments
            .ok_or_else(|| refused("prepared caller factory arguments absent"))?;
        if let Some(old) = &prepare_arguments {
            need(
                old == &arguments,
                "prepared caller factory arguments differ across outcomes",
            )?;
        } else {
            prepare_arguments = Some(arguments);
        }
        match path.locals.get(&0) {
            Some(CallerExpr::Returned(receipt)) => {
                need(
                    path.branch.as_deref() == Some("Continue")
                        && returned_receipt.replace(*receipt).is_none(),
                    "prepared caller success return differs",
                )?;
                commit_argument = path.commit_argument;
            }
            Some(CallerExpr::Denied(error)) => {
                need(
                    path.branch.as_deref() == Some("Break")
                        && path.commit_argument.is_none()
                        && propagated_error.replace(*error).is_none(),
                    "prepared caller denial commits or loses its residual",
                )?;
            }
            _ => return Err(refused("prepared caller returns an unsupported result")),
        }
    }
    Ok(Caller {
        prepare_arguments: prepare_arguments
            .ok_or_else(|| refused("prepared caller arguments absent"))?,
        commit_argument: commit_argument
            .ok_or_else(|| refused("prepared caller commit argument absent"))?,
        returned_receipt: returned_receipt
            .ok_or_else(|| refused("prepared caller receipt absent"))?,
        propagated_error: propagated_error
            .ok_or_else(|| refused("prepared caller error absent"))?,
    })
}

fn scan_control(
    doc: &Document<'_>,
    block: &Value,
    path: &str,
    depth: usize,
    count: &mut usize,
) -> Result<(), Refusal> {
    need(
        depth <= MAX_BRANCH_DEPTH,
        "prepared commit control depth exceeded",
    )?;
    for (index, statement) in array(member(block, "statements")?)?.iter().enumerate() {
        *count = count
            .checked_add(1)
            .ok_or_else(|| refused("prepared commit control count overflow"))?;
        need(
            *count <= MAX_STATEMENTS,
            "prepared commit control statement bound exceeded",
        )?;
        let kind = member(statement, "kind")?;
        if matches!(kind.as_str(), Some("Return" | "UnwindResume" | "Nop")) {
            continue;
        }
        let object = kind
            .as_object()
            .filter(|fields| fields.len() == 1)
            .ok_or_else(|| refused("invalid prepared commit control statement"))?;
        let (name, value) = object
            .iter()
            .next()
            .ok_or_else(|| refused("empty prepared commit control statement"))?;
        let site = format!("{path}/{index}");
        match name.as_str() {
            "StorageLive" | "StorageDead" => {
                natural(value)?;
            }
            "Borrowck" | "Assign" => {}
            "Call" => {
                let name = doc.function(&value["call"])?;
                need(
                    matches!(
                        name.as_str(),
                        "alloc::vec::index_mut"
                            | "core::mem::replace"
                            | "core::option::is_some"
                            | "affectio::desc::prepared::new"
                            | "affectio::desc::prepared::commit"
                            | "core::result::branch"
                            | "core::result::from_residual"
                            | "builtin::ArrayToSliceShared"
                    ),
                    "opaque or additional prepared commit/caller effect",
                )?;
                scan_control(
                    doc,
                    &value["on_unwind"],
                    &format!("{site}/unwind"),
                    depth + 1,
                    count,
                )?;
            }
            "Drop" => {
                need(
                    matches!(value["kind"].as_str(), Some("Conditional" | "Precise")),
                    "prepared commit drop mode differs",
                )?;
                let id = natural(&value["fn_ptr"]["kind"]["Fun"]["Regular"])?;
                let name = doc.function_name(id)?;
                need(
                    matches!(
                        name.as_str(),
                        "affectio::desc::Outcome::drop_glue"
                            | "affectio::desc::State::drop_glue"
                            | "affectio::desc::prepared::Prepared::drop_glue"
                            | "affectio::desc::prepared::Receipt::drop_glue"
                            | "alloc::vec::Vec::drop_glue"
                            | "core::result::Result::drop_glue"
                            | "core::ops::control_flow::ControlFlow::drop_glue"
                    ),
                    "unreviewed prepared commit cleanup callee",
                )?;
                scan_control(
                    doc,
                    &value["on_unwind"],
                    &format!("{site}/drop-unwind"),
                    depth + 1,
                    count,
                )?;
            }
            "Switch" => {
                if let Some(parts) = value.get("If") {
                    let parts = array(parts)?;
                    need(parts.len() == 3, "prepared commit If control differs")?;
                    scan_control(doc, &parts[1], &format!("{site}/true"), depth + 1, count)?;
                    scan_control(doc, &parts[2], &format!("{site}/false"), depth + 1, count)?;
                } else if let Some(parts) = value.get("Match") {
                    let parts = array(parts)?;
                    need(
                        parts.len() == 3 && parts[2].is_null(),
                        "prepared caller Match control differs",
                    )?;
                    for (branch_index, branch) in array(&parts[1])?.iter().enumerate() {
                        scan_control(
                            doc,
                            pair(branch)?.1,
                            &format!("{site}/case{branch_index}"),
                            depth + 1,
                            count,
                        )?;
                    }
                } else {
                    return Err(refused("unsupported prepared commit control branch"));
                }
            }
            "Abort" => need(
                matches!(
                    value.as_str(),
                    Some("UnwindTerminate" | "UndefinedBehavior")
                ),
                "prepared commit abort kind differs",
            )?,
            _ => return Err(refused("unsupported prepared commit/caller control effect")),
        }
    }
    Ok(())
}

fn normalized(raw: &Value) -> Result<Value, Refusal> {
    let mut raw = raw.clone();
    let options = raw["translated"]["options"]
        .as_object_mut()
        .ok_or_else(|| refused("missing prepared commit options"))?;
    options.remove("dest_file");
    options.remove("dest_dir");
    let mut names = BTreeMap::new();
    for entry in array(&raw["translated"]["short_names"])? {
        need(
            entry.as_object().is_some_and(|fields| {
                fields.len() == 2 && fields.contains_key("key") && fields.contains_key("value")
            }),
            "prepared commit short-name fields differ",
        )?;
        let key = serde_json::to_string(&entry["key"])
            .map_err(|_| refused("invalid prepared commit short name"))?;
        need(
            names.insert(key, entry.clone()).is_none(),
            "duplicate prepared commit short-name key",
        )?;
    }
    raw["translated"]["short_names"] = Value::Array(names.into_values().collect());
    let mut graph = Graph::new(&raw)?;
    let document = graph.normalize(&raw, 0)?;
    Ok(json!({"document":document,"nodes":graph.nodes}))
}

fn selected_source(raw: &Value) -> Result<Value, Refusal> {
    let doc = Document::new(raw)?;
    let selected = [
        doc.find_function("affectio::desc::prepared::commit")?,
        doc.find_function("vave::continuation::protected::invoke")?,
    ];
    let mut translated = raw["translated"].clone();
    let object = translated
        .as_object_mut()
        .ok_or_else(|| refused("missing prepared commit crate"))?;
    object.retain(|key, _| {
        matches!(
            key.as_str(),
            "crate_name"
                | "type_decls"
                | "fun_decls"
                | "global_decls"
                | "trait_decls"
                | "trait_impls"
        )
    });
    for (id, function) in object
        .get_mut("fun_decls")
        .and_then(Value::as_array_mut)
        .ok_or_else(|| refused("missing prepared commit function table"))?
        .iter_mut()
        .enumerate()
    {
        if !function.is_null() && !selected.contains(&id) {
            function
                .as_object_mut()
                .ok_or_else(|| refused("invalid prepared commit declaration"))?
                .remove("body");
            function["item_meta"]
                .as_object_mut()
                .ok_or_else(|| refused("invalid prepared commit declaration metadata"))?
                .remove("source_text");
        }
    }
    let selected = json!({"charon_version":raw["charon_version"],"has_errors":raw["has_errors"],"translated":translated});
    let mut graph = Graph::new(raw)?;
    let document = graph.normalize(&selected, 0)?;
    Ok(json!({"document":document,"nodes":graph.nodes}))
}

fn check_sources(raw: &Value, pins: &Value, sources: &[(&str, &str)]) -> Result<(), Refusal> {
    need(
        sources.len() == SOURCE_PATHS.len(),
        "prepared commit source binding count differs",
    )?;
    let mut actual = BTreeMap::new();
    let mut bytes = 0usize;
    for (path, text) in sources {
        need(
            SOURCE_PATHS.contains(path) && actual.insert(*path, *text).is_none(),
            "unknown or duplicate prepared commit source binding",
        )?;
        bytes = bytes
            .checked_add(text.len())
            .ok_or_else(|| refused("prepared commit source byte overflow"))?;
        need(
            bytes <= 1024 * 1024,
            "prepared commit source byte bound exceeded",
        )?;
        need(
            pins["sources"][*path].as_str() == Some(sha(text.as_bytes()).as_str()),
            "prepared commit source differs",
        )?;
    }
    let mut embedded = BTreeSet::new();
    let mut declared = BTreeSet::new();
    for file in array(&raw["translated"]["files"])? {
        if let Some(name) = file.pointer("/name/Local").and_then(Value::as_str) {
            if SOURCE_PATHS.contains(&name) {
                need(
                    declared.insert(name),
                    "duplicate prepared commit source path",
                )?;
            }
            if let Some(contents) = file["contents"].as_str() {
                need(
                    embedded.insert(name) && actual.get(name).copied() == Some(contents),
                    "prepared commit embedded source differs",
                )?;
            }
        }
    }
    need(
        declared.len() == SOURCE_PATHS.len() && embedded.len() == 3,
        "prepared commit source closure differs",
    )
}

/// Bind actual typed commit/caller instructions to exact reviewed source input.
///
/// `sources` supplies every complete path/text pair in [`SOURCE_PATHS`]. Only
/// destination paths, source locations and typed short-name ordering are outside
/// the normalized fingerprint. Actual operand modes, regions, types, branches,
/// conditional drops and unwind trees remain in the admitted source evidence.
/// Source/control admission is not a native primitive or executable theorem.
///
/// # Errors
/// Refuses malformed encoding, drift, unsupported effects or resource excess.
pub fn audit_prepared_commit<'a>(
    input: LlbcDocument<'a>,
    sources: &[(&str, &str)],
) -> Result<PreparedCommitAudit<'a>, Refusal> {
    let raw = parse_exact(input.as_str())?;
    let doc = Document::new(&raw)?;
    let pins: Value = serde_json::from_str(BINDINGS)
        .map_err(|_| refused("invalid prepared commit source pins"))?;
    need(
        pins["format"] == FORMAT,
        "prepared commit profile format differs",
    )?;
    check_sources(&raw, &pins, sources)?;
    let normalized = normalized(&raw)?;
    let fingerprint = sha(serde_json::to_string(&normalized)
        .map_err(|_| refused("cannot encode prepared commit fingerprint"))?
        .as_bytes());
    need(
        pins["normalized_sha256"].as_str() == Some(fingerprint.as_str()),
        "complete prepared commit source profile differs",
    )?;
    let commit = doc.find_function("affectio::desc::prepared::commit")?;
    let invoke = doc.find_function("vave::continuation::protected::invoke")?;
    let mut count = 0;
    scan_control(&doc, doc.body(commit)?, "commit", 0, &mut count)?;
    scan_control(&doc, doc.body(invoke)?, "invoke", 0, &mut count)?;
    let program = project_commit(&doc, commit)?;
    let caller = project_caller(&doc, invoke)?;
    let source = selected_source(&raw)?;
    let retained = crate::encoding::parse(SELECTED, MAX_OUTPUT_BYTES, 128, 1_000_000)
        .map_err(|_| refused("invalid retained prepared commit typed closure"))?;
    need(
        source == retained,
        "retained prepared commit typed closure differs",
    )?;
    let audit = PreparedCommitAudit {
        input,
        profile_digest: fingerprint,
        program,
        caller,
        source,
    };
    audit.report_json()?;
    audit.lean_program()?;
    Ok(audit)
}

#[cfg(test)]
mod tests;
