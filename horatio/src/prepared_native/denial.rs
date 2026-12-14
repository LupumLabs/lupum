//! Typed source contact for the eight returning preparation-denial cuts.
//!
//! The decoder follows only the recorded materialize/copy_state syntax. Cell
//! labels describe initialized field results and source moves. In particular a
//! packet-view field and the packet-vector backing are exclusive obligations:
//! retiring the backing must not run inclusive `Vec<Packet>` cleanup a second time.
//! Native primitive ownership, drop realization, progress and cost are not proved.

use std::collections::{BTreeMap, BTreeSet};

use serde::Serialize;
use serde_json::{Value, json};

use super::refused;
use crate::{LlbcDocument, Refusal, parse_exact};

mod source;
use source::{Document, array, nat, pair, sha};

const BINDINGS: &str = include_str!("denial/bindings.json");
const SELECTED: &str = include_str!("denial/fixtures/selected.json");
const FORMAT: &str = "prepared-denial-source/v1";
const MAX_OUTPUT: usize = 4 * 1024 * 1024;

/// Complete current sources bound to the selected typed preparation bodies.
pub const SOURCE_PATHS: &[&str] = &[
    "affectio/src/lib.rs",
    "affectio/src/desc.rs",
    "affectio/src/desc/prepared.rs",
];

fn need(condition: bool, reason: &'static str) -> Result<(), Refusal> {
    if condition {
        Ok(())
    } else {
        Err(refused(reason))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "camelCase")]
enum Phase {
    Admission,
    Prefix,
    Trace,
    Packets,
    View,
    Resource,
    FaultCumulative,
    Cumulative,
    Copy,
}

impl Phase {
    fn lean(self) -> &'static str {
        match self {
            Self::Admission => ".admission",
            Self::Prefix => ".prefix",
            Self::Trace => ".trace",
            Self::Packets => ".packets",
            Self::View => ".view",
            Self::Resource => ".resource",
            Self::FaultCumulative => ".faultCumulative",
            Self::Cumulative => ".cumulative",
            Self::Copy => ".copy",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Role {
    Prefix,
    Trace,
    History,
    View,
    Resource,
    Cumulative,
    Copy,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
struct Root {
    local: usize,
    fields: Vec<String>,
}

impl Root {
    fn local(local: usize) -> Self {
        Self {
            local,
            fields: Vec::new(),
        }
    }
    fn field(&self, field: String) -> Self {
        let mut result = self.clone();
        result.fields.push(field);
        result
    }
    fn lean(&self) -> String {
        format!(
            "⟨{}, [{}]⟩",
            self.local,
            self.fields
                .iter()
                .map(|s| lean_string(s))
                .collect::<Vec<_>>()
                .join(", ")
        )
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Cell {
    id: String,
    role: Role,
    birth: usize,
}

#[derive(Clone, Debug)]
enum Expr {
    Empty,
    Atom(String),
    Borrow(Root, Box<Expr>),
    Vec(Option<Cell>, Vec<Expr>),
    Record {
        owner: String,
        variant: Option<String>,
        fields: BTreeMap<String, Expr>,
    },
    Result {
        success: Box<Expr>,
        cause: Box<Cause>,
    },
    Branch {
        success: Box<Expr>,
        cause: Box<Cause>,
    },
    Error(Box<Cause>),
    FaultCondition,
}

fn record(
    owner: &str,
    variant: Option<&str>,
    fields: impl IntoIterator<Item = (String, Expr)>,
) -> Expr {
    Expr::Record {
        owner: owner.into(),
        variant: variant.map(str::to_owned),
        fields: fields.into_iter().collect(),
    }
}

fn atom(value: &Expr) -> Result<&str, Refusal> {
    match value {
        Expr::Atom(value) => Ok(value),
        Expr::Borrow(_, value) => atom(value),
        _ => Err(refused("denial operand has no scalar source origin")),
    }
}

fn borrowed(value: &Expr) -> Result<(&Root, &Expr), Refusal> {
    if let Expr::Borrow(root, value) = value {
        Ok((root, value))
    } else {
        Err(refused("denial operand is not a source borrow"))
    }
}

fn field_expr<'a>(value: &'a Expr, field: &str) -> Result<&'a Expr, Refusal> {
    if let Expr::Record { fields, .. } = value {
        fields
            .get(field)
            .ok_or_else(|| refused("denial source record field absent"))
    } else {
        Err(refused("denial source operand is not a record"))
    }
}

fn short(owner: &str) -> &str {
    owner.rsplit("::").next().unwrap_or(owner)
}

fn cells(value: &Expr, root: &Root, output: &mut Vec<(Cell, Root)>) {
    match value {
        Expr::Vec(cell, elements) => {
            if let Some(cell) = cell {
                output.push((cell.clone(), root.clone()));
            }
            for element in elements {
                cells(element, &root.field("Vec.element".into()), output);
            }
        }
        Expr::Record {
            owner,
            variant,
            fields,
        } => {
            for (field, value) in fields {
                let path = variant.as_ref().map_or_else(
                    || format!("{}.{field}", short(owner)),
                    |v| format!("{}.{v}.{field}", short(owner)),
                );
                cells(value, &root.field(path), output);
            }
        }
        // A reference does not add an owned field, and an unchecked result has
        // not yet selected its success payload.
        _ => {}
    }
}

#[derive(Clone, Debug)]
struct Cause {
    phase: Phase,
    call: String,
    initialized: Vec<(Cell, Root)>,
    mapped: bool,
}

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "camelCase")]
struct Located {
    location: String,
    root: Root,
    acquisition: String,
}

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "camelCase")]
struct Cut {
    phase: Phase,
    call: String,
    residual: String,
    initialized: Vec<Located>,
    cleanup: Vec<String>,
    source_drops: Vec<Root>,
}

impl Cut {
    fn lean(&self) -> String {
        format!(
            "{{ phase := {}, callSite := {}, residualSite := {}\n    initialized := [{}]\n    cleanup := [{}]\n    sourceDrops := [{}] }}",
            self.phase.lean(),
            lean_string(&self.call),
            lean_string(&self.residual),
            self.initialized
                .iter()
                .map(|v| format!(
                    "⟨.{}, {}, {}⟩",
                    v.location,
                    v.root.lean(),
                    lean_string(&v.acquisition)
                ))
                .collect::<Vec<_>>()
                .join(", "),
            self.cleanup
                .iter()
                .map(|v| format!(".{v}"))
                .collect::<Vec<_>>()
                .join(", "),
            self.source_drops
                .iter()
                .map(Root::lean)
                .collect::<Vec<_>>()
                .join(", ")
        )
    }
}

fn lean_string(value: &str) -> String {
    serde_json::to_string(value).expect("string encoding")
}

#[derive(Clone)]
struct Frame {
    locals: BTreeMap<usize, Expr>,
    fault: Option<bool>,
    denied: Option<(Cause, String)>,
    dropped: Vec<(Root, Vec<String>)>,
    returned: bool,
    cumulative_success: bool,
    outcome_initialized: bool,
    next_birth: usize,
}

impl Frame {
    fn new(arguments: &[&str]) -> Self {
        Self {
            locals: arguments
                .iter()
                .enumerate()
                .map(|(i, name)| (i + 1, Expr::Atom((*name).into())))
                .collect(),
            fault: None,
            denied: None,
            dropped: Vec::new(),
            returned: false,
            cumulative_success: false,
            outcome_initialized: false,
            next_birth: 0,
        }
    }

    fn initialized(&self) -> Result<Vec<(Cell, Root)>, Refusal> {
        let mut output = Vec::new();
        for (local, value) in &self.locals {
            cells(value, &Root::local(*local), &mut output);
        }
        // Source call chronology supplies this order; the Lean recipe is never
        // consulted by the decoder.
        output.sort_by_key(|(cell, _)| cell.birth);
        let mut ids = BTreeSet::new();
        need(
            output.iter().all(|(cell, _)| ids.insert(cell.id.clone())),
            "denial source duplicates an initialized owner",
        )?;
        Ok(output)
    }

    fn cause(&self, phase: Phase, site: &str, mapped: bool) -> Result<Cause, Refusal> {
        need(
            !self.outcome_initialized && self.denied.is_none(),
            "denial callback follows Outcome or an earlier error",
        )?;
        Ok(Cause {
            phase,
            call: site.into(),
            initialized: self.initialized()?,
            mapped,
        })
    }
}

fn read(doc: &Document<'_>, frame: &Frame, place: &Value) -> Result<(Root, Expr), Refusal> {
    if let Some(id) = place.pointer("/kind/Local") {
        let id = nat(id)?;
        return Ok((
            Root::local(id),
            frame
                .locals
                .get(&id)
                .cloned()
                .ok_or_else(|| refused("unbound denial source local"))?,
        ));
    }
    let (base, projection) = pair(&place["kind"]["Projection"])?;
    let (root, value) = read(doc, frame, base)?;
    if projection == "Deref" {
        // Input references are explicit source roots. Internal references retain
        // their original target even through temporary reference locals.
        return match value {
            Expr::Borrow(root, value) => Ok((root, *value)),
            Expr::Atom(value)
                if matches!(
                    value.as_str(),
                    "store" | "program" | "env" | "storage" | "copyInput"
                ) =>
            {
                Ok((root, Expr::Atom(value)))
            }
            _ => Err(refused("denial dereference has another field root")),
        };
    }
    let (owner, variant, field) = doc.field(projection)?;
    need(
        doc.type_name(&base["ty"])? == owner,
        "denial field does not belong to the typed source root",
    )?;
    let path = variant.as_ref().map_or_else(
        || format!("{}.{field}", short(&owner)),
        |v| format!("{}.{v}.{field}", short(&owner)),
    );
    let value = match value {
        Expr::Record {
            owner: actual,
            variant: active,
            fields,
        } => {
            need(
                actual == owner && active == variant,
                "denial field reads another result branch or aggregate",
            )?;
            fields
                .get(&field)
                .cloned()
                .ok_or_else(|| refused("denial initialized field absent"))?
        }
        Expr::Atom(value) => Expr::Atom(format!("{value}.{path}")),
        _ => return Err(refused("unsupported denial source field origin")),
    };
    Ok((root.field(path), value))
}

fn clear(frame: &mut Frame, root: &Root) -> Result<(), Refusal> {
    let mut value = frame
        .locals
        .get_mut(&root.local)
        .ok_or_else(|| refused("moved denial local absent"))?;
    for field in &root.fields {
        let name = field
            .rsplit('.')
            .next()
            .ok_or_else(|| refused("invalid denial move field"))?;
        let Expr::Record { fields, .. } = value else {
            return Err(refused("unsupported partial denial move"));
        };
        value = fields
            .get_mut(name)
            .ok_or_else(|| refused("moved denial field absent"))?;
    }
    *value = Expr::Empty;
    Ok(())
}

fn operand(doc: &Document<'_>, frame: &mut Frame, value: &Value) -> Result<Expr, Refusal> {
    if let Some(place) = value.get("Move") {
        let (root, value) = read(doc, frame, place)?;
        need(
            !matches!(value, Expr::Empty),
            "denial moves an uninitialized source local",
        )?;
        clear(frame, &root)?;
        return Ok(value);
    }
    if let Some(place) = value.get("Copy") {
        let (root, value) = read(doc, frame, place)?;
        let ty = doc.resolve(&place["ty"])?;
        if let Some(reference) = ty.get("Ref") {
            need(
                array(reference)?[2] == "Shared",
                "denial copies a mutable source reference",
            )?;
        } else {
            need(
                !matches!(
                    doc.type_name(ty)?.as_str(),
                    "alloc::vec::Vec"
                        | "affectio::desc::State"
                        | "affectio::desc::Packet"
                        | "affectio::desc::Outcome"
                        | "affectio::desc::prepared::Materialized"
                        | "affectio::desc::prepared::PrepareError"
                        | "core::result::Result"
                        | "core::ops::control_flow::ControlFlow"
                ),
                "denial copies a non-Copy source owner or result",
            )?;
        }
        let mut owned = Vec::new();
        cells(&value, &root, &mut owned);
        need(
            owned.is_empty()
                && !matches!(
                    value,
                    Expr::Empty | Expr::Error(_) | Expr::Result { .. } | Expr::Branch { .. }
                ),
            "denial copies an owned or uninitialized source field",
        )?;
        return Ok(value);
    }
    if let Some(value) = value.get("Const") {
        need(
            value.pointer("/kind/Literal/Scalar/Unsigned") == Some(&json!(["Usize", "1"])),
            "unsupported denial source constant",
        )?;
        return Ok(Expr::Atom("1usize".into()));
    }
    Err(refused("unsupported denial operand mode"))
}

fn assign(
    doc: &Document<'_>,
    frame: &mut Frame,
    dest: &Value,
    value: &Value,
    copying: bool,
) -> Result<Expr, Refusal> {
    if let Some(value) = value.get("Use") {
        let (value, mode) = pair(value)?;
        need(mode == "Yes", "denial source use mode differs")?;
        return operand(doc, frame, value);
    }
    if let Some(value) = value.get("Ref") {
        need(
            matches!(
                value["kind"].as_str(),
                Some("Shared" | "Mut" | "TwoPhaseMut")
            ),
            "denial source borrow mode differs",
        )?;
        let (root, value) = read(doc, frame, &value["place"])?;
        return Ok(Expr::Borrow(root, Box::new(value)));
    }
    if let Some(value) = value.get("BinaryOp") {
        let parts = array(value)?;
        need(parts.len() == 3, "denial arithmetic arity differs")?;
        let operation = if parts[0] == json!({"Add":"Panic"}) {
            "add"
        } else if parts[0] == json!({"Sub":"Panic"}) {
            "sub"
        } else {
            return Err(refused("unsupported denial arithmetic"));
        };
        let left = operand(doc, frame, &parts[1])?;
        let right = operand(doc, frame, &parts[2])?;
        return Ok(Expr::Atom(format!(
            "{operation}({},{})",
            atom(&left)?,
            atom(&right)?
        )));
    }
    let (kind, fields) = pair(&value["Aggregate"])?;
    let parts = array(&kind["Adt"])?;
    need(
        parts.len() == 3 && parts[2].is_null(),
        "denial aggregate shape differs",
    )?;
    need(
        doc.resolve(&dest["ty"])?["Adt"]["id"] == parts[0]["id"],
        "denial aggregate has another typed initializer root",
    )?;
    let owner = doc.type_name(&dest["ty"])?;
    need(
        matches!(
            owner.as_str(),
            "affectio::desc::State"
                | "affectio::desc::Tag"
                | "affectio::desc::Packet"
                | "affectio::desc::Witness"
                | "affectio::desc::Outcome"
                | "affectio::desc::prepared::Materialized"
                | "core::option::Option"
                | "core::result::Result"
                | "Tuple"
        ),
        "unsupported denial aggregate",
    )?;
    let variant = if parts[1].is_null() {
        None
    } else {
        Some(nat(&parts[1])?)
    };
    let variant_name = variant.map(|v| doc.variant(&dest["ty"], v)).transpose()?;
    let fields = array(fields)?
        .iter()
        .map(|v| operand(doc, frame, v))
        .collect::<Result<Vec<_>, _>>()?;
    if owner == "affectio::desc::Tag" {
        need(
            variant_name.as_deref() == Some("Fault") && fields.is_empty(),
            "denial guard compares another tag",
        )?;
        return Ok(Expr::Atom("Fault".into()));
    }
    if owner == "affectio::desc::Outcome" {
        need(
            frame.cumulative_success && !frame.outcome_initialized,
            "Outcome is initialized before cumulative success",
        )?;
        frame.outcome_initialized = true;
    }
    let names = doc.fields(&dest["ty"], variant)?;
    need(
        names.len() == fields.len(),
        "denial initializer field arity differs",
    )?;
    let result = record(
        &owner,
        variant_name.as_deref(),
        names.into_iter().zip(fields),
    );
    if owner == "affectio::desc::State" && !copying {
        for (field, expected) in [
            ("key", "before.State.key"),
            ("epoch", "add(before.State.epoch,u64(writes))"),
            ("allowance", "sub(before.State.allowance,u64(writes))"),
            ("live", "before.State.live"),
        ] {
            need(
                atom(field_expr(&result, field)?)? == expected,
                "materialize State initializer has another field origin",
            )?;
        }
        let Expr::Vec(Some(prefix), _) = field_expr(&result, "prefix")? else {
            return Err(refused(
                "materialize State initializer loses its supplied prefix",
            ));
        };
        need(
            prefix.role == Role::Prefix,
            "materialize State initializer has another prefix root",
        )?;
    }
    Ok(result)
}

fn initialized_vec(frame: &mut Frame, role: Role, site: &str) -> Expr {
    let birth = frame.next_birth;
    frame.next_birth += 1;
    Expr::Vec(
        Some(Cell {
            id: site.into(),
            role,
            birth,
        }),
        Vec::new(),
    )
}

fn result(
    frame: &Frame,
    phase: Phase,
    site: &str,
    success: Expr,
    mapped: bool,
) -> Result<Expr, Refusal> {
    Ok(Expr::Result {
        success: Box::new(success),
        cause: Box::new(frame.cause(phase, site, mapped)?),
    })
}

fn check_atoms(args: &[Expr], expected: &[&str]) -> Result<(), Refusal> {
    need(args.len() == expected.len(), "denial call arity differs")?;
    for (arg, expected) in args.iter().zip(expected) {
        need(
            atom(arg)? == *expected,
            "denial call has another typed field origin",
        )?;
    }
    Ok(())
}

fn scalar_state(prefix: &str, bits: Expr) -> Expr {
    record(
        "affectio::desc::State",
        None,
        ["key", "epoch", "prefix", "allowance", "live"]
            .into_iter()
            .map(|field| {
                (
                    field.into(),
                    if field == "prefix" {
                        bits.clone()
                    } else {
                        Expr::Atom(format!("{prefix}.State.{field}"))
                    },
                )
            }),
    )
}

fn call(
    doc: &Document<'_>,
    frame: &mut Frame,
    call: &Value,
    site: &str,
    copying: bool,
) -> Result<Expr, Refusal> {
    let name = doc.callee(call)?;
    let args = array(&call["args"])?
        .iter()
        .map(|v| operand(doc, frame, v))
        .collect::<Result<Vec<_>, _>>()?;
    match name.as_str() {
        "affectio::desc::prepared::admit" => {
            check_atoms(&args, &["store", "program", "handle", "env", "limits"])?;
            let success = record(
                "affectio::desc::prepared::Admission",
                None,
                [
                    "renewed",
                    "step",
                    "bit",
                    "refusal",
                    "prefix_length",
                    "trace_length",
                    "event_count",
                ]
                .into_iter()
                .map(|f| (f.into(), Expr::Atom(format!("admission.Admission.{f}")))),
            );
            result(frame, Phase::Admission, site, success, true)
        }
        "alloc::vec::index" => {
            check_atoms(&args, &["store.Store.resources", "handle.Handle.key"])?;
            Ok(Expr::Borrow(
                Root::local(usize::MAX),
                Box::new(scalar_state(
                    "before",
                    Expr::Atom("before.State.prefix".into()),
                )),
            ))
        }
        "core::option::is_none" => {
            check_atoms(&args, &["admission.Admission.refusal"])?;
            Ok(Expr::Atom("writes".into()))
        }
        "reservation::booleans" | "reservation::events" | "reservation::packets" => {
            let (phase, role, length) = match name.as_str() {
                "reservation::booleans" if copying => {
                    (Phase::Copy, Role::Copy, "len(copyInput.State.prefix)")
                }
                "reservation::booleans" => (
                    Phase::Prefix,
                    Role::Prefix,
                    "admission.Admission.prefix_length",
                ),
                "reservation::events" => {
                    (Phase::Trace, Role::Trace, "admission.Admission.event_count")
                }
                _ => {
                    need(
                        frame.fault == Some(false),
                        "packet acquisition is on the wrong source branch",
                    )?;
                    (Phase::Packets, Role::History, "1usize")
                }
            };
            check_atoms(&args, &["storage", length])?;
            let success = initialized_vec(frame, role, site);
            result(frame, phase, site, success, false)
        }
        "affectio::desc::prepared::reservation_result" => {
            need(args.len() == 1, "denial reservation mapping arity differs")?;
            let Expr::Result { success, mut cause } = args.into_iter().next().unwrap() else {
                return Err(refused(
                    "denial reservation mapping loses its callback result",
                ));
            };
            need(!cause.mapped, "denial reservation error mapped twice")?;
            cause.mapped = true;
            Ok(Expr::Result { success, cause })
        }
        "core::result::branch" => {
            need(args.len() == 1, "denial try branch arity differs")?;
            let Expr::Result { success, cause } = args.into_iter().next().unwrap() else {
                return Err(refused("denial try branches another result"));
            };
            need(
                cause.mapped,
                "denial callback error bypasses PrepareError mapping",
            )?;
            Ok(Expr::Branch { success, cause })
        }
        "core::result::from_residual" => {
            need(args.len() == 1, "denial residual arity differs")?;
            let Expr::Error(cause) = args.into_iter().next().unwrap() else {
                return Err(refused("denial propagates another residual"));
            };
            need(frame.denied.is_none(), "denial residual propagated twice")?;
            frame.denied = Some(((*cause).clone(), site.into()));
            Ok(Expr::Error(cause))
        }
        "alloc::vec::deref" => {
            need(args.len() == 1, "denial slice arity differs")?;
            borrowed(&args[0])?;
            Ok(args[0].clone())
        }
        "alloc::vec::len" => {
            need(copying && args.len() == 1, "unexpected denial length call")?;
            Ok(Expr::Atom(format!("len({})", atom(&args[0])?)))
        }
        "core::convert::num::from" => {
            check_atoms(&args, &["writes"])?;
            Ok(Expr::Atom("u64(writes)".into()))
        }
        "affectio::desc::prepared::fill_prefix" | "affectio::desc::prepared::append_copy" => {
            need(
                name == if copying {
                    "affectio::desc::prepared::append_copy"
                } else {
                    "affectio::desc::prepared::fill_prefix"
                },
                "denial initializer uses another helper",
            )?;
            let expected = if copying {
                vec!["copyInput.State.prefix"]
            } else {
                vec!["before.State.prefix", "writes", "admission.Admission.bit"]
            };
            need(
                args.len() == expected.len() + 1,
                "denial initializer call arity differs",
            )?;
            check_atoms(&args[1..], &expected)?;
            let Expr::Vec(Some(cell), elements) = &args[0] else {
                return Err(refused("denial initializer has no acquired buffer"));
            };
            need(
                elements.is_empty() && cell.role == if copying { Role::Copy } else { Role::Prefix },
                "denial initializer fills another owned buffer",
            )?;
            Ok(args[0].clone())
        }
        "affectio::desc::prepared::fill_trace" => {
            need(args.len() == 5, "denial trace initializer arity differs")?;
            check_atoms(
                &args[1..],
                &[
                    "admission.Admission.refusal",
                    "before.State.key",
                    "admission.Admission.step.Step.kind",
                    "admission.Admission.bit",
                ],
            )?;
            let Expr::Vec(Some(cell), _) = &args[0] else {
                return Err(refused("trace initializer has no acquired buffer"));
            };
            need(
                cell.role == Role::Trace,
                "trace initializer fills another buffer",
            )?;
            Ok(record(
                "Tuple",
                None,
                [
                    ("0".into(), Expr::Atom("tag".into())),
                    ("1".into(), args[0].clone()),
                ],
            ))
        }
        "affectio::desc::eq" => {
            check_atoms(&args, &["tag", "Fault"])?;
            Ok(Expr::FaultCondition)
        }
        "alloc::vec::new" => {
            need(
                args.is_empty() && frame.fault == Some(true),
                "empty history is on another branch",
            )?;
            Ok(Expr::Vec(None, Vec::new()))
        }
        "affectio::desc::prepared::copy_state" => {
            need(
                !copying && args.len() == 2 && frame.fault == Some(false),
                "copy_state is on another source branch",
            )?;
            need(
                atom(&args[1])? == "storage",
                "copy_state uses another provider",
            )?;
            let (_, state) = borrowed(&args[0])?;
            let Expr::Vec(Some(prefix), _) = field_expr(state, "prefix")? else {
                return Err(refused(
                    "copy_state does not borrow the initialized state prefix",
                ));
            };
            need(
                prefix.role == Role::Prefix,
                "copy_state borrows another State root",
            )?;
            let has_view = frame
                .initialized()?
                .iter()
                .any(|(cell, _)| cell.role == Role::View);
            let (phase, role) = if has_view {
                (Phase::Resource, Role::Resource)
            } else {
                (Phase::View, Role::View)
            };
            let mut success = state.clone();
            let Expr::Record { fields, .. } = &mut success else {
                return Err(refused("copy_state input is not State"));
            };
            fields.insert("prefix".into(), initialized_vec(frame, role, site));
            result(frame, phase, site, success, true)
        }
        "alloc::vec::push" => {
            need(
                args.len() == 2 && frame.fault == Some(false),
                "denial packet push shape differs",
            )?;
            let (root, previous) = borrowed(&args[0])?;
            let Expr::Vec(Some(cell), elements) = previous else {
                return Err(refused("packet push has no history backing"));
            };
            need(
                cell.role == Role::History && elements.is_empty() && root.fields.is_empty(),
                "packet push has another history root",
            )?;
            let Expr::Vec(Some(view), _) = field_expr(field_expr(&args[1], "view")?, "prefix")?
            else {
                return Err(refused(
                    "packet initializer loses its initialized view prefix",
                ));
            };
            need(
                view.role == Role::View,
                "packet initializer moves another view field",
            )?;
            frame.locals.insert(
                root.local,
                Expr::Vec(Some(cell.clone()), vec![args[1].clone()]),
            );
            Ok(Expr::Atom("unit".into()))
        }
        "affectio::desc::prepared::fill_cumulative" => {
            need(args.len() == 4, "denial cumulative arity differs")?;
            check_atoms(
                &args[..3],
                &[
                    "storage",
                    "admission.Admission.trace_length",
                    "store.Store.trace",
                ],
            )?;
            let (_, trace) = borrowed(&args[3])?;
            let Expr::Vec(Some(cell), _) = trace else {
                return Err(refused("cumulative call has no initialized trace"));
            };
            need(
                cell.role == Role::Trace,
                "cumulative call borrows another trace root",
            )?;
            let phase = match frame.fault {
                Some(true) => Phase::FaultCumulative,
                Some(false) => Phase::Cumulative,
                None => return Err(refused("cumulative call precedes tag branch")),
            };
            let success = initialized_vec(frame, Role::Cumulative, site);
            result(frame, phase, site, success, true)
        }
        _ => Err(refused("unsupported preparation source call")),
    }
}

fn execute(
    doc: &Document<'_>,
    block: &Value,
    frames: Vec<Frame>,
    path: &str,
    depth: usize,
    copying: bool,
    budget: &mut usize,
) -> Result<Vec<Frame>, Refusal> {
    need(depth <= 24, "denial branch depth exceeded")?;
    let mut frames = frames;
    for (i, statement) in array(&block["statements"])?.iter().enumerate() {
        *budget = budget
            .checked_sub(1)
            .ok_or_else(|| refused("denial source statement budget exceeded"))?;
        let site = format!("{path}/{i}");
        let kind = &statement["kind"];
        let mut next = Vec::new();
        for mut frame in frames {
            if frame.returned {
                next.push(frame);
                continue;
            }
            if kind == "Return" {
                frame.returned = true;
            } else if let Some(values) = kind.get("Assign") {
                let (dest, value) = pair(values)?;
                let value = assign(doc, &mut frame, dest, value, copying)?;
                frame.locals.insert(nat(&dest["kind"]["Local"])?, value);
            } else if let Some(value) = kind.get("Call") {
                let value = &value["call"];
                let result = call(doc, &mut frame, value, &site, copying)?;
                frame
                    .locals
                    .insert(nat(&value["dest"]["kind"]["Local"])?, result);
            } else if let Some(value) = kind.get("Drop") {
                need(
                    matches!(value["kind"].as_str(), Some("Conditional" | "Precise")),
                    "denial drop mode differs",
                )?;
                let callee = doc.name(
                    "fun_decls",
                    nat(&value["fn_ptr"]["kind"]["Fun"]["Regular"])?,
                )?;
                need(
                    matches!(
                        callee.as_str(),
                        "core::result::Result::drop_glue"
                            | "core::ops::control_flow::ControlFlow::drop_glue"
                            | "alloc::vec::Vec::drop_glue"
                            | "affectio::desc::State::drop_glue"
                            | "affectio::desc::Packet::drop_glue"
                            | "core::option::Option::drop_glue"
                            | "affectio::<tuple_2>::drop_glue"
                            | "affectio::desc::Outcome::drop_glue"
                            | "affectio::desc::prepared::Materialized::drop_glue"
                    ),
                    "unreviewed preparation drop source callee",
                )?;
                let (root, expr) = read(doc, &frame, &value["place"])?;
                let mut owned = Vec::new();
                cells(&expr, &root, &mut owned);
                if !owned.is_empty() && frame.denied.is_some() {
                    frame.dropped.push((
                        root.clone(),
                        owned.iter().map(|(cell, _)| cell.id.clone()).collect(),
                    ));
                }
                clear(&mut frame, &root)?;
            } else if let Some(value) = kind.get("Switch") {
                if let Some(parts) = value.get("Match") {
                    let parts = array(parts)?;
                    need(
                        parts.len() == 3 && parts[2].is_null(),
                        "denial try match fallback differs",
                    )?;
                    let (root, expr) = read(doc, &frame, &parts[0])?;
                    let Expr::Branch { success, cause } = expr else {
                        return Err(refused("denial match branches another result"));
                    };
                    let branches = array(&parts[1])?;
                    need(
                        branches.len() == 2 && root.fields.is_empty(),
                        "denial try omits a result branch",
                    )?;
                    let mut seen = BTreeSet::new();
                    for branch in branches {
                        let (ids, body) = pair(branch)?;
                        let ids = array(ids)?;
                        need(ids.len() == 1, "denial try coalesces result branches")?;
                        let variant = doc.variant(&parts[0]["ty"], nat(&ids[0])?)?;
                        need(
                            matches!(variant.as_str(), "Continue" | "Break")
                                && seen.insert(variant.clone()),
                            "denial try branch differs",
                        )?;
                        let mut branch_frame = frame.clone();
                        let payload = if variant == "Continue" {
                            if matches!(cause.phase, Phase::Cumulative | Phase::FaultCumulative) {
                                branch_frame.cumulative_success = true;
                            }
                            (*success).clone()
                        } else {
                            Expr::Error(cause.clone())
                        };
                        branch_frame.locals.insert(
                            root.local,
                            record(
                                "core::ops::control_flow::ControlFlow",
                                Some(&variant),
                                [("0".into(), payload)],
                            ),
                        );
                        next.extend(execute(
                            doc,
                            body,
                            vec![branch_frame],
                            &format!("{site}/{variant}"),
                            depth + 1,
                            copying,
                            budget,
                        )?);
                    }
                } else if let Some(parts) = value.get("If") {
                    let parts = array(parts)?;
                    need(parts.len() == 3, "denial fault branch arity differs")?;
                    need(
                        matches!(operand(doc, &mut frame, &parts[0])?, Expr::FaultCondition)
                            && frame.fault.is_none(),
                        "denial If tests another branch condition",
                    )?;
                    for (fault, body) in [(true, &parts[1]), (false, &parts[2])] {
                        let mut branch = frame.clone();
                        branch.fault = Some(fault);
                        next.extend(execute(
                            doc,
                            body,
                            vec![branch],
                            &format!("{site}/{fault}"),
                            depth + 1,
                            copying,
                            budget,
                        )?);
                    }
                } else {
                    return Err(refused("unsupported preparation source switch"));
                }
                continue;
            } else if let Some(id) = kind.get("StorageLive") {
                frame.locals.insert(nat(id)?, Expr::Empty);
            } else if let Some(id) = kind.get("StorageDead") {
                let id = nat(id)?;
                if let Some(value) = frame.locals.get(&id) {
                    let mut owned = Vec::new();
                    cells(value, &Root::local(id), &mut owned);
                    need(
                        owned.is_empty(),
                        "denial source ends storage with an initialized owned field",
                    )?;
                }
                frame.locals.remove(&id);
            } else if !(kind.get("Borrowck").is_some() || kind == "Nop") {
                return Err(refused("unsupported preparation normal source statement"));
            }
            next.push(frame);
        }
        need(next.len() <= 10, "denial source path bound exceeded")?;
        frames = next;
    }
    Ok(frames)
}

fn validate_copy(doc: &Document<'_>) -> Result<(), Refusal> {
    let mut budget = 4096;
    let paths = execute(
        doc,
        doc.body(doc.find("affectio::desc::prepared::copy_state")?)?,
        vec![Frame::new(&["copyInput", "storage"])],
        "copy_state",
        0,
        true,
        &mut budget,
    )?;
    need(
        paths.len() == 2 && paths.iter().all(|p| p.returned),
        "copy_state does not retain exactly both returns",
    )?;
    let mut success = false;
    let mut denial = false;
    for path in paths {
        match path.locals.get(&0) {
            Some(Expr::Error(cause)) => {
                need(
                    cause.phase == Phase::Copy
                        && cause.mapped
                        && cause.initialized.is_empty()
                        && !denial,
                    "copy_state denial initializes or loses its owner",
                )?;
                denial = true;
            }
            Some(Expr::Record {
                owner,
                variant,
                fields,
            }) if owner == "core::result::Result" && variant.as_deref() == Some("Ok") => {
                need(!success, "copy_state repeats success")?;
                let state = fields
                    .get("0")
                    .ok_or_else(|| refused("copy_state returned State absent"))?;
                for field in ["key", "epoch", "allowance", "live"] {
                    need(
                        atom(field_expr(state, field)?)? == format!("copyInput.State.{field}"),
                        "copy_state initializes State from another input field",
                    )?;
                }
                let Expr::Vec(Some(cell), elements) = field_expr(state, "prefix")? else {
                    return Err(refused("copy_state return has no initialized prefix"));
                };
                need(
                    cell.role == Role::Copy && elements.is_empty(),
                    "copy_state returns another acquired prefix",
                )?;
                success = true;
            }
            _ => return Err(refused("copy_state returns an unsupported source value")),
        }
    }
    need(success && denial, "copy_state result coverage differs")
}

fn project(raw: &Value) -> Result<Vec<Cut>, Refusal> {
    let doc = Document::new(raw)?;
    validate_copy(&doc)?;
    let mut budget = 8192;
    let paths = execute(
        &doc,
        doc.body(doc.find("affectio::desc::prepared::materialize")?)?,
        vec![Frame::new(&[
            "store", "program", "handle", "env", "limits", "storage",
        ])],
        "materialize",
        0,
        false,
        &mut budget,
    )?;
    need(
        paths.len() == 10 && paths.iter().all(|p| p.returned),
        "materialize source return coverage differs",
    )?;
    let mut cuts = Vec::new();
    let mut success = BTreeSet::new();
    for path in paths {
        if let Some((cause, residual)) = path.denied {
            need(
                matches!(path.locals.get(&0), Some(Expr::Error(returned)) if returned.call == cause.call),
                "materialize returns another denial residual",
            )?;
            let expected: BTreeSet<_> = cause
                .initialized
                .iter()
                .map(|(cell, _)| cell.id.clone())
                .collect();
            let dropped: Vec<_> = path
                .dropped
                .iter()
                .flat_map(|(_, ids)| ids.iter().cloned())
                .collect();
            need(
                dropped.len() == expected.len()
                    && dropped.iter().cloned().collect::<BTreeSet<_>>() == expected,
                "denial source drops omit or duplicate initialized field origins",
            )?;
            let initialized = cause
                .initialized
                .into_iter()
                .map(|(cell, root)| {
                    let location = match cell.role {
                        Role::Prefix => "statePrefix",
                        Role::Trace => "trace",
                        Role::History => match cause.phase {
                            Phase::View => "innerHistory",
                            Phase::Resource => "tupleHistory",
                            Phase::Cumulative => "history",
                            _ => {
                                return Err(refused(
                                    "history is initialized at another denial cut",
                                ));
                            }
                        },
                        Role::View => match cause.phase {
                            Phase::Resource => "tuplePacketView",
                            Phase::Cumulative => "packetView",
                            _ => {
                                return Err(refused(
                                    "packet view is initialized at another denial cut",
                                ));
                            }
                        },
                        Role::Resource if cause.phase == Phase::Cumulative => "resourcePrefix",
                        _ => {
                            return Err(refused("unexpected initialized allocation at denial cut"));
                        }
                    };
                    Ok(Located {
                        location: location.into(),
                        root,
                        acquisition: cell.id,
                    })
                })
                .collect::<Result<Vec<_>, Refusal>>()?;
            let cleanup = initialized
                .iter()
                .rev()
                .map(|v| v.location.clone())
                .collect();
            cuts.push(Cut {
                phase: cause.phase,
                call: cause.call,
                residual,
                initialized,
                cleanup,
                source_drops: path.dropped.into_iter().map(|(root, _)| root).collect(),
            });
        } else {
            need(
                path.outcome_initialized && path.cumulative_success && success.insert(path.fault),
                "materialize success is duplicated or precedes initialization",
            )?;
        }
    }
    cuts.sort_by_key(|cut| cut.phase);
    need(
        cuts.len() == 8
            && cuts.iter().map(|c| c.phase).collect::<BTreeSet<_>>().len() == 8
            && success.len() == 2,
        "denial source cut coverage differs",
    )?;
    Ok(cuts)
}

/// Exact admitted compiler bytes together with their decoded initialized cuts.
#[derive(Debug)]
pub struct PreparedDenialAudit<'a> {
    input: LlbcDocument<'a>,
    digest: String,
    cuts: Vec<Cut>,
    source: Value,
}

impl<'a> PreparedDenialAudit<'a> {
    /// The same unmodified complete compiler document checked by this profile.
    pub const fn document(&self) -> LlbcDocument<'a> {
        self.input
    }

    /// Render typed source evidence without asserting native cleanup execution.
    ///
    /// # Errors
    /// Refuses serialization failure or output beyond the fixed evidence bound.
    pub fn report_json(&self) -> Result<String, Refusal> {
        bounded(serde_json::to_string(&json!({"format":FORMAT,"scope":"Initialized typed source field results, moves and returning propagation cuts only. Exclusive backing retirement, native release execution, termination and cost remain primitive adequacy obligations.","input_sha256":sha(self.input.as_str().as_bytes()),"normalized_sha256":self.digest,"cuts":self.cuts,"source":self.source})).map_err(|_| refused("cannot render denial source evidence"))?)
    }

    /// Emit the source-decoded finite descriptors and their Lean recipe check.
    ///
    /// # Errors
    /// Refuses generated output beyond the fixed bound.
    pub fn lean_program(&self) -> Result<String, Refusal> {
        bounded(format!(
            "-- Generated by Horatio from actual pinned materialize/copy_state LLBC.\n-- Admitted normalized source SHA256: {}\n-- Native field/backing release realization, termination and cost are separate.\nimport Minerva.Verification.Desc.PreparedDenialContact\n\nnamespace Desc.PreparedDenialProgram\n\nopen Minerva.Verification.Desc.PreparedDenial.Contact\n\ndef program : List Descriptor := [\n  {}]\n\ntheorem checked : check program = true := by decide\n\n/-- info: 'Desc.PreparedDenialProgram.program' does not depend on any axioms -/\n#guard_msgs in\n#print axioms program\n/-- info: 'Desc.PreparedDenialProgram.checked' does not depend on any axioms -/\n#guard_msgs in\n#print axioms checked\n\nend Desc.PreparedDenialProgram",
            self.digest,
            self.cuts
                .iter()
                .map(Cut::lean)
                .collect::<Vec<_>>()
                .join(",\n  ")
        ))
    }
}

fn bounded(text: String) -> Result<String, Refusal> {
    need(text.len() <= MAX_OUTPUT, "denial output bound exceeded")?;
    Ok(text)
}

/// Authenticate complete source and compiler artifacts, then decode the cuts.
///
/// The exact whole-document profile retains moves, typed fields, branches,
/// conditional drops and unwind topology. Locations, metadata and destination
/// paths follow the existing source-contact normalization. A successful audit
/// establishes syntax admission, not native execution or primitive adequacy.
///
/// # Errors
/// Refuses source/profile drift, unsupported shapes, incorrect origins or bounds.
pub fn audit_prepared_denial<'a>(
    input: LlbcDocument<'a>,
    sources: &[(&str, &str)],
) -> Result<PreparedDenialAudit<'a>, Refusal> {
    let raw = parse_exact(input.as_str())?;
    let pins: Value =
        serde_json::from_str(BINDINGS).map_err(|_| refused("invalid denial source pins"))?;
    need(
        pins["format"] == FORMAT,
        "denial source profile format differs",
    )?;
    source::check_sources(&raw, &pins, sources)?;
    let normalized = source::normalized(&raw)?;
    let digest = sha(serde_json::to_string(&normalized)
        .map_err(|_| refused("cannot encode denial source profile"))?
        .as_bytes());
    need(
        pins["normalized_sha256"].as_str() == Some(&digest),
        "complete denial source profile differs",
    )?;
    let source = source::selected(&raw)?;
    let retained = crate::encoding::parse(SELECTED, MAX_OUTPUT, 128, 1_000_000)
        .map_err(|_| refused("invalid retained denial typed closure"))?;
    need(source == retained, "retained denial typed closure differs")?;
    let cuts = project(&raw)?;
    let audit = PreparedDenialAudit {
        input,
        digest,
        cuts,
        source,
    };
    audit.report_json()?;
    audit.lean_program()?;
    Ok(audit)
}

#[cfg(test)]
mod tests;
