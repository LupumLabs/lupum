//! Conservative owned-guard flow for a pinned, explicit primitive profile.
//!
//! Reports possible held places, not deadlock freedom or native execution proofs.
//! The input must be well-typed compiler output. Primitive meaning is assumed;
//! neither compiler adequacy nor the analysis soundness theorem is supplied here.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;

use serde::Serialize;
use serde_json::Value;

use super::storage::{Role, Shape, ShapeId, Storage};
use super::{Control, EdgeKind};
use crate::{LlbcDocument, Refusal, parse_exact};

mod profile;
use profile::{Model, Primitive};

#[cfg(test)]
mod tests;

const MAX_BLOCKS: usize = 128;
const MAX_LOCALS: usize = 128;
const MAX_LEAVES: usize = 256;
const MAX_STEPS: usize = 65536;
const MAX_DEPTH: usize = 16;

/// Refusal category; unsupported input never becomes an empty resource set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    /// Input does not have the admitted compiler encoding.
    Malformed,
    /// A place is invalid or crosses an unsupported ownership boundary.
    Place,
    /// A type has no interpretation in this primitive profile.
    Type,
    /// An operation has no interpretation in this profile.
    Operation,
    /// A callee is not one of the modeled standard-library operations.
    Callee,
    /// A write could erase a resource without a modeled release.
    Overwrite,
    /// A resource-bearing value would be copied.
    Copy,
    /// Finite analysis capacity was exhausted.
    Limit,
}

/// Location of an analysis refusal in the unchanged compiler body.
#[derive(Debug)]
pub struct Error {
    reason: Reason,
    block: Option<usize>,
    statement: Option<usize>,
    source: Option<Refusal>,
}

impl Error {
    /// Stable refusal category.
    pub const fn reason(&self) -> Reason {
        self.reason
    }

    /// Original block index, when interpretation reached a block.
    pub const fn block(&self) -> Option<usize> {
        self.block
    }

    /// Original statement index; absent for terminators or admission failures.
    pub const fn statement(&self) -> Option<usize> {
        self.statement
    }
}

impl From<Reason> for Error {
    fn from(reason: Reason) -> Self {
        Self {
            reason,
            block: None,
            statement: None,
            source: None,
        }
    }
}

impl From<Refusal> for Error {
    fn from(source: Refusal) -> Self {
        Self {
            source: Some(source),
            ..Reason::Malformed.into()
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ULLBC guard flow: {:?}", self.reason)?;
        if let Some(block) = self.block {
            write!(f, " at block {block}")?;
        }
        if let Some(statement) = self.statement {
            write!(f, ", statement {statement}")?;
        }
        if let Some(source) = &self.source {
            write!(f, ": {source}")?;
        }
        Ok(())
    }
}

impl std::error::Error for Error {}

type Result<T> = std::result::Result<T, Reason>;

/// A compiler field selector. Variant identity remains part of the path.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct Field {
    variant: Option<usize>,
    index: usize,
}

/// An owned leaf in one function's local storage; not a global lock identity.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct HeldPlace {
    local: usize,
    fields: Vec<Field>,
}

impl HeldPlace {
    fn root(local: usize) -> Self {
        Self {
            local,
            fields: Vec::new(),
        }
    }

    fn contains(&self, other: &Self) -> bool {
        self.local == other.local && other.fields.starts_with(&self.fields)
    }

    fn child(&self, variant: Option<usize>, index: usize) -> Self {
        let mut result = self.clone();
        result.fields.push(Field { variant, index });
        result
    }
}

#[derive(Clone, Debug)]
struct Place {
    owned: Option<HeldPlace>,
    shape: ShapeId,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct State {
    held: BTreeSet<HeldPlace>,
    discriminants: Vec<Option<HeldPlace>>,
}

impl State {
    fn join(&mut self, other: &Self) -> bool {
        let before = self.clone();
        for leaf in &other.held {
            self.held.insert(leaf.clone());
        }
        // Indexed traversal avoids the pinned extractor's mutable-iterator clash.
        let shared = self.discriminants.len().min(other.discriminants.len());
        for local in 0..shared {
            if self.discriminants[local] != other.discriminants[local] {
                self.discriminants[local] = None;
            }
        }
        *self != before
    }

    fn forget_discriminants(&mut self, place: &HeldPlace) {
        for local in 0..self.discriminants.len() {
            if local == place.local
                || self.discriminants[local]
                    .as_ref()
                    .is_some_and(|source| place.contains(source) || source.contains(place))
            {
                self.discriminants[local] = None;
            }
        }
    }

    fn remove(&mut self, place: &HeldPlace) {
        self.held.retain(|leaf| !place.contains(leaf));
        self.forget_discriminants(place);
    }
}

// Explicit roots avoid pinned Charon's incomplete inherent-method selection.
#[allow(dead_code)]
fn guard_join_extraction_root(state: &mut State, other: &State) -> bool {
    state.join(other)
}

#[allow(dead_code)]
fn guard_remove_extraction_root(state: &mut State, place: &HeldPlace) {
    state.remove(place);
}

/// One reachable potentially blocking operation under the primitive assumptions.
#[derive(Debug, Serialize)]
pub struct BlockingSite {
    block: usize,
    callee: u64,
    operation: Primitive,
    may_hold: Vec<HeldPlace>,
}

/// Conditional flow observations coupled to the original compiler artifact.
///
/// An empty local set excludes only tracked owned guards. Every blocking site
/// still requires accounting for ambient caller-held resources. Nonempty sets
/// are overapproximations, not concrete executions or deadlock counterexamples.
#[derive(Debug, Serialize)]
pub struct Report<'a> {
    #[serde(skip)]
    input: LlbcDocument<'a>,
    profile: &'static str,
    subject: u64,
    assumptions: [&'static str; 3],
    requires_no_ambient_guards: bool,
    blocking_sites: Vec<BlockingSite>,
    exit_may_hold: BTreeMap<usize, Vec<HeldPlace>>,
}

impl<'a> Report<'a> {
    /// Exact bytes supplying all local, field, and callee identities.
    pub const fn document(&self) -> LlbcDocument<'a> {
        self.input
    }
}

struct Analysis<'a> {
    storage: &'a Storage<'a>,
    model: Model<'a>,
    leaves: Vec<BTreeSet<HeldPlace>>,
}

fn array(value: &Value) -> Result<&[Value]> {
    value.as_array().map(Vec::as_slice).ok_or(Reason::Malformed)
}

fn index(value: &Value) -> Result<usize> {
    value
        .as_u64()
        .and_then(|n| usize::try_from(n).ok())
        .ok_or(Reason::Malformed)
}

fn tagged(value: &Value) -> Result<(&str, &Value)> {
    let map = value
        .as_object()
        .filter(|map| map.len() == 1)
        .ok_or(Reason::Malformed)?;
    let (key, value) = map.iter().next().ok_or(Reason::Malformed)?;
    Ok((key.as_str(), value))
}

impl Analysis<'_> {
    fn place(&self, value: &Value, depth: usize) -> Result<Place> {
        if depth > MAX_DEPTH {
            return Err(Reason::Limit);
        }
        let (kind, argument) = tagged(&value["kind"])?;
        match kind {
            "Local" => {
                let local = index(argument)?;
                let shape = self
                    .storage
                    .locals()
                    .get(local)
                    .ok_or(Reason::Place)?
                    .shape();
                Ok(Place {
                    owned: Some(HeldPlace::root(local)),
                    shape,
                })
            }
            "Projection" => {
                let [base, projection] = array(argument)? else {
                    return Err(Reason::Place);
                };
                let base = self.place(base, depth + 1)?;
                if projection == "Deref" {
                    let Shape::Reference { target, .. } = self.model.shape(base.shape) else {
                        return Err(Reason::Place);
                    };
                    return Ok(Place {
                        owned: None,
                        shape: *target,
                    });
                }
                let (kind, argument) = tagged(projection)?;
                if kind != "Field" {
                    return Err(Reason::Place);
                }
                let [owner, field] = array(argument)? else {
                    return Err(Reason::Place);
                };
                let field = index(field)?;
                let (variant, fields) = self.model.fields(base.shape, owner)?;
                let shape = *fields.get(field).ok_or(Reason::Place)?;
                Ok(Place {
                    owned: base.owned.map(|p| p.child(variant, field)),
                    shape,
                })
            }
            _ => Err(Reason::Place),
        }
    }

    fn operand(
        &self,
        value: &Value,
        state: &mut State,
    ) -> Result<(Option<Place>, BTreeSet<Vec<Field>>)> {
        let (kind, payload) = tagged(value)?;
        if kind == "Const" {
            self.model.constant(payload)?;
            return Ok((None, BTreeSet::new()));
        }
        if !matches!(kind, "Move" | "Copy") {
            return Err(Reason::Operation);
        }
        let place = self.place(payload, 0)?;
        let mut held = BTreeSet::new();
        if let Some(path) = &place.owned {
            for leaf in &state.held {
                if path.contains(leaf) {
                    held.insert(leaf.fields[path.fields.len()..].to_vec());
                }
            }
            if kind == "Copy" && self.model.has_guard(place.shape)? {
                return Err(Reason::Copy);
            }
            if kind == "Move" {
                state.remove(path);
            }
        } else if self.model.has_guard(place.shape)? {
            return Err(Reason::Place);
        }
        Ok((Some(place), held))
    }

    fn write(&self, place: &Place, held: BTreeSet<Vec<Field>>, state: &mut State) -> Result<()> {
        if let Some(path) = &place.owned {
            if state.held.iter().any(|leaf| path.contains(leaf)) {
                return Err(Reason::Overwrite);
            }
            state.forget_discriminants(path);
            for fields in held {
                let mut leaf = path.clone();
                leaf.fields.extend(fields);
                if !self.leaves[path.local].contains(&leaf) {
                    return Err(Reason::Type);
                }
                state.held.insert(leaf);
            }
        } else if !self.model.is_bool(place.shape) || !held.is_empty() {
            return Err(Reason::Place);
        }
        Ok(())
    }

    fn statement(&self, statement: &Value, state: &mut State) -> Result<()> {
        let value = &statement["kind"];
        if value == "Nop" {
            return Ok(());
        }
        let (kind, value) = tagged(value)?;
        if matches!(kind, "StorageLive" | "StorageDead") {
            let local = index(value)?;
            if local >= self.storage.locals().len() {
                return Err(Reason::Place);
            }
            // Storage lifetime alone never releases a held resource.
            state.forget_discriminants(&HeldPlace::root(local));
            return Ok(());
        }
        if kind != "Assign" {
            return Err(Reason::Operation);
        }
        let [destination, rvalue] = array(value)? else {
            return Err(Reason::Malformed);
        };
        let destination = self.place(destination, 0)?;
        let (kind, value) = tagged(rvalue)?;
        let mut origin = None;
        let mut held = BTreeSet::new();
        match kind {
            "Use" => {
                let [operand, retag] = array(value)? else {
                    return Err(Reason::Malformed);
                };
                if !matches!(retag.as_str(), Some("Yes" | "No")) {
                    return Err(Reason::Operation);
                }
                // Save before a move invalidates its source discriminant.
                if let Ok(("Move" | "Copy", source)) = tagged(operand) {
                    let source = self.place(source, 0)?;
                    if let Some(path) = source.owned.filter(|p| p.fields.is_empty()) {
                        origin = state.discriminants[path.local].clone();
                    }
                }
                let (source, resources) = self.operand(operand, state)?;
                if let Some(source) = source {
                    if source.shape != destination.shape {
                        return Err(Reason::Type);
                    }
                } else if !self.model.is_bool(destination.shape) {
                    return Err(Reason::Type);
                }
                held = resources;
            }
            "Ref" => {
                let source = self.place(&value["place"], 0)?;
                let Shape::Reference { mutable, target } = self.model.shape(destination.shape)
                else {
                    return Err(Reason::Type);
                };
                if *target != source.shape
                    || value["kind"] != if *mutable { "Mut" } else { "Shared" }
                {
                    return Err(Reason::Type);
                }
            }
            "Discriminant" => {
                let source = self.place(value, 0)?;
                if !self.model.is_result(source.shape) || !self.model.is_isize(destination.shape) {
                    return Err(Reason::Type);
                }
                origin = source.owned;
            }
            "Aggregate" => {
                let [kind, operands] = array(value)? else {
                    return Err(Reason::Malformed);
                };
                let (variant, fields) = self.model.aggregate(destination.shape, kind)?;
                let operands = array(operands)?;
                if operands.len() != fields.len() {
                    return Err(Reason::Type);
                }
                for (i, (operand, shape)) in operands.iter().zip(fields).enumerate() {
                    let (source, resources) = self.operand(operand, state)?;
                    if source.as_ref().map(|source| source.shape) != Some(*shape)
                        && !(source.is_none() && self.model.is_bool(*shape))
                    {
                        return Err(Reason::Type);
                    }
                    for suffix in resources {
                        let mut path = vec![Field { variant, index: i }];
                        path.extend(suffix);
                        held.insert(path);
                    }
                }
            }
            _ => return Err(Reason::Operation),
        }
        self.write(&destination, held, state)?;
        if let Some(path) = destination.owned.filter(|p| p.fields.is_empty()) {
            state.discriminants[path.local] = origin;
        }
        Ok(())
    }

    fn select(&self, state: &mut State, origin: &HeldPlace, variants: &BTreeSet<usize>) {
        state.held.retain(|leaf| {
            !origin.contains(leaf)
                || leaf
                    .fields
                    .get(origin.fields.len())
                    .and_then(|field| field.variant)
                    .is_none_or(|v| variants.contains(&v))
        });
    }
}

/// Interprets a bounded control graph under the built-in mutex/receiver profile.
///
/// Joins retain every possible held leaf. Precise drops remove leaves only on
/// normal return; unwind retains them conservatively. Both Result alternatives
/// carry resources until a compiler discriminant narrows the active alternative.
///
/// # Errors
/// Refuses unmodeled operations, unknown owned storage, resource-copy/overwrite,
/// invalid places, and bounded-analysis exhaustion. This is not a Rust validator.
pub fn inspect<'a>(control: &Control<'a>) -> std::result::Result<Report<'a>, Error> {
    let storage = super::storage::inspect(control)?;
    let document = parse_exact(control.document().as_str())?;
    if control.blocks().len() > MAX_BLOCKS || storage.locals().len() > MAX_LOCALS {
        return Err(Reason::Limit.into());
    }
    let model = Model::new(&storage, &document)?;
    let mut leaves = Vec::new();
    let mut count = 0;
    for (local, slot) in storage.locals().iter().enumerate() {
        let paths = model.leaves(slot.shape(), HeldPlace::root(local))?;
        count += paths.len();
        if count > MAX_LEAVES {
            return Err(Reason::Limit.into());
        }
        leaves.push(paths);
    }
    let mut entry = State {
        held: BTreeSet::new(),
        discriminants: vec![None; storage.locals().len()],
    };
    for (local, paths) in storage.locals().iter().zip(&leaves) {
        if local.role() == Role::Argument {
            entry.held.extend(paths.iter().cloned());
        }
    }
    let analysis = Analysis {
        storage: &storage,
        model,
        leaves,
    };
    let mut states = vec![None; control.blocks().len()];
    states[0] = Some(entry);
    let mut pending = VecDeque::from([0]);
    let mut sites: BTreeMap<usize, BlockingSite> = BTreeMap::new();
    let mut exits = BTreeMap::new();
    let mut steps = 0;
    while let Some(id) = pending.pop_front() {
        let block = &control.blocks()[id];
        let mut state = states[id].clone().ok_or(Reason::Malformed)?;
        let statements = array(&block.source()["statements"])?;
        for (i, statement) in statements.iter().enumerate() {
            steps += 1;
            if steps > MAX_STEPS {
                return Err(Error {
                    block: Some(id),
                    ..Reason::Limit.into()
                });
            }
            analysis
                .statement(statement, &mut state)
                .map_err(|reason| Error {
                    block: Some(id),
                    statement: Some(i),
                    ..reason.into()
                })?;
        }
        let (normal, selected) =
            analysis
                .transfer(block, &state, id, &mut sites)
                .map_err(|reason| Error {
                    block: Some(id),
                    ..reason.into()
                })?;
        if block.edges().is_empty() {
            exits.insert(id, state.held.iter().cloned().collect());
        }
        for edge in block.edges() {
            steps += 1;
            if steps > MAX_STEPS {
                return Err(Error {
                    block: Some(id),
                    ..Reason::Limit.into()
                });
            }
            let Some(state) = analysis
                .successor(block, edge, &state, &normal, selected.as_ref())
                .map_err(|reason| Error {
                    block: Some(id),
                    ..reason.into()
                })?
            else {
                continue;
            };
            let target = edge.target();
            let changed = if let Some(old) = &mut states[target] {
                old.join(&state)
            } else {
                states[target] = Some(state);
                true
            };
            if changed && !pending.contains(&target) {
                pending.push_back(target);
            }
        }
    }
    Ok(Report {
        input: control.document(),
        profile: "conditional-ullbc-mutex-guard-flow-v1",
        subject: control.subject().get(),
        assumptions: [
            "well_typed_pinned_compiler_input",
            "modeled_standard_primitive_effects",
            "ambient_resources_require_caller_analysis",
        ],
        requires_no_ambient_guards: !sites.is_empty(),
        blocking_sites: sites.into_values().collect(),
        exit_may_hold: exits,
    })
}

impl Analysis<'_> {
    fn transfer(
        &self,
        block: &super::Block,
        state: &State,
        id: usize,
        sites: &mut BTreeMap<usize, BlockingSite>,
    ) -> Result<(State, Option<HeldPlace>)> {
        let value = &block.source()["terminator"]["kind"];
        let mut normal = state.clone();
        let mut selected = None;
        if matches!(value.as_str(), Some("Return" | "UnwindResume")) {
            return Ok((normal, None));
        }
        let (kind, value) = tagged(value)?;
        match kind {
            "Abort" => return Ok((normal, None)),
            "Goto" => {}
            "Switch" => {
                if let Ok(("Move" | "Copy", operand)) = tagged(&value["discr"]) {
                    let source = self.place(operand, 0)?;
                    if let Some(path) = source.owned.filter(|p| p.fields.is_empty()) {
                        selected = normal.discriminants[path.local].clone();
                    }
                }
                let (_, resources) = self.operand(&value["discr"], &mut normal)?;
                if !resources.is_empty() {
                    return Err(Reason::Type);
                }
            }
            "Call" | "Drop" => {
                let callee = block.callee().ok_or(Reason::Callee)?.get();
                let operation = self.model.primitive(callee)?;
                let (argument, destination) = if kind == "Drop" {
                    if operation != Primitive::Drop {
                        return Err(Reason::Callee);
                    }
                    (self.place(&value["place"], 0)?, None)
                } else {
                    let call = &value["call"];
                    let [argument] = array(&call["args"])? else {
                        return Err(Reason::Callee);
                    };
                    let (argument, _) = self.operand(argument, &mut normal)?;
                    (
                        argument.ok_or(Reason::Callee)?,
                        Some(self.place(&call["dest"], 0)?),
                    )
                };
                self.model.call(
                    operation,
                    callee,
                    argument.shape,
                    destination.as_ref().map(|p| p.shape),
                )?;
                if operation.blocks() {
                    sites.insert(
                        id,
                        BlockingSite {
                            block: id,
                            callee,
                            operation,
                            may_hold: state.held.iter().cloned().collect(),
                        },
                    );
                }
                if operation == Primitive::Drop {
                    if let Some(path) = &argument.owned {
                        normal.remove(path);
                    } else {
                        return Err(Reason::Place);
                    }
                }
                if let Some(destination) = destination {
                    let mut resources = BTreeSet::new();
                    if operation == Primitive::Lock {
                        let path = destination.owned.as_ref().ok_or(Reason::Place)?;
                        for leaf in &self.leaves[path.local] {
                            if path.contains(leaf) {
                                resources.insert(leaf.fields[path.fields.len()..].to_vec());
                            }
                        }
                    }
                    self.write(&destination, resources, &mut normal)?;
                }
            }
            _ => return Err(Reason::Operation),
        }
        Ok((normal, selected))
    }

    fn successor(
        &self,
        block: &super::Block,
        edge: &super::Edge,
        state: &State,
        normal: &State,
        selected: Option<&HeldPlace>,
    ) -> Result<Option<State>> {
        // Called only after charging the edge visit. Never materialize all states
        // of a wide switch before enforcing the work budget.
        let mut next = if *edge.kind() == EdgeKind::Unwind {
            state.clone()
        } else {
            normal.clone()
        };
        if let Some(origin) = selected {
            let variants = match edge.kind() {
                EdgeKind::Case(value) => BTreeSet::from([profile::variant(value)?]),
                EdgeKind::Otherwise => {
                    let mut variants = BTreeSet::from([0, 1]);
                    for edge in block.edges() {
                        if let EdgeKind::Case(value) = edge.kind() {
                            variants.remove(&profile::variant(value)?);
                        }
                    }
                    variants
                }
                _ => return Err(Reason::Operation),
            };
            if variants.is_empty() {
                return Ok(None);
            }
            self.select(&mut next, origin, &variants);
        }
        Ok(Some(next))
    }
}
