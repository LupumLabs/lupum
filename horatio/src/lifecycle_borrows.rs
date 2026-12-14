//! Resolved reference context for the lifecycle accessor pair.
//!
//! The import preserves regions, places, call instantiation and cleanup. It is
//! structural evidence tied to compiler input, not a native borrowing semantics.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use serde::Serialize;
use serde_json::Value;

use crate::{LlbcDocument, Refusal, graph::has_name, parse_exact};

mod origins;
pub mod writer_route;

const MAX_VISITS: usize = 1_000_000;
const MAX_DEPTH: usize = 64;
const MAX_ITEMS: usize = 4096;
const MAX_LOCALS: usize = 32;
const MAX_STATEMENTS: usize = 64;
const MAX_EXPANDED_BYTES: usize = 8 * 1024 * 1024;

/// Classification of an unsupported or inconsistent accessor context.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    /// Malformed compiler encoding or ambiguous shared nodes.
    Encoding,
    /// Missing, ambiguous or inconsistent nominal declarations.
    Declaration,
    /// Unsupported type, binder or signature.
    Type,
    /// A projection disagrees with its local or nominal field type.
    Place,
    /// An instruction lies outside the reference-only fragment.
    Operation,
    /// A call or generic instantiation does not match the imported helper.
    Call,
    /// A traversal or output bound was exceeded.
    Limit,
}

/// Refusal at a compiler function and statement, when available.
#[derive(Debug)]
pub struct Error {
    reason: Reason,
    function: Option<usize>,
    statement: Option<usize>,
    source: Option<Refusal>,
}

impl Error {
    /// Stable refusal category.
    pub const fn reason(&self) -> Reason {
        self.reason
    }

    /// Function declaration slot in the input document.
    pub const fn function(&self) -> Option<usize> {
        self.function
    }

    /// Original statement identifier, including unwind statements.
    pub const fn statement(&self) -> Option<usize> {
        self.statement
    }
}

impl From<Reason> for Error {
    fn from(reason: Reason) -> Self {
        Self {
            reason,
            function: None,
            statement: None,
            source: None,
        }
    }
}

impl From<Refusal> for Error {
    fn from(source: Refusal) -> Self {
        Self {
            source: Some(source),
            ..Reason::Encoding.into()
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "lifecycle borrow context: {:?}", self.reason)?;
        if let Some(function) = self.function {
            write!(f, " in function {function}")?;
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

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
enum Region {
    Free(usize),
    Body(usize),
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
enum Ty {
    Parameter(usize),
    U32,
    Unit,
    Reference {
        region: Region,
        target: Box<Ty>,
    },
    Record {
        declaration: usize,
        regions: Vec<Region>,
        arguments: Vec<Ty>,
    },
}

impl Ty {
    // Inference-region occurrences differ across places in Charon's body encoding.
    // Keep them in the output; this comparison checks only value-type consistency.
    fn same_shape(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Reference { target: a, .. }, Self::Reference { target: b, .. }) => {
                a.same_shape(b)
            }
            (
                Self::Record {
                    declaration: a,
                    arguments: xs,
                    regions: rs,
                },
                Self::Record {
                    declaration: b,
                    arguments: ys,
                    regions: ss,
                },
            ) => {
                a == b
                    && rs.len() == ss.len()
                    && xs.len() == ys.len()
                    && xs.iter().zip(ys).all(|(x, y)| x.same_shape(y))
            }
            _ => self == other,
        }
    }

    fn substitute(&self, arguments: &[Ty], regions: &[Region]) -> Result<Self> {
        Ok(match self {
            Self::Parameter(index) => arguments.get(*index).ok_or(Reason::Type)?.clone(),
            Self::Reference {
                region: Region::Free(index),
                target,
            } => Self::Reference {
                region: regions.get(*index).ok_or(Reason::Type)?.clone(),
                target: Box::new(target.substitute(arguments, regions)?),
            },
            Self::Record {
                declaration,
                regions: inner,
                arguments: types,
            } => Self::Record {
                declaration: *declaration,
                regions: inner
                    .iter()
                    .map(|r| match r {
                        Region::Free(index) => regions.get(*index).cloned().ok_or(Reason::Type),
                        Region::Body(_) => Err(Reason::Type),
                    })
                    .collect::<Result<_>>()?,
                arguments: types
                    .iter()
                    .map(|t| t.substitute(arguments, regions))
                    .collect::<Result<_>>()?,
            },
            Self::Reference { .. } => return Err(Reason::Type),
            Self::U32 | Self::Unit => self.clone(),
        })
    }
}

#[derive(Debug, Serialize)]
struct Place {
    ty: Ty,
    kind: PlaceKind,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "snake_case")]
enum PlaceKind {
    Local(usize),
    Deref(Box<Place>),
    Field {
        base: Box<Place>,
        declaration: usize,
        field: usize,
    },
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "snake_case")]
enum BorrowKind {
    Mut,
    TwoPhaseMut,
}

#[derive(Debug, Serialize)]
struct Statement {
    id: usize,
    operation: Operation,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "snake_case")]
enum Operation {
    StorageLive(usize),
    StorageDead(usize),
    Borrow {
        destination: usize,
        kind: BorrowKind,
        place: Place,
    },
    Call {
        function: usize,
        regions: Vec<Region>,
        arguments: Vec<Ty>,
        moved: usize,
        destination: usize,
        unwind: Vec<Statement>,
    },
    Return,
    UnwindResume,
}

#[derive(Debug, Serialize)]
struct Function {
    declaration: usize,
    identity: Value,
    source: Value,
    generics: Value,
    receiver: Ty,
    returned: Ty,
    body_regions: usize,
    locals: Vec<Ty>,
    statements: Vec<Statement>,
}

/// Typed accessor bodies coupled to the exact, unmodified LLBC input.
///
/// All inference regions are retained. Shape checks do not solve region
/// constraints or establish loan validity, cleanup adequacy or native safety.
#[derive(Serialize)]
pub struct Context<'a> {
    #[serde(skip)]
    input: LlbcDocument<'a>,
    profile: &'static str,
    files: Vec<Value>,
    target: Value,
    options: Value,
    declarations: Vec<Value>,
    borrowed: Function,
    retiring: Function,
}

impl fmt::Debug for Context<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("Context")
            .field("input", &self.input)
            .field("profile", &self.profile)
            .field("borrowed", &self.borrowed.declaration)
            .field("retiring", &self.retiring.declaration)
            .finish_non_exhaustive()
    }
}

impl<'a> Context<'a> {
    /// Input defining every declaration, region, local and statement identifier.
    pub const fn document(&self) -> LlbcDocument<'a> {
        self.input
    }

    /// Render the reference-origin projection checked by Lean.
    ///
    /// The companion context retains types and regions. This projection does
    /// not establish loan validity or a correspondence to native execution.
    pub fn lean_origins(&self) -> std::result::Result<String, Error> {
        origins::render(self).map_err(Error::from)
    }
}

fn array(value: &Value) -> Result<&[Value]> {
    value.as_array().map(Vec::as_slice).ok_or(Reason::Encoding)
}

fn index(value: &Value) -> Result<usize> {
    value
        .as_u64()
        .and_then(|n| usize::try_from(n).ok())
        .ok_or(Reason::Encoding)
}

fn fields(value: &Value, expected: &[&str]) -> Result<()> {
    let map = value.as_object().ok_or(Reason::Encoding)?;
    if map.len() != expected.len() || expected.iter().any(|key| !map.contains_key(*key)) {
        return Err(Reason::Encoding);
    }
    Ok(())
}

fn tag(value: &Value) -> Result<(&str, &Value)> {
    let map = value
        .as_object()
        .filter(|m| m.len() == 1)
        .ok_or(Reason::Encoding)?;
    let (name, value) = map.iter().next().ok_or(Reason::Encoding)?;
    Ok((name, value))
}

fn binders(value: &Value, types: usize, regions: usize) -> Result<()> {
    for (name, count) in [("types", types), ("regions", regions)] {
        let parameters = array(&value[name])?;
        if parameters.len() != count
            || parameters
                .iter()
                .enumerate()
                .any(|(i, p)| p["index"].as_u64() != Some(i as u64))
        {
            return Err(Reason::Type);
        }
    }
    for name in ["const_generics", "trait_clauses", "trait_type_constraints"] {
        if !array(&value[name])?.is_empty() {
            return Err(Reason::Type);
        }
    }
    Ok(())
}

struct Nodes<'a> {
    definitions: BTreeMap<usize, &'a Value>,
    references: BTreeSet<usize>,
    remaining: usize,
    bytes: usize,
}

impl<'a> Nodes<'a> {
    fn new(value: &'a Value) -> Result<Self> {
        let mut nodes = Self {
            definitions: BTreeMap::new(),
            references: BTreeSet::new(),
            remaining: MAX_VISITS,
            bytes: MAX_EXPANDED_BYTES,
        };
        nodes.scan(value, 0)?;
        if nodes
            .references
            .iter()
            .any(|id| !nodes.definitions.contains_key(id))
        {
            return Err(Reason::Encoding);
        }
        Ok(nodes)
    }

    fn scan(&mut self, value: &'a Value, depth: usize) -> Result<()> {
        self.remaining = self.remaining.checked_sub(1).ok_or(Reason::Limit)?;
        if depth > MAX_DEPTH {
            return Err(Reason::Limit);
        }
        match value {
            Value::Object(map) => {
                if let Some(parts) = map.get("HashConsedValue") {
                    let [id, body] = array(parts)? else {
                        return Err(Reason::Encoding);
                    };
                    if map.len() != 1 || self.definitions.insert(index(id)?, body).is_some() {
                        return Err(Reason::Encoding);
                    }
                } else if let Some(id) = map.get("Deduplicated") {
                    if map.len() != 1 {
                        return Err(Reason::Encoding);
                    }
                    self.references.insert(index(id)?);
                }
                for value in map.values() {
                    self.scan(value, depth + 1)?;
                }
            }
            Value::Array(values) => {
                for value in values {
                    self.scan(value, depth + 1)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn resolve(&self, value: &'a Value) -> Result<&'a Value> {
        if let Some(parts) = value.get("HashConsedValue") {
            return Ok(&array(parts)?[1]);
        }
        if let Some(id) = value.get("Deduplicated") {
            return self
                .definitions
                .get(&index(id)?)
                .copied()
                .ok_or(Reason::Encoding);
        }
        Ok(value)
    }

    fn expand(&mut self, value: &'a Value, depth: usize) -> Result<Value> {
        self.remaining = self.remaining.checked_sub(1).ok_or(Reason::Limit)?;
        if depth > MAX_DEPTH {
            return Err(Reason::Limit);
        }
        let resolved = self.resolve(value)?;
        if value.get("HashConsedValue").is_some() || value.get("Deduplicated").is_some() {
            return self.expand(resolved, depth + 1);
        }
        let bytes = match value {
            Value::String(text) => text.len().saturating_mul(6).saturating_add(2),
            Value::Object(map) => map.keys().try_fold(2_usize, |size, key| {
                size.checked_add(key.len().saturating_mul(6).saturating_add(4))
                    .ok_or(Reason::Limit)
            })?,
            _ => 32,
        };
        self.bytes = self.bytes.checked_sub(bytes).ok_or(Reason::Limit)?;
        Ok(match value {
            Value::Object(map) => Value::Object(
                map.iter()
                    .map(|(k, v)| Ok((k.clone(), self.expand(v, depth + 1)?)))
                    .collect::<Result<_>>()?,
            ),
            Value::Array(values) => Value::Array(
                values
                    .iter()
                    .map(|v| self.expand(v, depth + 1))
                    .collect::<Result<_>>()?,
            ),
            other => other.clone(),
        })
    }
}

fn region(value: &Value, free: usize, body: Option<usize>) -> Result<Region> {
    match tag(value)? {
        ("Var", value) => {
            let ("Free", value) = tag(value)? else {
                return Err(Reason::Type);
            };
            let id = index(value)?;
            if body.is_some() || id >= free {
                return Err(Reason::Type);
            }
            Ok(Region::Free(id))
        }
        ("Body", value) => {
            let id = index(value)?;
            if body.is_none_or(|bound| id >= bound) {
                return Err(Reason::Type);
            }
            Ok(Region::Body(id))
        }
        _ => Err(Reason::Type),
    }
}

struct Model {
    retiring: usize,
    borrowed: usize,
    declarations: Vec<Value>,
}

impl Model {
    fn ty(
        &self,
        value: &Value,
        parameters: usize,
        regions: usize,
        body: Option<usize>,
        depth: usize,
    ) -> Result<Ty> {
        if depth > 16 {
            return Err(Reason::Limit);
        }
        match tag(value)? {
            ("TypeVar", value) => {
                let ("Free", value) = tag(value)? else {
                    return Err(Reason::Type);
                };
                let id = index(value)?;
                if id >= parameters {
                    return Err(Reason::Type);
                }
                Ok(Ty::Parameter(id))
            }
            ("Literal", value) if value == &serde_json::json!({"UInt": "U32"}) => Ok(Ty::U32),
            ("Ref", value) => {
                let [lifetime, target, kind] = array(value)? else {
                    return Err(Reason::Type);
                };
                if kind != "Mut" {
                    return Err(Reason::Type);
                }
                Ok(Ty::Reference {
                    region: region(lifetime, regions, body)?,
                    target: Box::new(self.ty(target, parameters, regions, body, depth + 1)?),
                })
            }
            ("Adt", value) => {
                fields(value, &["id", "generics"])?;
                let generic = &value["generics"];
                fields(
                    generic,
                    &["regions", "types", "const_generics", "trait_refs"],
                )?;
                if !array(&generic["const_generics"])?.is_empty()
                    || !array(&generic["trait_refs"])?.is_empty()
                {
                    return Err(Reason::Type);
                }
                let arguments = array(&generic["types"])?;
                let lifetimes = array(&generic["regions"])?;
                if value["id"] == "Tuple" && arguments.is_empty() && lifetimes.is_empty() {
                    return Ok(Ty::Unit);
                }
                let ("Adt", id) = tag(&value["id"])? else {
                    return Err(Reason::Type);
                };
                let id = index(id)?;
                if ![self.retiring, self.borrowed].contains(&id)
                    || arguments.len() != 2
                    || lifetimes.len() != 1
                {
                    return Err(Reason::Type);
                }
                Ok(Ty::Record {
                    declaration: id,
                    regions: lifetimes
                        .iter()
                        .map(|r| region(r, regions, body))
                        .collect::<Result<_>>()?,
                    arguments: arguments
                        .iter()
                        .map(|t| self.ty(t, parameters, regions, body, depth + 1))
                        .collect::<Result<_>>()?,
                })
            }
            _ => Err(Reason::Type),
        }
    }

    fn field(&self, base: &Ty, declaration: usize, field: usize) -> Result<Ty> {
        let Ty::Record {
            declaration: owner,
            regions,
            arguments,
        } = base
        else {
            return Err(Reason::Place);
        };
        if *owner != declaration {
            return Err(Reason::Place);
        }
        let decl = self
            .declarations
            .iter()
            .find(|d| d["def_id"].as_u64() == Some(declaration as u64))
            .ok_or(Reason::Declaration)?;
        let field = array(&decl["kind"]["Struct"])?
            .get(field)
            .ok_or(Reason::Place)?;
        self.ty(&field["ty"], 2, 1, None, 0)?
            .substitute(arguments, regions)
    }
}

struct Body<'a> {
    model: &'a Model,
    parameters: usize,
    regions: usize,
    body_regions: usize,
    locals: Vec<Ty>,
    helper: Option<&'a Function>,
    statements: BTreeSet<usize>,
}

impl Body<'_> {
    fn ty(&self, value: &Value) -> Result<Ty> {
        self.model.ty(
            value,
            self.parameters,
            self.regions,
            Some(self.body_regions),
            0,
        )
    }

    fn place(&self, value: &Value, depth: usize) -> Result<Place> {
        if depth > 16 {
            return Err(Reason::Limit);
        }
        fields(value, &["kind", "ty"])?;
        let ty = self.ty(&value["ty"])?;
        let kind = match tag(&value["kind"])? {
            ("Local", local) => {
                let local = index(local)?;
                if self.locals.get(local) != Some(&ty) {
                    return Err(Reason::Place);
                }
                PlaceKind::Local(local)
            }
            ("Projection", projection) => {
                let [base, step] = array(projection)? else {
                    return Err(Reason::Place);
                };
                let base = self.place(base, depth + 1)?;
                if step == "Deref" {
                    let Ty::Reference { target, .. } = &base.ty else {
                        return Err(Reason::Place);
                    };
                    if !ty.same_shape(target) {
                        return Err(Reason::Place);
                    }
                    PlaceKind::Deref(Box::new(base))
                } else {
                    let ("Field", selector) = tag(step)? else {
                        return Err(Reason::Place);
                    };
                    let [owner, field] = array(selector)? else {
                        return Err(Reason::Place);
                    };
                    let ("Adt", owner) = tag(owner)? else {
                        return Err(Reason::Place);
                    };
                    let [owner, variant] = array(owner)? else {
                        return Err(Reason::Place);
                    };
                    if !variant.is_null() {
                        return Err(Reason::Place);
                    }
                    let declaration = index(owner)?;
                    let field = index(field)?;
                    if !ty.same_shape(&self.model.field(&base.ty, declaration, field)?) {
                        return Err(Reason::Place);
                    }
                    PlaceKind::Field {
                        base: Box::new(base),
                        declaration,
                        field,
                    }
                }
            }
            _ => return Err(Reason::Place),
        };
        Ok(Place { ty, kind })
    }

    fn local(&self, value: &Value) -> Result<usize> {
        match self.place(value, 0)?.kind {
            PlaceKind::Local(id) => Ok(id),
            _ => Err(Reason::Place),
        }
    }

    fn block(&mut self, value: &Value, unwind: bool) -> std::result::Result<Vec<Statement>, Error> {
        fields(value, &["span", "id", "statements"])?;
        let statements = array(&value["statements"])?;
        if statements.is_empty() || statements.len() > MAX_STATEMENTS {
            return Err(Reason::Limit.into());
        }
        let mut result = Vec::new();
        for (position, statement) in statements.iter().enumerate() {
            fields(statement, &["span", "id", "kind", "comments_before"])?;
            let id = index(&statement["id"])?;
            if !self.statements.insert(id) {
                return Err(Reason::Encoding.into());
            }
            let operation = self
                .operation(&statement["kind"], unwind)
                .map_err(|mut error| {
                    if error.statement.is_none() {
                        error.statement = Some(id);
                    }
                    error
                })?;
            let terminal = matches!(operation, Operation::Return | Operation::UnwindResume);
            if terminal != (position + 1 == statements.len()) {
                return Err(Reason::Operation.into());
            }
            result.push(Statement { id, operation });
        }
        Ok(result)
    }

    fn operation(&mut self, value: &Value, unwind: bool) -> std::result::Result<Operation, Error> {
        if value == "Return" && !unwind {
            return Ok(Operation::Return);
        }
        if value == "UnwindResume" && unwind {
            return Ok(Operation::UnwindResume);
        }
        let (kind, payload) = tag(value)?;
        if matches!(kind, "StorageLive" | "StorageDead") {
            let local = index(payload)?;
            if local >= self.locals.len() || (unwind && kind != "StorageDead") {
                return Err(Reason::Operation.into());
            }
            return Ok(if kind == "StorageLive" {
                Operation::StorageLive(local)
            } else {
                Operation::StorageDead(local)
            });
        }
        if unwind {
            return Err(Reason::Operation.into());
        }
        if kind == "Assign" {
            let [destination, rvalue] = array(payload)? else {
                return Err(Reason::Operation.into());
            };
            let destination = self.local(destination)?;
            let ("Ref", reference) = tag(rvalue)? else {
                return Err(Reason::Operation.into());
            };
            fields(reference, &["place", "kind", "ptr_metadata"])?;
            let kind = match reference["kind"].as_str() {
                Some("Mut") => BorrowKind::Mut,
                Some("TwoPhaseMut") => BorrowKind::TwoPhaseMut,
                _ => return Err(Reason::Operation.into()),
            };
            let place = self.place(&reference["place"], 0)?;
            let Ty::Reference { target, .. } = &self.locals[destination] else {
                return Err(Reason::Type.into());
            };
            if !target.same_shape(&place.ty) {
                return Err(Reason::Type.into());
            }
            let ("Const", metadata) = tag(&reference["ptr_metadata"])? else {
                return Err(Reason::Operation.into());
            };
            fields(metadata, &["kind", "ty"])?;
            if metadata["kind"] != serde_json::json!({"Adt": [null, []]})
                || self.ty(&metadata["ty"])? != Ty::Unit
            {
                return Err(Reason::Operation.into());
            }
            return Ok(Operation::Borrow {
                destination,
                kind,
                place,
            });
        }
        if kind != "Call" {
            return Err(Reason::Operation.into());
        }
        fields(payload, &["call", "on_unwind"])?;
        let call = &payload["call"];
        fields(call, &["func", "args", "dest"])?;
        let ("Regular", function) = tag(&call["func"])? else {
            return Err(Reason::Call.into());
        };
        fields(function, &["kind", "generics"])?;
        let ("Fun", target) = tag(&function["kind"])? else {
            return Err(Reason::Call.into());
        };
        let ("Regular", target) = tag(target)? else {
            return Err(Reason::Call.into());
        };
        let helper = self.helper.ok_or(Reason::Call)?;
        if index(target)? != helper.declaration {
            return Err(Reason::Call.into());
        }
        let generics = &function["generics"];
        fields(
            generics,
            &["regions", "types", "const_generics", "trait_refs"],
        )?;
        if !array(&generics["const_generics"])?.is_empty()
            || !array(&generics["trait_refs"])?.is_empty()
        {
            return Err(Reason::Call.into());
        }
        let regions = array(&generics["regions"])?
            .iter()
            .map(|r| region(r, self.regions, Some(self.body_regions)))
            .collect::<Result<Vec<_>>>()?;
        let arguments = array(&generics["types"])?
            .iter()
            .map(|t| self.ty(t))
            .collect::<Result<Vec<_>>>()?;
        if regions.len() != 2 || arguments.len() != 2 {
            return Err(Reason::Call.into());
        }
        let [argument] = array(&call["args"])? else {
            return Err(Reason::Call.into());
        };
        let ("Move", argument) = tag(argument)? else {
            return Err(Reason::Call.into());
        };
        let moved = self.local(argument)?;
        let destination = self.local(&call["dest"])?;
        if !self.locals[moved].same_shape(&helper.receiver.substitute(&arguments, &regions)?)
            || !self.locals[destination]
                .same_shape(&helper.returned.substitute(&arguments, &regions)?)
        {
            return Err(Reason::Call.into());
        }
        let function = helper.declaration;
        let unwind = self.block(&payload["on_unwind"], true)?;
        Ok(Operation::Call {
            function,
            regions,
            arguments,
            moved,
            destination,
            unwind,
        })
    }
}

fn select<'a>(table: &'a [Value], path: &[&str]) -> Result<&'a Value> {
    let mut selected = table.iter().filter(|d| has_name(d, path));
    let result = selected.next().ok_or(Reason::Declaration)?;
    if selected.next().is_some() {
        return Err(Reason::Declaration);
    }
    Ok(result)
}

fn method<'a>(
    table: &'a [Value],
    module: &[&str],
    model: &Model,
    owner: usize,
) -> Result<&'a Value> {
    let mut selected = None;
    for function in table.iter().filter(|d| !d.is_null()) {
        let name = array(&function["item_meta"]["name"])?;
        if name.len() != module.len() + 2
            || !name
                .iter()
                .zip(module)
                .all(|(n, s)| n == &serde_json::json!({"Ident": [s,0]}))
            || name.last() != Some(&serde_json::json!({"Ident": ["resource_mut",0]}))
        {
            continue;
        }
        let ("Impl", implementation) = tag(&name[module.len()])? else {
            return Err(Reason::Declaration);
        };
        let ("Ty", implementation) = tag(implementation)? else {
            return Err(Reason::Declaration);
        };
        fields(implementation, &["params", "skip_binder", "kind"])?;
        if implementation["kind"] != "InherentImplBlock" {
            return Err(Reason::Declaration);
        }
        if implementation["skip_binder"]["Adt"]["id"] != serde_json::json!({"Adt":owner}) {
            continue;
        }
        let outer = owner == model.retiring;
        let parameter = |index| serde_json::json!({"TypeVar":{"Bound":[0,index]}});
        let record = |id, region, types: Vec<Value>| {
            serde_json::json!({"Adt": {
            "id":{"Adt":id}, "generics":{"regions":[{"Var":{"Bound":[0,region]}}],
                "types":types,"const_generics":[],"trait_refs":[]}}})
        };
        let resource = usize::from(outer);
        let borrowed = record(
            model.borrowed,
            resource,
            vec![parameter(resource), parameter(resource + 1)],
        );
        let expected = if outer {
            record(owner, 0, vec![parameter(0), borrowed])
        } else {
            borrowed
        };
        binders(
            &implementation["params"],
            if outer { 3 } else { 2 },
            if outer { 2 } else { 1 },
        )?;
        if implementation["skip_binder"] != expected {
            return Err(Reason::Declaration);
        }
        if selected.replace(function).is_some() {
            return Err(Reason::Declaration);
        }
    }
    selected.ok_or(Reason::Declaration)
}

fn function(
    value: &Value,
    model: &Model,
    outer: bool,
    helper: Option<&Function>,
) -> std::result::Result<Function, Error> {
    let id = index(&value["def_id"])?;
    let build = || {
        let parameters = if outer { 3 } else { 2 };
        let regions = if outer { 3 } else { 2 };
        let generics = &value["generics"];
        binders(generics, parameters, regions)?;
        if value["src"] != "TopLevel"
            || !value["is_global_initializer"].is_null()
            || value["item_meta"]["is_local"] != true
            || value["item_meta"]["opacity"] != "Transparent"
        {
            return Err(Reason::Declaration.into());
        }
        let signature = &value["signature"];
        fields(
            signature,
            &["is_unsafe", "abi", "is_variadic", "inputs", "output"],
        )?;
        if signature["is_unsafe"] != false
            || signature["abi"] != "Rust"
            || signature["is_variadic"] != false
        {
            return Err(Reason::Type.into());
        }
        let [input] = array(&signature["inputs"])? else {
            return Err(Reason::Type.into());
        };
        let receiver = model.ty(input, parameters, regions, None, 0)?;
        let returned = model.ty(&signature["output"], parameters, regions, None, 0)?;
        let resource = if outer { 1 } else { 0 };
        let borrowed = Ty::Record {
            declaration: model.borrowed,
            regions: vec![Region::Free(if outer { 1 } else { 0 })],
            arguments: vec![Ty::Parameter(resource), Ty::Parameter(resource + 1)],
        };
        let owner = if outer {
            Ty::Record {
                declaration: model.retiring,
                regions: vec![Region::Free(0)],
                arguments: vec![Ty::Parameter(0), borrowed],
            }
        } else {
            borrowed
        };
        if receiver
            != (Ty::Reference {
                region: Region::Free(regions - 1),
                target: Box::new(owner),
            })
            || returned
                != (Ty::Reference {
                    region: Region::Free(regions - 1),
                    target: Box::new(Ty::Parameter(resource)),
                })
        {
            return Err(Reason::Type.into());
        }
        let ("Structured", body) = tag(&value["body"])? else {
            return Err(Reason::Operation.into());
        };
        fields(
            body,
            &["span", "bound_body_regions", "locals", "body", "comments"],
        )?;
        let body_regions = index(&body["bound_body_regions"])?;
        if body_regions == 0 || body_regions > 256 {
            return Err(Reason::Limit.into());
        }
        fields(&body["locals"], &["arg_count", "locals"])?;
        if body["locals"]["arg_count"] != 1 {
            return Err(Reason::Type.into());
        }
        let locals = array(&body["locals"]["locals"])?;
        if !(2..=MAX_LOCALS).contains(&locals.len()) {
            return Err(Reason::Limit.into());
        }
        let locals = locals
            .iter()
            .enumerate()
            .map(|(i, v)| {
                if index(&v["index"])? != i {
                    return Err(Reason::Declaration);
                }
                model.ty(&v["ty"], parameters, regions, Some(body_regions), 0)
            })
            .collect::<Result<Vec<_>>>()?;
        if !locals[0].same_shape(&returned) || !locals[1].same_shape(&receiver) {
            return Err(Reason::Type.into());
        }
        let mut context = Body {
            model,
            parameters,
            regions,
            body_regions,
            locals,
            helper,
            statements: BTreeSet::new(),
        };
        let statements = context.block(&body["body"], false)?;
        Ok(Function {
            declaration: id,
            identity: value["item_meta"]["name"].clone(),
            source: serde_json::json!({"span":value["item_meta"]["span"],"text":value["item_meta"]["source_text"]}),
            generics: generics.clone(),
            receiver,
            returned,
            body_regions,
            locals: context.locals,
            statements,
        })
    };
    build().map_err(|mut error: Error| {
        error.function = Some(id);
        error
    })
}

/// Imports both accessors using nominal impl identities and resolved call IDs.
///
/// Supports mutable reference assignments, direct helper calls, local storage
/// events, normal return and the call's cleanup continuation. Unsupported bodies
/// fail closed. This checks type shapes while retaining, not solving, regions.
///
/// # Errors
/// Refuses ambiguous identities, invalid type/place/call bindings, unsupported
/// operations, malformed shared nodes and exhausted resource bounds.
pub fn inspect(input: LlbcDocument<'_>) -> std::result::Result<Context<'_>, Error> {
    let document = parse_exact(input.as_str())?;
    if document["charon_version"] != "0.1.232"
        || document["has_errors"] != false
        || document["translated"]["crate_name"] != "issy_lifecycle"
        || document["translated"]["options"]["preset"] != "Aeneas"
        || document["translated"]["options"]["monomorphize_mut"] != "ExceptTypes"
    {
        return Err(Reason::Declaration.into());
    }
    let mut nodes = Nodes::new(&document)?;
    let types = array(&document["translated"]["type_decls"])?;
    let functions = array(&document["translated"]["fun_decls"])?;
    for table in [types, functions] {
        if table.len() > MAX_ITEMS {
            return Err(Reason::Limit.into());
        }
        for (slot, decl) in table.iter().enumerate() {
            if !decl.is_null() && index(&decl["def_id"])? != slot {
                return Err(Reason::Declaration.into());
            }
        }
    }
    let retiring = select(types, &["issy_lifecycle", "runtime", "Retiring"])?;
    let borrowed = select(
        types,
        &["issy_lifecycle", "release", "borrowed", "Borrowed"],
    )?;
    let mut declarations = Vec::new();
    for (decl, names) in [
        (retiring, &["incarnation", "state", "release", "brand"][..]),
        (borrowed, &["resource", "capability"][..]),
    ] {
        if decl["item_meta"]["is_local"] != true || decl["item_meta"]["opacity"] != "Transparent" {
            return Err(Reason::Declaration.into());
        }
        let actual = array(&decl["kind"]["Struct"])?;
        binders(&decl["generics"], 2, 1)?;
        if actual.len() != names.len()
            || actual
                .iter()
                .zip(names)
                .any(|(f, n)| f["name"] != *n || f["attr_info"]["public"] != false)
        {
            return Err(Reason::Declaration.into());
        }
        declarations.push(nodes.expand(decl, 0)?);
    }
    let model = Model {
        retiring: index(&retiring["def_id"])?,
        borrowed: index(&borrowed["def_id"])?,
        declarations,
    };
    let functions = functions
        .iter()
        .filter(|f| {
            f["item_meta"]["name"]
                .as_array()
                .and_then(|name| name.last())
                == Some(&serde_json::json!({"Ident":["resource_mut",0]}))
        })
        .map(|f| nodes.expand(f, 0))
        .collect::<Result<Vec<_>>>()?;
    let borrowed = method(
        &functions,
        &["issy_lifecycle", "release", "borrowed"],
        &model,
        model.borrowed,
    )?;
    let borrowed = function(borrowed, &model, false, None)?;
    let retiring = method(
        &functions,
        &["issy_lifecycle", "runtime"],
        &model,
        model.retiring,
    )?;
    let retiring = function(retiring, &model, true, Some(&borrowed))?;
    let mut files = Vec::new();
    let table = array(&document["translated"]["files"])?;
    for id in BTreeSet::from([
        index(&borrowed.source["span"]["data"]["file_id"])?,
        index(&retiring.source["span"]["data"]["file_id"])?,
    ]) {
        let mut matches = table
            .iter()
            .filter(|file| file["id"].as_u64() == Some(id as u64));
        let file = matches.next().ok_or(Reason::Declaration)?;
        if matches.next().is_some() || !file["contents"].is_string() {
            return Err(Reason::Declaration.into());
        }
        files.push(nodes.expand(file, 0)?);
    }
    let target = nodes.expand(&document["translated"]["target_information"], 0)?;
    if array(&target)?.is_empty() {
        return Err(Reason::Declaration.into());
    }
    let options = nodes.expand(&document["translated"]["options"], 0)?;
    Ok(Context {
        input,
        profile: "lifecycle-reference-context-v1",
        files,
        target,
        options,
        declarations: model.declarations,
        borrowed,
        retiring,
    })
}
