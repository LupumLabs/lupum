//! Finite, region-erased field shapes derived from a precise ULLBC body's locals.
//!
//! This view substitutes actual type arguments into transparent fields. It does
//! not infer ownership from generic arguments of opaque types. Reference targets
//! remain distinct from stored fields. No initialization, move, loan, destructor,
//! layout, or resource-liveness semantics is supplied by this view.

use std::collections::{BTreeMap, BTreeSet};

use serde::Serialize;
use serde_json::Value;

use super::{Control, refused};
use crate::{LlbcDocument, Refusal, parse_exact};

const MAX_ITEMS: usize = 4096;
const MAX_LINKS: usize = 65536;
const MAX_DEPTH: usize = 64;
const MAX_VISITS: usize = 1_000_000;

/// Index into one storage view's shape table, not a Rust type identity.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct ShapeId(usize);

impl ShapeId {
    /// Table index in the originating view.
    pub const fn index(self) -> usize {
        self.0
    }
}

/// Body of an instantiated nominal type, retaining every enum alternative.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Body {
    /// Hidden fields. This must never be interpreted as an empty product.
    Opaque,
    /// Fields in compiler declaration order.
    Struct(Vec<ShapeId>),
    /// Alternatives in variant-ID order, each with its own ordered fields.
    Enum(Vec<Vec<ShapeId>>),
}

/// Region-erased shape. Equality here does not imply Rust type equality.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Shape {
    /// A built-in scalar, with its pinned Charon spelling.
    Scalar(String),
    /// The uninhabited built-in type.
    Never,
    /// A borrowed target, not an owned field of the reference value.
    Reference {
        /// Whether this is a mutable reference.
        mutable: bool,
        /// Shape of the referent.
        target: ShapeId,
    },
    /// Ordered tuple fields, including the empty tuple.
    Tuple(Vec<ShapeId>),
    /// Nominal identity and type arguments remain visible even for hidden fields.
    Adt {
        /// Type declaration slot in the unchanged ULLBC document.
        declaration: u64,
        /// Instantiated type arguments; these are not necessarily stored fields.
        arguments: Vec<ShapeId>,
        /// Instantiated fields, alternatives, or explicit opacity.
        body: Body,
    },
}

/// Compiler local role. Arguments may carry resources at function entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Role {
    /// Function result slot, not an initialized entry value.
    Return,
    /// An incoming function argument.
    Argument,
    /// A local whose initialization requires a control-flow interpretation.
    Temporary,
}

/// A local slot's declared shape, not its current value or liveness.
#[derive(Debug, Serialize)]
pub struct Local {
    role: Role,
    shape: ShapeId,
}

impl Local {
    /// Entry argument, result, or temporary.
    pub const fn role(&self) -> Role {
        self.role
    }

    /// Declared field shape in this view's table.
    pub const fn shape(&self) -> ShapeId {
        self.shape
    }
}

/// Bounded field graph of all locals in one admitted control view.
///
/// Indices are tied to the unchanged document. Regions and trait evidence are
/// omitted, so this cannot discharge lifetime, trait, or Rust typing obligations.
/// Omitted region payloads and trait proofs are not checked for well-formedness.
/// Opaque nodes are unknown storage, including when they have no type arguments.
#[derive(Debug, Serialize)]
pub struct Storage<'a> {
    #[serde(skip)]
    input: LlbcDocument<'a>,
    profile: &'static str,
    subject: u64,
    locals: Vec<Local>,
    shapes: Vec<Shape>,
}

impl<'a> Storage<'a> {
    /// Original bytes for nominal identities and omitted compiler metadata.
    pub const fn document(&self) -> LlbcDocument<'a> {
        self.input
    }

    /// Declared local slots, in compiler index order.
    pub fn locals(&self) -> &[Local] {
        &self.locals
    }

    /// Shared shapes; every link points to an earlier table entry.
    pub fn shapes(&self) -> &[Shape] {
        &self.shapes
    }
}

struct Builder<'a> {
    declarations: &'a [Value],
    definitions: BTreeMap<u64, &'a Value>,
    shapes: Vec<Shape>,
    interned: BTreeMap<Shape, ShapeId>,
    instantiated: BTreeMap<(u64, Vec<ShapeId>), ShapeId>,
    resolved: BTreeMap<(u64, Vec<ShapeId>), ShapeId>,
    active: BTreeSet<(u64, Vec<ShapeId>)>,
    visits: usize,
    links: usize,
    unbound: bool,
    memo_links: usize,
}

fn array(value: &Value) -> Result<&[Value], Refusal> {
    value
        .as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| refused("storage: expected array"))
}

fn object(value: &Value, keys: &[&str]) -> Result<(), Refusal> {
    if value
        .as_object()
        .is_none_or(|m| m.len() != keys.len() || keys.iter().any(|key| !m.contains_key(*key)))
    {
        return Err(refused("storage: unexpected object fields"));
    }
    Ok(())
}

impl<'a> Builder<'a> {
    fn tick(&mut self, depth: usize) -> Result<(), Refusal> {
        self.visits = self
            .visits
            .checked_sub(1)
            .ok_or_else(|| refused("storage: traversal bound exceeded"))?;
        if depth > MAX_DEPTH {
            return Err(refused("storage: depth bound exceeded"));
        }
        Ok(())
    }

    fn scan(&mut self, value: &'a Value, depth: usize) -> Result<(), Refusal> {
        self.tick(depth)?;
        match value {
            Value::Object(map) => {
                if let Some(parts) = map.get("HashConsedValue") {
                    let parts = array(parts)?;
                    if map.len() != 1 || parts.len() != 2 {
                        return Err(refused("storage: malformed shared definition"));
                    }
                    let id = parts[0]
                        .as_u64()
                        .ok_or_else(|| refused("storage: malformed shared identifier"))?;
                    if self.definitions.insert(id, &parts[1]).is_some() {
                        return Err(refused("storage: duplicate shared definition"));
                    }
                }
                for child in map.values() {
                    self.scan(child, depth + 1)?;
                }
            }
            Value::Array(values) => {
                for child in values {
                    self.scan(child, depth + 1)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn resolve(&self, value: &'a Value) -> Result<&'a Value, Refusal> {
        let map = value
            .as_object()
            .filter(|map| map.len() == 1)
            .ok_or_else(|| refused("storage: malformed type node"))?;
        if let Some(parts) = map.get("HashConsedValue") {
            return Ok(&array(parts)?[1]); // The complete input was scanned first.
        }
        if let Some(id) = map.get("Deduplicated") {
            return id
                .as_u64()
                .and_then(|id| self.definitions.get(&id).copied())
                .ok_or_else(|| refused("storage: unresolved type node"));
        }
        Err(refused("storage: expected shared type node"))
    }

    fn intern(&mut self, shape: Shape, links: usize) -> Result<ShapeId, Refusal> {
        if let Some(id) = self.interned.get(&shape) {
            return Ok(*id);
        }
        if self.shapes.len() == MAX_ITEMS || links > MAX_LINKS - self.links {
            return Err(refused("storage: graph bound exceeded"));
        }
        self.links += links;
        let id = ShapeId(self.shapes.len());
        self.interned.insert(shape.clone(), id);
        self.shapes.push(shape);
        Ok(id)
    }

    fn types(
        &mut self,
        values: &'a Value,
        environment: &[ShapeId],
        depth: usize,
    ) -> Result<Vec<ShapeId>, Refusal> {
        let values = array(values)?;
        if values.len() > MAX_ITEMS {
            return Err(refused("storage: arity bound exceeded"));
        }
        values
            .iter()
            .map(|value| self.ty(value, environment, depth))
            .collect()
    }

    fn fields(
        &mut self,
        fields: &'a Value,
        environment: &[ShapeId],
        depth: usize,
    ) -> Result<Vec<ShapeId>, Refusal> {
        let fields = array(fields)?;
        if fields.len() > MAX_ITEMS {
            return Err(refused("storage: field bound exceeded"));
        }
        fields
            .iter()
            .map(|field| self.ty(&field["ty"], environment, depth))
            .collect()
    }

    fn ty(
        &mut self,
        value: &'a Value,
        environment: &[ShapeId],
        depth: usize,
    ) -> Result<ShapeId, Refusal> {
        self.tick(depth)?;
        let id = value
            .pointer("/HashConsedValue/0")
            .or_else(|| value.get("Deduplicated"))
            .and_then(Value::as_u64)
            .ok_or_else(|| refused("storage: expected shared type identifier"))?;
        let key = (id, environment.to_vec());
        if let Some(id) = self.resolved.get(&key) {
            // Validate the occurrence even when its definition was already used.
            self.resolve(value)?;
            return Ok(*id);
        }
        let shape = self.expand(value, environment, depth)?;
        let links = environment.len() + 1;
        if links > MAX_LINKS - self.memo_links {
            return Err(refused("storage: substitution cache bound exceeded"));
        }
        self.memo_links += links;
        self.resolved.insert(key, shape);
        Ok(shape)
    }

    fn expand(
        &mut self,
        value: &'a Value,
        environment: &[ShapeId],
        depth: usize,
    ) -> Result<ShapeId, Refusal> {
        let value = self.resolve(value)?;
        if value == "Never" {
            return self.intern(Shape::Never, 0);
        }
        let map = value
            .as_object()
            .filter(|map| map.len() == 1)
            .ok_or_else(|| refused("storage: unsupported type"))?;
        if let Some(variable) = map.get("TypeVar") {
            let index = if self.unbound {
                object(variable, &["Free"])?;
                &variable["Free"]
            } else {
                object(variable, &["Bound"])?;
                let bound = array(&variable["Bound"])?;
                if bound.len() != 2 || bound[0] != 0 {
                    return Err(refused("storage: unsupported type binder"));
                }
                &bound[1]
            };
            return index
                .as_u64()
                .and_then(|id| usize::try_from(id).ok())
                .and_then(|id| environment.get(id).copied())
                .ok_or_else(|| refused("storage: unbound type argument"));
        }
        if let Some(literal) = map.get("Literal") {
            let spelling = match literal {
                Value::String(s) if matches!(s.as_str(), "Bool" | "Char") => s.clone(),
                Value::Object(m) if m.len() == 1 => {
                    let (kind, name) = m.iter().next().expect("one literal entry");
                    let name = name.as_str().unwrap_or("");
                    if !matches!(
                        (kind.as_str(), name),
                        ("Int", "Isize" | "I8" | "I16" | "I32" | "I64" | "I128")
                            | ("UInt", "Usize" | "U8" | "U16" | "U32" | "U64" | "U128")
                            | ("Float", "F16" | "F32" | "F64" | "F128")
                    ) {
                        return Err(refused("storage: unsupported scalar"));
                    }
                    format!("{kind}::{name}")
                }
                _ => return Err(refused("storage: unsupported scalar")),
            };
            return self.intern(Shape::Scalar(spelling), 0);
        }
        if let Some(reference) = map.get("Ref") {
            let parts = array(reference)?;
            if parts.len() != 3 || !matches!(parts[2].as_str(), Some("Shared" | "Mut")) {
                return Err(refused("storage: unsupported reference"));
            }
            let target = self.ty(&parts[1], environment, depth + 1)?;
            return self.intern(
                Shape::Reference {
                    mutable: parts[2] == "Mut",
                    target,
                },
                1,
            );
        }
        let adt = map
            .get("Adt")
            .ok_or_else(|| refused("storage: unsupported type constructor"))?;
        object(adt, &["id", "generics"])?;
        let generics = &adt["generics"];
        object(
            generics,
            &["regions", "types", "const_generics", "trait_refs"],
        )?;
        if !array(&generics["const_generics"])?.is_empty() {
            return Err(refused("storage: const generics are unsupported"));
        }
        let arguments = self.types(&generics["types"], environment, depth + 1)?;
        if adt["id"] == "Tuple" {
            if !array(&generics["regions"])?.is_empty()
                || !array(&generics["trait_refs"])?.is_empty()
            {
                return Err(refused("storage: malformed tuple arguments"));
            }
            let links = arguments.len();
            return self.intern(Shape::Tuple(arguments), links);
        }
        object(&adt["id"], &["Adt"])?;
        let id = adt["id"]["Adt"]
            .as_u64()
            .ok_or_else(|| refused("storage: invalid type declaration"))?;
        let declaration = usize::try_from(id)
            .ok()
            .and_then(|id| self.declarations.get(id))
            .filter(|declaration| declaration["def_id"] == id)
            .ok_or_else(|| refused("storage: missing type declaration"))?;
        let parameters = &declaration["generics"];
        let types = array(&parameters["types"])?;
        if types.len() != arguments.len()
            || types.iter().enumerate().any(|(id, ty)| ty["index"] != id)
            || array(&parameters["regions"])?.len() != array(&generics["regions"])?.len()
            || !array(&parameters["const_generics"])?.is_empty()
            || array(&parameters["trait_clauses"])?.len() != array(&generics["trait_refs"])?.len()
        {
            return Err(refused("storage: type argument arity mismatch"));
        }
        let key = (id, arguments);
        if let Some(shape) = self.instantiated.get(&key) {
            return Ok(*shape);
        }
        if !self.active.insert(key.clone()) {
            return Err(refused("storage: recursive field shape is unsupported"));
        }
        let mut links = key.1.len();
        let kind = &declaration["kind"];
        let body = if kind == "Opaque" {
            Body::Opaque
        } else if kind.get("Struct").is_some() {
            object(kind, &["Struct"])?;
            let fields = self.fields(&kind["Struct"], &key.1, depth + 1)?;
            links += fields.len();
            Body::Struct(fields)
        } else {
            object(kind, &["Enum"])?;
            let variants = array(&kind["Enum"])?;
            if variants.len() > MAX_ITEMS {
                return Err(refused("storage: variant bound exceeded"));
            }
            links += variants.len();
            if links > MAX_LINKS {
                return Err(refused("storage: graph bound exceeded"));
            }
            let mut alternatives = Vec::with_capacity(variants.len());
            for (id, variant) in variants.iter().enumerate() {
                if variant["id"] != id {
                    return Err(refused("storage: variant identifier differs from slot"));
                }
                let fields = self.fields(&variant["fields"], &key.1, depth + 1)?;
                links += fields.len();
                if links > MAX_LINKS {
                    return Err(refused("storage: graph bound exceeded"));
                }
                alternatives.push(fields);
            }
            Body::Enum(alternatives)
        };
        self.active.remove(&key);
        let shape = self.intern(
            Shape::Adt {
                declaration: id,
                arguments: key.1.clone(),
                body,
            },
            links,
        )?;
        self.instantiated.insert(key, shape);
        Ok(shape)
    }
}

/// Derives every local's finite field shape from an already inspected body.
///
/// Uses actual transparent fields, including private fields explicitly included
/// by extraction. Opaque types remain opaque; their generic arguments are not
/// treated as fields. Region erasure is confined to this descriptive view.
///
/// # Errors
/// Refuses recursive or unsupported types, open type variables, const generics,
/// malformed shared nodes or declaration links, and exhausted resource bounds.
/// This is not a Rust type checker or a guard-liveness analysis.
pub fn inspect<'a>(control: &Control<'a>) -> Result<Storage<'a>, Refusal> {
    let document = parse_exact(control.document().as_str())?;
    let mut builder = Builder {
        declarations: array(&document["translated"]["type_decls"])?,
        definitions: BTreeMap::new(),
        shapes: Vec::new(),
        interned: BTreeMap::new(),
        instantiated: BTreeMap::new(),
        resolved: BTreeMap::new(),
        active: BTreeSet::new(),
        visits: MAX_VISITS,
        links: 0,
        unbound: document["translated"]["options"]["unbind_item_vars"]
            .as_bool()
            .ok_or_else(|| refused("storage: missing binder convention"))?,
        memo_links: 0,
    };
    builder.scan(&document, 0)?;
    let function = &document["translated"]["fun_decls"][control.subject().get() as usize];
    let declaration = &function["body"]["Unstructured"]["locals"];
    let source = array(&declaration["locals"])?;
    let arguments = declaration["arg_count"]
        .as_u64()
        .and_then(|n| usize::try_from(n).ok())
        .filter(|n| *n < source.len())
        .ok_or_else(|| refused("storage: invalid argument count"))?;
    let inputs = array(&function["signature"]["inputs"])?;
    if inputs.len() != arguments {
        return Err(refused("storage: signature and argument count differ"));
    }
    if source.len() > MAX_ITEMS {
        return Err(refused("storage: local bound exceeded"));
    }
    let mut locals = Vec::with_capacity(source.len());
    for (index, local) in source.iter().enumerate() {
        if local["index"] != index {
            return Err(refused("storage: local identifier differs from slot"));
        }
        let role = if index == 0 {
            Role::Return
        } else if index <= arguments {
            Role::Argument
        } else {
            Role::Temporary
        };
        locals.push(Local {
            role,
            shape: builder.ty(&local["ty"], &[], 0)?,
        });
    }
    for (index, ty) in std::iter::once(&function["signature"]["output"])
        .chain(inputs.iter())
        .enumerate()
    {
        if builder.ty(ty, &[], 0)? != locals[index].shape {
            return Err(refused("storage: signature and local field shapes differ"));
        }
    }
    Ok(Storage {
        input: control.document(),
        profile: "finite-ullbc-field-shapes-v1",
        subject: control.subject().get(),
        locals,
        shapes: builder.shapes,
    })
}
