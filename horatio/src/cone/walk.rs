//! The canonical walk behind [`Cone::canonicalize`](super::Cone::canonicalize).
//!
//! Every object the walk meets must match a row of [`schema`](super::schema):
//! a known struct shape with members of the admitted forms, or a known tag with
//! a payload of the admitted forms. Anything else refuses, so a shape the tables
//! do not know, id-bearing or not, never reaches the digest. Numeric ids are
//! read only under the tags handled in [`Walker::tagged`] and as the `id` of an
//! `{id, generics}` reference at a position that fixes its kind ([`Slot`]).

use std::collections::{BTreeMap, BTreeSet};

use serde_json::{Map, Value};

use super::schema;
use super::{
    ItemKind, Llbc, MAX_CONE_BYTES, MAX_DEPTH, Node, NodeKind, Refusal, RustPath, ShapeError,
    local, name,
};

type Object = Map<String, Value>;

const NULL: u8 = 0;
const FALSE: u8 = 1;
const TRUE: u8 = 2;
const NUMBER: u8 = 3;
const STRING: u8 = 4;
const ARRAY: u8 = 5;
const OBJECT: u8 = 6;
const ITEM: u8 = 7;

/// What an `{id, generics}` reference with a numeric `id` names at a position.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Slot {
    Any,
    Ref(ItemKind),
    Binder(ItemKind),
    EachRef(ItemKind),
    EachBinder(ItemKind),
}

impl Slot {
    fn element(self) -> Self {
        match self {
            Self::EachRef(kind) => Self::Ref(kind),
            Self::EachBinder(kind) => Self::Binder(kind),
            _ => Self::Any,
        }
    }

    /// `GlobalDeclRef`, `FunDeclRef`, `TraitDeclRef` and `TraitImplRef` share one
    /// shape; these are their positions in the walked part of the dialect.
    fn member(self, key: &str, parent: &Object) -> Self {
        match key {
            "Global" => Self::Ref(ItemKind::Global),
            "Function" => Self::Ref(ItemKind::Fun),
            "TraitImpl" => Self::Ref(ItemKind::TraitImpl),
            "impl_trait" => Self::Ref(ItemKind::TraitDecl),
            "trait_decl_ref" | "trait_" => Self::Binder(ItemKind::TraitDecl),
            // A closure type's call implementations, under `src.Closure.info`.
            "fn_once_impl" | "fn_mut_impl" | "fn_impl" => Self::Binder(ItemKind::TraitImpl),
            "default" if parent.contains_key("signature") => Self::Ref(ItemKind::Fun),
            "default" if parent.contains_key("ty") => Self::Ref(ItemKind::Global),
            "skip_binder" => match self {
                Self::Binder(kind) => Self::Ref(kind),
                _ => Self::Any,
            },
            _ => Self::Any,
        }
    }
}

pub(super) struct Walker<'d> {
    llbc: &'d Llbc,
    numbers: BTreeMap<(ItemKind, usize), u32>,
    order: Vec<(ItemKind, usize)>,
    /// Canonical bytes of each expanded shared node, with its height below the reference.
    shared: BTreeMap<u64, (Vec<u8>, usize)>,
    active: BTreeSet<u64>,
    /// Shared nodes already shape-checked, with their heights.
    checked: schema::Heights,
    /// Deepest nesting reached so far, so a cached node keeps its depth cost.
    deepest: usize,
    spent: usize,
    current: (ItemKind, usize),
}

/// A finished walk: the nodes, and which declarations and shared nodes it read.
pub(super) struct Walked {
    pub(super) nodes: Vec<Node>,
    #[cfg(test)]
    pub(super) items: Vec<(ItemKind, usize)>,
    #[cfg(test)]
    pub(super) shared: Vec<u64>,
}

impl<'d> Walker<'d> {
    pub(super) fn run(llbc: &'d Llbc, root: usize) -> Result<Walked, Refusal> {
        let mut walker = Self {
            llbc,
            numbers: BTreeMap::new(),
            order: Vec::new(),
            shared: BTreeMap::new(),
            active: BTreeSet::new(),
            checked: BTreeMap::new(),
            deepest: 0,
            spent: 0,
            current: (ItemKind::Fun, root),
        };
        walker.number(ItemKind::Fun, root)?;
        let mut nodes = Vec::new();
        while let Some(&(kind, slot)) = walker.order.get(nodes.len()) {
            walker.current = (kind, slot);
            nodes.push(walker.item(kind, slot)?);
        }
        Ok(Walked {
            nodes,
            #[cfg(test)]
            items: walker.order,
            #[cfg(test)]
            shared: walker.shared.into_keys().collect(),
        })
    }

    fn here(&self) -> RustPath {
        render(self.llbc, self.current.0, self.current.1)
    }

    fn unsupported(&self, construct: &'static str) -> Refusal {
        Refusal::Unsupported {
            item: self.here(),
            construct,
        }
    }

    fn item(&mut self, kind: ItemKind, slot: usize) -> Result<Node, Refusal> {
        let llbc = self.llbc;
        let declaration = llbc
            .declaration(kind, slot)
            .ok_or_else(|| Refusal::Dangling(self.here()))?;
        let shapes = llbc.check_shapes_with(kind, slot, &mut self.checked);
        shapes.map_err(|error| match error {
            ShapeError::Construct(construct) => self.unsupported(construct),
            ShapeError::Depth => Refusal::Bounds(self.here()),
        })?;
        let malformed = || self.unsupported("missing or malformed declaration member");
        let is_local = local(declaration).ok_or_else(malformed)?;
        let member = |key: &str| declaration.get(key).ok_or_else(malformed);
        let text = |key: &str| declaration.get(key).and_then(Value::as_str);
        let empty = |key: &str| {
            declaration
                .get(key)
                .and_then(Value::as_array)
                .is_some_and(|rows| rows.iter().all(Value::is_null))
        };
        let interface;
        let mut members = Vec::new();
        let (node, fields): (_, &[(&str, Slot)]) = match (kind, is_local) {
            (ItemKind::Fun, _) => {
                members.push(("body", self.body(declaration, is_local)?, Slot::Any));
                (
                    NodeKind::Function,
                    &[("generics", Slot::Any), ("signature", Slot::Any)],
                )
            }
            // Charon records no mutability: every static could be written outside the cone.
            (ItemKind::Global, _)
                if !matches!(text("global_kind"), Some("NamedConst" | "AnonConst")) =>
            {
                return Err(Refusal::Storage(self.here()));
            }
            (ItemKind::Global, _) => (
                NodeKind::Global,
                &[
                    ("generics", Slot::Any),
                    ("ty", Slot::Any),
                    ("global_kind", Slot::Any),
                    ("value", Slot::Any),
                ],
            ),
            (ItemKind::Type, _) if text("kind") == Some("Opaque") => {
                return Err(Refusal::Opaque(self.here()));
            }
            (ItemKind::Type, _) => (
                NodeKind::Type,
                &[
                    ("generics", Slot::Any),
                    ("src", Slot::Any),
                    ("kind", Slot::Any),
                    ("layout", Slot::Any),
                    ("ptr_metadata", Slot::Any),
                ],
            ),
            (ItemKind::TraitDecl, true) => (
                NodeKind::Trait,
                &[
                    ("generics", Slot::Any),
                    ("implied_clauses", Slot::Any),
                    ("consts", Slot::Any),
                    ("types", Slot::Any),
                    ("methods", Slot::Any),
                ],
            ),
            (ItemKind::TraitDecl, false) => {
                // Default bodies stay out of the node; `check_shapes` checked their shapes.
                interface = self.interface(declaration)?;
                members.push(("interface", &interface, Slot::Any));
                (
                    NodeKind::Trait,
                    &[("generics", Slot::Any), ("implied_clauses", Slot::Any)],
                )
            }
            (ItemKind::TraitImpl, true) => (
                NodeKind::Impl,
                &[
                    ("impl_trait", Slot::Ref(ItemKind::TraitDecl)),
                    ("generics", Slot::Any),
                    ("implied_trait_refs", Slot::Any),
                    ("consts", Slot::EachRef(ItemKind::Global)),
                    ("types", Slot::Any),
                    ("methods", Slot::EachBinder(ItemKind::Fun)),
                ],
            ),
            (ItemKind::TraitImpl, false)
                if !(empty("methods") && empty("consts") && empty("types")) =>
            {
                return Err(Refusal::Foreign(self.here()));
            }
            (ItemKind::TraitImpl, false) => (
                NodeKind::Impl,
                &[
                    ("impl_trait", Slot::Ref(ItemKind::TraitDecl)),
                    ("generics", Slot::Any),
                    ("implied_trait_refs", Slot::Any),
                ],
            ),
        };
        for &(key, slot) in fields {
            members.push((key, member(key)?, slot));
        }
        self.finish(node, is_local, declaration, members)
    }

    /// The ordinal-addressed items of a trait from another crate: each row's
    /// members less those [`schema::ERASED`] drops there (default bodies). The
    /// item name moves to a key Charon never emits, so no document shape matches.
    fn interface(&self, declaration: &Object) -> Result<Value, Refusal> {
        let malformed = || self.unsupported("missing or malformed declaration member");
        let project = |key: &str, binder: bool, label: &str| {
            let rows = declaration
                .get(key)
                .and_then(Value::as_array)
                .ok_or_else(malformed)?;
            // Empty slots stay, so every item keeps its ordinal.
            let rows = rows.iter().map(|row| {
                let mut projected = Map::new();
                let item = match (row, binder) {
                    (Value::Null, _) => return Ok(Value::Null),
                    (_, true) => {
                        for key in ["params", "kind"] {
                            let value = row.get(key).ok_or_else(malformed)?;
                            projected.insert(key.to_owned(), value.clone());
                        }
                        row.get("skip_binder").and_then(Value::as_object)
                    }
                    (_, false) => row.as_object(),
                };
                for (field, value) in item.ok_or_else(malformed)? {
                    if !schema::erased_everywhere(field) && !schema::erased_in_foreign_trait(field)
                    {
                        let field = if field == "name" { label } else { field };
                        projected.insert(field.to_owned(), value.clone());
                    }
                }
                Ok(Value::Object(projected))
            });
            rows.collect::<Result<Vec<_>, Refusal>>().map(Value::Array)
        };
        Ok(Value::Object(Map::from_iter([
            ("consts".to_owned(), project("consts", false, "constant")?),
            ("methods".to_owned(), project("methods", true, "method")?),
            (
                "types".to_owned(),
                project("types", true, "associated_type")?,
            ),
        ])))
    }

    /// Returns the structured body, or the refusal for a body the document lacks.
    fn body<'v>(&self, declaration: &'v Object, is_local: bool) -> Result<&'v Value, Refusal> {
        let missing = || {
            if is_local {
                Refusal::Opaque(self.here())
            } else {
                Refusal::Foreign(self.here())
            }
        };
        let structured = |payload: &Value| {
            payload.get("locals").is_some_and(Value::is_object)
                && payload
                    .get("body")
                    .and_then(|block| block.get("statements"))
                    .is_some_and(Value::is_array)
        };
        match declaration.get("body") {
            Some(Value::String(form)) if form == "Opaque" || form == "Missing" => Err(missing()),
            Some(Value::Object(body)) if body.len() == 1 => match body.iter().next() {
                Some((form, payload)) if form == "Structured" && structured(payload) => Ok(payload),
                Some((form, _)) if form == "Extern" || form == "Intrinsic" => Err(missing()),
                Some((form, _)) if form == "Error" => Err(Refusal::Untranslated(self.here())),
                _ => Err(self.unsupported("function body form")),
            },
            _ => Err(self.unsupported("function body form")),
        }
    }

    /// Encodes the chosen members as one object; items from other crates add their path.
    fn finish(
        &mut self,
        kind: NodeKind,
        is_local: bool,
        declaration: &Object,
        members: Vec<(&str, &Value, Slot)>,
    ) -> Result<Node, Refusal> {
        let path = match is_local {
            true => None,
            false => Some(Value::Array(name(declaration).cloned().ok_or_else(
                || self.unsupported("missing or malformed declaration member"),
            )?)),
        };
        let mut members = members;
        if let Some(path) = &path {
            members.push(("name", path, Slot::Any));
        }
        members.sort_by_key(|&(key, _, _)| key);
        let mut canonical = Vec::new();
        self.head(&mut canonical, OBJECT, members.len())?;
        for (key, value, slot) in members {
            self.text(&mut canonical, STRING, key)?;
            self.walk(&mut canonical, value, slot, 1)?;
        }
        Ok(Node {
            kind,
            local: is_local,
            canonical,
        })
    }

    fn walk(
        &mut self,
        out: &mut Vec<u8>,
        value: &Value,
        slot: Slot,
        depth: usize,
    ) -> Result<(), Refusal> {
        if depth > MAX_DEPTH {
            return Err(Refusal::Bounds(self.here()));
        }
        self.deepest = self.deepest.max(depth);
        match value {
            Value::Null => self.emit(out, &[NULL]),
            Value::Bool(false) => self.emit(out, &[FALSE]),
            Value::Bool(true) => self.emit(out, &[TRUE]),
            Value::Number(number) => self.text(out, NUMBER, &number.to_string()),
            Value::String(text) => self.text(out, STRING, text),
            Value::Array(items) => {
                self.head(out, ARRAY, items.len())?;
                items
                    .iter()
                    .try_for_each(|item| self.walk(out, item, slot.element(), depth + 1))
            }
            Value::Object(map) => self.object(out, map, slot, depth),
        }
    }

    fn object(
        &mut self,
        out: &mut Vec<u8>,
        map: &Object,
        slot: Slot,
        depth: usize,
    ) -> Result<(), Refusal> {
        let Some(shape) = schema::shape(map) else {
            return match map.iter().next() {
                Some((tag, inner)) if map.len() == 1 => {
                    self.variant(out, map, tag, inner, slot, depth)
                }
                _ => Err(self.unsupported("unknown shape")),
            };
        };
        for (key, member) in map {
            if !shape.erases(key) && !shape.admits(key, member) {
                return Err(self.unsupported("malformed member"));
            }
        }
        if !complete(map) {
            return Err(self.unsupported("incomplete reference or call"));
        }
        if map.len() == 2
            && map.contains_key("trait_decl_ref")
            && map.get("kind").and_then(Value::as_str) == Some("Dyn")
        {
            return Err(Refusal::DynamicCall(self.here()));
        }
        if let (Some(generics), Some(id @ Value::Number(_))) = (map.get("generics"), map.get("id"))
        {
            let (Slot::Ref(kind), 2) = (slot, map.len()) else {
                return Err(self.unsupported("item reference in an unrecognized position"));
            };
            self.head(out, OBJECT, 2)?;
            self.text(out, STRING, "generics")?;
            self.walk(out, generics, Slot::Any, depth + 1)?;
            self.text(out, STRING, "id")?;
            return self.reference(out, kind, id);
        }
        // `TypeId` has one unit variant.
        let unit_id = map.get("id").and_then(Value::as_str);
        if matches!(slot, Slot::Ref(_)) || unit_id.is_some_and(|id| id != "Tuple") {
            return Err(self.unsupported("malformed item reference"));
        }
        let mut kept = map
            .iter()
            .filter(|&(key, _)| !shape.erases(key))
            .map(|(key, member)| (key.as_str(), member))
            .collect::<Vec<_>>();
        kept.sort_by_key(|&(key, _)| key);
        self.head(out, OBJECT, kept.len())?;
        for (key, member) in kept {
            self.text(out, STRING, key)?;
            self.walk(out, member, slot.member(key, map), depth + 1)?;
        }
        Ok(())
    }

    /// An externally tagged variant: refusal tags, then a known tag with an
    /// admitted payload.
    fn variant(
        &mut self,
        out: &mut Vec<u8>,
        map: &Object,
        tag: &str,
        inner: &Value,
        slot: Slot,
        depth: usize,
    ) -> Result<(), Refusal> {
        match tag {
            "Deduplicated" => return self.shared(out, inner, depth),
            "Dynamic" => return Err(Refusal::DynamicCall(self.here())),
            "Error" | "Unknown" => return Err(Refusal::Untranslated(self.here())),
            "Opaque" => return Err(Refusal::Opaque(self.here())),
            "InlineAsm" => return Err(self.unsupported("inline assembly")),
            _ => {}
        }
        let forms = schema::variant(tag).ok_or_else(|| self.unsupported("unknown variant"))?;
        if !schema::admits(forms, inner) {
            return Err(self.unsupported("malformed variant"));
        }
        if self.tagged(out, tag, inner, depth)? {
            return Ok(());
        }
        if matches!(slot, Slot::Ref(_)) {
            return Err(self.unsupported("malformed item reference"));
        }
        self.head(out, OBJECT, 1)?;
        self.text(out, STRING, tag)?;
        self.walk(out, inner, slot.member(tag, map), depth + 1)
    }

    /// Reads ids under the tags that carry them. Returns `false` for an
    /// ordinary variant, which the caller encodes as a plain object.
    fn tagged(
        &mut self,
        out: &mut Vec<u8>,
        tag: &str,
        inner: &Value,
        depth: usize,
    ) -> Result<bool, Refusal> {
        let (kind, rest) = match (tag, inner) {
            // TypeId::Adt and FunId::Regular.
            ("Adt", Value::Number(_)) => (ItemKind::Type, None),
            ("Regular", Value::Number(_)) => (ItemKind::Fun, None),
            // ImplElem::Trait in a name.
            ("Trait", Value::Number(_)) => (ItemKind::TraitImpl, None),
            // FieldProjKind::Adt(type, variant), and BinderKind's trait-item binders.
            ("Adt", Value::Array(parts))
                if matches!(
                    parts.as_slice(),
                    [Value::Number(_), Value::Null | Value::Number(_)]
                ) =>
            {
                (ItemKind::Type, Some(&parts[1]))
            }
            ("TraitMethod" | "TraitType", Value::Array(parts))
                if matches!(parts.as_slice(), [Value::Number(_), Value::Number(_)]) =>
            {
                (ItemKind::TraitDecl, Some(&parts[1]))
            }
            // The same tags name ordinary variants only in these shapes.
            ("Adt" | "Regular" | "Trait" | "TraitMethod" | "TraitType", _)
                if !ordinary_variant(tag, inner) =>
            {
                return Err(self.unsupported("malformed item reference"));
            }
            // FnPtrKind::Trait: a call through an implementation needs its body.
            ("Trait", Value::Array(parts)) => {
                self.selected_method(&parts[0], &parts[1])?;
                return Ok(false);
            }
            _ => return Ok(false),
        };
        self.head(out, OBJECT, 1)?;
        self.text(out, STRING, tag)?;
        match rest {
            None => self.reference(out, kind, inner)?,
            Some(rest) => {
                self.head(out, ARRAY, 2)?;
                self.reference(out, kind, &inner[0])?;
                self.walk(out, rest, Slot::Any, depth + 1)?;
            }
        }
        Ok(true)
    }

    /// A method call through an implementation must reach a body: the selected
    /// slot, or a local trait's default. Calls through clauses stay parametric.
    fn selected_method(&self, trait_ref: &Value, method: &Value) -> Result<(), Refusal> {
        let llbc = self.llbc;
        let index = |value: Option<&Value>| {
            value
                .and_then(Value::as_u64)
                .and_then(|id| usize::try_from(id).ok())
        };
        let contents = match trait_ref.get("Deduplicated") {
            Some(id) => id.as_u64().and_then(|id| llbc.pool.get(&id)),
            None => Some(trait_ref),
        };
        let Some(reference) = contents.and_then(|contents| contents.pointer("/kind/TraitImpl"))
        else {
            return Ok(());
        };
        let method =
            index(Some(method)).ok_or_else(|| self.unsupported("malformed item reference"))?;
        let implementation = index(reference.get("id"))
            .and_then(|id| Some((id, llbc.declaration(ItemKind::TraitImpl, id)?)))
            .ok_or_else(|| Refusal::Dangling(self.here()))?;
        let slot =
            |declaration: &Object| declaration.get("methods")?.as_array()?.get(method).cloned();
        if slot(implementation.1).is_some_and(|row| !row.is_null()) {
            return Ok(());
        }
        let trait_id = index(
            implementation
                .1
                .get("impl_trait")
                .and_then(|trait_ref| trait_ref.get("id")),
        );
        let declaration = trait_id.and_then(|id| llbc.declaration(ItemKind::TraitDecl, id));
        let default = declaration
            .filter(|declaration| local(declaration) == Some(true))
            .and_then(slot)
            .is_some_and(|row| {
                row.pointer("/skip_binder/default")
                    .is_some_and(|d| !d.is_null())
            });
        match (default, trait_id, declaration.and_then(local)) {
            (true, _, _) => Ok(()),
            (false, Some(id), Some(false)) => {
                Err(Refusal::Foreign(render(llbc, ItemKind::TraitDecl, id)))
            }
            _ => Err(Refusal::Opaque(render(
                llbc,
                ItemKind::TraitImpl,
                implementation.0,
            ))),
        }
    }

    fn shared(&mut self, out: &mut Vec<u8>, id: &Value, depth: usize) -> Result<(), Refusal> {
        let id = id
            .as_u64()
            .ok_or_else(|| self.unsupported("shared node identifier"))?;
        // A copy costs the depth the first expansion reached, so the bound does not
        // depend on which occurrence came first.
        if let Some((bytes, height)) = self.shared.remove(&id) {
            let copied = if depth + height > MAX_DEPTH {
                Err(Refusal::Bounds(self.here()))
            } else {
                self.deepest = self.deepest.max(depth + height);
                self.emit(out, &bytes)
            };
            self.shared.insert(id, (bytes, height));
            return copied;
        }
        let llbc = self.llbc;
        let payload = llbc
            .pool
            .get(&id)
            .ok_or_else(|| self.unsupported("undefined shared node"))?;
        if !self.active.insert(id) {
            return Err(self.unsupported("cyclic shared node"));
        }
        let mut bytes = Vec::new();
        let outer = std::mem::replace(&mut self.deepest, depth);
        self.walk(&mut bytes, payload, Slot::Any, depth + 1)?;
        let height = self.deepest - depth;
        self.deepest = self.deepest.max(outer);
        self.active.remove(&id);
        self.emit(out, &bytes)?;
        self.shared.insert(id, (bytes, height));
        Ok(())
    }

    fn reference(&mut self, out: &mut Vec<u8>, kind: ItemKind, id: &Value) -> Result<(), Refusal> {
        let slot = id
            .as_u64()
            .and_then(|id| usize::try_from(id).ok())
            .ok_or_else(|| self.unsupported("item identifier"))?;
        let number = self.number(kind, slot)?;
        self.emit(out, &[ITEM, kind.tag()])?;
        self.emit(out, &number.to_le_bytes())
    }

    fn number(&mut self, kind: ItemKind, slot: usize) -> Result<u32, Refusal> {
        if let Some(&number) = self.numbers.get(&(kind, slot)) {
            return Ok(number);
        }
        if self.llbc.declaration(kind, slot).is_none() {
            return Err(Refusal::Dangling(self.here()));
        }
        let number = u32::try_from(self.order.len()).map_err(|_| Refusal::Bounds(self.here()))?;
        self.numbers.insert((kind, slot), number);
        self.order.push((kind, slot));
        Ok(number)
    }

    fn head(&mut self, out: &mut Vec<u8>, tag: u8, count: usize) -> Result<(), Refusal> {
        self.emit(out, &[tag])?;
        self.emit(out, &super::length(count))
    }

    fn text(&mut self, out: &mut Vec<u8>, tag: u8, text: &str) -> Result<(), Refusal> {
        self.head(out, tag, text.len())?;
        self.emit(out, text.as_bytes())
    }

    fn emit(&mut self, out: &mut Vec<u8>, bytes: &[u8]) -> Result<(), Refusal> {
        self.spent = self
            .spent
            .checked_add(bytes.len())
            .filter(|&spent| spent <= MAX_CONE_BYTES)
            .ok_or_else(|| Refusal::Bounds(self.here()))?;
        out.extend_from_slice(bytes);
        Ok(())
    }
}

/// Whether a reference-bearing tag holds one of its non-reference variants:
/// `TyKind::Adt`, `AggregateKind::Adt`, `ConstantExprKind::Adt`,
/// `FnOperand::Regular`, `FnPtrKind::Trait` or `TyKind::TraitType`.
/// Whether an object that names a callee or an implementation has every member
/// that does: `FunDeclRef`-shaped references, `FnPtr`, `TraitRefContents`,
/// `Call` and the call statement.
fn complete(map: &Object) -> bool {
    let exact =
        |keys: &[&str]| map.len() == keys.len() && keys.iter().all(|key| map.contains_key(*key));
    let variant = |value: Option<&Value>, tags: &[&str]| match value {
        Some(Value::Object(variant)) => {
            variant.len() == 1 && variant.keys().all(|tag| tags.contains(&tag.as_str()))
        }
        _ => false,
    };
    if map.contains_key("generics") {
        let kind = map.get("kind");
        let function = kind.and_then(|kind| kind.get("Fun"));
        return exact(&["id", "generics"])
            || exact(&["kind", "generics"])
                && variant(kind, &["Fun", "Trait"])
                && (function.is_none() || variant(function, &["Regular", "Builtin"]));
    }
    if map.contains_key("trait_decl_ref") {
        return exact(&["kind", "trait_decl_ref"])
            && (map.get("kind").is_some_and(Value::is_string)
                || variant(
                    map.get("kind"),
                    &[
                        "TraitImpl",
                        "Clause",
                        "ParentClause",
                        "ItemClause",
                        "BuiltinOrAuto",
                        "Unknown",
                    ],
                ));
    }
    if map.contains_key("args") || map.contains_key("dest") || map.contains_key("func") {
        return exact(&["func", "args", "dest"])
            && variant(map.get("func"), &["Regular", "Dynamic"]);
    }
    !map.contains_key("call") || exact(&["call", "on_unwind"])
}

fn ordinary_variant(tag: &str, inner: &Value) -> bool {
    use Value::{Array, Null, Number, Object};
    match (tag, inner) {
        ("Adt" | "Regular", Object(_)) => true,
        ("Adt", Array(parts)) => matches!(
            parts.as_slice(),
            [Object(_), _, _] | [Null | Number(_), Array(_)]
        ),
        ("Trait", Array(parts)) => matches!(parts.as_slice(), [Object(_), Number(_)]),
        ("TraitType", Array(parts)) => {
            matches!(parts.as_slice(), [Object(_), Number(_), Object(_)])
        }
        _ => false,
    }
}

/// Renders a declaration's Charon name. Display only: the digest never reads it.
pub(super) fn render(llbc: &Llbc, kind: ItemKind, slot: usize) -> RustPath {
    let mut rendering = Rendering::default();
    item_path(llbc, kind, slot, &mut rendering, 0);
    RustPath(rendering.text)
}

/// Renders a name only if it is exact: nothing cut and nothing abbreviated, so
/// a rendering never selects a root that another placement shares.
pub(super) fn render_whole(llbc: &Llbc, kind: ItemKind, slot: usize) -> Option<RustPath> {
    let mut rendering = Rendering::default();
    item_path(llbc, kind, slot, &mut rendering, 0);
    (!rendering.inexact).then_some(RustPath(rendering.text))
}

const RENDER_DEPTH: usize = 6;
/// Caps a rendering, so a hostile name costs bounded work.
const RENDER_BYTES: usize = RustPath::LIMIT;

/// A rendering capped at [`RENDER_BYTES`] that records whether it lost information.
#[derive(Default)]
struct Rendering {
    text: String,
    inexact: bool,
}

impl Rendering {
    /// Whether the cap is reached; the caller then stops and the rendering is inexact.
    fn full(&mut self) -> bool {
        let full = self.text.len() >= RENDER_BYTES;
        self.inexact |= full;
        full
    }

    /// Stands in for a part this rendering cannot spell exactly.
    fn unknown(&mut self) {
        self.push("_");
        self.inexact = true;
    }

    /// Appends document text with control characters escaped, up to the cap.
    fn push(&mut self, text: &str) {
        for character in text.chars() {
            let room = RENDER_BYTES.saturating_sub(self.text.len());
            let escaped = character
                .is_control()
                .then(|| character.escape_unicode().to_string());
            let width = escaped.as_ref().map_or(character.len_utf8(), String::len);
            if width > room {
                self.inexact = true;
                return;
            }
            match escaped {
                Some(escaped) => self.text.push_str(&escaped),
                None => self.text.push(character),
            }
        }
    }
}

fn item_path(llbc: &Llbc, kind: ItemKind, slot: usize, out: &mut Rendering, depth: usize) {
    let Some(elements) = llbc.declaration(kind, slot).and_then(name) else {
        out.unknown();
        return;
    };
    for (index, element) in elements.iter().enumerate() {
        if out.full() {
            return;
        }
        if index > 0 {
            out.push("::");
        }
        if let Some([ident, disambiguator]) = element
            .get("Ident")
            .and_then(Value::as_array)
            .map(Vec::as_slice)
        {
            match ident.as_str() {
                Some(ident) => out.push(ident),
                None => out.unknown(),
            }
            match disambiguator.as_u64() {
                Some(0) => {}
                Some(number) => out.push(&format!("#{number}")),
                None => out.unknown(),
            }
        } else if let Some(block) = element.get("Impl") {
            out.push("{impl ");
            if depth >= RENDER_DEPTH {
                out.unknown();
            } else if let Some(binder) = block.get("Ty") {
                type_name(llbc, binder.get("skip_binder"), out, depth + 1);
            } else if let Some(trait_ref) = block
                .get("Trait")
                .and_then(Value::as_u64)
                .and_then(|id| usize::try_from(id).ok())
                .and_then(|id| llbc.declaration(ItemKind::TraitImpl, id))
                .and_then(|implementation| implementation.get("impl_trait"))
            {
                // `Trait<A, B> for Self`: the first type argument is the self type.
                let types = type_arguments(trait_ref);
                match trait_ref
                    .get("id")
                    .and_then(Value::as_u64)
                    .and_then(|id| usize::try_from(id).ok())
                {
                    Some(id) => item_path(llbc, ItemKind::TraitDecl, id, out, depth + 1),
                    None => out.unknown(),
                }
                arguments(llbc, types.get(1..).unwrap_or(&[]), trait_ref, out, depth);
                out.push(" for ");
                type_name(llbc, types.first(), out, depth + 1);
            } else {
                out.unknown();
            }
            out.push("}");
        } else {
            out.unknown();
        }
    }
}

fn type_arguments(reference: &Value) -> &[Value] {
    reference
        .pointer("/generics/types")
        .and_then(Value::as_array)
        .map_or(&[], Vec::as_slice)
}

/// Writes `<types, constants>` when either list is nonempty.
fn arguments(llbc: &Llbc, types: &[Value], reference: &Value, out: &mut Rendering, depth: usize) {
    let constants = reference
        .pointer("/generics/const_generics")
        .and_then(Value::as_array)
        .map_or(&[][..], Vec::as_slice);
    if types.is_empty() && constants.is_empty() {
        return;
    }
    out.push("<");
    let parts = types.iter().map(Ok).chain(constants.iter().map(Err));
    for (index, part) in parts.enumerate() {
        if out.full() {
            return;
        }
        if index > 0 {
            out.push(", ");
        }
        match part {
            Ok(ty) => type_name(llbc, Some(ty), out, depth + 1),
            Err(constant) => constant_name(constant, out),
        }
    }
    out.push(">");
}

/// A const generic argument: a literal value, or a parameter by position (`_c0`).
fn constant_name(constant: &Value, out: &mut Rendering) {
    let kind = constant.get("kind");
    if let Some(index) = kind
        .and_then(|kind| kind.get("Var"))
        .and_then(|var| var.get("Free").or_else(|| var.pointer("/Bound/1")))
        .and_then(Value::as_u64)
    {
        out.push(&format!("_c{index}"));
        return;
    }
    let literal = kind.and_then(|kind| kind.get("Literal"));
    let scalar = literal
        .and_then(|literal| literal.get("Scalar"))
        .and_then(Value::as_object)
        .and_then(|scalar| scalar.values().next())
        .and_then(|value| value.get(1))
        .and_then(Value::as_str);
    match (scalar, literal.and_then(|literal| literal.get("Bool"))) {
        (Some(value), _) => out.push(value),
        (None, Some(Value::Bool(value))) => out.push(if *value { "true" } else { "false" }),
        _ => out.unknown(),
    }
}

/// Abbreviated type rendering for impl-block path segments. Parameters print
/// by position (`_0`), so renaming one keeps the rendering; a type this cannot
/// spell prints `_` and makes the rendering inexact.
fn type_name(llbc: &Llbc, node: Option<&Value>, out: &mut Rendering, depth: usize) {
    if out.full() {
        return;
    }
    let resolved = match node {
        Some(Value::Object(map)) => match map.get("Deduplicated").and_then(Value::as_u64) {
            Some(id) => llbc.pool.get(&id),
            None => node,
        },
        _ => None,
    };
    let kind = match resolved {
        Some(Value::String(never)) if never == "Never" => return out.push("!"),
        Some(Value::Object(kind)) if depth < RENDER_DEPTH => kind,
        _ => return out.unknown(),
    };
    let pair = |key: &str| match kind.get(key).and_then(Value::as_array).map(Vec::as_slice) {
        Some([first, second]) => Some((first, second)),
        _ => None,
    };
    if let Some(reference) = kind.get("Adt") {
        let types = type_arguments(reference);
        let id = reference.get("id");
        if id.and_then(Value::as_str) == Some("Tuple") {
            out.push("(");
            for (index, ty) in types.iter().enumerate() {
                if out.full() {
                    return;
                }
                if index > 0 {
                    out.push(", ");
                }
                type_name(llbc, Some(ty), out, depth + 1);
            }
            return out.push(")");
        }
        match (
            id.and_then(|id| id.get("Adt"))
                .and_then(Value::as_u64)
                .and_then(|id| usize::try_from(id).ok()),
            id.and_then(|id| id.get("Builtin")).and_then(Value::as_str),
        ) {
            (Some(adt), _) => item_path(llbc, ItemKind::Type, adt, out, depth + 1),
            (None, Some(builtin)) => out.push(builtin),
            (None, None) => out.unknown(),
        }
        arguments(llbc, types, reference, out, depth);
    } else if let Some(Value::String(scalar)) =
        kind.get("Literal").and_then(|literal| match literal {
            Value::Object(map) => map.values().next(),
            scalar => Some(scalar),
        })
    {
        let start = out.text.len();
        out.push(scalar);
        out.text[start..].make_ascii_lowercase();
    } else if let Some(index) = kind
        .get("TypeVar")
        .and_then(|var| var.get("Free").or_else(|| var.pointer("/Bound/1")))
        .and_then(Value::as_u64)
    {
        out.push(&format!("_{index}"));
    } else if let Some([_, target, mutability]) =
        kind.get("Ref").and_then(Value::as_array).map(Vec::as_slice)
    {
        out.push(if mutability == "Mut" { "&mut " } else { "&" });
        type_name(llbc, Some(target), out, depth + 1);
    } else if let Some((target, mutability)) = pair("RawPtr") {
        out.push(if mutability == "Mut" {
            "*mut "
        } else {
            "*const "
        });
        type_name(llbc, Some(target), out, depth + 1);
    } else if let Some(element) = kind.get("Slice") {
        out.push("[");
        type_name(llbc, Some(element), out, depth + 1);
        out.push("]");
    } else if let Some((element, length)) = pair("Array") {
        out.push("[");
        type_name(llbc, Some(element), out, depth + 1);
        out.push("; ");
        constant_name(length, out);
        out.push("]");
    } else {
        out.unknown();
    }
}
