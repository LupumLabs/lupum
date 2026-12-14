use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};

use serde_json::Value;

use super::{
    MAX_DEPTH, MAX_ENCODED_DOCUMENT_DEPTH, MAX_ITEMS, MAX_NODES, MAX_TYPE_NODES, MAX_TYPE_WORK,
    Reason, Result, array, fields, index, tag,
};

pub(super) struct Nodes<'a> {
    definitions: BTreeMap<usize, &'a Value>,
}

impl<'a> Nodes<'a> {
    pub(super) fn new(document: &'a Value) -> Result<Self> {
        let mut definitions = BTreeMap::new();
        let mut references = BTreeSet::new();
        let mut remaining = MAX_NODES;
        fn scan<'a>(
            v: &'a Value,
            depth: usize,
            remaining: &mut usize,
            definitions: &mut BTreeMap<usize, &'a Value>,
            references: &mut BTreeSet<usize>,
        ) -> Result<()> {
            *remaining = remaining.checked_sub(1).ok_or(Reason::Limit)?;
            if depth > MAX_ENCODED_DOCUMENT_DEPTH {
                return Err(Reason::Limit.into());
            }
            match v {
                Value::Object(map) => {
                    if let Some(parts) = map.get("HashConsedValue") {
                        fields(v, &["HashConsedValue"])?;
                        let [id, body] = array(parts)? else {
                            return Err(Reason::Encoding.into());
                        };
                        if definitions.insert(index(id)?, body).is_some() {
                            return Err(Reason::Encoding.into());
                        }
                    } else if let Some(id) = map.get("Deduplicated") {
                        fields(v, &["Deduplicated"])?;
                        references.insert(index(id)?);
                    }
                    for item in map.values() {
                        scan(item, depth + 1, remaining, definitions, references)?;
                    }
                }
                Value::Array(values) => {
                    for item in values {
                        scan(item, depth + 1, remaining, definitions, references)?;
                    }
                }
                _ => {}
            }
            Ok(())
        }
        scan(
            document,
            0,
            &mut remaining,
            &mut definitions,
            &mut references,
        )?;
        if references.iter().any(|id| !definitions.contains_key(id)) {
            return Err(Reason::Encoding.into());
        }
        Ok(Self { definitions })
    }

    fn resolve(&self, v: &'a Value) -> Result<&'a Value> {
        if let Some(parts) = v.get("HashConsedValue") {
            return array(parts)?.get(1).ok_or_else(|| Reason::Encoding.into());
        }
        if let Some(id) = v.get("Deduplicated") {
            return self
                .definitions
                .get(&index(id)?)
                .copied()
                .ok_or_else(|| Reason::Encoding.into());
        }
        Ok(v)
    }
}

/// Cumulative work shared by all type operations for one document contact.
pub(super) struct TypeBudget {
    remaining: Cell<usize>,
}

impl TypeBudget {
    pub(super) fn new() -> Self {
        Self {
            remaining: Cell::new(MAX_TYPE_WORK),
        }
    }

    fn ensure(&self, count: usize) -> Result<()> {
        if count > self.remaining.get() {
            return Err(Reason::Limit.into());
        }
        Ok(())
    }

    fn step(&self) -> Result<()> {
        self.remaining
            .set(self.remaining.get().checked_sub(1).ok_or(Reason::Limit)?);
        Ok(())
    }

    fn node(&self, remaining: &mut usize, depth: usize) -> Result<()> {
        if depth > MAX_DEPTH {
            return Err(Reason::Limit.into());
        }
        *remaining = remaining.checked_sub(1).ok_or(Reason::Limit)?;
        self.step()
    }

    fn children(&self, count: usize, remaining: usize) -> Result<()> {
        if count > remaining {
            return Err(Reason::Limit.into());
        }
        self.ensure(count)
    }
}

// No derived Clone/Eq: recursive work and every allocated type node must use the
// document budget. A per-result cap also bounds every retained owned type tree.
#[derive(Debug)]
pub(super) enum Ty {
    U32,
    Bool,
    Unit,
    Param(usize),
    Adt(usize, Vec<Ty>),
    Ref(bool, Box<Ty>),
}

impl Ty {
    pub(super) fn copy(&self, budget: &TypeBudget) -> Result<Ty> {
        let mut remaining = MAX_TYPE_NODES;
        self.copy_at(budget, &mut remaining, 0)
    }

    fn copy_at(&self, budget: &TypeBudget, remaining: &mut usize, depth: usize) -> Result<Ty> {
        budget.node(remaining, depth)?;
        Ok(match self {
            Self::U32 => Self::U32,
            Self::Bool => Self::Bool,
            Self::Unit => Self::Unit,
            Self::Param(id) => Self::Param(*id),
            Self::Adt(id, types) => {
                budget.children(types.len(), *remaining)?;
                Self::Adt(
                    *id,
                    types
                        .iter()
                        .map(|t| t.copy_at(budget, remaining, depth + 1))
                        .collect::<Result<_>>()?,
                )
            }
            Self::Ref(mutable, ty) => Self::Ref(
                *mutable,
                Box::new(ty.copy_at(budget, remaining, depth + 1)?),
            ),
        })
    }

    pub(super) fn substitute(&self, args: &[Ty], budget: &TypeBudget) -> Result<Ty> {
        let mut remaining = MAX_TYPE_NODES;
        self.substitute_at(args, budget, &mut remaining, 0)
    }

    fn substitute_at(
        &self,
        args: &[Ty],
        budget: &TypeBudget,
        remaining: &mut usize,
        depth: usize,
    ) -> Result<Ty> {
        if let Self::Param(id) = self {
            budget.step()?;
            return args
                .get(*id)
                .ok_or(Reason::Type)?
                .copy_at(budget, remaining, depth);
        }
        budget.node(remaining, depth)?;
        Ok(match self {
            Self::Param(_) => unreachable!("parameters are handled before node allocation"),
            Self::Adt(id, types) => Self::Adt(*id, {
                budget.children(types.len(), *remaining)?;
                types
                    .iter()
                    .map(|t| t.substitute_at(args, budget, remaining, depth + 1))
                    .collect::<Result<_>>()?
            }),
            Self::Ref(mutable, ty) => Self::Ref(
                *mutable,
                Box::new(ty.substitute_at(args, budget, remaining, depth + 1)?),
            ),
            Self::U32 => Self::U32,
            Self::Bool => Self::Bool,
            Self::Unit => Self::Unit,
        })
    }

    pub(super) fn same(&self, other: &Ty, budget: &TypeBudget) -> Result<bool> {
        budget.step()?;
        Ok(match (self, other) {
            (Self::U32, Self::U32) | (Self::Bool, Self::Bool) | (Self::Unit, Self::Unit) => true,
            (Self::Param(left), Self::Param(right)) => left == right,
            (Self::Adt(left, left_types), Self::Adt(right, right_types)) => {
                if left != right || left_types.len() != right_types.len() {
                    return Ok(false);
                }
                for (left, right) in left_types.iter().zip(right_types) {
                    if !left.same(right, budget)? {
                        return Ok(false);
                    }
                }
                true
            }
            (Self::Ref(left_mut, left), Self::Ref(right_mut, right)) => {
                left_mut == right_mut && left.same(right, budget)?
            }
            _ => false,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Role {
    Invoke,
    IntoOwner,
    Twice,
    Followup,
    Lower,
    Upper,
    Update,
    Canonical,
}

impl Role {
    pub(super) fn name(self) -> &'static str {
        match self {
            Self::Invoke => "shared_bounds::SharedBounds::invoke",
            Self::IntoOwner => "shared_bounds::Reply::into_owner",
            Self::Twice => "shared_bounds::SharedBounds::invoke_twice",
            Self::Followup => "shared_bounds::SharedBounds::invoke_with_followup",
            Self::Lower => "bounds::Bounds::lower",
            Self::Upper => "bounds::Bounds::upper",
            Self::Update => "bounds::Bounds::try_update",
            Self::Canonical => "bounds_contract::try_bounds",
        }
    }

    pub(super) fn source_path(self) -> &'static str {
        match self {
            Self::Invoke | Self::IntoOwner | Self::Twice | Self::Followup => {
                "lifecycle/shared_bounds.rs"
            }
            Self::Lower | Self::Upper | Self::Update => "lifecycle/bounds.rs",
            Self::Canonical => "lifecycle/../contract/try_bounds_u32.rs",
        }
    }
}

pub(super) struct Ids {
    pub(super) allowance: usize,
    pub(super) owner: usize,
    pub(super) reply: usize,
    pub(super) two_reply: usize,
    pub(super) request: usize,
    pub(super) side: usize,
    pub(super) reason: usize,
    pub(super) decision: usize,
    pub(super) invocation: usize,
    pub(super) bounds: usize,
    pub(super) pair: usize,
    pub(super) refusal: usize,
    pub(super) result: usize,
    pub(super) option: usize,
    pub(super) is_none: usize,
    pub(super) u32_max: usize,
    pub(super) u32_max_initializer: usize,
    pub(super) mints: BTreeSet<usize>,
    pub(super) functions: BTreeMap<usize, Role>,
}

pub(super) struct Model<'a> {
    pub(super) document: &'a Value,
    nodes: Nodes<'a>,
    types: &'a [Value],
    pub(super) functions: &'a [Value],
    globals: &'a [Value],
    pub(super) ids: Ids,
    type_budget: TypeBudget,
}

fn ident(v: &Value, expected: &str) -> bool {
    v == &serde_json::json!({"Ident":[expected,0]})
}

impl<'a> Model<'a> {
    pub(super) fn new(document: &'a Value, nodes: Nodes<'a>) -> Result<Self> {
        if document["charon_version"] != "0.1.232"
            || document["has_errors"] != false
            || document["translated"]["crate_name"] != "issy_lifecycle"
            || document["translated"]["options"]["ullbc"] != false
            || document["translated"]["options"]["preset"] != "Aeneas"
            || document["translated"]["options"]["skip_borrowck"] != false
            || document["translated"]["options"]["no_typecheck"] != false
        {
            return Err(Reason::Encoding.into());
        }
        let types = array(&document["translated"]["type_decls"])?;
        let functions = array(&document["translated"]["fun_decls"])?;
        let globals = array(&document["translated"]["global_decls"])?;
        for table in [types, functions, globals] {
            if table.len() > MAX_ITEMS {
                return Err(Reason::Limit.into());
            }
            for (id, decl) in table.iter().enumerate() {
                if !decl.is_null() && index(&decl["def_id"])? != id {
                    return Err(Reason::Declaration.into());
                }
            }
        }
        let files = array(&document["translated"]["files"])?;
        for (id, file) in files.iter().enumerate() {
            if index(&file["id"])? != id {
                return Err(Reason::Declaration.into());
            }
        }
        let select = |path: &[&str]| -> Result<usize> {
            let ids: Vec<_> = types
                .iter()
                .enumerate()
                .filter(|(_, d)| crate::graph::has_name(d, path))
                .map(|(id, _)| id)
                .collect();
            let [id] = ids.as_slice() else {
                return Err(Reason::Declaration.into());
            };
            Ok(*id)
        };
        let local = |name| select(&["issy_lifecycle", "shared_bounds", name]);
        let ids = Ids {
            allowance: local("Allowance")?,
            owner: local("SharedBounds")?,
            reply: local("Reply")?,
            two_reply: local("TwoReply")?,
            request: local("Request")?,
            side: local("Side")?,
            reason: local("RefusalReason")?,
            decision: local("Decision")?,
            invocation: local("Invocation")?,
            bounds: select(&["issy_lifecycle", "bounds", "Bounds"])?,
            pair: select(&["issy_lifecycle", "release", "borrowed", "field", "Pair"])?,
            refusal: select(&["issy_lifecycle", "bounds", "BoundsRefusal"])?,
            result: select(&["core", "result", "Result"])?,
            option: select(&["core", "option", "Option"])?,
            is_none: 0,
            u32_max: 0,
            u32_max_initializer: 0,
            mints: BTreeSet::new(),
            functions: BTreeMap::new(),
        };
        let mut model = Self {
            document,
            nodes,
            types,
            functions,
            globals,
            ids,
            type_budget: TypeBudget::new(),
        };
        model.check_carriers()?;
        for (module, ty, name, role) in [
            ("shared_bounds", model.ids.owner, "invoke", Role::Invoke),
            (
                "shared_bounds",
                model.ids.reply,
                "into_owner",
                Role::IntoOwner,
            ),
            (
                "shared_bounds",
                model.ids.owner,
                "invoke_twice",
                Role::Twice,
            ),
            (
                "shared_bounds",
                model.ids.owner,
                "invoke_with_followup",
                Role::Followup,
            ),
            ("bounds", model.ids.bounds, "lower", Role::Lower),
            ("bounds", model.ids.bounds, "upper", Role::Upper),
            ("bounds", model.ids.bounds, "try_update", Role::Update),
        ] {
            let id = model.method(&["issy_lifecycle", module], ty, name)?;
            model.ids.functions.insert(id, role);
        }
        let canonical = model.free(&["issy_lifecycle", "bounds_contract", "try_bounds"])?;
        model.ids.functions.insert(canonical, Role::Canonical);
        model.ids.is_none = model.method(&["core", "option"], model.ids.option, "is_none")?;
        for id in [
            model.method(
                &["issy_lifecycle", "shared_bounds"],
                model.ids.allowance,
                "issue",
            )?,
            model.method(
                &["issy_lifecycle", "shared_bounds"],
                model.ids.owner,
                "from_issued",
            )?,
            model.free(&["issy_lifecycle", "shared_bounds_client", "issue"])?,
            model.free(&["issy_lifecycle", "shared_bounds_client", "grant_for_client"])?,
        ] {
            model.ids.mints.insert(id);
        }
        model.check_signatures()?;
        model.check_u32_max()?;
        Ok(model)
    }

    fn empty_params(v: &Value) -> Result<()> {
        let names = [
            "regions",
            "types",
            "const_generics",
            "trait_clauses",
            "regions_outlive",
            "types_outlive",
            "trait_type_constraints",
        ];
        fields(v, &names)?;
        for name in names {
            if !array(&v[name])?.is_empty() {
                return Err(Reason::Type.into());
            }
        }
        Ok(())
    }

    fn u32_max_name(&self, decl: &'a Value) -> Result<bool> {
        let name = array(&decl["item_meta"]["name"])?;
        if name.len() != 4
            || !ident(&name[0], "core")
            || !ident(&name[1], "num")
            || !ident(&name[3], "MAX")
        {
            return Ok(false);
        }
        fields(&name[2], &["Impl"])?;
        fields(&name[2]["Impl"], &["Ty"])?;
        let implementation = &name[2]["Impl"]["Ty"];
        fields(implementation, &["params", "skip_binder", "kind"])?;
        if implementation["kind"] != "InherentImplBlock" {
            return Err(Reason::Declaration.into());
        }
        Self::empty_params(&implementation["params"])?;
        let scalar = self.nodes.resolve(&implementation["skip_binder"])?;
        if scalar == &serde_json::json!({"Literal":{"UInt":"U32"}}) {
            return match self.ty(&implementation["skip_binder"])? {
                Ty::U32 => Ok(true),
                _ => Err(Reason::Type.into()),
            };
        }
        // Rust also emits `core::num::<usize>::MAX`. It is a valid but
        // unrelated constant; recognize only its literal scalar tag here,
        // without admitting Usize as an owned-flow type.
        if scalar == &serde_json::json!({"Literal":{"UInt":"Usize"}}) {
            return Ok(false);
        }
        Err(Reason::Type.into())
    }

    // This scalar contact admits no global place, write, reference or projection.
    // Its value semantics remain outside owner-flow inspection.
    fn check_u32_max(&mut self) -> Result<()> {
        let mut selected = None;
        for (id, decl) in self.globals.iter().enumerate() {
            if !decl.is_null() && self.u32_max_name(decl)? && selected.replace(id).is_some() {
                return Err(Reason::Declaration.into());
            }
        }
        let id = selected.ok_or(Reason::Declaration)?;
        let global = &self.globals[id];
        if global["global_kind"] != "NamedConst"
            || global["src"] != "TopLevel"
            || global["item_meta"]["is_local"] != false
            || global["item_meta"]["opacity"] != "Foreign"
        {
            return Err(Reason::Declaration.into());
        }
        Self::empty_params(&global["generics"])?;
        if !matches!(self.ty(&global["ty"])?, Ty::U32) {
            return Err(Reason::Type.into());
        }
        fields(&global["value"], &["kind", "ty"])?;
        let ("Call", call) = tag(&global["value"]["kind"])? else {
            return Err(Reason::Declaration.into());
        };
        let [function, args] = array(call)? else {
            return Err(Reason::Declaration.into());
        };
        fields(function, &["kind", "generics"])?;
        let ("Fun", function_id) = tag(&function["kind"])? else {
            return Err(Reason::Declaration.into());
        };
        let ("Regular", initializer) = tag(function_id)? else {
            return Err(Reason::Declaration.into());
        };
        let initializer = index(initializer)?;
        if !array(args)?.is_empty()
            || !self.generics(&function["generics"], 0)?.is_empty()
            || !array(&function["generics"]["regions"])?.is_empty()
            || !matches!(self.ty(&global["value"]["ty"])?, Ty::U32)
        {
            return Err(Reason::Type.into());
        }
        let mut named_initializer = None;
        for (id, decl) in self.functions.iter().enumerate() {
            if !decl.is_null()
                && self.u32_max_name(decl)?
                && named_initializer.replace(id).is_some()
            {
                return Err(Reason::Declaration.into());
            }
        }
        if named_initializer != Some(initializer) {
            return Err(Reason::Declaration.into());
        }
        let init = self.functions.get(initializer).ok_or(Reason::Declaration)?;
        if init.is_null()
            || !self.u32_max_name(init)?
            || init["is_global_initializer"] != id
            || init["src"] != "TopLevel"
            || init["item_meta"]["is_local"] != false
            || init["item_meta"]["opacity"] != "Foreign"
            || init["body"] != "Opaque"
        {
            return Err(Reason::Declaration.into());
        }
        Self::empty_params(&init["generics"])?;
        let (inputs, output) = self.signature(initializer, &[])?;
        if !inputs.is_empty() || !matches!(output, Ty::U32) {
            return Err(Reason::Type.into());
        }
        self.ids.u32_max = id;
        self.ids.u32_max_initializer = initializer;
        Ok(())
    }

    pub(super) fn scalar_constant(&self, global: &'a Value, ty: &'a Value) -> Result<Ty> {
        fields(global, &["id", "generics"])?;
        if index(&global["id"])? != self.ids.u32_max {
            return Err(Reason::Declaration.into());
        }
        if !self.generics(&global["generics"], 0)?.is_empty()
            || !array(&global["generics"]["regions"])?.is_empty()
            || !matches!(self.ty(ty)?, Ty::U32)
        {
            return Err(Reason::Type.into());
        }
        Ok(Ty::U32)
    }

    fn free(&self, path: &[&str]) -> Result<usize> {
        let ids: Vec<_> = self
            .functions
            .iter()
            .enumerate()
            .filter(|(_, d)| crate::graph::has_name(d, path))
            .map(|(id, _)| id)
            .collect();
        let [id] = ids.as_slice() else {
            return Err(Reason::Declaration.into());
        };
        Ok(*id)
    }

    fn method(&self, path: &[&str], ty: usize, name: &str) -> Result<usize> {
        let mut found = Vec::new();
        for (id, decl) in self.functions.iter().enumerate() {
            let Some(parts) = decl.pointer("/item_meta/name").and_then(Value::as_array) else {
                continue;
            };
            if parts.len() != path.len() + 2
                || !parts.iter().zip(path).all(|(p, n)| ident(p, n))
                || !ident(&parts[path.len() + 1], name)
            {
                continue;
            }
            let implementation = &parts[path.len()]["Impl"]["Ty"];
            if implementation["kind"] != "InherentImplBlock" {
                continue;
            }
            let actual = self.ty(&implementation["skip_binder"])?;
            if matches!(actual, Ty::Adt(id, _) if id == ty) {
                found.push(id);
            }
        }
        let [id] = found.as_slice() else {
            return Err(Reason::Declaration.into());
        };
        Ok(*id)
    }

    pub(super) fn ty(&self, v: &'a Value) -> Result<Ty> {
        let mut remaining = MAX_TYPE_NODES;
        self.ty_at(v, 0, &mut remaining)
    }

    fn ty_at(&self, v: &'a Value, depth: usize, remaining: &mut usize) -> Result<Ty> {
        self.type_budget.node(remaining, depth)?;
        let v = self.nodes.resolve(v)?;
        let (kind, body) = tag(v)?;
        match kind {
            "Literal" if body == &serde_json::json!({"UInt":"U32"}) => Ok(Ty::U32),
            "Literal" if body == "Bool" => Ok(Ty::Bool),
            "TypeVar" => {
                let (kind, value) = tag(body)?;
                if kind == "Free" {
                    return Ok(Ty::Param(index(value)?));
                }
                if kind == "Bound" {
                    let [binder, id] = array(value)? else {
                        return Err(Reason::Type.into());
                    };
                    if index(binder)? == 0 {
                        return Ok(Ty::Param(index(id)?));
                    }
                }
                Err(Reason::Type.into())
            }
            "Adt" => {
                fields(body, &["id", "generics"])?;
                let args = self.generics_at(&body["generics"], depth + 1, remaining)?;
                if body["id"] == "Tuple" && args.is_empty() {
                    return Ok(Ty::Unit);
                }
                let ("Adt", id) = tag(&body["id"])? else {
                    return Err(Reason::Type.into());
                };
                let id = index(id)?;
                let decl = self
                    .types
                    .get(id)
                    .filter(|d| !d.is_null())
                    .ok_or(Reason::Type)?;
                if array(&decl["generics"]["types"])?.len() != args.len() {
                    return Err(Reason::Type.into());
                }
                Ok(Ty::Adt(id, args))
            }
            "Ref" => {
                let [region, target, kind] = array(body)? else {
                    return Err(Reason::Type.into());
                };
                self.region(region)?;
                let mutable = match kind.as_str() {
                    Some("Mut") => true,
                    Some("Shared") => false,
                    _ => return Err(Reason::Type.into()),
                };
                Ok(Ty::Ref(
                    mutable,
                    Box::new(self.ty_at(target, depth + 1, remaining)?),
                ))
            }
            _ => Err(Reason::Type.into()),
        }
    }

    fn region(&self, v: &Value) -> Result<()> {
        self.type_budget.step()?;
        let (kind, value) = tag(v)?;
        if kind == "Body" {
            index(value)?;
            return Ok(());
        }
        if kind == "Var" {
            let (kind, value) = tag(value)?;
            if kind == "Free" {
                index(value)?;
                return Ok(());
            }
            if kind == "Bound" && array(value)?.len() == 2 {
                for item in array(value)? {
                    index(item)?;
                }
                return Ok(());
            }
        }
        Err(Reason::Type.into())
    }

    pub(super) fn generics(&self, v: &'a Value, depth: usize) -> Result<Vec<Ty>> {
        // Leave room for an aggregate's parent node. The allowance is shared by
        // all arguments, including repeated references to the same definition.
        let mut remaining = MAX_TYPE_NODES - 1;
        self.generics_at(v, depth, &mut remaining)
    }

    fn generics_at(&self, v: &'a Value, depth: usize, remaining: &mut usize) -> Result<Vec<Ty>> {
        fields(v, &["regions", "types", "const_generics", "trait_refs"])?;
        if !array(&v["const_generics"])?.is_empty() || !array(&v["trait_refs"])?.is_empty() {
            return Err(Reason::Type.into());
        }
        for region in array(&v["regions"])? {
            self.region(region)?;
        }
        let types = array(&v["types"])?;
        self.type_budget.children(types.len(), *remaining)?;
        types
            .iter()
            .map(|t| self.ty_at(t, depth + 1, remaining))
            .collect()
    }

    pub(super) fn aggregate_ty(&self, id: usize, args: Vec<Ty>) -> Result<Ty> {
        self.type_budget.step()?;
        Ok(Ty::Adt(id, args))
    }

    pub(super) fn copy_ty(&self, ty: &Ty) -> Result<Ty> {
        ty.copy(&self.type_budget)
    }

    pub(super) fn same(&self, left: &Ty, right: &Ty) -> Result<bool> {
        left.same(right, &self.type_budget)
    }

    pub(super) fn same_types(&self, left: &[Ty], right: &[Ty]) -> Result<bool> {
        if left.len() != right.len() {
            return Ok(false);
        }
        for (left, right) in left.iter().zip(right) {
            if !self.same(left, right)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn layout(&self, id: usize, expected: &str) -> Result<&'a [Value]> {
        let decl = self.types.get(id).ok_or(Reason::Type)?;
        let (kind, members) = tag(&decl["kind"])?;
        if kind != expected {
            return Err(Reason::Type.into());
        }
        array(members)
    }

    pub(super) fn adt_fields(&self, id: usize, variant: Option<usize>) -> Result<&'a [Value]> {
        if let Some(variant) = variant {
            let v = self.layout(id, "Enum")?.get(variant).ok_or(Reason::Type)?;
            if index(&v["id"])? != variant {
                return Err(Reason::Declaration.into());
            }
            array(&v["fields"])
        } else {
            self.layout(id, "Struct")
        }
    }

    pub(super) fn field_ty(&self, ty: &Ty, variant: Option<usize>, field: usize) -> Result<Ty> {
        let Ty::Adt(id, args) = ty else {
            return Err(Reason::Type.into());
        };
        let field = self
            .adt_fields(*id, variant)?
            .get(field)
            .ok_or(Reason::Type)?;
        self.ty(&field["ty"])?.substitute(args, &self.type_budget)
    }

    pub(super) fn variant_count(&self, ty: &Ty) -> Result<usize> {
        let Ty::Adt(id, _) = ty else {
            return Err(Reason::Type.into());
        };
        let variants = self.layout(*id, "Enum")?;
        for (id, variant) in variants.iter().enumerate() {
            if index(&variant["id"])? != id {
                return Err(Reason::Declaration.into());
            }
        }
        Ok(variants.len())
    }

    pub(super) fn variant_name(&self, id: usize, variant: usize) -> Result<&str> {
        self.layout(id, "Enum")?
            .get(variant)
            .and_then(|v| v["name"].as_str())
            .ok_or_else(|| Reason::Declaration.into())
    }

    pub(super) fn owned(&self, ty: &Ty) -> Result<bool> {
        self.type_budget.step()?;
        Ok(match ty {
            Ty::Adt(id, _)
                if [
                    self.ids.owner,
                    self.ids.allowance,
                    self.ids.bounds,
                    self.ids.reply,
                    self.ids.two_reply,
                ]
                .contains(id) =>
            {
                true
            }
            Ty::Adt(_, args) => {
                for ty in args {
                    if self.owned(ty)? {
                        return Ok(true);
                    }
                }
                false
            }
            _ => false,
        })
    }

    pub(super) fn copyable(&self, ty: &Ty) -> Result<bool> {
        self.type_budget.step()?;
        Ok(match ty {
            Ty::U32 | Ty::Bool | Ty::Unit | Ty::Ref(false, _) => true,
            Ty::Adt(id, args)
                if [
                    self.ids.side,
                    self.ids.reason,
                    self.ids.decision,
                    self.ids.request,
                ]
                .contains(id) =>
            {
                args.is_empty()
            }
            Ty::Adt(id, args) if *id == self.ids.option || *id == self.ids.result => {
                for ty in args {
                    if !self.copyable(ty)? {
                        return Ok(false);
                    }
                }
                true
            }
            _ => false,
        })
    }

    fn check_carriers(&self) -> Result<()> {
        let ids = &self.ids;
        let adt = |id| Ty::Adt(id, vec![]);
        for (id, expected) in [
            (ids.allowance, vec![("remaining", Ty::U32)]),
            (
                ids.owner,
                vec![
                    ("left", adt(ids.bounds)),
                    ("right", adt(ids.bounds)),
                    ("allowance", adt(ids.allowance)),
                ],
            ),
            (
                ids.reply,
                vec![
                    ("invocation", adt(ids.invocation)),
                    ("owner", adt(ids.owner)),
                ],
            ),
            (
                ids.two_reply,
                vec![
                    ("first", adt(ids.invocation)),
                    ("second", adt(ids.invocation)),
                    ("owner", adt(ids.owner)),
                ],
            ),
            (
                ids.request,
                vec![
                    ("side", adt(ids.side)),
                    ("lower", Ty::U32),
                    ("upper", Ty::U32),
                    ("payload", Ty::U32),
                ],
            ),
            (
                ids.invocation,
                vec![
                    ("request", adt(ids.request)),
                    ("decision", adt(ids.decision)),
                    (
                        "canonical",
                        Ty::Adt(ids.result, vec![Ty::U32, adt(ids.refusal)]),
                    ),
                ],
            ),
            (ids.bounds, vec![("pair", adt(ids.pair))]),
            (ids.pair, vec![("left", Ty::U32), ("right", Ty::U32)]),
            (ids.refusal, vec![("previous_lower", Ty::U32)]),
        ] {
            let decl = &self.types[id];
            if decl["item_meta"]["is_local"] != true
                || decl["item_meta"]["opacity"] != "Transparent"
            {
                return Err(Reason::Declaration.into());
            }
            let actual = self.layout(id, "Struct")?;
            if actual.len() != expected.len() {
                return Err(Reason::Declaration.into());
            }
            for (actual, (name, ty)) in actual.iter().zip(expected) {
                if actual["name"] != name || !self.same(&self.ty(&actual["ty"])?, &ty)? {
                    return Err(Reason::Type.into());
                }
            }
        }
        for (id, names) in [
            (ids.side, &["Left", "Right"][..]),
            (
                ids.reason,
                &[
                    "Unordered",
                    "NonContaining",
                    "Exhausted",
                    "CanonicalRefusal",
                ][..],
            ),
            (ids.decision, &["Accepted", "Refused"][..]),
            (ids.result, &["Ok", "Err"][..]),
            (ids.option, &["None", "Some"][..]),
        ] {
            let actual = self.layout(id, "Enum")?;
            if actual.len() != names.len()
                || actual
                    .iter()
                    .zip(names)
                    .enumerate()
                    .any(|(n, (v, name))| v["id"] != n || v["name"] != *name)
            {
                return Err(Reason::Declaration.into());
            }
        }
        Ok(())
    }

    pub(super) fn signature(&self, id: usize, args: &[Ty]) -> Result<(Vec<Ty>, Ty)> {
        let f = self
            .functions
            .get(id)
            .filter(|f| !f.is_null())
            .ok_or(Reason::Call)?;
        let s = &f["signature"];
        if s["is_unsafe"] != false || s["abi"] != "Rust" || s["is_variadic"] != false {
            return Err(Reason::Type.into());
        }
        let inputs = array(&s["inputs"])?;
        if inputs.len() > MAX_ITEMS {
            return Err(Reason::Limit.into());
        }
        self.type_budget.ensure(inputs.len())?;
        let inputs = inputs
            .iter()
            .map(|t| self.ty(t)?.substitute(args, &self.type_budget))
            .collect::<Result<_>>()?;
        Ok((
            inputs,
            self.ty(&s["output"])?.substitute(args, &self.type_budget)?,
        ))
    }

    fn check_signatures(&self) -> Result<()> {
        let adt = |id| Ty::Adt(id, vec![]);
        let reference = |mutable, ty| Ty::Ref(mutable, Box::new(ty));
        let ids = &self.ids;
        for (&id, &role) in &ids.functions {
            if matches!(role, Role::Invoke | Role::Followup) {
                Self::empty_params(&self.functions[id]["generics"])?;
            }
            let expected = match role {
                Role::Invoke => (vec![adt(ids.owner), adt(ids.request)], adt(ids.reply)),
                Role::IntoOwner => (vec![adt(ids.reply)], adt(ids.owner)),
                Role::Twice => (
                    vec![adt(ids.owner), adt(ids.request), adt(ids.request)],
                    adt(ids.two_reply),
                ),
                Role::Followup => (vec![adt(ids.owner), adt(ids.request)], adt(ids.two_reply)),
                Role::Lower | Role::Upper => (vec![reference(false, adt(ids.bounds))], Ty::U32),
                Role::Update => (
                    vec![reference(true, adt(ids.bounds)), Ty::U32, Ty::U32, Ty::Bool],
                    Ty::Adt(ids.result, vec![Ty::U32, adt(ids.refusal)]),
                ),
                Role::Canonical => (
                    vec![
                        reference(true, Ty::U32),
                        reference(true, Ty::U32),
                        Ty::U32,
                        Ty::U32,
                        Ty::Bool,
                    ],
                    Ty::Adt(ids.result, vec![Ty::U32, Ty::U32]),
                ),
            };
            let actual = self.signature(id, &[])?;
            if !self.same_types(&actual.0, &expected.0)? || !self.same(&actual.1, &expected.1)? {
                return Err(Reason::Type.into());
            }
        }
        let expected = (
            vec![reference(false, Ty::Adt(ids.option, vec![adt(ids.reason)]))],
            Ty::Bool,
        );
        let actual = self.signature(ids.is_none, &[adt(ids.reason)])?;
        if !self.same_types(&actual.0, &expected.0)?
            || !self.same(&actual.1, &expected.1)?
            || self.functions[ids.is_none]["body"] != "Opaque"
        {
            return Err(Reason::Type.into());
        }
        Ok(())
    }

    pub(super) fn source_contact(&self, decl: &Value, role: Role) -> Result<()> {
        if decl["item_meta"]["is_local"] != true
            || decl["item_meta"]["opacity"] != "Transparent"
            || decl["src"] != "TopLevel"
            || !decl["is_global_initializer"].is_null()
        {
            return Err(Reason::Declaration.into());
        }
        let span = &decl["item_meta"]["span"]["data"];
        let file = self.document["translated"]["files"]
            .get(index(&span["file_id"])?)
            .ok_or(Reason::SourceBinding)?;
        if file["name"] != serde_json::json!({"Local":role.source_path()})
            || file["crate_name"] != "issy_lifecycle"
        {
            return Err(Reason::SourceBinding.into());
        }
        let text = file["contents"].as_str().ok_or(Reason::SourceBinding)?;
        let beg_line = index(&span["beg"]["line"])?;
        let end_line = index(&span["end"]["line"])?;
        let beg_col = index(&span["beg"]["col"])?;
        let end_col = index(&span["end"]["col"])?;
        let mut offsets = vec![0];
        offsets.extend(text.match_indices('\n').map(|(i, _)| i + 1));
        let position = |line: usize, col: usize| -> Result<usize> {
            let start = *offsets
                .get(line.checked_sub(1).ok_or(Reason::SourceBinding)?)
                .ok_or(Reason::SourceBinding)?;
            let end = offsets.get(line).copied().unwrap_or(text.len());
            let slice = text.get(start..end).ok_or(Reason::SourceBinding)?;
            let byte = if col == slice.chars().count() {
                slice.len()
            } else {
                slice
                    .char_indices()
                    .nth(col)
                    .map(|(i, _)| i)
                    .ok_or(Reason::SourceBinding)?
            };
            Ok(start + byte)
        };
        let actual = text
            .get(position(beg_line, beg_col)?..position(end_line, end_col)?)
            .ok_or(Reason::SourceBinding)?;
        if decl["item_meta"]["source_text"].as_str() != Some(actual) {
            return Err(Reason::SourceBinding.into());
        }
        Ok(())
    }
}
