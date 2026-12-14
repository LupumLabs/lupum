use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};

use serde::Serialize;
use serde_json::{Value, json};

use super::{
    BODY, CHOOSE, EXECUTE, Error, FUSION, INDEX, MAX_DEPTH, MAX_NODES, MAX_OUTPUT_BYTES, MAX_STEPS,
    RETIRED, RUN, Reason, Result, SELECT, SELECTION, SOURCE_PATH, require,
};

const EXECUTION_DROP: &str = "minerva::metis::petri::fusion::Execution::trait-impl::drop_glue";
const TUPLE_DROP: &str = "vave::<tuple_2>::trait-impl::drop_glue";
const DESTRUCT: &str = "core::marker::Destruct";

pub(super) fn array(value: &Value) -> Result<&[Value]> {
    value
        .as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| Error::new(Reason::Encoding, "expected LLBC array"))
}

pub(super) fn integer(value: &Value) -> Result<u64> {
    value
        .as_u64()
        .ok_or_else(|| Error::new(Reason::Encoding, "expected LLBC identifier"))
}

pub(super) fn index(value: &Value) -> Result<usize> {
    usize::try_from(integer(value)?)
        .map_err(|_| Error::new(Reason::Encoding, "LLBC index exceeds host range"))
}

pub(super) fn text(value: &Value) -> Result<&str> {
    value
        .as_str()
        .ok_or_else(|| Error::new(Reason::Encoding, "expected LLBC string"))
}

pub(super) fn field<'a>(value: &'a Value, key: &str) -> Result<&'a Value> {
    value
        .as_object()
        .and_then(|map| map.get(key))
        .ok_or_else(|| Error::new(Reason::Encoding, format!("missing LLBC field: {key}")))
}

pub(super) fn exact_fields(value: &Value, fields: &[&str], detail: &str) -> Result<()> {
    require(
        value.as_object().is_some_and(|map| {
            map.len() == fields.len() && fields.iter().all(|key| map.contains_key(*key))
        }),
        Reason::Encoding,
        detail,
    )
}

pub(super) fn tag(value: &Value) -> Result<(&str, &Value)> {
    let map = value
        .as_object()
        .filter(|map| map.len() == 1)
        .ok_or_else(|| Error::new(Reason::Encoding, "expected one LLBC variant"))?;
    map.iter()
        .next()
        .map(|(key, value)| (key.as_str(), value))
        .ok_or_else(|| Error::new(Reason::Encoding, "expected one LLBC variant"))
}

pub(super) fn parts<const N: usize>(value: &Value) -> Result<&[Value; N]> {
    array(value)?
        .try_into()
        .map_err(|_| Error::new(Reason::Encoding, "LLBC tuple arity differs"))
}

pub(super) fn aggregate_adt(value: &Value) -> Result<&[Value; 3]> {
    let (kind, payload) = tag(value)?;
    require(
        kind == "Adt",
        Reason::Operation,
        "unreviewed aggregate kind",
    )?;
    parts(payload)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Ty {
    Literal(Value),
    Reference {
        kind: String,
        target: Box<Ty>,
    },
    Tuple(Vec<Ty>),
    Adt {
        id: u64,
        name: String,
        arguments: Vec<Ty>,
    },
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Fragment {
    Frame,
    Reflection,
}

enum LayoutType {
    Boolean,
    Index,
    Nominal(&'static str),
    Shared(&'static str),
}

impl Ty {
    pub(super) fn owns(&self) -> bool {
        match self {
            Self::Tuple(types) => types.iter().any(Self::owns),
            Self::Adt { name, .. } => name == &(FUSION.to_owned() + "Execution"),
            _ => false,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Place {
    pub(super) local: u64,
    pub(super) path: Vec<String>,
    pub(super) ty: Ty,
}

#[derive(Clone, Debug, Serialize)]
pub(super) struct PrimitiveSite {
    source: &'static str,
    pub(super) span: Value,
    pub(super) expression: String,
}

pub(super) struct Crate<'d, 's> {
    data: &'d Value,
    source: &'s str,
    cons: BTreeMap<u64, &'d Value>,
    pub(super) types: BTreeMap<u64, &'d Value>,
    functions: BTreeMap<u64, &'d Value>,
    names: BTreeMap<u64, String>,
    drop_self: BTreeMap<u64, &'d Value>,
    type_names: Option<BTreeMap<String, Option<u64>>>,
    steps: usize,
    remaining_names: Cell<usize>,
    remaining_name_bytes: Cell<usize>,
    remaining_materialization: Cell<usize>,
    remaining_materialization_bytes: Cell<usize>,
}

impl<'d, 's> Crate<'d, 's> {
    pub(super) fn new(document: &'d Value, source: &'s str) -> Result<Self> {
        require(
            document["charon_version"] == "0.1.232",
            Reason::Declaration,
            "unreviewed Charon schema",
        )?;
        require(
            document["has_errors"] == false,
            Reason::Declaration,
            "Charon reported errors",
        )?;
        let data = field(document, "translated")?;
        require(
            data["crate_name"] == "vave",
            Reason::Declaration,
            "wrong extracted crate",
        )?;
        let mut krate = Self {
            data,
            source,
            cons: BTreeMap::new(),
            types: Self::table(&data["type_decls"])?,
            functions: Self::table(&data["fun_decls"])?,
            names: BTreeMap::new(),
            drop_self: BTreeMap::new(),
            type_names: None,
            steps: 0,
            remaining_names: Cell::new(MAX_STEPS),
            remaining_name_bytes: Cell::new(MAX_OUTPUT_BYTES),
            remaining_materialization: Cell::new(MAX_NODES),
            remaining_materialization_bytes: Cell::new(MAX_OUTPUT_BYTES),
        };
        let mut references = BTreeSet::new();
        let mut remaining = MAX_NODES;
        krate.collect(document, &mut references, &mut remaining, 0)?;
        require(
            references.iter().all(|id| krate.cons.contains_key(id)),
            Reason::Encoding,
            "missing interned value",
        )?;
        let mut type_names = BTreeMap::new();
        for (id, declaration) in &krate.types {
            let name = match krate.name(&declaration["item_meta"]["name"]) {
                Ok(name) => name,
                Err(error)
                    if error.reason() == Reason::Declaration
                        && matches!(
                            error.detail(),
                            "unsupported symbol path" | "disambiguated symbol"
                        ) =>
                {
                    continue;
                }
                Err(error) => return Err(error),
            };
            type_names
                .entry(name)
                .and_modify(|binding| *binding = None)
                .or_insert(Some(*id));
        }
        // Unsupported unused names stay outside this closed nominal boundary.
        krate.type_names = Some(type_names);
        for (id, function) in &krate.functions {
            let name = krate.name(&function["item_meta"]["name"])?;
            let drop_self = krate
                .function_path(function, &name)
                .map_err(|error| error.at_function(&name))?;
            if let Some(drop_self) = drop_self {
                krate.account_materialization(1, 2 * std::mem::size_of::<(u64, &Value)>())?;
                krate.drop_self.insert(*id, drop_self);
            }
            krate.names.insert(*id, name);
        }
        Ok(krate)
    }

    fn consume(budget: &Cell<usize>, amount: usize, detail: &str) -> Result<()> {
        budget.set(
            budget
                .get()
                .checked_sub(amount)
                .ok_or_else(|| Error::new(Reason::Limit, detail))?,
        );
        Ok(())
    }

    fn copy_name(&self, text: &str) -> Result<String> {
        Self::consume(
            &self.remaining_name_bytes,
            text.len(),
            "nominal output byte bound exceeded",
        )?;
        Ok(text.to_owned())
    }

    pub(super) fn concat_name(&self, parts: &[&str]) -> Result<String> {
        let bytes = parts.iter().try_fold(0_usize, |bytes, part| {
            bytes
                .checked_add(part.len())
                .ok_or_else(|| Error::new(Reason::Limit, "nominal output byte bound exceeded"))
        })?;
        Self::consume(
            &self.remaining_name_bytes,
            bytes,
            "nominal output byte bound exceeded",
        )?;
        Ok(parts.concat())
    }

    pub(super) fn account_materialization(&self, nodes: usize, bytes: usize) -> Result<()> {
        Self::consume(
            &self.remaining_materialization,
            nodes,
            "type materialization node bound exceeded",
        )?;
        Self::consume(
            &self.remaining_materialization_bytes,
            bytes,
            "type materialization byte bound exceeded",
        )
    }

    pub(super) fn account_literal(&self, value: &Value) -> Result<()> {
        let mut pending = vec![value];
        while let Some(value) = pending.pop() {
            self.account_materialization(1, 2 * std::mem::size_of::<Value>())?;
            match value {
                Value::String(text) => self.account_materialization(0, text.len())?,
                Value::Object(map) => {
                    for (key, value) in map {
                        self.account_materialization(0, key.len())?;
                        pending.push(value);
                    }
                }
                Value::Array(values) => pending.extend(values),
                _ => {}
            }
        }
        Ok(())
    }

    pub(super) fn clone_type(&self, ty: &Ty) -> Result<Ty> {
        let mut pending = vec![(ty, 0)];
        while let Some((ty, depth)) = pending.pop() {
            require(
                depth <= MAX_DEPTH,
                Reason::Limit,
                "cloned type depth exceeded",
            )?;
            self.account_materialization(1, 2 * std::mem::size_of::<Ty>())?;
            match ty {
                Ty::Literal(value) => self.account_literal(value)?,
                Ty::Reference { kind, target } => {
                    self.account_materialization(0, kind.len())?;
                    pending.push((target, depth + 1));
                }
                Ty::Tuple(types) => pending.extend(types.iter().map(|ty| (ty, depth + 1))),
                Ty::Adt {
                    name, arguments, ..
                } => {
                    self.account_materialization(0, name.len())?;
                    pending.extend(arguments.iter().map(|ty| (ty, depth + 1)));
                }
            }
        }
        Ok(ty.clone())
    }

    fn table(declarations: &'d Value) -> Result<BTreeMap<u64, &'d Value>> {
        let mut result = BTreeMap::new();
        for (slot, declaration) in array(declarations)?.iter().enumerate() {
            if declaration.is_null() {
                continue;
            }
            let id = integer(&declaration["def_id"])?;
            require(
                result.insert(id, declaration).is_none(),
                Reason::Declaration,
                "duplicate declaration ID",
            )?;
            require(
                id == slot as u64,
                Reason::Declaration,
                "declaration ID differs from table slot",
            )?;
        }
        Ok(result)
    }

    fn collect(
        &mut self,
        value: &'d Value,
        references: &mut BTreeSet<u64>,
        remaining: &mut usize,
        depth: usize,
    ) -> Result<()> {
        *remaining = remaining
            .checked_sub(1)
            .ok_or_else(|| Error::new(Reason::Limit, "interned node scan bound exceeded"))?;
        require(
            depth <= MAX_DEPTH,
            Reason::Limit,
            "interned node scan depth exceeded",
        )?;
        match value {
            Value::Object(map) => {
                if let Some(value) = map.get("HashConsedValue") {
                    require(
                        map.len() == 1,
                        Reason::Encoding,
                        "invalid interned definition",
                    )?;
                    let [id, body] = parts(value)?;
                    require(
                        self.cons.insert(integer(id)?, body).is_none(),
                        Reason::Encoding,
                        "duplicate interned value",
                    )?;
                } else if let Some(value) = map.get("Deduplicated") {
                    require(
                        map.len() == 1,
                        Reason::Encoding,
                        "invalid interned reference",
                    )?;
                    references.insert(integer(value)?);
                }
                for child in map.values() {
                    self.collect(child, references, remaining, depth + 1)?;
                }
            }
            Value::Array(values) => {
                for child in values {
                    self.collect(child, references, remaining, depth + 1)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    pub(super) fn resolve<'v>(&self, mut value: &'v Value) -> Result<&'v Value>
    where
        'd: 'v,
    {
        let mut seen = BTreeSet::new();
        while let Some(map) = value.as_object() {
            let (id, next) = if let Some(parts_value) = map.get("HashConsedValue") {
                let [id, body] = parts(parts_value)?;
                (integer(id)?, body)
            } else if let Some(id) = map.get("Deduplicated") {
                let id = integer(id)?;
                (
                    id,
                    *self
                        .cons
                        .get(&id)
                        .ok_or_else(|| Error::new(Reason::Encoding, "missing interned value"))?,
                )
            } else {
                break;
            };
            require(seen.insert(id), Reason::Encoding, "cyclic interned value")?;
            require(
                seen.len() <= MAX_DEPTH,
                Reason::Limit,
                "interned resolution depth exceeded",
            )?;
            value = next;
        }
        Ok(value)
    }

    pub(super) fn name(&self, path: &Value) -> Result<String> {
        self.name_at(path, 0)
    }

    fn name_at(&self, path: &Value, depth: usize) -> Result<String> {
        require(
            depth <= MAX_DEPTH,
            Reason::Limit,
            "symbol name depth exceeded",
        )?;
        Self::consume(&self.remaining_names, 1, "nominal traversal bound exceeded")?;
        let mut names = Vec::new();
        for component in array(path)? {
            let (kind, value) = tag(component)?;
            match kind {
                "Ident" => {
                    let [name, disambiguator] = parts(value)?;
                    let name = text(name)?;
                    require(
                        !name.is_empty() && !name.contains(':'),
                        Reason::Declaration,
                        "invalid symbol identifier",
                    )?;
                    require(
                        integer(disambiguator)? == 0,
                        Reason::Declaration,
                        "disambiguated symbol",
                    )?;
                    names.push(self.copy_name(name)?);
                }
                "Impl" if value.get("Ty").is_some() => {
                    let name = self.type_name_at(&value["Ty"]["skip_binder"], depth + 1)?;
                    names.push(self.copy_name(name.rsplit("::").next().unwrap_or(&name))?);
                }
                "Impl" if value.get("Trait").is_some() => names.push(self.copy_name("trait-impl")?),
                _ => return Err(Error::new(Reason::Declaration, "unsupported symbol path")),
            }
        }
        let bytes = names.iter().try_fold(
            names.len().saturating_sub(1).saturating_mul(2),
            |bytes, name| {
                bytes
                    .checked_add(name.len())
                    .ok_or_else(|| Error::new(Reason::Limit, "nominal output byte bound exceeded"))
            },
        )?;
        Self::consume(
            &self.remaining_name_bytes,
            bytes,
            "nominal output byte bound exceeded",
        )?;
        Ok(names.join("::"))
    }

    pub(super) fn type_name(&self, value: &Value) -> Result<String> {
        self.type_name_at(value, 0)
    }

    fn type_name_at(&self, value: &Value, depth: usize) -> Result<String> {
        require(
            depth <= MAX_DEPTH,
            Reason::Limit,
            "type name depth exceeded",
        )?;
        Self::consume(&self.remaining_names, 1, "nominal traversal bound exceeded")?;
        let (kind, value) = tag(self.resolve(value)?)?;
        match kind {
            "Adt" => {
                let id = &value["id"];
                if id == "Tuple" {
                    return self.copy_name("tuple");
                }
                if let Some(builtin) = id.get("Builtin") {
                    return self.concat_name(&["builtin::", text(builtin)?]);
                }
                self.nominal_name_at(integer(&id["Adt"])?, depth + 1)
            }
            "Ref" => {
                let [_, target, kind] = parts(value)?;
                require(
                    kind == "Shared",
                    Reason::Type,
                    "mutable reference in call frame",
                )?;
                self.concat_name(&["&", &self.type_name_at(target, depth + 1)?])
            }
            "Literal" => {
                if let Some(value) = value.as_str() {
                    self.copy_name(value)
                } else {
                    let value = super::encoding::bounded_json(
                        value,
                        false,
                        self.remaining_name_bytes.get(),
                    )?;
                    Self::consume(
                        &self.remaining_name_bytes,
                        value.len(),
                        "nominal output byte bound exceeded",
                    )?;
                    Ok(value)
                }
            }
            _ => self.copy_name(kind),
        }
    }

    pub(super) fn function(&self, name: &str) -> Result<&'d Value> {
        let mut found = self
            .functions
            .iter()
            .filter(|(id, _)| self.names.get(id).is_some_and(|n| n == name));
        let result = found.next().map(|(_, value)| *value);
        require(
            result.is_some() && found.next().is_none(),
            Reason::Declaration,
            &format!("missing or duplicate function: {name}"),
        )?;
        result.ok_or_else(|| Error::new(Reason::Declaration, "missing function"))
    }

    fn function_path(&self, function: &'d Value, name: &str) -> Result<Option<&'d Value>> {
        let nominal = match name {
            RUN | BODY => Some("vave::petri::Prepared"),
            CHOOSE => Some("vave::petri::Choice"),
            SELECTION => Some("vave::petri::Selection"),
            EXECUTE => Some("minerva::metis::petri::fusion::Execution"),
            RETIRED => Some("minerva::metis::petri::fusion::Record"),
            "vav::vector::CapturedView::apply" => Some("vav::vector::CapturedView"),
            "vav::vector::ViewApplication::index" | "vav::vector::ViewApplication::value" => {
                Some("vav::vector::ViewApplication")
            }
            "minerva::metis::petri::affine::AffineContent::numerator"
            | "minerva::metis::petri::affine::AffineContent::denominator" => {
                Some("minerva::metis::petri::affine::AffineContent")
            }
            SELECT | INDEX => None,
            EXECUTION_DROP | TUPLE_DROP => {
                return self.cleanup_declaration(function, name).map(Some);
            }
            _ => return Ok(None),
        };
        let path = array(&function["item_meta"]["name"])?;
        require(
            path.len() == name.split("::").count(),
            Reason::Declaration,
            "function path shape differs",
        )?;
        for (slot, (component, expected)) in path.iter().zip(name.split("::")).enumerate() {
            Self::consume(&self.remaining_names, 1, "nominal traversal bound exceeded")?;
            if let Some(nominal) = nominal.filter(|_| slot + 2 == path.len()) {
                self.inherent_impl(component, nominal)?;
            } else {
                let (kind, value) = tag(component)?;
                require(
                    kind == "Ident",
                    Reason::Declaration,
                    "function path shape differs",
                )?;
                let [identifier, disambiguator] = parts(value)?;
                require(
                    text(identifier)? == expected && integer(disambiguator)? == 0,
                    Reason::Declaration,
                    "function path shape differs",
                )?;
            }
        }
        Ok(None)
    }

    fn ident_path(&self, path: &Value, expected: &str, detail: &str) -> Result<()> {
        let path = array(path)?;
        require(
            path.len() == expected.split("::").count(),
            Reason::Declaration,
            detail,
        )?;
        for (component, expected) in path.iter().zip(expected.split("::")) {
            Self::consume(&self.remaining_names, 1, "nominal traversal bound exceeded")?;
            let (kind, value) = tag(component)?;
            require(kind == "Ident", Reason::Declaration, detail)?;
            let [identifier, disambiguator] = parts(value)?;
            require(
                text(identifier)? == expected && integer(disambiguator)? == 0,
                Reason::Declaration,
                detail,
            )?;
        }
        Ok(())
    }

    fn cleanup_entry(&self, table: &str, id: u64, detail: &str) -> Result<&'d Value> {
        let declarations = array(field(self.data, table)?)?;
        let slot = usize::try_from(id).map_err(|_| Error::new(Reason::Declaration, detail))?;
        let declaration = declarations
            .get(slot)
            .filter(|declaration| declaration["def_id"].as_u64() == Some(id))
            .ok_or_else(|| Error::new(Reason::Declaration, detail))?;
        let mut matches = 0;
        for entry in declarations {
            Self::consume(&self.remaining_names, 1, "nominal traversal bound exceeded")?;
            matches += usize::from(entry["def_id"].as_u64() == Some(id));
        }
        require(matches == 1, Reason::Declaration, detail)?;
        Ok(declaration)
    }

    fn cleanup_parameters(&self, generics: &Value, count: usize) -> Result<()> {
        let parameters = array(&generics["types"])?;
        require(
            parameters.len() == count
                && array(&generics["const_generics"])?.is_empty()
                && array(&generics["trait_clauses"])?.is_empty()
                && array(&generics["trait_type_constraints"])?.is_empty(),
            Reason::Declaration,
            "cleanup generic parameters differ",
        )?;
        for (index, parameter) in parameters.iter().enumerate() {
            Self::consume(&self.remaining_names, 1, "nominal traversal bound exceeded")?;
            require(
                parameter["index"].as_u64() == Some(index as u64),
                Reason::Declaration,
                "cleanup generic parameters differ",
            )?;
        }
        Ok(())
    }

    fn free_parameter(&self, value: &Value, index: usize) -> Result<bool> {
        let value = self.resolve(value)?;
        Ok(value.as_object().is_some_and(|map| {
            map.len() == 1
                && map.get("TypeVar").is_some_and(|value| {
                    value.as_object().is_some_and(|map| {
                        map.len() == 1
                            && map.get("Free").and_then(Value::as_u64) == Some(index as u64)
                    })
                })
        }))
    }

    fn cleanup_method_kind(&self, method: &Value, trait_id: u64) -> Result<()> {
        let (kind, value) = tag(&method["kind"])?;
        require(
            kind == "TraitMethod",
            Reason::Declaration,
            "cleanup method identity differs",
        )?;
        let [owner, slot] = parts(value)?;
        require(
            owner.as_u64() == Some(trait_id) && slot.as_u64() == Some(0),
            Reason::Declaration,
            "cleanup method identity differs",
        )
    }

    fn cleanup_declaration(&self, function: &'d Value, name: &str) -> Result<&'d Value> {
        let count = usize::from(name == TUPLE_DROP) * 2;
        let path = array(&function["item_meta"]["name"])?;
        require(
            path.len() == name.split("::").count(),
            Reason::Declaration,
            "cleanup function path shape differs",
        )?;
        let mut impl_id = None;
        for (slot, (component, expected)) in path.iter().zip(name.split("::")).enumerate() {
            Self::consume(&self.remaining_names, 1, "nominal traversal bound exceeded")?;
            let (kind, value) = tag(component)?;
            if slot + 2 == path.len() {
                require(
                    kind == "Impl"
                        && value.as_object().is_some_and(|map| {
                            map.len() == 1 && map.get("Trait").is_some_and(Value::is_u64)
                        }),
                    Reason::Declaration,
                    "cleanup function path shape differs",
                )?;
                impl_id = value["Trait"].as_u64();
            } else {
                require(
                    kind == "Ident",
                    Reason::Declaration,
                    "cleanup function path shape differs",
                )?;
                let [identifier, disambiguator] = parts(value)?;
                require(
                    text(identifier)? == expected && integer(disambiguator)? == 0,
                    Reason::Declaration,
                    "cleanup function path shape differs",
                )?;
            }
        }
        let implementation = self.cleanup_entry(
            "trait_impls",
            impl_id.ok_or_else(|| {
                Error::new(Reason::Declaration, "cleanup function path shape differs")
            })?,
            "cleanup impl identity differs",
        )?;
        require(
            array(&implementation["item_meta"]["name"])? == &path[..path.len() - 1],
            Reason::Declaration,
            "cleanup impl identity differs",
        )?;
        let trait_ref = &implementation["impl_trait"];
        let trait_id = integer(&trait_ref["id"])?;
        let declaration =
            self.cleanup_entry("trait_decls", trait_id, "cleanup trait identity differs")?;
        self.ident_path(
            &declaration["item_meta"]["name"],
            DESTRUCT,
            "cleanup trait identity differs",
        )?;
        let mut matches = 0;
        for entry in array(&self.data["trait_decls"])? {
            Self::consume(&self.remaining_names, 1, "nominal traversal bound exceeded")?;
            matches += usize::from(entry["item_meta"]["name"] == declaration["item_meta"]["name"]);
        }
        require(
            matches == 1,
            Reason::Declaration,
            "cleanup trait identity differs",
        )?;
        // Region and outlives metadata stays erased; glue behavior and safety are not interpreted.
        self.cleanup_parameters(&declaration["generics"], 1)?;
        self.cleanup_parameters(&implementation["generics"], count)?;
        self.cleanup_parameters(&function["generics"], count)?;
        let generics = &trait_ref["generics"];
        let types = array(&generics["types"])?;
        require(
            types.len() == 1
                && array(&generics["const_generics"])?.is_empty()
                && array(&generics["trait_refs"])?.is_empty(),
            Reason::Declaration,
            "cleanup self type differs",
        )?;
        let self_type = &types[0];
        let (kind, value) = tag(self.resolve(self_type)?)?;
        require(
            kind == "Adt",
            Reason::Declaration,
            "cleanup self type differs",
        )?;
        let generics = &value["generics"];
        let arguments = array(&generics["types"])?;
        require(
            arguments.len() == count
                && array(&generics["const_generics"])?.is_empty()
                && array(&generics["trait_refs"])?.is_empty(),
            Reason::Declaration,
            "cleanup self type differs",
        )?;
        if name == EXECUTION_DROP {
            let id = self.nominal_type_id("minerva::metis::petri::fusion::Execution")?;
            require(
                value["id"].as_object().is_some_and(|map| map.len() == 1)
                    && value["id"]["Adt"].as_u64() == Some(id),
                Reason::Declaration,
                "cleanup self type differs",
            )?;
            self.cleanup_parameters(&self.type_declaration(id)?["generics"], 0)?;
        } else {
            require(
                value["id"] == "Tuple",
                Reason::Declaration,
                "cleanup self type differs",
            )?;
            for (index, argument) in arguments.iter().enumerate() {
                require(
                    self.free_parameter(argument, index)?,
                    Reason::Declaration,
                    "cleanup self type differs",
                )?;
            }
        }
        let methods = array(&implementation["methods"])?;
        let declared_methods = array(&declaration["methods"])?;
        require(
            methods.len() == 1 && declared_methods.len() == 1,
            Reason::Declaration,
            "cleanup method identity differs",
        )?;
        let method = &methods[0];
        let declared_method = &declared_methods[0];
        self.cleanup_method_kind(method, trait_id)?;
        self.cleanup_method_kind(declared_method, trait_id)?;
        self.cleanup_parameters(&method["params"], 0)?;
        self.cleanup_parameters(&declared_method["params"], 0)?;
        let reference = &method["skip_binder"];
        require(
            reference["id"].as_u64() == function["def_id"].as_u64(),
            Reason::Declaration,
            "cleanup method identity differs",
        )?;
        let declared = &declared_method["skip_binder"];
        require(
            declared["name"] == "drop_glue",
            Reason::Declaration,
            "cleanup method identity differs",
        )?;
        self.ident_path(
            &declared["item_meta"]["name"],
            "core::marker::Destruct::drop_glue",
            "cleanup method identity differs",
        )?;
        let generics = &reference["generics"];
        let arguments = array(&generics["types"])?;
        require(
            arguments.len() == count
                && array(&generics["const_generics"])?.is_empty()
                && array(&generics["trait_refs"])?.is_empty(),
            Reason::Declaration,
            "cleanup method type arguments differ",
        )?;
        for (index, argument) in arguments.iter().enumerate() {
            require(
                self.free_parameter(argument, index)?,
                Reason::Declaration,
                "cleanup method type arguments differ",
            )?;
        }
        Ok(self_type)
    }

    fn inherent_impl(&self, component: &Value, nominal: &str) -> Result<()> {
        let (kind, value) = tag(component)?;
        require(
            kind == "Impl"
                && value
                    .as_object()
                    .is_some_and(|map| map.len() == 1 && map.contains_key("Ty")),
            Reason::Declaration,
            "function path shape differs",
        )?;
        let binder = &value["Ty"];
        exact_fields(
            binder,
            &["params", "skip_binder", "kind"],
            "unexpected impl binder fields",
        )?;
        require(
            binder["kind"] == "InherentImplBlock",
            Reason::Declaration,
            "function path shape differs",
        )?;
        // Lifetime and outlives metadata stays erased, as in call signatures.
        let parameters = &binder["params"];
        require(
            array(&parameters["types"])?.is_empty()
                && array(&parameters["const_generics"])?.is_empty()
                && array(&parameters["trait_clauses"])?.is_empty()
                && array(&parameters["trait_type_constraints"])?.is_empty(),
            Reason::Declaration,
            "impl type arguments differ",
        )?;
        let (kind, value) = tag(self.resolve(&binder["skip_binder"])?)?;
        let expected = self.nominal_type_id(nominal)?;
        require(
            kind == "Adt"
                && value["id"].as_object().is_some_and(|map| map.len() == 1)
                && value["id"]["Adt"].as_u64() == Some(expected),
            Reason::Declaration,
            "impl nominal identity differs",
        )?;
        let arguments = &value["generics"];
        let declaration = self.type_declaration(expected)?;
        let declared = &declaration["generics"];
        require(
            array(&arguments["types"])?.is_empty()
                && array(&arguments["const_generics"])?.is_empty()
                && array(&arguments["trait_refs"])?.is_empty()
                && array(&declared["types"])?.is_empty()
                && array(&declared["const_generics"])?.is_empty()
                && array(&declared["trait_clauses"])?.is_empty()
                && array(&declared["trait_type_constraints"])?.is_empty(),
            Reason::Declaration,
            "impl type arguments differ",
        )
    }

    pub(super) fn type_declaration(&self, id: u64) -> Result<&'d Value> {
        self.types
            .get(&id)
            .copied()
            .ok_or_else(|| Error::new(Reason::Declaration, "missing type declaration"))
    }

    pub(super) fn nominal_type_id(&self, name: &str) -> Result<u64> {
        let id = self
            .type_names
            .as_ref()
            .and_then(|names| names.get(name))
            .ok_or_else(|| Error::new(Reason::Declaration, "missing nominal type name"))?
            .ok_or_else(|| Error::new(Reason::Declaration, "duplicate nominal type name"))?;
        for component in array(&self.type_declaration(id)?["item_meta"]["name"])? {
            Self::consume(&self.remaining_names, 1, "nominal traversal bound exceeded")?;
            require(
                tag(component)?.0 == "Ident",
                Reason::Declaration,
                "nominal type path shape differs",
            )?;
        }
        Ok(id)
    }

    fn nominal_name_at(&self, id: u64, depth: usize) -> Result<String> {
        let declaration = self.type_declaration(id)?;
        let name = self.name_at(&declaration["item_meta"]["name"], depth)?;
        if self.type_names.is_some() {
            require(
                self.nominal_type_id(&name)? == id,
                Reason::Declaration,
                "nominal type name binds a different declaration",
            )?;
        }
        Ok(name)
    }

    pub(super) fn nominal_name(&self, id: u64) -> Result<String> {
        self.nominal_name_at(id, 0)
    }

    pub(super) fn canonical_type(&self, name: &str) -> Result<Ty> {
        let id = self.nominal_type_id(name)?;
        self.account_materialization(1, 2 * std::mem::size_of::<Ty>() + name.len())?;
        Ok(Ty::Adt {
            id,
            name: self.copy_name(name)?,
            arguments: vec![],
        })
    }

    /// Bind Option VariantIds and the generic payload used by Match.
    /// Numeric discriminants and descriptive metadata remain outside this contract.
    pub(super) fn option_layout(&self, ty: &Ty) -> Result<()> {
        let Ty::Adt {
            id,
            name,
            arguments,
        } = ty
        else {
            return Err(Error::new(Reason::Type, "option layout type differs"));
        };
        require(
            name == "core::option::Option"
                && *id == self.nominal_type_id("core::option::Option")?,
            Reason::Declaration,
            "option layout identity differs",
        )?;
        let declaration = self.type_declaration(*id)?;
        require(
            arguments.len() == 1 && array(&declaration["generics"]["types"])?.len() == 1,
            Reason::Type,
            "option layout generic arity differs",
        )?;
        self.call_type(ty, 0)?;
        let (kind, variants) = tag(&declaration["kind"])?;
        require(kind == "Enum", Reason::Type, "option layout is not an enum")?;
        let variants = array(variants)?;
        require(
            variants.len() == 2,
            Reason::Type,
            "option layout variant count differs",
        )?;
        for (slot, expected_name) in [(0_u64, "None"), (1, "Some")] {
            let variant = &variants[slot as usize];
            require(
                variant["id"].as_u64() == Some(slot),
                Reason::Type,
                "option layout variant IDs differ",
            )?;
            require(
                variant["name"] == expected_name,
                Reason::Type,
                "option layout variant names differ",
            )?;
        }
        require(
            array(&variants[0]["fields"])?.is_empty(),
            Reason::Type,
            "option layout None payload differs",
        )?;
        let some = array(&variants[1]["fields"])?;
        require(
            some.len() == 1,
            Reason::Type,
            "option layout Some payload differs",
        )?;
        require(
            some[0].get("name") == Some(&Value::Null)
                && self.resolve(field(&some[0], "ty")?)? == &json!({"TypeVar":{"Free":0}}),
            Reason::Type,
            "option layout Some payload differs",
        )
    }

    fn layout_nominal(&self, ty: &Ty, expected: &str) -> Result<bool> {
        let Ty::Adt {
            id,
            name,
            arguments,
        } = ty
        else {
            return Ok(false);
        };
        let matches =
            name == expected && arguments.is_empty() && *id == self.nominal_type_id(expected)?;
        if matches {
            self.call_type(ty, 0)?;
        }
        Ok(matches)
    }

    fn layout_field_type(&self, ty: &Ty, expected: &LayoutType) -> Result<bool> {
        match expected {
            LayoutType::Boolean => Ok(matches!(ty, Ty::Literal(value) if value == "Bool")),
            LayoutType::Index => {
                Ok(matches!(ty, Ty::Literal(value) if value == &json!({"UInt":"Usize"})))
            }
            LayoutType::Nominal(name) => self.layout_nominal(ty, name),
            LayoutType::Shared(name) => match ty {
                Ty::Reference { kind, target } if kind == "Shared" => {
                    self.layout_nominal(target, name)
                }
                _ => Ok(false),
            },
        }
    }

    fn layout_fields(&self, value: &Value, expected: &[(&str, LayoutType)]) -> Result<()> {
        let fields = array(value)?;
        require(
            fields.len() == expected.len()
                && fields.iter().zip(expected).all(|(field, (name, _))| {
                    field.get("name").and_then(Value::as_str) == Some(*name)
                }),
            Reason::Type,
            "interpreted field identities differ",
        )?;
        for (field, (_, expected)) in fields.iter().zip(expected) {
            require(
                self.layout_field_type(&self.type_key(&field["ty"])?, expected)?,
                Reason::Type,
                "interpreted field types differ",
            )?;
        }
        Ok(())
    }

    // Names and positional payloads must identify the generated values used by
    // CallFrameMeaning. Unconsumed and opaque declaration layouts stay outside it.
    fn interpreted_layout(&self, ty: &Ty) -> Result<()> {
        use LayoutType::{Boolean, Index, Nominal, Shared};

        let Ty::Adt {
            id,
            name,
            arguments,
        } = ty
        else {
            return Ok(());
        };
        if name == "core::option::Option" {
            return self.option_layout(ty);
        }
        let expected: &[(&str, LayoutType)] = match name.as_str() {
            "vave::petri::Prepared" => &[
                ("source", Nominal("vav::vector::CapturedView")),
                ("first_index", Index),
                ("first", Nominal("vave::petri::Choice")),
                ("then", Nominal("vave::petri::Choice")),
            ],
            "vave::petri::Choice" => &[
                (
                    "when_false",
                    Nominal("minerva::metis::petri::fusion::Request"),
                ),
                (
                    "when_true",
                    Nominal("minerva::metis::petri::fusion::Request"),
                ),
            ],
            "vave::petri::Selection" => &[("index", Index), ("value", Boolean)],
            "vave::petri::Report" => &[
                ("source", Shared("vave::petri::Prepared")),
                ("commit", Boolean),
                ("next_commit", Boolean),
                ("state", Nominal("vave::petri::State")),
            ],
            "vave::petri::State" => &[],
            _ => return Ok(()),
        };
        require(
            arguments.is_empty(),
            Reason::Type,
            "interpreted layout generic arity differs",
        )?;
        self.call_type(ty, 0)?;
        let declaration = self.type_declaration(*id)?;
        let (kind, payload) = tag(&declaration["kind"])?;
        if name != "vave::petri::State" {
            require(
                kind == "Struct",
                Reason::Type,
                "aggregate declaration kind differs",
            )?;
            return self.layout_fields(payload, expected);
        }
        require(
            kind == "Enum",
            Reason::Type,
            "state variant identities differ",
        )?;
        let expected: &[(&str, &[(&str, LayoutType)])] = &[
            ("NotSelected", &[]),
            (
                "Stopped",
                &[
                    ("selection", Nominal("vave::petri::Selection")),
                    ("first", Nominal("minerva::metis::petri::fusion::Record")),
                ],
            ),
            (
                "SelectionRefused",
                &[
                    ("selection", Nominal("vave::petri::Selection")),
                    ("first", Nominal("minerva::metis::petri::fusion::Record")),
                    ("index", Index),
                ],
            ),
            (
                "Continued",
                &[
                    ("selection", Nominal("vave::petri::Selection")),
                    ("first", Nominal("minerva::metis::petri::fusion::Record")),
                    ("next", Nominal("vave::petri::Selection")),
                    ("tail", Nominal("minerva::metis::petri::fusion::Record")),
                ],
            ),
        ];
        let variants = array(payload)?;
        require(
            variants.len() == expected.len()
                && variants
                    .iter()
                    .zip(expected)
                    .enumerate()
                    .all(|(slot, (variant, (name, _)))| {
                        variant["id"].as_u64() == Some(slot as u64)
                            && variant["name"].as_str() == Some(*name)
                    }),
            Reason::Type,
            "state variant identities differ",
        )?;
        for (variant, (_, fields)) in variants.iter().zip(expected) {
            self.layout_fields(&variant["fields"], fields)?;
        }
        Ok(())
    }

    fn unique_struct_field_names(&self, fields: &[Value]) -> Result<()> {
        self.account_materialization(1, 256)?;
        let mut names = BTreeSet::new();
        for field in fields {
            let name = text(&field["name"])?;
            self.account_materialization(1, 4 * std::mem::size_of::<&str>())?;
            require(
                names.insert(name),
                Reason::Place,
                "duplicate struct field name",
            )?;
        }
        Ok(())
    }

    pub(super) fn local_types(&self, function: &Value) -> Result<BTreeMap<u64, Ty>> {
        let signature = &function["signature"];
        let locals = &function["body"]["Structured"]["locals"];
        let inputs = array(&signature["inputs"])?;
        require(
            integer(&locals["arg_count"])? == inputs.len() as u64,
            Reason::Declaration,
            "local argument count differs from signature",
        )?;
        let mut types = BTreeMap::new();
        for (index, local) in array(&locals["locals"])?.iter().enumerate() {
            require(
                integer(&local["index"])? == index as u64,
                Reason::Declaration,
                "local declaration indices are not contiguous",
            )?;
            types.insert(index as u64, self.type_key(&local["ty"])?);
        }
        require(
            types.get(&0) == Some(&self.type_key(&signature["output"])?),
            Reason::Type,
            "return local type differs",
        )?;
        for (index, input) in inputs.iter().enumerate() {
            require(
                types.get(&(index as u64 + 1)) == Some(&self.type_key(input)?),
                Reason::Type,
                "argument local types differ",
            )?;
        }
        Ok(types)
    }

    pub(super) fn type_key(&self, value: &Value) -> Result<Ty> {
        let mut remaining = MAX_STEPS;
        self.type_key_at(value, &[], 0, &mut remaining)
    }

    pub(super) fn instantiate(&self, value: &Value, parameters: &[Ty]) -> Result<Ty> {
        let mut remaining = MAX_STEPS;
        self.type_key_at(value, parameters, 0, &mut remaining)
    }

    pub(super) fn reflected_constant(&self, value: &Value) -> Result<u64> {
        let (kind, literal) = tag(&value["kind"])?;
        require(
            kind == "Literal",
            Reason::Operation,
            "unreviewed reflected constant",
        )?;
        let (kind, scalar) = tag(literal)?;
        require(
            kind == "Scalar",
            Reason::Operation,
            "unreviewed reflected constant",
        )?;
        let (kind, unsigned) = tag(scalar)?;
        require(
            kind == "Unsigned",
            Reason::Operation,
            "unreviewed reflected constant",
        )?;
        let [kind, scalar] = parts(unsigned)?;
        require(
            kind == "Usize" && (scalar == "0" || scalar == "1"),
            Reason::Operation,
            "unreviewed reflected constant",
        )?;
        require(
            self.type_key(&value["ty"])? == Ty::Literal(json!({"UInt":"Usize"})),
            Reason::Type,
            "reflected constant type differs",
        )?;
        Ok(if scalar == "0" { 0 } else { 1 })
    }

    pub(super) fn operand_type(
        &self,
        operand: &Value,
        locals: &BTreeMap<u64, Ty>,
        fragment: Fragment,
    ) -> Result<Ty> {
        let (kind, value) = tag(operand)?;
        if fragment == Fragment::Reflection && kind == "Const" {
            self.reflected_constant(value)?;
            return self.type_key(&value["ty"]);
        }
        require(
            matches!(kind, "Copy" | "Move"),
            Reason::Operation,
            "unreviewed operand",
        )?;
        Ok(self.place(value, Some(locals))?.ty)
    }

    pub(super) fn rvalue_type(
        &self,
        rvalue: &Value,
        locals: &BTreeMap<u64, Ty>,
        fragment: Fragment,
    ) -> Result<Ty> {
        let (kind, value) = tag(rvalue)?;
        match kind {
            "Use" => {
                let [operand, _] = parts(value)?;
                self.operand_type(operand, locals, fragment)
            }
            "Ref" => {
                let kind = text(&value["kind"])?;
                require(
                    kind == "Shared",
                    Reason::Operation,
                    if fragment == Fragment::Frame {
                        "mutable borrow in call frame"
                    } else {
                        "unreviewed reflected borrow"
                    },
                )?;
                let (metadata_kind, metadata) = tag(&value["ptr_metadata"])?;
                require(
                    metadata_kind == "Const",
                    Reason::Operation,
                    "non-unit pointer metadata",
                )?;
                require(
                    metadata["kind"] == json!({"Adt":[null,[]]})
                        && matches!(self.type_key(&metadata["ty"] )?, Ty::Tuple(types) if types.is_empty()),
                    Reason::Operation,
                    "non-unit pointer metadata",
                )?;
                self.account_materialization(1, 2 * std::mem::size_of::<Ty>() + kind.len())?;
                Ok(Ty::Reference {
                    kind: kind.into(),
                    target: Box::new(self.place(&value["place"], Some(locals))?.ty),
                })
            }
            "BinaryOp" if fragment == Fragment::Reflection => {
                let [operation, left, right] = parts(value)?;
                require(
                    operation == "Eq",
                    Reason::Operation,
                    "unreviewed reflected binary operation",
                )?;
                let left = self.operand_type(left, locals, fragment)?;
                let right = self.operand_type(right, locals, fragment)?;
                require(left == right, Reason::Type, "equality operand types differ")?;
                require(
                    matches!(&left, Ty::Literal(value) if value == "Bool"
                        || value == &json!({"UInt":"U64"}) || value == &json!({"UInt":"Usize"})),
                    Reason::Type,
                    "unreviewed equality type",
                )?;
                self.type_key(&json!({"Literal":"Bool"}))
            }
            "Aggregate" => {
                let [aggregate, operands] = parts(value)?;
                let [adt, variant, field] = aggregate_adt(aggregate)?;
                require(field.is_null(), Reason::Operation, "union aggregate")?;
                self.account_literal(adt)?;
                let ty = self.type_key(&json!({"Adt":adt}))?;
                let operand_types = array(operands)?
                    .iter()
                    .map(|operand| self.operand_type(operand, locals, fragment))
                    .collect::<Result<Vec<_>>>()?;
                if adt["id"] == "Tuple" {
                    require(variant.is_null(), Reason::Type, "tuple variant")?;
                    require(
                        matches!(&ty, Ty::Tuple(arguments) if arguments.is_empty()),
                        Reason::Type,
                        "tuple constructor carries explicit type arguments",
                    )?;
                    return Ok(Ty::Tuple(operand_types));
                }
                self.call_type(&ty, 0)?;
                let Ty::Adt { arguments, .. } = &ty else {
                    return Err(Error::new(Reason::Type, "invalid aggregate type"));
                };
                let definition = self.type_declaration(integer(&adt["id"]["Adt"])?)?;
                let (kind, payload) = tag(&definition["kind"])?;
                require(
                    kind == if variant.is_null() { "Struct" } else { "Enum" },
                    Reason::Type,
                    "aggregate declaration kind differs",
                )?;
                self.interpreted_layout(&ty)?;
                let declared = if variant.is_null() {
                    payload
                } else {
                    let variant = index(variant)?;
                    &array(payload)?.get(variant).ok_or_else(|| {
                        Error::new(Reason::Type, "aggregate variant outside declaration")
                    })?["fields"]
                };
                let fields = array(declared)?
                    .iter()
                    .map(|field| self.instantiate(&field["ty"], arguments))
                    .collect::<Result<Vec<_>>>()?;
                require(
                    operand_types == fields,
                    Reason::Type,
                    "aggregate payload types differ",
                )?;
                Ok(ty)
            }
            _ => Err(Error::new(Reason::Type, "unreviewed rvalue type")),
        }
    }

    fn type_key_at(
        &self,
        value: &Value,
        parameters: &[Ty],
        depth: usize,
        remaining: &mut usize,
    ) -> Result<Ty> {
        self.account_materialization(1, 2 * std::mem::size_of::<Ty>())?;
        *remaining = remaining
            .checked_sub(1)
            .ok_or_else(|| Error::new(Reason::Limit, "frame type expansion bound exceeded"))?;
        require(
            depth <= MAX_DEPTH,
            Reason::Limit,
            "frame type depth exceeded",
        )?;
        let (kind, value) = tag(self.resolve(value)?)?;
        match kind {
            "Literal" => {
                self.account_literal(value)?;
                Ok(Ty::Literal(value.clone()))
            }
            "Ref" => {
                let [_, target, kind] = parts(value)?;
                let kind = text(kind)?;
                self.account_materialization(0, kind.len())?;
                Ok(Ty::Reference {
                    kind: kind.into(),
                    target: Box::new(self.type_key_at(target, parameters, depth + 1, remaining)?),
                })
            }
            "TypeVar" => {
                exact_fields(value, &["Free"], "unbound type parameter")?;
                let parameter = parameters
                    .get(index(&value["Free"])?)
                    .ok_or_else(|| Error::new(Reason::Type, "unbound type parameter"))?;
                self.clone_type(parameter)
            }
            "Adt" => {
                let generics = field(value, "generics")?;
                require(
                    array(&generics["const_generics"])?.is_empty()
                        && array(&generics["trait_refs"])?.is_empty(),
                    Reason::Type,
                    "unreviewed frame type arguments",
                )?;
                let arguments = array(&generics["types"])?
                    .iter()
                    .map(|value| self.type_key_at(value, parameters, depth + 1, remaining))
                    .collect::<Result<Vec<_>>>()?;
                if value["id"] == "Tuple" {
                    return Ok(Ty::Tuple(arguments));
                }
                exact_fields(&value["id"], &["Adt"], "unreviewed frame builtin")?;
                let id = integer(&value["id"]["Adt"])?;
                let name = self.nominal_name_at(id, depth + 1)?;
                self.account_materialization(0, name.len())?;
                Ok(Ty::Adt {
                    id,
                    name,
                    arguments,
                })
            }
            _ => Err(Error::new(Reason::Type, "unreviewed frame type")),
        }
    }

    pub(super) fn target(&self, pointer: &Value) -> Result<String> {
        exact_fields(
            pointer,
            &["kind", "generics"],
            "unexpected function pointer fields",
        )?;
        let (kind, function) = tag(&pointer["kind"])?;
        require(kind == "Fun", Reason::Call, "indirect or trait call")?;
        exact_fields(function, &["Regular"], "indirect or trait call")?;
        let generics = &pointer["generics"];
        require(
            array(&generics["const_generics"])?.is_empty()
                && array(&generics["trait_refs"])?.is_empty(),
            Reason::Call,
            "effectful generic call",
        )?;
        let name = self
            .names
            .get(&integer(&function["Regular"])?)
            .ok_or_else(|| Error::new(Reason::Call, "call targets a missing declaration"))?;
        self.copy_name(name)
    }

    fn call_type(&self, ty: &Ty, depth: usize) -> Result<()> {
        require(
            depth <= MAX_DEPTH,
            Reason::Limit,
            "call type depth exceeded",
        )?;
        match ty {
            Ty::Literal(_) => Ok(()),
            Ty::Reference { target, .. } => self.call_type(target, depth + 1),
            Ty::Tuple(types) => {
                for ty in types {
                    self.call_type(ty, depth + 1)?;
                }
                Ok(())
            }
            Ty::Adt {
                id,
                name,
                arguments,
            } => {
                require(
                    self.nominal_type_id(name)? == *id,
                    Reason::Declaration,
                    "call nominal type identity differs",
                )?;
                let generics = field(self.type_declaration(*id)?, "generics")?;
                require(
                    array(&generics["const_generics"])?.is_empty()
                        && array(&generics["trait_clauses"])?.is_empty()
                        && array(&generics["trait_type_constraints"])?.is_empty(),
                    Reason::Type,
                    "unreviewed call nominal constraints",
                )?;
                let parameters = array(&generics["types"])?;
                require(
                    arguments.len() == parameters.len(),
                    Reason::Type,
                    "call nominal type argument arity differs",
                )?;
                for (index, parameter) in parameters.iter().enumerate() {
                    require(
                        integer(&parameter["index"])? == index as u64,
                        Reason::Declaration,
                        "call nominal type parameter indices are not contiguous",
                    )?;
                }
                for argument in arguments {
                    self.call_type(argument, depth + 1)?;
                }
                Ok(())
            }
        }
    }

    fn checked_signature<'f>(&self, function: &'f Value, client_root: bool) -> Result<&'f Value> {
        let signature = &function["signature"];
        require(
            signature["is_unsafe"] == false,
            Reason::Declaration,
            if client_root {
                "unsafe client root"
            } else {
                "unsafe call signature"
            },
        )?;
        require(
            signature["abi"] == "Rust" && signature["is_variadic"] == false,
            Reason::Declaration,
            if client_root {
                "client ABI drift"
            } else {
                "unsupported call signature"
            },
        )?;
        Ok(signature)
    }

    fn call_parameters<'f>(&self, function: &'f Value) -> Result<&'f [Value]> {
        // Lifetime and outlives metadata remains erased; this is not lifetime adequacy.
        let generics = field(function, "generics")?;
        require(
            array(&generics["const_generics"])?.is_empty()
                && array(&generics["trait_clauses"])?.is_empty()
                && array(&generics["trait_type_constraints"])?.is_empty(),
            Reason::Call,
            "unreviewed call generic constraints",
        )?;
        array(&generics["types"])
    }

    pub(super) fn root_signature<'f>(
        &self,
        function: &'f Value,
        client_root: bool,
    ) -> Result<&'f Value> {
        let signature = self.checked_signature(function, client_root)?;
        require(
            self.call_parameters(function)?.is_empty(),
            Reason::Declaration,
            "generic projected root",
        )?;
        Ok(signature)
    }

    // Both consumers validate the instantiated contract before erasing types or moving operands.
    pub(super) fn call_contract(
        &self,
        pointer: &Value,
        arguments: &[Ty],
        destination: &Ty,
    ) -> Result<(String, Ty)> {
        let name = self.target(pointer)?;
        let function = self.function(&name)?;
        require(
            integer(&function["def_id"])? == integer(&pointer["kind"]["Fun"]["Regular"])?,
            Reason::Declaration,
            "call target identity differs",
        )?;
        let signature = self.checked_signature(function, matches!(name.as_str(), RUN | BODY))?;
        let declared = self.call_parameters(function)?;
        let supplied = array(&pointer["generics"]["types"])?;
        require(
            supplied.len() == declared.len(),
            Reason::Call,
            "call type argument arity differs",
        )?;
        for (index, parameter) in declared.iter().enumerate() {
            require(
                integer(&parameter["index"])? == index as u64,
                Reason::Declaration,
                "call type parameter indices are not contiguous",
            )?;
        }
        let parameters = supplied
            .iter()
            .map(|ty| self.type_key(ty))
            .collect::<Result<Vec<_>>>()?;
        for ty in &parameters {
            self.call_type(ty, 0)?;
        }
        let inputs = array(&signature["inputs"])?
            .iter()
            .map(|ty| self.instantiate(ty, &parameters))
            .collect::<Result<Vec<_>>>()?;
        for ty in inputs.iter().chain(arguments) {
            self.call_type(ty, 0)?;
        }
        require(
            arguments == inputs,
            Reason::Type,
            "call argument types differ",
        )?;
        let output = self.instantiate(&signature["output"], &parameters)?;
        self.call_type(&output, 0)?;
        self.call_type(destination, 0)?;
        require(
            destination == &output,
            Reason::Type,
            "assignment or call result type differs from destination",
        )?;
        Ok((name, output))
    }

    pub(super) fn place(&self, value: &Value, locals: Option<&BTreeMap<u64, Ty>>) -> Result<Place> {
        self.place_at(value, locals, 0)
    }

    fn place_at(
        &self,
        value: &Value,
        locals: Option<&BTreeMap<u64, Ty>>,
        depth: usize,
    ) -> Result<Place> {
        require(
            depth <= MAX_DEPTH,
            Reason::Limit,
            "place projection depth exceeded",
        )?;
        let (kind, payload) = tag(&value["kind"])?;
        if kind == "Local" {
            let local = integer(payload)?;
            let actual = self.type_key(&value["ty"])?;
            let expected = match locals {
                None => {
                    return Ok(Place {
                        local,
                        path: vec![],
                        ty: actual,
                    });
                }
                Some(locals) => self.clone_type(
                    locals
                        .get(&local)
                        .ok_or_else(|| Error::new(Reason::Place, "undeclared local"))?,
                )?,
            };
            require(
                actual == expected,
                Reason::Place,
                "local place type differs from its declaration",
            )?;
            return Ok(Place {
                local,
                path: vec![],
                ty: expected,
            });
        }
        require(kind == "Projection", Reason::Place, "unsupported place")?;
        let [base, projection] = parts(payload)?;
        let mut base = self.place_at(base, locals, depth + 1)?;
        let (label, expected) = if projection == "Deref" {
            match base.ty {
                Ty::Reference { kind, target } if kind == "Shared" => {
                    (self.copy_name("deref")?, *target)
                }
                _ => return Err(Error::new(Reason::Place, "invalid shared dereference")),
            }
        } else {
            let (kind, value) = tag(projection)?;
            require(
                kind == "Field",
                Reason::Place,
                "unsupported place projection",
            )?;
            let [owner, slot] = parts(value)?;
            let slot = index(slot)?;
            let (kind, owner) = tag(owner)?;
            if kind == "Tuple" {
                let Ty::Tuple(fields) = &base.ty else {
                    return Err(Error::new(Reason::Place, "tuple projection type"));
                };
                require(
                    index(owner)? == fields.len(),
                    Reason::Place,
                    "tuple projection type",
                )?;
                let expected = self.clone_type(fields.get(slot).ok_or_else(|| {
                    Error::new(Reason::Place, "tuple field outside declaration")
                })?)?;
                (self.concat_name(&["tuple.", &slot.to_string()])?, expected)
            } else {
                require(kind == "Adt", Reason::Place, "unsupported field owner")?;
                let [id, variant] = parts(owner)?;
                let id = integer(id)?;
                let declaration = self.type_declaration(id)?;
                let name = self.nominal_name(id)?;
                let Ty::Adt {
                    id: base_id,
                    name: base_name,
                    arguments,
                } = &base.ty
                else {
                    return Err(Error::new(Reason::Place, "field projection type"));
                };
                require(
                    *base_id == id && base_name == &name,
                    Reason::Place,
                    "field projection type",
                )?;
                let (kind, payload) = tag(&declaration["kind"])?;
                require(
                    kind == if variant.is_null() { "Struct" } else { "Enum" },
                    Reason::Place,
                    "field declaration kind differs",
                )?;
                let (label, fields) = if variant.is_null() {
                    let fields = array(payload)?;
                    self.unique_struct_field_names(fields)?;
                    self.interpreted_layout(&base.ty)?;
                    let item = fields
                        .get(slot)
                        .ok_or_else(|| Error::new(Reason::Place, "field outside declaration"))?;
                    (
                        self.concat_name(&[&name, ".", text(&item["name"])?])?,
                        fields,
                    )
                } else {
                    self.interpreted_layout(&base.ty)?;
                    let variant_index = index(variant)?;
                    let case = array(payload)?
                        .get(variant_index)
                        .ok_or_else(|| Error::new(Reason::Place, "variant outside declaration"))?;
                    require(
                        index(&case["id"])? == variant_index,
                        Reason::Place,
                        "variant ID drift",
                    )?;
                    (
                        self.concat_name(&[
                            &name,
                            ".",
                            text(&case["name"])?,
                            ".",
                            &slot.to_string(),
                        ])?,
                        array(&case["fields"])?,
                    )
                };
                let item = fields
                    .get(slot)
                    .ok_or_else(|| Error::new(Reason::Place, "field outside declaration"))?;
                (label, self.instantiate(&item["ty"], arguments)?)
            }
        };
        require(
            self.type_key(&value["ty"])? == expected,
            Reason::Place,
            "projected place type differs from its declaration",
        )?;
        base.path.push(label);
        base.ty = expected;
        Ok(base)
    }

    pub(super) fn tick(&mut self) -> Result<()> {
        self.steps += 1;
        require(
            self.steps <= MAX_STEPS,
            Reason::Limit,
            "call frame exceeds inspection bound",
        )
    }

    pub(super) fn drop_target(&self, value: &Value) -> Result<()> {
        require(
            value["kind"] == "Conditional",
            Reason::Ownership,
            "unconditional drop in call frame",
        )?;
        let pointer = &value["fn_ptr"];
        let target = self.target(pointer)?;
        require(
            target == EXECUTION_DROP || target == TUPLE_DROP,
            Reason::Call,
            "unreviewed drop target",
        )?;
        let function = self.function(&target)?;
        let id = integer(&pointer["kind"]["Fun"]["Regular"])?;
        require(
            function["def_id"].as_u64() == Some(id),
            Reason::Declaration,
            "drop target identity differs",
        )?;
        let self_type = self
            .drop_self
            .get(&id)
            .copied()
            .ok_or_else(|| Error::new(Reason::Declaration, "unreviewed cleanup declaration"))?;
        let supplied = array(&pointer["generics"]["types"])?;
        let declared = array(&function["generics"]["types"])?;
        require(
            supplied.len() == declared.len(),
            Reason::Call,
            "drop type argument arity differs",
        )?;
        for (index, parameter) in declared.iter().enumerate() {
            require(
                parameter["index"].as_u64() == Some(index as u64),
                Reason::Declaration,
                "cleanup generic parameters differ",
            )?;
        }
        let parameters = supplied
            .iter()
            .map(|ty| self.type_key(ty))
            .collect::<Result<Vec<_>>>()?;
        for parameter in &parameters {
            self.call_type(parameter, 0)?;
        }
        let expected = self.instantiate(self_type, &parameters)?;
        let actual = self.type_key(&value["place"]["ty"])?;
        self.call_type(&expected, 0)?;
        self.call_type(&actual, 0)?;
        require(actual == expected, Reason::Type, "drop self type differs")
    }

    pub(super) fn cleanup(&mut self, block: &Value, depth: usize) -> Result<()> {
        require(depth <= MAX_DEPTH, Reason::Limit, "cleanup depth exceeded")?;
        for statement in array(&block["statements"])? {
            self.tick()?;
            let result = (|| {
                let kind = &statement["kind"];
                if kind == "UnwindResume" {
                    return Ok(());
                }
                let (key, value) = tag(kind)?;
                match key {
                    "StorageLive" | "StorageDead" => {
                        integer(value)?;
                    }
                    "Abort" => require(
                        value == "UnwindTerminate",
                        Reason::Operation,
                        "unexpected cleanup abort",
                    )?,
                    "Drop" => {
                        self.drop_target(value)?;
                        self.cleanup(&value["on_unwind"], depth + 1)?;
                    }
                    _ => {
                        return Err(Error::new(
                            Reason::Operation,
                            "unreviewed cleanup operation",
                        ));
                    }
                }
                Ok(())
            })();
            result.map_err(|error: Error| error.at_statement(statement["id"].as_u64()))?;
        }
        Ok(())
    }

    pub(super) fn source_span(&self, span: &Value) -> Result<String> {
        require(
            field(span, "generated_from_span")?.is_null(),
            Reason::Source,
            "macro-generated call site",
        )?;
        let data = field(span, "data")?;
        let mut files = array(&self.data["files"])?
            .iter()
            .filter(|file| file["id"] == data["file_id"]);
        let source = files.next();
        require(
            source.is_some() && files.next().is_none(),
            Reason::Source,
            "missing or duplicate source file",
        )?;
        let source = source.ok_or_else(|| Error::new(Reason::Source, "missing source file"))?;
        require(
            source["name"] == json!({"Local":SOURCE_PATH}),
            Reason::Source,
            "call site source path drift",
        )?;
        require(
            source["contents"] == self.source,
            Reason::Source,
            "embedded source differs from production",
        )?;
        let begin = &data["beg"];
        let end = &data["end"];
        let first = index(&begin["line"])?;
        let last = index(&end["line"])?;
        require(
            first > 0 && first <= last,
            Reason::Source,
            "invalid source span",
        )?;
        let lines: Vec<_> = self.source.lines().collect();
        require(
            last <= lines.len(),
            Reason::Source,
            "source span outside file",
        )?;
        let start_column = index(&begin["col"])?;
        let end_column = index(&end["col"])?;
        let selected = &lines[first - 1..last];
        require(
            start_column <= selected[0].chars().count()
                && end_column <= selected[selected.len() - 1].chars().count(),
            Reason::Source,
            "source column outside line",
        )?;
        let mut selected: Vec<String> = selected.iter().map(|line| (*line).into()).collect();
        let last_index = selected.len() - 1;
        selected[last_index] = selected[last_index].chars().take(end_column).collect();
        selected[0] = selected[0].chars().skip(start_column).collect();
        Ok(selected.join("\n"))
    }

    fn census(&mut self, name: &str, expected: &[(&str, usize)]) -> Result<Vec<PrimitiveSite>> {
        let function = self.function(name)?;
        require(
            function["item_meta"]["is_local"] == true && function["body"] != "Opaque",
            Reason::Declaration,
            "opaque local helper",
        )?;
        self.source_span(&function["item_meta"]["span"])?;
        let expected: BTreeMap<_, _> = expected
            .iter()
            .map(|(name, count)| ((*name).to_owned(), *count))
            .collect();
        let mut found = BTreeMap::new();
        let mut sites = Vec::new();
        self.census_block(
            &function["body"]["Structured"]["body"],
            &mut found,
            &mut sites,
            &expected,
            name,
            0,
        )?;
        require(
            found == expected,
            Reason::Call,
            &format!("direct call census differs: {name}"),
        )?;
        for target in found.keys() {
            if !is_local_helper(target) {
                require(
                    self.function(target)?["body"] == "Opaque",
                    Reason::Call,
                    "canonical call lost opacity",
                )?;
            }
        }
        Ok(sites)
    }

    fn census_block(
        &mut self,
        body: &Value,
        calls: &mut BTreeMap<String, usize>,
        sites: &mut Vec<PrimitiveSite>,
        expected: &BTreeMap<String, usize>,
        name: &str,
        depth: usize,
    ) -> Result<()> {
        require(
            depth <= MAX_DEPTH,
            Reason::Limit,
            "call census block depth exceeded",
        )?;
        for statement in array(&body["statements"])? {
            self.tick()?;
            let result = (|| {
                if statement["kind"] == "Return" {
                    return Ok(());
                }
                let (kind, value) = tag(&statement["kind"])?;
                match kind {
                    "Call" => {
                        exact_fields(&value["call"]["func"], &["Regular"], "indirect helper call")?;
                        let target = self.target(&value["call"]["func"]["Regular"])?;
                        require(
                            expected.get(&target).is_some_and(|limit| {
                                calls.get(&target).copied().unwrap_or(0) < *limit
                            }),
                            Reason::Call,
                            &format!("direct call census differs: {name}"),
                        )?;
                        *calls.entry(target.clone()).or_insert(0) += 1;
                        if target == EXECUTE {
                            let expression = compact(&self.source_span(&statement["span"])?);
                            require(
                                expression == "owner.execute(request,commit)"
                                    || expression == "owner.execute(request,next_commit)",
                                Reason::Source,
                                "primitive source occurrence drift",
                            )?;
                            self.account_literal(&statement["span"]["data"])?;
                            sites.push(PrimitiveSite {
                                source: SOURCE_PATH,
                                span: statement["span"]["data"].clone(),
                                expression,
                            });
                        }
                        self.cleanup(&value["on_unwind"], depth + 1)?;
                    }
                    "Drop" => {
                        self.drop_target(value)?;
                        self.cleanup(&value["on_unwind"], depth + 1)?;
                    }
                    "Switch" => {
                        let (mode, branches) = tag(value)?;
                        match mode {
                            "If" => {
                                let [_, left, right] = parts(branches)?;
                                self.census_block(left, calls, sites, expected, name, depth + 1)?;
                                self.census_block(right, calls, sites, expected, name, depth + 1)?;
                            }
                            "Match" => {
                                let [_, cases, otherwise] = parts(branches)?;
                                for case in array(cases)? {
                                    let [_, child] = parts(case)?;
                                    self.census_block(
                                        child,
                                        calls,
                                        sites,
                                        expected,
                                        name,
                                        depth + 1,
                                    )?;
                                }
                                if !otherwise.is_null() {
                                    self.census_block(
                                        otherwise,
                                        calls,
                                        sites,
                                        expected,
                                        name,
                                        depth + 1,
                                    )?;
                                }
                            }
                            _ => {
                                return Err(Error::new(
                                    Reason::Operation,
                                    "unreviewed helper switch",
                                ));
                            }
                        }
                    }
                    "Assign" | "StorageLive" | "StorageDead" | "Borrowck" => {}
                    _ => {
                        return Err(Error::new(Reason::Operation, "unreviewed helper statement"));
                    }
                }
                Ok(())
            })();
            result.map_err(|error: Error| error.at_statement(statement["id"].as_u64()))?;
        }
        Ok(())
    }

    pub(super) fn census_all(&mut self) -> Result<Vec<PrimitiveSite>> {
        let mut primitive_sites = Vec::new();
        for (name, expected) in call_profiles() {
            let sites = self
                .census(name, expected)
                .map_err(|error| error.at_function(name))?;
            if name == BODY {
                primitive_sites = sites;
            }
        }
        let distinct: BTreeSet<_> = primitive_sites
            .iter()
            .map(|site| site.expression.as_str())
            .collect();
        require(
            distinct.len() == 2,
            Reason::Source,
            "primitive occurrences are not distinct",
        )?;
        Ok(primitive_sites)
    }
}

pub(super) fn compact(text: &str) -> String {
    text.chars()
        .filter(|character| !character.is_whitespace())
        .collect()
}

fn is_local_helper(name: &str) -> bool {
    matches!(name, RUN | BODY | SELECT | SELECTION | CHOOSE | INDEX)
}

fn call_profiles() -> [(&'static str, &'static [(&'static str, usize)]); 6] {
    [
        (RUN, &[(BODY, 1)]),
        (
            BODY,
            &[
                (SELECT, 2),
                (CHOOSE, 2),
                (EXECUTE, 2),
                (RETIRED, 1),
                (INDEX, 1),
            ],
        ),
        (
            SELECT,
            &[("vav::vector::CapturedView::apply", 1), (SELECTION, 1)],
        ),
        (
            SELECTION,
            &[
                ("vav::vector::ViewApplication::index", 1),
                ("vav::vector::ViewApplication::value", 1),
            ],
        ),
        (CHOOSE, &[]),
        (
            INDEX,
            &[
                ("minerva::metis::petri::affine::AffineContent::numerator", 1),
                (
                    "minerva::metis::petri::affine::AffineContent::denominator",
                    1,
                ),
            ],
        ),
    ]
}
