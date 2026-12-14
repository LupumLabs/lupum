//! The supported library contracts and their compiler-resolved nominal owners.

use serde_json::json;

use super::*;
use crate::control::storage::Body;

const MUTEX: &[&str] = &["std", "sync", "poison", "mutex", "Mutex"];
const GUARD: &[&str] = &["std", "sync", "poison", "mutex", "MutexGuard"];
const RECEIVER: &[&str] = &["std", "sync", "mpsc", "Receiver"];
const RECEIVE_ERROR: &[&str] = &["std", "sync", "mpsc", "RecvError"];
const POISON: &[&str] = &["std", "sync", "poison", "PoisonError"];
const RESULT: &[&str] = &["core", "result", "Result"];

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum Primitive {
    Lock,
    Receive,
    Deref,
    DerefMut,
    Drop,
}

impl Primitive {
    pub(super) fn blocks(self) -> bool {
        matches!(self, Self::Lock | Self::Receive)
    }
}

pub(super) struct Model<'a> {
    storage: &'a Storage<'a>,
    document: &'a Value,
    nodes: BTreeMap<u64, &'a Value>,
    paths: Vec<Vec<Vec<Field>>>,
    droppable: Vec<bool>,
}

fn name(parts: &[&str]) -> Value {
    json!(
        parts
            .iter()
            .map(|part| json!({"Ident":[part,0]}))
            .collect::<Vec<_>>()
    )
}

impl<'a> Model<'a> {
    pub(super) fn new(storage: &'a Storage<'a>, document: &'a Value) -> Result<Self> {
        let mut model = Self {
            storage,
            document,
            nodes: BTreeMap::new(),
            paths: vec![],
            droppable: vec![],
        };
        let mut pending = vec![document];
        let mut visits = 0;
        while let Some(value) = pending.pop() {
            visits += 1;
            if visits > 1_000_000 {
                return Err(Reason::Limit);
            }
            match value {
                Value::Object(map) => {
                    if let Some(value) = map.get("HashConsedValue") {
                        let [id, body] = array(value)? else {
                            return Err(Reason::Malformed);
                        };
                        let id = id.as_u64().ok_or(Reason::Malformed)?;
                        if model.nodes.insert(id, body).is_some() {
                            return Err(Reason::Malformed);
                        }
                    }
                    pending.extend(map.values());
                }
                Value::Array(values) => pending.extend(values),
                _ => {}
            }
        }
        for shape in storage.shapes() {
            let fields: Vec<(Option<usize>, &[ShapeId])> = match shape {
                Shape::Scalar(s) if matches!(s.as_str(), "Bool" | "Int::Isize") => vec![],
                Shape::Never | Shape::Reference { .. } => vec![],
                Shape::Tuple(fields) => vec![(None, fields)],
                Shape::Adt {
                    declaration,
                    arguments,
                    body,
                } => {
                    if model.named(*declaration, GUARD) {
                        if !matches!(arguments.as_slice(), [a] if model.is_bool(*a))
                            || *body != Body::Opaque
                        {
                            return Err(Reason::Type);
                        }
                        model.paths.push(vec![vec![]]);
                        model.droppable.push(true);
                        continue;
                    } else if model.named(*declaration, MUTEX) {
                        if !matches!(arguments.as_slice(), [a] if model.is_bool(*a))
                            || *body != Body::Opaque
                        {
                            return Err(Reason::Type);
                        }
                        vec![]
                    } else if model.named(*declaration, RECEIVER) {
                        if !matches!(arguments.as_slice(), [a] if model.is_unit(*a))
                            || *body != Body::Opaque
                        {
                            return Err(Reason::Type);
                        }
                        vec![]
                    } else if model.named(*declaration, RECEIVE_ERROR) {
                        if !arguments.is_empty() || *body != Body::Struct(vec![]) {
                            return Err(Reason::Type);
                        }
                        vec![]
                    } else if model.named(*declaration, POISON) {
                        let Body::Struct(fields) = body else {
                            return Err(Reason::Type);
                        };
                        if fields != arguments || fields.len() != 1 {
                            return Err(Reason::Type);
                        }
                        vec![(None, fields)]
                    } else if model.named(*declaration, RESULT) {
                        let Body::Enum(variants) = body else {
                            return Err(Reason::Type);
                        };
                        if arguments.len() != 2
                            || variants != &vec![vec![arguments[0]], vec![arguments[1]]]
                        {
                            return Err(Reason::Type);
                        }
                        vec![(Some(0), &variants[0]), (Some(1), &variants[1])]
                    } else {
                        return Err(Reason::Type);
                    }
                }
                _ => return Err(Reason::Type),
            };
            let mut paths = Vec::new();
            for (variant, fields) in fields {
                for (index, field) in fields.iter().enumerate() {
                    for suffix in model.paths.get(field.index()).ok_or(Reason::Type)? {
                        if paths.len() >= MAX_LEAVES || suffix.len() >= MAX_DEPTH {
                            return Err(Reason::Limit);
                        }
                        let mut path = vec![Field { variant, index }];
                        path.extend(suffix.iter().cloned());
                        paths.push(path);
                    }
                }
            }
            let droppable = match shape {
                Shape::Scalar(_) | Shape::Never | Shape::Reference { .. } => true,
                Shape::Tuple(fields) => fields.iter().all(|id| model.droppable[id.index()]),
                Shape::Adt {
                    declaration, body, ..
                } => match body {
                    Body::Struct(fields)
                        if model.named(*declaration, POISON)
                            || model.named(*declaration, RECEIVE_ERROR) =>
                    {
                        fields.iter().all(|id| model.droppable[id.index()])
                    }
                    Body::Enum(variants) if model.named(*declaration, RESULT) => variants
                        .iter()
                        .flatten()
                        .all(|id| model.droppable[id.index()]),
                    _ => false,
                },
            };
            model.droppable.push(droppable);
            model.paths.push(paths);
        }
        Ok(model)
    }

    pub(super) fn shape(&self, id: ShapeId) -> &Shape {
        &self.storage.shapes()[id.index()]
    }
    pub(super) fn is_bool(&self, id: ShapeId) -> bool {
        self.shape(id) == &Shape::Scalar("Bool".into())
    }
    pub(super) fn is_isize(&self, id: ShapeId) -> bool {
        self.shape(id) == &Shape::Scalar("Int::Isize".into())
    }
    fn is_unit(&self, id: ShapeId) -> bool {
        matches!(self.shape(id), Shape::Tuple(fields) if fields.is_empty())
    }
    fn is_named(&self, id: ShapeId, path: &[&str]) -> bool {
        matches!(self.shape(id), Shape::Adt { declaration, .. } if self.named(*declaration,path))
    }
    pub(super) fn is_result(&self, id: ShapeId) -> bool {
        self.is_named(id, RESULT)
    }

    fn named(&self, declaration: u64, path: &[&str]) -> bool {
        let Some(declaration) = usize::try_from(declaration)
            .ok()
            .and_then(|i| self.document["translated"]["type_decls"].get(i))
        else {
            return false;
        };
        declaration["item_meta"]["is_local"] == false
            && declaration["item_meta"]["name"] == name(path)
    }

    pub(super) fn has_guard(&self, id: ShapeId) -> Result<bool> {
        Ok(!self.paths.get(id.index()).ok_or(Reason::Type)?.is_empty())
    }

    pub(super) fn leaves(&self, id: ShapeId, root: HeldPlace) -> Result<BTreeSet<HeldPlace>> {
        Ok(self.paths[id.index()]
            .iter()
            .map(|path| {
                let mut leaf = root.clone();
                leaf.fields.extend(path.iter().cloned());
                leaf
            })
            .collect())
    }

    pub(super) fn fields(&self, id: ShapeId, owner: &Value) -> Result<(Option<usize>, &[ShapeId])> {
        let (kind, value) = tagged(owner)?;
        match (self.shape(id), kind) {
            (Shape::Tuple(fields), "Tuple") if index(value)? == fields.len() => Ok((None, fields)),
            (
                Shape::Adt {
                    declaration, body, ..
                },
                "Adt",
            ) => {
                let [owner, variant] = array(value)? else {
                    return Err(Reason::Place);
                };
                if owner.as_u64() != Some(*declaration) {
                    return Err(Reason::Place);
                }
                match body {
                    Body::Struct(fields) if variant.is_null() => Ok((None, fields)),
                    Body::Enum(variants) => {
                        let variant = index(variant)?;
                        Ok((Some(variant), variants.get(variant).ok_or(Reason::Place)?))
                    }
                    _ => Err(Reason::Place),
                }
            }
            _ => Err(Reason::Place),
        }
    }

    pub(super) fn aggregate(
        &self,
        id: ShapeId,
        kind: &Value,
    ) -> Result<(Option<usize>, &[ShapeId])> {
        let (kind, value) = tagged(kind)?;
        if kind != "Adt" {
            return Err(Reason::Operation);
        }
        let [owner, variant, extra] = array(value)? else {
            return Err(Reason::Malformed);
        };
        if !extra.is_null() {
            return Err(Reason::Operation);
        }
        let selector = if owner["id"] == "Tuple" {
            let Shape::Tuple(fields) = self.shape(id) else {
                return Err(Reason::Type);
            };
            if !variant.is_null() {
                return Err(Reason::Type);
            }
            json!({"Tuple": fields.len()})
        } else {
            json!({"Adt":[owner["id"]["Adt"],variant]})
        };
        self.fields(id, &selector)
    }

    pub(super) fn constant(&self, value: &Value) -> Result<()> {
        if value["kind"]["Literal"]["Bool"].as_bool().is_some() {
            Ok(())
        } else {
            Err(Reason::Operation)
        }
    }

    fn resolve(&self, mut value: &'a Value) -> Result<&'a Value> {
        for _ in 0..64 {
            if let Some(parts) = value.get("HashConsedValue") {
                let [_, body] = array(parts)? else {
                    return Err(Reason::Malformed);
                };
                value = body;
            } else if let Some(id) = value.get("Deduplicated") {
                value = self
                    .nodes
                    .get(&id.as_u64().ok_or(Reason::Malformed)?)
                    .ok_or(Reason::Malformed)?;
            } else {
                return Ok(value);
            }
        }
        Err(Reason::Limit)
    }

    fn owner(&self, value: &'a Value) -> Result<u64> {
        self.resolve(value)?["Adt"]["id"]["Adt"]
            .as_u64()
            .ok_or(Reason::Callee)
    }

    fn function(&self, id: u64) -> Result<&'a Value> {
        let i = usize::try_from(id).map_err(|_| Reason::Callee)?;
        self.document["translated"]["fun_decls"]
            .get(i)
            .filter(|f| f["def_id"] == id && f["item_meta"]["is_local"] == false)
            .ok_or(Reason::Callee)
    }

    fn method(&self, id: u64) -> Result<(u64, &'a Value, &'a Value)> {
        let function = self.function(id)?;
        let parts = array(&function["item_meta"]["name"])?;
        let method = parts.last().ok_or(Reason::Callee)?;
        let implementation = parts
            .get(parts.len().checked_sub(2).ok_or(Reason::Callee)?)
            .ok_or(Reason::Callee)?;
        if let Some(ty) = implementation.pointer("/Impl/Ty/skip_binder") {
            let owner = self.owner(ty)?;
            let owner_name = array(
                &self.document["translated"]["type_decls"][owner as usize]["item_meta"]["name"],
            )?;
            if parts[..parts.len() - 2]
                != owner_name[..owner_name.len().checked_sub(1).ok_or(Reason::Callee)?]
            {
                return Err(Reason::Callee);
            }
            Ok((owner, method, &Value::Null))
        } else {
            let i = index(&implementation["Impl"]["Trait"])?;
            let implementation = &self.document["translated"]["trait_impls"][i];
            if implementation["def_id"] != i || implementation["item_meta"]["is_local"] != false {
                return Err(Reason::Callee);
            }
            let declaration = &implementation["impl_trait"];
            let [self_type] = array(&declaration["generics"]["types"])? else {
                return Err(Reason::Callee);
            };
            let owner = self.owner(self_type)?;
            let trait_id = index(&declaration["id"])?;
            let trait_ = &self.document["translated"]["trait_decls"][trait_id];
            if trait_["def_id"] != trait_id || trait_["item_meta"]["is_local"] != false {
                return Err(Reason::Callee);
            }
            let owner_name = array(
                &self.document["translated"]["type_decls"][owner as usize]["item_meta"]["name"],
            )?;
            let drop = *method == json!({"Ident":["drop_glue",0]});
            let prefix = if drop {
                owner_name
            } else {
                &owner_name[..owner_name.len().checked_sub(1).ok_or(Reason::Callee)?]
            };
            if parts[..parts.len() - 2] != *prefix {
                return Err(Reason::Callee);
            }
            Ok((owner, method, &trait_["item_meta"]["name"]))
        }
    }

    pub(super) fn primitive(&self, id: u64) -> Result<Primitive> {
        let function = self.function(id)?;
        if function["item_meta"]["name"] == name(&["core", "mem", "drop"])
            && function["item_meta"]["diagnostic_item"] == "mem_drop"
        {
            return Ok(Primitive::Drop);
        }
        let (owner, method, trait_) = self.method(id)?;
        let is = |s| *method == json!({"Ident":[s,0]});
        if self.named(owner, MUTEX) && is("lock") && trait_.is_null() {
            Ok(Primitive::Lock)
        } else if self.named(owner, RECEIVER) && is("recv") && trait_.is_null() {
            Ok(Primitive::Receive)
        } else if self.named(owner, GUARD)
            && is("deref_mut")
            && *trait_ == name(&["core", "ops", "deref", "DerefMut"])
        {
            Ok(Primitive::DerefMut)
        } else if self.named(owner, GUARD)
            && is("deref")
            && *trait_ == name(&["core", "ops", "deref", "Deref"])
        {
            Ok(Primitive::Deref)
        } else if [GUARD, RESULT, POISON, RECEIVE_ERROR]
            .iter()
            .any(|path| self.named(owner, path))
            && is("drop_glue")
            && *trait_ == name(&["core", "marker", "Destruct"])
        {
            Ok(Primitive::Drop)
        } else {
            Err(Reason::Callee)
        }
    }

    fn reference(&self, id: ShapeId, mutable: bool, path: &[&str]) -> bool {
        matches!(self.shape(id), Shape::Reference {mutable:m,target} if *m == mutable && self.is_named(*target,path))
    }

    pub(super) fn call(
        &self,
        primitive: Primitive,
        callee: u64,
        argument: ShapeId,
        destination: Option<ShapeId>,
    ) -> Result<()> {
        let valid = match primitive {
            Primitive::Lock => {
                self.reference(argument, false, MUTEX)
                    && destination.is_some_and(|id| {
                        let Shape::Adt { arguments, .. } = self.shape(id) else {
                            return false;
                        };
                        self.is_result(id)
                            && arguments.len() == 2
                            && self.is_named(arguments[0], GUARD)
                            && matches!(self.shape(arguments[1]), Shape::Adt {arguments:inner,..}
                        if self.is_named(arguments[1],POISON) && inner == &vec![arguments[0]])
                    })
            }
            Primitive::Receive => {
                self.reference(argument, false, RECEIVER)
                    && destination.is_some_and(|id| {
                        let Shape::Adt { arguments, .. } = self.shape(id) else {
                            return false;
                        };
                        self.is_result(id)
                            && arguments.len() == 2
                            && self.is_unit(arguments[0])
                            && self.is_named(arguments[1], RECEIVE_ERROR)
                    })
            }
            Primitive::Deref | Primitive::DerefMut => {
                let mutable = primitive == Primitive::DerefMut;
                self.reference(argument,mutable,GUARD) && destination.is_some_and(|id|
                    matches!(self.shape(id),Shape::Reference {mutable:m,target} if *m == mutable && self.is_bool(*target)))
            }
            Primitive::Drop => {
                let function = self.function(callee)?;
                let mem_drop = function["item_meta"]["name"] == name(&["core", "mem", "drop"]);
                let owner_matches = if mem_drop {
                    true
                } else {
                    let (owner, _, _) = self.method(callee)?;
                    matches!(self.shape(argument),Shape::Adt {declaration,..} if *declaration == owner)
                };
                // Explicit glue calls take a reference, unlike precise Drop terminators.
                // Only mem::drop is admitted as an ordinary by-value call.
                owner_matches
                    && self.droppable[argument.index()]
                    && match destination {
                        Some(id) => mem_drop && self.is_unit(id),
                        None => !mem_drop,
                    }
            }
        };
        if valid { Ok(()) } else { Err(Reason::Callee) }
    }
}

pub(super) fn variant(value: &Value) -> Result<usize> {
    if *value == json!({"Scalar":{"Signed":["Isize","0"]}}) {
        Ok(0)
    } else if *value == json!({"Scalar":{"Signed":["Isize","1"]}}) {
        Ok(1)
    } else {
        Err(Reason::Operation)
    }
}
