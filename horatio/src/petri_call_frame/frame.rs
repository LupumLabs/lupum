use std::collections::{BTreeMap, BTreeSet};

use serde::{Serialize, Serializer};
use serde_json::{Value, json};

use super::input::{
    Crate, Fragment, Ty, aggregate_adt, array, compact, exact_fields, integer, parts, tag,
};
use super::{
    BODY, CHOOSE, CLIENT, EXECUTE, Error, FUSION, INDEX, MAX_DEPTH, MAX_NODES, MAX_STEPS, RETIRED,
    RUN, Reason, Result, SELECT, require,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Symbol {
    Input(String),
    Result(usize),
    Reference(Box<Symbol>),
    Tuple(Vec<Symbol>),
    Field(Box<Symbol>, String),
    Construct(String, Vec<Symbol>),
}

impl Symbol {
    fn cost(&self) -> Result<(usize, usize)> {
        let mut pending = vec![(self, 0)];
        let mut nodes = 0;
        let mut bytes = 0_usize;
        while let Some((value, depth)) = pending.pop() {
            nodes += 1;
            require(
                nodes <= MAX_STEPS,
                Reason::Limit,
                "symbolic value exceeds node bound",
            )?;
            require(
                depth <= MAX_DEPTH,
                Reason::Limit,
                "symbolic value exceeds depth bound",
            )?;
            bytes = bytes
                .checked_add(2 * std::mem::size_of::<Symbol>())
                .ok_or_else(|| Error::new(Reason::Limit, "symbolic value exceeds byte bound"))?;
            let text_bytes = match value {
                Self::Input(name) | Self::Field(_, name) | Self::Construct(name, _) => name.len(),
                _ => 0,
            };
            bytes = bytes
                .checked_add(text_bytes)
                .ok_or_else(|| Error::new(Reason::Limit, "symbolic value exceeds byte bound"))?;
            match value {
                Self::Reference(value) | Self::Field(value, _) => pending.push((value, depth + 1)),
                Self::Tuple(values) | Self::Construct(_, values) => {
                    pending.extend(values.iter().map(|value| (value, depth + 1)))
                }
                Self::Input(_) | Self::Result(_) => {}
            }
        }
        Ok((nodes, bytes))
    }

    fn input(name: &str) -> Self {
        Self::Input(name.into())
    }
    fn field(value: Self, name: &str) -> Self {
        Self::Field(Box::new(value), name.into())
    }
    fn reference(value: Self) -> Self {
        Self::Reference(Box::new(value))
    }
    fn json(&self) -> Value {
        match self {
            Self::Input(name) => json!(["input", name]),
            Self::Result(index) => json!(["result", index]),
            Self::Reference(value) => json!(["ref", value]),
            Self::Tuple(values) => json!(["tuple", values]),
            Self::Field(value, name) => json!(["field", value, name]),
            Self::Construct(name, values) => json!(["construct", name, values]),
        }
    }

    fn project(self, field: &str) -> Result<Self> {
        if field == "deref" {
            let Self::Reference(value) = self else {
                return Err(Error::new(Reason::Place, "dereference of a non-reference"));
            };
            return Ok(*value);
        }
        if let Self::Tuple(values) = &self
            && let Some(index) = field.strip_prefix("tuple.")
        {
            let index = index
                .parse::<usize>()
                .map_err(|_| Error::new(Reason::Place, "invalid tuple field"))?;
            return values
                .get(index)
                .cloned()
                .ok_or_else(|| Error::new(Reason::Place, "tuple field outside value"));
        }
        Ok(Self::field(self, field))
    }
}

impl Serialize for Symbol {
    fn serialize<S: Serializer>(&self, serializer: S) -> std::result::Result<S::Ok, S::Error> {
        self.json().serialize(serializer)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Call {
    name: String,
    arguments: Vec<Symbol>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Path {
    gates: Vec<(Symbol, u64)>,
    calls: Vec<Call>,
    output: Symbol,
}

#[derive(Clone, Debug, Serialize)]
struct GateSummary {
    result_of_call: usize,
    variant: &'static str,
}

#[derive(Clone, Debug, Serialize)]
struct PrimitiveCall {
    call: usize,
    arguments: Vec<Symbol>,
}

#[derive(Clone, Debug, Serialize)]
pub(super) struct PathSummary {
    gates: Vec<GateSummary>,
    calls: Vec<String>,
    primitive_calls: Vec<PrimitiveCall>,
    returned_owner: Symbol,
    returned_state: String,
}

impl PathSummary {
    pub(super) fn new(path: &Path) -> Result<Self> {
        // check() compares every path against the reviewed expected form first.
        let gates = path
            .gates
            .iter()
            .map(|(value, variant)| {
                if let Symbol::Result(index) = value {
                    require(
                        *variant <= 1,
                        Reason::Control,
                        "invalid summarized option gate",
                    )?;
                    Ok(GateSummary {
                        result_of_call: *index,
                        variant: if *variant == 1 { "Some" } else { "None" },
                    })
                } else {
                    Err(Error::new(
                        Reason::Control,
                        "summarized gate is not a call result",
                    ))
                }
            })
            .collect::<Result<_>>()?;
        let (returned_owner, returned_state) = if let Symbol::Tuple(values) = &path.output
            && let [owner, Symbol::Construct(name, _)] = values.as_slice()
        {
            (owner.clone(), name.clone())
        } else {
            return Err(Error::new(
                Reason::Control,
                "summarized return is not an owner/state pair",
            ));
        };
        Ok(Self {
            gates,
            calls: path.calls.iter().map(|call| call.name.clone()).collect(),
            primitive_calls: path
                .calls
                .iter()
                .enumerate()
                .filter(|(_, call)| call.name == EXECUTE)
                .map(|(index, call)| PrimitiveCall {
                    call: index,
                    arguments: call.arguments.clone(),
                })
                .collect(),
            returned_owner,
            returned_state,
        })
    }
}

struct Frame {
    types: BTreeMap<u64, Ty>,
    values: BTreeMap<u64, Symbol>,
    live: BTreeSet<u64>,
    moved: BTreeSet<(u64, Vec<String>)>,
    calls: Vec<Call>,
    gates: Vec<(Symbol, u64)>,
    remaining_values: usize,
}

impl Frame {
    fn copy_symbol(krate: &Crate<'_, '_>, value: &Symbol) -> Result<Symbol> {
        let (nodes, bytes) = value.cost()?;
        krate.account_materialization(nodes, bytes)?;
        Ok(value.clone())
    }

    fn copy_moved(&self, krate: &Crate<'_, '_>) -> Result<BTreeSet<(u64, Vec<String>)>> {
        // StorageDead removes values but keeps these paths for later ownership checks.
        for (_, path) in &self.moved {
            krate.account_materialization(1, 2 * std::mem::size_of::<(u64, Vec<String>)>())?;
            for field in path {
                krate.account_materialization(1, 2 * std::mem::size_of::<String>())?;
                krate.account_materialization(0, field.len())?;
            }
        }
        Ok(self.moved.clone())
    }

    fn fork(&self, krate: &Crate<'_, '_>) -> Result<Self> {
        let moved = self.copy_moved(krate)?;
        let types = self
            .types
            .iter()
            .map(|(local, ty)| Ok((*local, krate.clone_type(ty)?)))
            .collect::<Result<_>>()?;
        let values = self
            .values
            .iter()
            .map(|(local, value)| Ok((*local, Self::copy_symbol(krate, value)?)))
            .collect::<Result<_>>()?;
        let mut calls = Vec::new();
        for call in &self.calls {
            krate.account_materialization(0, call.name.len())?;
            calls.push(Call {
                name: call.name.clone(),
                arguments: call
                    .arguments
                    .iter()
                    .map(|value| Self::copy_symbol(krate, value))
                    .collect::<Result<_>>()?,
            });
        }
        let gates = self
            .gates
            .iter()
            .map(|(value, variant)| Ok((Self::copy_symbol(krate, value)?, *variant)))
            .collect::<Result<_>>()?;
        Ok(Self {
            types,
            values,
            live: self.live.clone(),
            moved,
            calls,
            gates,
            remaining_values: self.remaining_values,
        })
    }

    fn new(krate: &Crate<'_, '_>, function: &Value) -> Result<Self> {
        let types = krate.local_types(function)?;
        Ok(Self {
            types,
            values: BTreeMap::from([
                (1, Symbol::reference(Symbol::input("prepared"))),
                (2, Symbol::input("owner")),
                (3, Symbol::input("commit")),
                (4, Symbol::input("next_commit")),
            ]),
            live: BTreeSet::from([1, 2, 3, 4]),
            moved: BTreeSet::new(),
            calls: vec![],
            gates: vec![],
            remaining_values: MAX_NODES,
        })
    }

    fn read(&mut self, krate: &Crate<'_, '_>, place: &Value, moving: bool) -> Result<Symbol> {
        let place = krate.place(place, Some(&self.types))?;
        require(
            !(moving && place.path.iter().any(|field| field == "deref") && place.ty.owns()),
            Reason::Ownership,
            "moved execution owner through a shared reference",
        )?;
        let value = self
            .values
            .get(&place.local)
            .ok_or_else(|| Error::new(Reason::Ownership, "read of an uninitialized local"))?;
        let (nodes, bytes) = value.cost()?;
        krate.account_materialization(nodes, bytes)?;
        self.remaining_values = self
            .remaining_values
            .checked_sub(nodes)
            .ok_or_else(|| Error::new(Reason::Limit, "symbolic inspection bound exceeded"))?;
        let mut value = value.clone();
        require(
            !self.moved.iter().any(|(local, path)| {
                *local == place.local
                    && (path.starts_with(&place.path) || place.path.starts_with(path))
            }),
            Reason::Ownership,
            "read after move",
        )?;
        for field in &place.path {
            value = value.project(field)?;
        }
        if moving {
            self.moved.insert((place.local, place.path));
        }
        Ok(value)
    }

    fn write(
        &mut self,
        krate: &Crate<'_, '_>,
        destination: &Value,
        value: Symbol,
        ty: Ty,
    ) -> Result<()> {
        let destination = krate.place(destination, Some(&self.types))?;
        require(
            destination.path.is_empty(),
            Reason::Place,
            "write through a projected place",
        )?;
        require(
            self.live.contains(&destination.local),
            Reason::Ownership,
            "write to storage that is not live",
        )?;
        require(
            destination.ty == ty,
            Reason::Type,
            "assignment or call result type differs from destination",
        )?;
        let (nodes, bytes) = value.cost()?;
        krate.account_materialization(nodes, bytes)?;
        self.remaining_values = self
            .remaining_values
            .checked_sub(nodes)
            .ok_or_else(|| Error::new(Reason::Limit, "symbolic inspection bound exceeded"))?;
        self.values.insert(destination.local, value);
        self.moved.retain(|(local, _)| *local != destination.local);
        Ok(())
    }

    fn operand_type(&self, krate: &Crate<'_, '_>, operand: &Value) -> Result<Ty> {
        krate.operand_type(operand, &self.types, Fragment::Frame)
    }

    fn operand(&mut self, krate: &Crate<'_, '_>, operand: &Value) -> Result<Symbol> {
        let (kind, value) = tag(operand)?;
        require(
            matches!(kind, "Copy" | "Move"),
            Reason::Operation,
            "unreviewed operand",
        )?;
        let ty = krate.place(value, Some(&self.types))?.ty;
        require(
            kind != "Copy" || !ty.owns(),
            Reason::Ownership,
            "copied execution owner",
        )?;
        self.read(krate, value, kind == "Move")
    }

    fn rvalue_type(&self, krate: &Crate<'_, '_>, rvalue: &Value) -> Result<Ty> {
        krate.rvalue_type(rvalue, &self.types, Fragment::Frame)
    }

    fn rvalue(&mut self, krate: &Crate<'_, '_>, rvalue: &Value) -> Result<Symbol> {
        let (kind, value) = tag(rvalue)?;
        match kind {
            "Use" => {
                let [operand, semantics] = parts(value)?;
                require(
                    semantics == "Yes",
                    Reason::Operation,
                    "unreviewed move semantics",
                )?;
                self.operand(krate, operand)
            }
            "Ref" => {
                require(
                    value["kind"] == "Shared",
                    Reason::Operation,
                    "mutable borrow in call frame",
                )?;
                Ok(Symbol::reference(self.read(
                    krate,
                    &value["place"],
                    false,
                )?))
            }
            "Aggregate" => {
                let [aggregate, operands] = parts(value)?;
                let [adt, variant, field] = aggregate_adt(aggregate)?;
                require(field.is_null(), Reason::Operation, "union aggregate")?;
                let values = array(operands)?
                    .iter()
                    .map(|operand| self.operand(krate, operand))
                    .collect::<Result<Vec<_>>>()?;
                if adt["id"] == "Tuple" {
                    require(variant.is_null(), Reason::Type, "tuple variant")?;
                    return Ok(Symbol::Tuple(values));
                }
                let declaration = krate.type_declaration(integer(&adt["id"]["Adt"])?)?;
                let mut name = krate.nominal_name(integer(&adt["id"]["Adt"])?)?;
                let (kind, payload) = tag(&declaration["kind"])?;
                require(
                    kind == if variant.is_null() { "Struct" } else { "Enum" },
                    Reason::Type,
                    "aggregate declaration kind differs",
                )?;
                let fields = if variant.is_null() {
                    array(payload)?
                } else {
                    let variant = super::input::index(variant)?;
                    let case = array(payload)?.get(variant).ok_or_else(|| {
                        Error::new(Reason::Type, "aggregate variant outside declaration")
                    })?;
                    require(
                        super::input::index(&case["id"])? == variant,
                        Reason::Type,
                        "aggregate variant ID drift",
                    )?;
                    name = krate.concat_name(&[&name, "::", super::input::text(&case["name"])?])?;
                    array(&case["fields"])?
                };
                require(
                    fields.len() == values.len(),
                    Reason::Type,
                    "aggregate field count",
                )?;
                Ok(Symbol::Construct(name, values))
            }
            _ => Err(Error::new(Reason::Operation, "unreviewed rvalue")),
        }
    }

    fn walk(
        &mut self,
        krate: &mut Crate<'_, '_>,
        statements: &[&Value],
        depth: usize,
    ) -> Result<Vec<Path>> {
        require(
            depth <= MAX_DEPTH,
            Reason::Limit,
            "normal branch depth exceeded",
        )?;
        for (position, statement) in statements.iter().enumerate() {
            krate.tick()?;
            let result = self
                .statement(krate, statement, &statements[position + 1..], depth)
                .map_err(|error| error.at_statement(statement["id"].as_u64()))?;
            if let Some(paths) = result {
                return Ok(paths);
            }
        }
        Err(Error::new(Reason::Control, "normal path without return"))
    }

    fn statement(
        &mut self,
        krate: &mut Crate<'_, '_>,
        statement: &Value,
        rest: &[&Value],
        depth: usize,
    ) -> Result<Option<Vec<Path>>> {
        if statement["kind"] == "Return" {
            let output = self
                .values
                .get(&0)
                .cloned()
                .ok_or_else(|| Error::new(Reason::Ownership, "missing returned value"))?;
            require(
                !self.moved.iter().any(|(local, _)| *local == 0),
                Reason::Ownership,
                "returned value was moved",
            )?;
            return Ok(Some(vec![Path {
                gates: self.gates.clone(),
                calls: self.calls.clone(),
                output,
            }]));
        }
        let (kind, value) = tag(&statement["kind"])?;
        match kind {
            "StorageLive" | "StorageDead" => {
                let local = integer(value)?;
                require(
                    self.types.contains_key(&local),
                    Reason::Declaration,
                    "storage operation on undeclared local",
                )?;
                self.values.remove(&local);
                if kind == "StorageLive" {
                    self.live.insert(local);
                    self.moved.retain(|(index, _)| *index != local);
                } else {
                    self.live.remove(&local);
                }
            }
            "Borrowck" => {
                exact_fields(value, &["FakeRead"], "unreviewed borrow-check operation")?;
                self.read(krate, &value["FakeRead"], false)?;
            }
            "Assign" => {
                let [destination, rvalue] = parts(value)?;
                let ty = self.rvalue_type(krate, rvalue)?;
                let value = self.rvalue(krate, rvalue)?;
                self.write(krate, destination, value, ty)?;
            }
            "Call" => {
                let call = &value["call"];
                exact_fields(&call["func"], &["Regular"], "indirect call")?;
                let pointer = &call["func"]["Regular"];
                require(
                    array(&pointer["generics"]["types"])?.is_empty(),
                    Reason::Call,
                    "generic frame call",
                )?;
                let operands = array(&call["args"])?;
                let actual = operands
                    .iter()
                    .map(|operand| self.operand_type(krate, operand))
                    .collect::<Result<Vec<_>>>()?;
                let destination = krate.place(&call["dest"], Some(&self.types))?;
                let (name, output) = krate.call_contract(pointer, &actual, &destination.ty)?;
                let arguments = operands
                    .iter()
                    .map(|operand| self.operand(krate, operand))
                    .collect::<Result<Vec<_>>>()?;
                if name == EXECUTE {
                    let flag = arguments
                        .last()
                        .ok_or_else(|| Error::new(Reason::Call, "missing primitive flag"))?;
                    require(
                        flag == &Symbol::input("commit") || flag == &Symbol::input("next_commit"),
                        Reason::Control,
                        "primitive commit provenance",
                    )?;
                    let Symbol::Input(flag) = flag else {
                        return Err(Error::new(Reason::Control, "primitive commit provenance"));
                    };
                    require(
                        compact(&krate.source_span(&statement["span"])?)
                            == format!("owner.execute(request,{flag})"),
                        Reason::Source,
                        "primitive occurrence/flag mismatch",
                    )?;
                }
                let result = Symbol::Result(self.calls.len());
                self.calls.push(Call { name, arguments });
                self.write(krate, &call["dest"], result, output)?;
                krate.cleanup(&value["on_unwind"], depth + 1)?;
            }
            "Drop" => {
                krate.drop_target(value)?;
                let place = krate.place(&value["place"], Some(&self.types))?;
                require(place.path.is_empty(), Reason::Place, "projected owner drop")?;
                require(
                    self.live.contains(&place.local),
                    Reason::Ownership,
                    "drop on storage that is not live",
                )?;
                let moved = |field: Option<&str>| {
                    self.moved.iter().any(|(local, path)| {
                        *local == place.local
                            && match field {
                                None => path.is_empty(),
                                Some(field) => matches!(path.as_slice(), [name] if name == field),
                            }
                    })
                };
                require(
                    moved(None) || (moved(Some("tuple.0")) && moved(Some("tuple.1"))),
                    Reason::Ownership,
                    "normal path drops a retained owner",
                )?;
                krate.cleanup(&value["on_unwind"], depth + 1)?;
            }
            "Switch" => {
                let (mode, value) = tag(value)?;
                require(mode == "Match", Reason::Control, "unreviewed control flow")?;
                let [place, cases, otherwise] = parts(value)?;
                let discriminator = self.read(krate, place, false)?;
                require(
                    krate.type_name(&place["ty"])? == "core::option::Option",
                    Reason::Control,
                    "non-option gate",
                )?;
                krate.option_layout(&krate.place(place, Some(&self.types))?.ty)?;
                let mut tags = BTreeSet::new();
                let mut branches = Vec::new();
                for case in array(cases)? {
                    let [labels, child] = parts(case)?;
                    let labels = array(labels)?
                        .iter()
                        .map(integer)
                        .collect::<Result<Vec<_>>>()?;
                    for label in &labels {
                        require(
                            *label <= 1 && tags.insert(*label),
                            Reason::Control,
                            "invalid option cases",
                        )?;
                    }
                    branches.push((labels, child));
                }
                if otherwise.is_null() {
                    require(
                        tags == BTreeSet::from([0, 1]),
                        Reason::Control,
                        "non-exhaustive gate",
                    )?;
                } else {
                    let missing: Vec<_> = [0, 1]
                        .into_iter()
                        .filter(|tag| !tags.contains(tag))
                        .collect();
                    require(
                        !missing.is_empty(),
                        Reason::Control,
                        "unreachable default branch",
                    )?;
                    branches.push((missing, otherwise));
                }
                let mut paths = Vec::new();
                for (labels, branch) in branches {
                    require(labels.len() == 1, Reason::Control, "merged option gates")?;
                    let mut child = self.fork(krate)?;
                    child
                        .gates
                        .push((Self::copy_symbol(krate, &discriminator)?, labels[0]));
                    let mut statements: Vec<_> = array(&branch["statements"])?.iter().collect();
                    statements.extend_from_slice(rest);
                    paths.extend(child.walk(krate, &statements, depth + 1)?);
                }
                require(
                    paths.len() <= 4,
                    Reason::Limit,
                    "too many client return paths",
                )?;
                return Ok(Some(paths));
            }
            _ => {
                return Err(Error::new(Reason::Operation, "unreviewed statement"));
            }
        }
        Ok(None)
    }
}

fn paths(krate: &mut Crate<'_, '_>, name: &str) -> Result<Vec<Path>> {
    let function = krate.function(name)?;
    require(
        function["item_meta"]["is_local"] == true && function["body"] != "Opaque",
        Reason::Declaration,
        "opaque client root",
    )?;
    let signature = krate.root_signature(function, true)?;
    let body = &function["body"]["Structured"];
    require(
        integer(&body["locals"]["arg_count"])? == 4,
        Reason::Declaration,
        "client argument count",
    )?;
    let inputs = array(&signature["inputs"])?;
    let input_types = inputs
        .iter()
        .map(|value| krate.type_key(value))
        .collect::<Result<Vec<_>>>()?;
    require(
        input_types
            == vec![
                Ty::Reference {
                    kind: "Shared".into(),
                    target: Box::new(krate.canonical_type(&format!("{CLIENT}Prepared"))?),
                },
                krate.canonical_type(&format!("{FUSION}Execution"))?,
                Ty::Literal(json!("Bool")),
                Ty::Literal(json!("Bool")),
            ],
        Reason::Type,
        "client argument types",
    )?;
    let result_name = format!("{CLIENT}{}", if name == BODY { "State" } else { "Report" });
    let expected_result = Ty::Tuple(vec![
        krate.canonical_type(&format!("{FUSION}Execution"))?,
        krate.canonical_type(&result_name)?,
    ]);
    require(
        krate.type_key(&signature["output"])? == expected_result,
        Reason::Type,
        "client return type differs",
    )?;
    let mut frame = Frame::new(krate, function)?;
    require(
        frame.types.get(&0) == Some(&expected_result),
        Reason::Type,
        "return local type differs",
    )?;
    let statements: Vec<_> = array(&body["body"]["statements"])?.iter().collect();
    frame
        .walk(krate, &statements, 0)
        .map_err(|error| error.at_function(name))
}

fn expected_paths() -> Vec<Path> {
    let result = Symbol::Result;
    let some = |value| Symbol::field(value, "core::option::Option.Some.0");
    let member = |name: &str| {
        Symbol::field(
            Symbol::input("prepared"),
            &format!("{CLIENT}Prepared.{name}"),
        )
    };
    let tuple_field =
        |index, coordinate| Symbol::field(result(index), &format!("tuple.{coordinate}"));
    let selection = some(result(0));
    let next_selection = some(result(5));
    let first_owner = tuple_field(2, 0);
    let first_record = tuple_field(2, 1);
    let call = |name: &str, arguments| Call {
        name: name.into(),
        arguments,
    };
    let calls = vec![
        call(
            SELECT,
            vec![Symbol::reference(member("source")), member("first_index")],
        ),
        call(
            CHOOSE,
            vec![
                member("first"),
                Symbol::field(selection.clone(), &format!("{CLIENT}Selection.value")),
            ],
        ),
        call(
            EXECUTE,
            vec![Symbol::input("owner"), result(1), Symbol::input("commit")],
        ),
        call(RETIRED, vec![Symbol::reference(first_record.clone())]),
        call(INDEX, vec![some(result(3))]),
        call(SELECT, vec![Symbol::reference(member("source")), result(4)]),
        call(
            CHOOSE,
            vec![
                member("then"),
                Symbol::field(next_selection.clone(), &format!("{CLIENT}Selection.value")),
            ],
        ),
        call(
            EXECUTE,
            vec![first_owner.clone(), result(6), Symbol::input("next_commit")],
        ),
    ];
    let output = |owner, name: &str, fields| {
        Symbol::Tuple(vec![
            owner,
            Symbol::Construct(format!("{CLIENT}State::{name}"), fields),
        ])
    };
    vec![
        Path {
            gates: vec![(result(0), 0)],
            calls: calls[..1].to_vec(),
            output: output(Symbol::input("owner"), "NotSelected", vec![]),
        },
        Path {
            gates: vec![(result(0), 1), (result(3), 0)],
            calls: calls[..4].to_vec(),
            output: output(
                first_owner.clone(),
                "Stopped",
                vec![selection.clone(), first_record.clone()],
            ),
        },
        Path {
            gates: vec![(result(0), 1), (result(3), 1), (result(5), 0)],
            calls: calls[..6].to_vec(),
            output: output(
                first_owner,
                "SelectionRefused",
                vec![selection.clone(), first_record.clone(), result(4)],
            ),
        },
        Path {
            gates: vec![(result(0), 1), (result(3), 1), (result(5), 1)],
            calls,
            output: output(
                tuple_field(7, 0),
                "Continued",
                vec![selection, first_record, next_selection, tuple_field(7, 1)],
            ),
        },
    ]
}

pub(super) fn check(krate: &mut Crate<'_, '_>) -> Result<Vec<Path>> {
    let actual = paths(krate, BODY)?;
    let expected = expected_paths();
    require(
        actual.len() == expected.len()
            && expected
                .iter()
                .all(|expected| actual.iter().filter(|actual| *actual == expected).count() == 1),
        Reason::Control,
        "primitive gates, requests, owner flow or returns differ",
    )?;
    let wrapper = paths(krate, RUN)?;
    let expected = Path {
        gates: vec![],
        calls: vec![Call {
            name: BODY.into(),
            arguments: vec![
                Symbol::reference(Symbol::input("prepared")),
                Symbol::input("owner"),
                Symbol::input("commit"),
                Symbol::input("next_commit"),
            ],
        }],
        output: Symbol::Tuple(vec![
            Symbol::field(Symbol::Result(0), "tuple.0"),
            Symbol::Construct(
                format!("{CLIENT}Report"),
                vec![
                    Symbol::reference(Symbol::input("prepared")),
                    Symbol::input("commit"),
                    Symbol::input("next_commit"),
                    Symbol::field(Symbol::Result(0), "tuple.1"),
                ],
            ),
        ]),
    };
    require(
        wrapper == vec![expected],
        Reason::Control,
        "retained-source wrapper differs",
    )?;
    Ok(actual)
}

#[cfg(test)]
mod value_bounds {
    use super::{Crate, Frame, MAX_DEPTH, Reason, Symbol};
    use serde_json::json;

    fn function(declarations: &serde_json::Value) -> serde_json::Value {
        json!({"signature":{
            "is_unsafe":false,"abi":"Rust","is_variadic":false,
            "inputs":(1..5).map(|index| &declarations[index]["ty"]).collect::<Vec<_>>(),
            "output":declarations[0]["ty"]
        },"body":{"Structured":{"locals":{"arg_count":4,"locals":declarations}}}})
    }

    #[test]
    fn bounds_symbolic_depth_and_aggregate_expansion_before_cloning_again() {
        let mut value = Symbol::Input("value".into());
        for _ in 0..=MAX_DEPTH {
            value = Symbol::Reference(Box::new(value));
        }
        assert_eq!(
            value.cost().unwrap_err().detail(),
            "symbolic value exceeds depth bound"
        );

        let mut value = Symbol::Input("value".into());
        for _ in 0..20 {
            value = Symbol::Tuple(vec![value.clone(), value]);
            if let Err(error) = value.cost() {
                assert_eq!(error.reason(), Reason::Limit);
                assert_eq!(error.detail(), "symbolic value exceeds node bound");
                return;
            }
        }
        panic!("symbolic aggregate expansion escaped its bound");
    }

    #[test]
    fn many_unused_locals_share_one_cumulative_type_materialization_budget() {
        let mut nodes = vec![json!({"HashConsedValue":[0,{"Literal":"Bool"}]})];
        for id in 1..14 {
            nodes.push(
                json!({"HashConsedValue":[id,{"Adt":{"id":"Tuple","generics":{
                    "types":[{"Deduplicated":id-1},{"Deduplicated":id-1}],
                    "const_generics":[],"trait_refs":[],"regions":[]
                }}}]}),
            );
        }
        let document = json!({"charon_version":"0.1.232","has_errors":false,"translated":{"crate_name":"vave","type_decls":[],"fun_decls":[]},"nodes":nodes});
        let krate = Crate::new(&document, "").unwrap();
        let declarations = json!(
            (0..80)
                .map(|index| json!({"index":index,"ty":{"Deduplicated":13}}))
                .collect::<Vec<_>>()
        );
        let error = Frame::new(&krate, &function(&declarations)).err().unwrap();
        assert_eq!(error.reason(), Reason::Limit);
        assert_eq!(error.detail(), "type materialization byte bound exceeded");
    }

    #[test]
    fn moved_field_paths_remain_budgeted_after_storage_dead_and_flat_option_forks() {
        let boolean = json!({"Literal":"Bool"});
        let adt = |id, types| {
            json!({"Adt":{"id":{"Adt":id},"generics":{
                "types":types,"const_generics":[],"trait_refs":[],"regions":[]
            }}})
        };
        let carrier = adt(0, vec![]);
        let option = adt(1, vec![boolean.clone()]);
        let document = json!({
            "charon_version":"0.1.232","has_errors":false,
            "translated":{"crate_name":"vave","fun_decls":[],"type_decls":[
                {"def_id":0,"item_meta":{"name":[{"Ident":["Carrier",0]}]},
                 "kind":{"Struct":[{"name":"x".repeat(1024*1024),"ty":boolean}]}},
                super::super::unit_tests::option_declaration(1)
            ]}
        });
        let raw = serde_json::to_string(&document).unwrap();
        assert!(raw.len() < super::super::MAX_LLBC_BYTES);
        let document = super::super::encoding::parse(&raw).unwrap();
        let mut krate = Crate::new(&document, "").unwrap();
        let declarations = json!(
            (0..7)
                .map(|index| json!({
                    "index":index,"ty":match index {
                        1 => &carrier,
                        6 => &option,
                        _ => &boolean,
                    }
                }))
                .collect::<Vec<_>>()
        );
        let mut frame = Frame::new(&krate, &function(&declarations)).unwrap();
        frame.values.insert(0, Symbol::input("returned"));
        frame.values.insert(1, Symbol::input("carrier"));
        frame.values.insert(6, Symbol::Result(0));
        frame.live.insert(6);
        let destination = json!({"kind":{"Local":5},"ty":boolean});
        let source = json!({"kind":{"Projection":[
            {"kind":{"Local":1},"ty":carrier},
            {"Field":[{"Adt":[0,null]},0]}
        ]},"ty":boolean});
        for statement in [
            json!({"id":0,"kind":{"StorageLive":5}}),
            json!({"id":1,"kind":{"Assign":[destination,
                {"Use":[{"Move":source},"Yes"]}]}}),
            json!({"id":2,"kind":{"StorageDead":5}}),
        ] {
            assert!(
                frame
                    .statement(&mut krate, &statement, &[], 0)
                    .unwrap()
                    .is_none()
            );
        }
        assert!(!frame.values.contains_key(&5));
        assert!(frame.moved.iter().any(|(local, path)| {
            *local == 1 && path.len() == 1 && path[0].len() > 1024 * 1024
        }));

        let mut statements: Vec<_> = (3..25)
            .map(|id| {
                json!({
                    "id":id,"kind":{"Switch":{"Match":[
                        {"kind":{"Local":6},"ty":option},
                        [[[0],{"statements":[]}],[[1],{"statements":[]}]],null
                    ]}}
                })
            })
            .collect();
        statements.push(json!({"id":25,"kind":"Return"}));
        let statements: Vec<_> = statements.iter().collect();
        let error = frame.walk(&mut krate, &statements, 0).unwrap_err();
        assert_eq!(error.reason(), Reason::Limit);
        assert_eq!(error.detail(), "type materialization byte bound exceeded");
    }

    #[test]
    fn frame_binds_option_layout_before_mapping_match_tags() {
        let declaration = super::super::unit_tests::option_declaration(0);
        let run = |declaration, use_option| {
            let boolean = json!({"Literal":"Bool"});
            let option = json!({"Adt":{"id":{"Adt":0},"generics":{
                "regions":[],"types":[boolean],"const_generics":[],"trait_refs":[]
            }}});
            let discriminator = if use_option { &option } else { &boolean };
            let document = json!({"charon_version":"0.1.232","has_errors":false,
                "translated":{"crate_name":"vave","fun_decls":[],"type_decls":[declaration]}});
            let mut krate = Crate::new(&document, "").unwrap();
            let declarations = json!(
                (0..7)
                    .map(|index| json!({
                        "index":index,"ty":if index == 6 {discriminator} else {&boolean}
                    }))
                    .collect::<Vec<_>>()
            );
            let mut frame = Frame::new(&krate, &function(&declarations)).unwrap();
            frame.values.insert(0, Symbol::input("returned"));
            frame.values.insert(6, Symbol::Result(0));
            frame.live.insert(6);
            let statement = json!({"id":100,"kind":{"Switch":{"Match":[
                {"kind":{"Local":6},"ty":discriminator},[
                    [[0],{"statements":[{"id":101,"kind":"Return"}]}],
                    [[1],{"statements":[{"id":102,"kind":"Return"}]}]
                ],null]}}});
            frame.walk(&mut krate, &[&statement], 0)
        };
        assert_eq!(run(declaration.clone(), true).unwrap().len(), 2);
        for (mutant, detail) in super::super::unit_tests::option_layout_mutants(&declaration) {
            let error = run(mutant, true).unwrap_err();
            assert_eq!(error.reason(), Reason::Type);
            assert_eq!(error.detail(), detail);
            assert_eq!(error.statement(), Some(100));
        }
        let error = run(declaration, false).unwrap_err();
        assert_eq!(error.reason(), Reason::Control);
        assert_eq!(error.detail(), "non-option gate");
    }
}
