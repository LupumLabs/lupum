use super::*;

impl Decoder {
    fn place(
        &mut self,
        place: &Value,
        locals: &[Value],
        path: &str,
        writable: bool,
    ) -> Result<Value> {
        object(place, &["kind", "ty"], path)?;
        self.ty(&place["ty"], path)?;
        let (tag, value) = variant(&place["kind"], path)?;
        match tag {
            "Local" => {
                let index = value.as_u64().and_then(|n| usize::try_from(n).ok());
                need(
                    index.is_some_and(|i| i < locals.len()),
                    Code::LocalBinding,
                    path,
                    canonical(value)?,
                )?;
                self.same(
                    &place["ty"],
                    &locals[index.unwrap_or_default()]["ty"],
                    path,
                    "local annotation differs",
                )?;
            }
            "Projection" => {
                let p = array(value, Some(2), path)?;
                let base = &p[0];
                let projection = &p[1];
                self.place(base, locals, path, writable)?;
                if projection == "Deref" {
                    need(
                        base["ty"].get("Ref").is_some(),
                        Code::ProjectionBinding,
                        path,
                        "dereference needs a reference",
                    )?;
                    self.same(
                        &place["ty"],
                        &base["ty"]["Ref"][1],
                        path,
                        "type binding differs",
                    )?;
                } else if projection == "PtrMetadata" {
                    need(
                        base["ty"].get("Ref").is_some(),
                        Code::ProjectionBinding,
                        path,
                        "metadata needs a reference",
                    )?;
                    self.same(
                        &place["ty"],
                        &if base["ty"]["Ref"][1].get("Slice").is_some() {
                            usize_ty()
                        } else {
                            unit()
                        },
                        path,
                        "type binding differs",
                    )?;
                } else {
                    let (tag, value) = variant(projection, path)?;
                    need(tag == "Field", Code::ProjectionEffects, path, tag)?;
                    let fields = array(value, Some(2), path)?;
                    let field_kind = &fields[0];
                    let field_id = &fields[1];
                    let variant_id = if let Some(adt) = field_kind.get("Adt") {
                        let adt = array(adt, Some(2), path)?;
                        need(
                            base["ty"]["Adt"]["id"] == projected!(self.payload, {"Adt":adt[0]}),
                            Code::ProjectionBinding,
                            path,
                            "ADT field owner differs",
                        )?;
                        self.payload.copy(&adt[1])?
                    } else {
                        need(
                            field_kind.get("Tuple").is_some() && base["ty"]["Adt"]["id"] == "Tuple",
                            Code::ProjectionBinding,
                            path,
                            "tuple owner differs",
                        )?;
                        need(
                            field_kind["Tuple"]
                                == array(&base["ty"]["Adt"]["generics"]["types"], None, path)?
                                    .len(),
                            Code::ProjectionBinding,
                            path,
                            "tuple arity differs",
                        )?;
                        Value::Null
                    };
                    let fields = self.fields(&base["ty"], &variant_id, path)?;
                    let index = field_id.as_u64().and_then(|n| usize::try_from(n).ok());
                    need(
                        index.is_some_and(|i| i < fields.len()),
                        Code::ProjectionBinding,
                        path,
                        "field out of range",
                    )?;
                    self.same(
                        &place["ty"],
                        &fields[index.unwrap_or_default()],
                        path,
                        "type binding differs",
                    )?;
                }
            }
            "Global" => {
                need(
                    !writable,
                    Code::GlobalEffects,
                    path,
                    "constant write unsupported",
                )?;
                object(value, &["id", "generics"], path)?;
                let declaration = self.lookup("global_decls", &value["id"], path)?;
                need(
                    declaration["global_kind"] == "NamedConst"
                        && name(&declaration["item_meta"]) == "core::num::{impl}::MAX",
                    Code::GlobalEffects,
                    path,
                    "only exact usize::MAX is contracted",
                )?;
                self.args(
                    &value["generics"],
                    Some(&declaration["generics"]),
                    path,
                    true,
                )?;
                self.same(
                    &place["ty"],
                    &declaration["ty"],
                    path,
                    "type binding differs",
                )?;
                need(
                    place["ty"] == usize_ty(),
                    Code::GlobalBinding,
                    path,
                    "MAX receiver must be usize",
                )?;
                let expression = &declaration["value"];
                object(expression, &["kind", "ty"], path)?;
                self.same(&expression["ty"], &usize_ty(), path, "type binding differs")?;
                let (tag, call) = variant(&expression["kind"], path)?;
                need(
                    tag == "Call",
                    Code::GlobalEffects,
                    path,
                    "missing constant initializer",
                )?;
                let call = array(call, Some(2), path)?;
                let pointer = &call[0];
                let values = &call[1];
                need(
                    array(values, None, path)?.is_empty()
                        && exact(&pointer["kind"]["Fun"], &["Regular"]),
                    Code::GlobalEffects,
                    path,
                    "indirect/argumentful initializer",
                )?;
                let target = self.add_instance(
                    &pointer["kind"]["Fun"]["Regular"],
                    &pointer["generics"],
                    path,
                )?;
                let expected = self.payload.copy(&self.instances[target]["identity"])?;
                need(
                    expected["signature"]
                        == projected!(self.payload, {"inputs":[],"output":usize_ty()}),
                    Code::GlobalBinding,
                    path,
                    "initializer signature differs",
                )?;
                self.operand_sites.push(projected!(self.payload, {"target":target,"expected":expected,"arguments":[],"destination":{"ty":usize_ty(),"payload":place},"payload":{"constantInitializer":declaration}}));
            }
            _ => return Err(Error::new(Code::PlaceEffects, path, tag)),
        }
        self.typed(&place["ty"], place)
    }
    fn operand(&mut self, operand: &Value, locals: &[Value], path: &str) -> Result<Value> {
        let (tag, value) = variant(operand, path)?;
        if ["Move", "Copy"].contains(&tag) {
            return Ok(
                projected!(self.payload, {"ty":self.place(value,locals,path,false)?["ty"],"payload":operand}),
            );
        }
        need(tag == "Const", Code::OperandEffects, path, tag)?;
        self.constant(value, path)?;
        if let Some(adt) = value["kind"].get("Adt") {
            let p = array(adt, Some(2), path)?;
            let fields = array(&p[1], None, path)?;
            let expected = self.fields(&value["ty"], &p[0], path)?;
            need(
                expected.len() == fields.len(),
                Code::ConstantBinding,
                path,
                "aggregate field count",
            )?;
            for (ty, field) in expected.iter().zip(fields) {
                self.same(ty, &field["ty"], path, "type binding differs")?;
            }
        }
        self.typed(&value["ty"], operand)
    }
    fn operation(
        &mut self,
        label: &str,
        args: Vec<Value>,
        destination: Value,
        payload: &Value,
        instantiation: Value,
    ) -> Result<Value> {
        let key = projected!(self.payload, {"builtin":{"name":label,"signature":{"inputs":args.iter().map(|a|self.payload.copy(&a["ty"])).collect::<Result<Vec<_>>>()?,"output":destination["ty"]},"instantiation":instantiation}});
        self.add_contract(&key, Vec::new(), Vec::new())?;
        Ok(
            projected!(self.payload, {"atom":{"primitive":@move key,"arguments":@array args,"destination":@move destination,"payload":payload}}),
        )
    }
    fn assignment(&mut self, assignment: &Value, locals: &[Value], path: &str) -> Result<Value> {
        let p = array(assignment, Some(2), path)?;
        let dest = &p[0];
        let rvalue = &p[1];
        let destination = self.place(dest, locals, path, true)?;
        let (tag, value) = variant(rvalue, path)?;
        let mut operands = Vec::new();
        let instantiation = match tag {
            "Use" => {
                let p = array(value, Some(2), path)?;
                need(
                    ["Yes", "No"].contains(&p[1].as_str().unwrap_or_default()),
                    Code::Retag,
                    path,
                    canonical(&p[1])?,
                )?;
                operands.push(self.operand(&p[0], locals, path)?);
                need(
                    operands[0]["ty"] == destination["ty"],
                    Code::AssignmentBinding,
                    path,
                    "Use type differs",
                )?;
                projected!(self.payload, {"retag":p[1]})
            }
            "Ref" => {
                object(value, &["place", "kind", "ptr_metadata"], path)?;
                let source = self.place(&value["place"], locals, path, false)?;
                let metadata = self.operand(&value["ptr_metadata"], locals, path)?;
                let mutability = if value["kind"] == "Shared" {
                    "Shared"
                } else {
                    "Mut"
                };
                need(
                    ["Shared", "Mut", "TwoPhaseMut"]
                        .contains(&value["kind"].as_str().unwrap_or_default()),
                    Code::BorrowEffects,
                    path,
                    canonical(&value["kind"])?,
                )?;
                need(
                    destination["ty"]
                        == projected!(self.payload, {"Ref":["Erased",source["ty"],mutability]}),
                    Code::AssignmentBinding,
                    path,
                    "reference type differs",
                )?;
                need(
                    metadata["ty"]
                        == if source["ty"].get("Slice").is_some() {
                            usize_ty()
                        } else {
                            unit()
                        },
                    Code::AssignmentBinding,
                    path,
                    "reference metadata type differs",
                )?;
                operands = vec![source, metadata];
                projected!(self.payload, {"borrowKind":value["kind"]})
            }
            "Aggregate" => {
                let p = array(value, Some(2), path)?;
                let (kind, reference) = variant(&p[0], path)?;
                need(kind == "Adt", Code::AggregateEffects, path, kind)?;
                let reference = array(reference, Some(3), path)?;
                let type_ref = &reference[0];
                let variant_id = &reference[1];
                let union_field = &reference[2];
                need(
                    union_field.is_null(),
                    Code::AggregateEffects,
                    path,
                    "union field unsupported",
                )?;
                if type_ref["id"] == "Tuple" {
                    need(
                        type_ref["generics"] == empty_args(0) && dest["ty"]["Adt"]["id"] == "Tuple",
                        Code::AggregateBinding,
                        path,
                        "tuple constructor binding",
                    )?;
                } else {
                    self.same(
                        &dest["ty"],
                        &projected!(self.payload, {"Adt":type_ref}),
                        path,
                        "type binding differs",
                    )?;
                }
                let expected = self.fields(&dest["ty"], variant_id, path)?;
                let values = array(&p[1], None, path)?;
                need(
                    values.len() == expected.len(),
                    Code::AggregateBinding,
                    path,
                    "field count differs",
                )?;
                for value in values {
                    operands.push(self.operand(value, locals, path)?);
                }
                let expected = expected
                    .iter()
                    .map(|ty| self.canonical_type(ty))
                    .collect::<Result<Vec<_>>>()?;
                need(
                    operands
                        .iter()
                        .map(|v| self.payload.copy(&v["ty"]))
                        .collect::<Result<Vec<_>>>()?
                        == expected,
                    Code::AggregateBinding,
                    path,
                    "field types differ",
                )?;
                projected!(self.payload, {"variant":variant_id,"unionField":union_field,"type":destination["ty"]})
            }
            "BinaryOp" | "UnaryOp" => {
                let values = array(value, Some(if tag == "BinaryOp" { 3 } else { 2 }), path)?;
                let operator = &values[0];
                for value in values.iter().skip(1) {
                    operands.push(self.operand(value, locals, path)?);
                }
                let scalar = &operands[0]["ty"];
                need(
                    operands.iter().all(|v| v["ty"] == *scalar) && scalar.get("Literal").is_some(),
                    Code::ScalarBinding,
                    path,
                    "nonuniform scalar operands",
                )?;
                let operator_name = if operator.is_object() {
                    let (op, mode) = variant(operator, path)?;
                    need(
                        ["Add", "Sub", "Mul"].contains(&op)
                            && ["Panic", "Wrap", "UB"].contains(&mode.as_str().unwrap_or_default()),
                        Code::ScalarEffects,
                        path,
                        canonical(operator)?,
                    )?;
                    op
                } else {
                    let op = operator.as_str().unwrap_or_default();
                    need(
                        [
                            "Eq", "Ne", "Lt", "Le", "Gt", "Ge", "BitAnd", "BitOr", "BitXor", "Not",
                        ]
                        .contains(&op),
                        Code::ScalarEffects,
                        path,
                        canonical(operator)?,
                    )?;
                    op
                };
                need(
                    destination["ty"]
                        == if ["Eq", "Ne", "Lt", "Le", "Gt", "Ge"].contains(&operator_name) {
                            bool_ty()
                        } else {
                            self.payload.copy(scalar)?
                        },
                    Code::ScalarBinding,
                    path,
                    "result type differs",
                )?;
                projected!(self.payload, {"operator":operator})
            }
            _ => return Err(Error::new(Code::RvalueEffects, path, tag)),
        };
        self.operation(
            &format!("llbc.Assign.{tag}"),
            operands,
            destination,
            assignment,
            instantiation,
        )
    }
    fn builtin_call(
        &mut self,
        builtin: &Value,
        args: &Value,
        operands: Vec<Value>,
        destination: Value,
        payload: &Value,
        path: &str,
    ) -> Result<Value> {
        self.args(args, None, path, true)?;
        let types = array(&args["types"], None, path)?;
        let consts = array(&args["const_generics"], None, path)?;
        need(
            types.len() == 1 && array(&args["trait_refs"], None, path)?.is_empty(),
            Code::BuiltinInstance,
            path,
            "requires one element type and no trait callbacks",
        )?;
        let element = self.canonical_type(&types[0])?;
        let reference = |inner: Value, mutability: &str| -> Result<Value> {
            Ok(projected!(self.payload, {"Ref":["Erased",inner,mutability]}))
        };
        let regions = array(&args["regions"], None, path)?.len();
        let (expected_args, expected_out) = if let Some(name) = builtin
            .as_str()
            .filter(|n| ["ArrayToSliceShared", "ArrayToSliceMut", "ArrayRepeat"].contains(n))
        {
            need(
                consts.len() == 1 && regions == usize::from(name != "ArrayRepeat"),
                Code::BuiltinInstance,
                path,
                format!("{name} generic arity"),
            )?;
            let array_ty = projected!(self.payload, {"Array":[element,self.canonical_args(args)?["const_generics"][0]]});
            if name == "ArrayRepeat" {
                (vec![self.payload.copy(&element)?], array_ty)
            } else {
                let mutability = if name.ends_with("Shared") {
                    "Shared"
                } else {
                    "Mut"
                };
                (
                    vec![reference(array_ty, mutability)?],
                    reference(projected!(self.payload, {"Slice":element}), mutability)?,
                )
            }
        } else if builtin.get("Index").is_some() {
            let flags = &builtin["Index"];
            object(flags, &["is_array", "is_range", "mutability"], path)?;
            need(
                flags["is_array"].is_boolean()
                    && flags["is_range"].is_boolean()
                    && ["Shared", "Mut"]
                        .contains(&flags["mutability"].as_str().unwrap_or_default()),
                Code::BuiltinInstance,
                path,
                "invalid index flags",
            )?;
            let is_array = flags["is_array"] == true;
            let is_range = flags["is_range"] == true;
            let mutability = flags["mutability"].as_str().unwrap_or_default();
            need(
                regions == 1 && consts.len() == usize::from(is_array),
                Code::BuiltinInstance,
                path,
                "Index generic arity",
            )?;
            let container = if is_array {
                projected!(self.payload, {"Array":[element,self.canonical_args(args)?["const_generics"][0]]})
            } else {
                projected!(self.payload, {"Slice":element})
            };
            let mut expected = vec![reference(container, mutability)?];
            expected.extend(vec![usize_ty(); if is_range { 2 } else { 1 }]);
            (
                expected,
                reference(
                    if is_range {
                        projected!(self.payload, {"Slice":element})
                    } else {
                        self.payload.copy(&element)?
                    },
                    mutability,
                )?,
            )
        } else {
            return Err(Error::new(Code::BuiltinEffects, path, canonical(builtin)?));
        };
        need(
            operands
                .iter()
                .map(|v| self.payload.copy(&v["ty"]))
                .collect::<Result<Vec<_>>>()?
                == expected_args
                && destination["ty"] == expected_out,
            Code::BuiltinBinding,
            path,
            "argument/return binding differs",
        )?;
        self.operation(
            &format!("llbc.Call.{}", canonical(builtin)?),
            operands,
            destination,
            payload,
            self.canonical_args(args)?,
        )
    }
    fn call(&mut self, call: &Value, locals: &[Value], path: &str) -> Result<Value> {
        object(call, &["func", "args", "dest"], path)?;
        let (tag, pointer) = variant(&call["func"], path)?;
        need(tag == "Regular", Code::IndirectDispatch, path, tag)?;
        object(pointer, &["kind", "generics"], path)?;
        let (tag, function) = variant(&pointer["kind"], path)?;
        need(tag == "Fun", Code::UnresolvedDispatch, path, tag)?;
        let (tag, target) = variant(function, path)?;
        let mut operands = Vec::new();
        for operand in array(&call["args"], None, path)? {
            operands.push(self.operand(operand, locals, &format!("{path}.args"))?);
        }
        let destination = self.place(&call["dest"], locals, &format!("{path}.dest"), true)?;
        if tag == "Builtin" {
            return self.builtin_call(
                target,
                &pointer["generics"],
                operands,
                destination,
                call,
                path,
            );
        }
        need(tag == "Regular", Code::UnresolvedDispatch, path, tag)?;
        let target = self.add_instance(target, &pointer["generics"], path)?;
        let expected = &self.instances[target]["identity"];
        need(
            projected!(
                self.payload,
                operands
                    .iter()
                    .map(|v| self.payload.copy(&v["ty"]))
                    .collect::<Result<Vec<_>>>()?
            ) == expected["signature"]["inputs"]
                && destination["ty"] == expected["signature"]["output"],
            Code::CallSignatureBinding,
            path,
            "argument/return types differ from instantiated callee",
        )?;
        Ok(
            projected!(self.payload, {"site":{"target":target,"expected":expected,"arguments":@array operands,"destination":@move destination,"payload":call}}),
        )
    }
    pub(super) fn block(
        &mut self,
        block: &Value,
        locals: &[Value],
        depth: usize,
        path: &str,
    ) -> Result<Value> {
        object(block, &["span", "id", "statements"], path)?;
        self.span(&block["span"], path)?;
        natural_value(&block["id"], path)?;
        let mut statements = Vec::new();
        for (index, statement) in array(&block["statements"], None, path)?.iter().enumerate() {
            statements.push(self.statement(
                statement,
                locals,
                depth,
                &format!("{path}.statements[{index}]"),
            )?);
        }
        Ok(
            projected!(self.payload, {"block":{"statements":@array statements,"payload":{"span":block["span"],"id":block["id"]}}}),
        )
    }
    fn statement(
        &mut self,
        statement: &Value,
        locals: &[Value],
        depth: usize,
        path: &str,
    ) -> Result<Value> {
        let outer = std::mem::take(&mut self.operand_sites);
        let result = self.statement_inner(statement, locals, depth, path)?;
        let sites = std::mem::replace(&mut self.operand_sites, outer);
        if sites.is_empty() {
            return Ok(result);
        }
        let mut statements=sites.iter().map(|site|Ok(projected!(self.payload, {"call":{"site":site,"onUnwind":{"block":{"statements":[],"payload":null}}}}))).collect::<Result<Vec<_>>>()?;
        statements.push(result);
        Ok(
            projected!(self.payload, {"block":{"statements":@array statements,"payload":{"operandInitializers":true}}}),
        )
    }
    fn statement_inner(
        &mut self,
        statement: &Value,
        locals: &[Value],
        depth: usize,
        path: &str,
    ) -> Result<Value> {
        self.statement_count += 1;
        need(
            self.statement_count <= MAX_STATEMENTS,
            Code::ResourceLimit,
            path,
            "statement bound exceeded",
        )?;
        object(statement, &["span", "id", "kind", "comments_before"], path)?;
        self.span(&statement["span"], path)?;
        natural_value(&statement["id"], path)?;
        let kind = &statement["kind"];
        if let Some(kind) = kind.as_str() {
            need(
                ["Return", "UnwindResume", "Nop"].contains(&kind),
                Code::StatementEffects,
                path,
                kind,
            )?;
            if kind == "Nop" {
                return self.operation(
                    "llbc.Nop",
                    Vec::new(),
                    self.typed(&unit(), &Value::Null)?,
                    statement,
                    projected!(self.payload, {}),
                );
            }
            return Ok(
                projected!(self.payload, {"exit":{"kind":if kind == "Return" {"return"}else{"unwindResume"},"payload":statement}}),
            );
        }
        let (tag, value) = variant(kind, path)?;
        match tag {
            "Call" => {
                object(value, &["call", "on_unwind"], path)?;
                let mut operation = self.call(&value["call"], locals, path)?;
                let unwind = self.block(
                    &value["on_unwind"],
                    locals,
                    depth,
                    &format!("{path}.on_unwind"),
                )?;
                if operation.get("site").is_some() {
                    operation["site"]["payload"] = projected!(self.payload, {"call":operation["site"]["payload"],"statement":self.without(statement,&["kind"])?});
                    Ok(
                        projected!(self.payload, {"call":{"site":operation["site"],"onUnwind":@move unwind}}),
                    )
                } else {
                    Ok(
                        projected!(self.payload, {"block":{"statements":[@move operation,@move unwind],"payload":self.without(statement,&["kind"])?}}),
                    )
                }
            }
            "Assign" => self.assignment(value, locals, path),
            "StorageLive" | "StorageDead" => {
                let index = value.as_u64().and_then(|i| usize::try_from(i).ok());
                need(
                    index.is_some_and(|i| i < locals.len()),
                    Code::LocalBinding,
                    path,
                    canonical(value)?,
                )?;
                self.operation(
                    &format!("llbc.{tag}"),
                    Vec::new(),
                    self.typed(&unit(), &Value::Null)?,
                    statement,
                    self.canonical_type(&locals[index.unwrap_or_default()]["ty"])?,
                )
            }
            "PlaceMention" | "Borrowck" => {
                let value = if tag == "Borrowck" {
                    let (tag, value) = variant(value, path)?;
                    need(tag == "FakeRead", Code::BorrowEffects, path, tag)?;
                    value
                } else {
                    value
                };
                let place = self.place(value, locals, path, false)?;
                self.operation(
                    &format!("llbc.{tag}"),
                    vec![place],
                    self.typed(&unit(), &Value::Null)?,
                    statement,
                    projected!(self.payload, {}),
                )
            }
            "Break" | "Continue" => {
                let level = membership_index(value, path)?;
                need(
                    level.is_some_and(|level| level < depth),
                    Code::LoopDepth,
                    path,
                    canonical(value)?,
                )?;
                let level = level.expect("checked loop membership");
                Ok(if tag == "Break" {
                    projected!(self.payload, {"break":{"depth":level,"payload":statement}})
                } else {
                    projected!(self.payload, {"continue":{"depth":level,"payload":statement}})
                })
            }
            "Loop" => Ok(
                projected!(self.payload, {"loop":{"body":@move self.block(value,locals,depth+1,&format!("{path}.loop"))?,"payload":statement["span"]}}),
            ),
            "Abort" => {
                need(
                    value == "UndefinedBehavior" || exact(value, &["Panic"]),
                    Code::AbortEffects,
                    path,
                    canonical(value)?,
                )?;
                Ok(
                    projected!(self.payload, {"exit":{"kind":if value == "UndefinedBehavior" {"undefinedBehavior"} else {"abort"},"payload":statement}}),
                )
            }
            "Switch" => self.switch(value, locals, depth, path),
            _ => Err(Error::new(
                Code::StatementEffects,
                path,
                format!("{tag}: unsupported cleanup/effects"),
            )),
        }
    }
    fn switch(
        &mut self,
        value: &Value,
        locals: &[Value],
        depth: usize,
        path: &str,
    ) -> Result<Value> {
        let (tag, value) = variant(value, path)?;
        let mut branches = Vec::new();
        let payload;
        if tag == "If" {
            let p = array(value, Some(3), path)?;
            need(
                self.operand(&p[0], locals, path)?["ty"] == bool_ty(),
                Code::SwitchBinding,
                path,
                "If needs Bool",
            )?;
            branches = vec![self.payload.copy(&p[1])?, self.payload.copy(&p[2])?];
            payload = projected!(self.payload, {"If":p[0]});
        } else if tag == "SwitchInt" {
            let p = array(value, Some(4), path)?;
            need(
                self.operand(&p[0], locals, path)?["ty"]
                    == projected!(self.payload, {"Literal":p[1]}),
                Code::SwitchBinding,
                path,
                "integer type differs",
            )?;
            let mut labels = Vec::new();
            let mut used = BTreeSet::new();
            for alternative in array(&p[2], None, path)? {
                let a = array(alternative, Some(2), path)?;
                for literal in array(&a[0], None, path)? {
                    need(
                        self.literal(literal, path)? == projected!(self.payload, {"Literal":p[1]}),
                        Code::SwitchBinding,
                        path,
                        "label type differs",
                    )?;
                    let key = self.payload.canonical(literal)?;
                    self.payload.reserve(&key)?;
                    need(
                        used.insert(key.clone()),
                        Code::DuplicateSwitchLabel,
                        path,
                        key,
                    )?;
                }
                labels.push(self.payload.copy(&a[0])?);
                branches.push(self.payload.copy(&a[1])?);
            }
            branches.push(self.payload.copy(&p[3])?);
            payload = projected!(self.payload, {"SwitchInt":[p[0],p[1],labels]});
        } else if tag == "Match" {
            let p = array(value, Some(3), path)?;
            let place = &p[0];
            self.place(place, locals, path, false)?;
            let mut labels = Vec::new();
            let mut used = BTreeSet::new();
            for alternative in array(&p[1], None, path)? {
                let a = array(alternative, Some(2), path)?;
                for variant in array(&a[0], None, path)? {
                    self.fields(&place["ty"], variant, path)?;
                    let key = u64_index(variant, path)?;
                    need(
                        used.insert(key),
                        Code::DuplicateSwitchLabel,
                        path,
                        key.to_string(),
                    )?;
                }
                labels.push(self.payload.copy(&a[0])?);
                branches.push(self.payload.copy(&a[1])?);
            }
            let type_row = self.lookup("type_decls", &place["ty"]["Adt"]["id"]["Adt"], path)?;
            need(
                type_row["kind"].get("Enum").is_some(),
                Code::SwitchBinding,
                path,
                "Match needs enum",
            )?;
            if !p[2].is_null() {
                branches.push(self.payload.copy(&p[2])?);
            } else {
                need(
                    used.iter()
                        .copied()
                        .eq(0..array(&type_row["kind"]["Enum"], None, path)?.len() as u64),
                    Code::MissingSwitchBranch,
                    path,
                    "nonexhaustive match",
                )?;
            }
            payload = projected!(self.payload, {"Match":[place,labels,!p[2].is_null()]});
        } else {
            return Err(Error::new(Code::SwitchEffects, path, tag));
        }
        need(
            !branches.is_empty(),
            Code::MissingSwitchBranch,
            path,
            "empty switch",
        )?;
        let mut projected = Vec::new();
        for branch in branches {
            projected.push(self.block(&branch, locals, depth, &format!("{path}.branch"))?);
        }
        Ok(
            projected!(self.payload, {"switch":{"branches":@array projected,"payload":@move payload}}),
        )
    }
}
