use std::collections::{BTreeMap, BTreeSet};

use serde_json::Value;

use super::model::{Model, Role, Ty};
use super::{
    Error, FollowupArm, FollowupCall, FollowupCertificate, FollowupRoute, FollowupRouteTag,
    FunctionReport, MAX_DEPTH, MAX_LOCALS, MAX_PATHS, MAX_STATEMENTS, Reason, Result, array,
    fields, hash, index, tag,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Origin {
    Receiver,
    InputReply,
    // The unique call statement ID in this body, on the current path.
    AfterCall(usize),
}

#[derive(Clone, Copy, Default)]
enum FollowupBranch {
    #[default]
    BeforeCanonical,
    Err(FollowupArm),
    Selected {
        tag: FollowupRouteTag,
        canonical: FollowupArm,
        side: Option<FollowupArm>,
    },
}

impl FollowupBranch {
    fn canonical_variant(self) -> Option<usize> {
        match self {
            Self::BeforeCanonical => None,
            Self::Err(canonical) | Self::Selected { canonical, .. } => Some(canonical.variant),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Root {
    Local(usize),
    Parameter(usize),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Address {
    root: Root,
    fields: Vec<usize>,
}

impl Address {
    fn local(id: usize) -> Self {
        Self {
            root: Root::Local(id),
            fields: vec![],
        }
    }
    fn overlaps(&self, other: &Self) -> bool {
        self.root == other.root
            && (self.fields.starts_with(&other.fields) || other.fields.starts_with(&self.fields))
    }
}

#[derive(Clone, Debug)]
enum Data {
    Plain,
    ConstructedVariant { declaration: usize, variant: usize },
    EntryRequest,
    Owner(Origin),
    Bounds,
    Allowance,
    Reply(Origin),
    TwoReply(Origin),
    Invocation(Origin),
    InvocationRequest(Origin),
    InvocationSide(Origin),
    Canonical(Origin),
    CanonicalPayload(Origin),
    Reference(Address, bool),
}

#[derive(Clone)]
struct State {
    locals: Vec<Option<Data>>,
    parameters: Vec<Data>,
    moved: BTreeSet<Address>,
    calls: usize,
    invoke_calls: [Option<FollowupCall>; 2],
    followup_branch: FollowupBranch,
    returned: bool,
}

impl State {
    fn reply_origin(&self, call: usize) -> Option<Origin> {
        self.invoke_calls[call].map(|call| Origin::AfterCall(call.statement))
    }

    fn variant(&self, address: &Address, declaration: usize) -> Result<Option<usize>> {
        Ok(match self.data(address)? {
            Data::ConstructedVariant {
                declaration: origin,
                variant,
            } if origin == declaration => Some(variant),
            Data::Canonical(origin) if Some(origin) == self.reply_origin(0) => {
                self.followup_branch.canonical_variant()
            }
            _ => None,
        })
    }

    fn data(&self, address: &Address) -> Result<Data> {
        if self.moved.iter().any(|p| p.overlaps(address)) {
            return Err(Reason::OwnerOrigin.into());
        }
        let mut data = match address.root {
            Root::Local(id) => self
                .locals
                .get(id)
                .and_then(Option::as_ref)
                .cloned()
                .ok_or(Reason::OwnerOrigin)?,
            Root::Parameter(id) => self.parameters.get(id).cloned().ok_or(Reason::Alias)?,
        };
        for field in &address.fields {
            data = match data {
                Data::Owner(_) => match *field {
                    0 | 1 => Data::Bounds,
                    2 => Data::Allowance,
                    _ => return Err(Reason::Type.into()),
                },
                Data::Reply(origin) if *field == 0 => Data::Invocation(origin),
                Data::Reply(origin) if *field == 1 => Data::Owner(origin),
                Data::TwoReply(origin) if *field == 2 => Data::Owner(origin),
                Data::Invocation(origin) if *field == 0 => Data::InvocationRequest(origin),
                Data::Invocation(origin) if *field == 2 => Data::Canonical(origin),
                Data::InvocationRequest(origin) if *field == 0 => Data::InvocationSide(origin),
                Data::Canonical(origin) if *field == 0 => Data::CanonicalPayload(origin),
                Data::Reference(_, _) => return Err(Reason::Alias.into()),
                _ => Data::Plain,
            };
        }
        Ok(data)
    }

    fn move_from(&mut self, address: &Address) -> Result<Data> {
        let data = self.data(address)?;
        self.moved.insert(address.clone());
        Ok(data)
    }

    fn set_local(&mut self, id: usize, data: Data) -> Result<()> {
        let address = Address::local(id);
        let live = self.locals.get(id).and_then(Option::as_ref).is_some()
            && !self.moved.iter().any(|p| p.overlaps(&address));
        if live
            && matches!(
                self.locals[id],
                Some(
                    Data::Owner(_)
                        | Data::Bounds
                        | Data::Allowance
                        | Data::Reply(_)
                        | Data::TwoReply(_)
                )
            )
        {
            return Err(Reason::OwnerOrigin.into());
        }
        self.moved.retain(|p| !p.overlaps(&address));
        *self.locals.get_mut(id).ok_or(Reason::Type)? = Some(data);
        Ok(())
    }
}

struct Body<'m, 'a> {
    model: &'m Model<'a>,
    id: usize,
    role: Role,
    locals: Vec<Ty>,
    statements: BTreeSet<usize>,
    blocks: BTreeSet<usize>,
    arms: usize,
    visits: usize,
    returns: usize,
    followup_routes: [Option<FollowupRoute>; 3],
    normal_statements: BTreeMap<usize, &'a Value>,
    reject_mints: bool,
}

impl<'m, 'a> Body<'m, 'a> {
    fn location<T>(&self, statement: usize, result: Result<T>) -> Result<T> {
        result.map_err(|mut e| {
            e.function = Some(self.id);
            e.statement.get_or_insert(statement);
            e
        })
    }

    fn place(&self, v: &'a Value, state: &State, depth: usize) -> Result<(Ty, Address)> {
        if depth > MAX_DEPTH {
            return Err(Reason::Limit.into());
        }
        fields(v, &["kind", "ty"])?;
        let (kind, body) = tag(&v["kind"])?;
        let (ty, address) = match kind {
            "Local" => {
                let id = index(body)?;
                (
                    self.model
                        .copy_ty(self.locals.get(id).ok_or(Reason::Type)?)?,
                    Address::local(id),
                )
            }
            "Projection" => {
                let [base, projection] = array(body)? else {
                    return Err(Reason::Type.into());
                };
                let (base_ty, mut address) = self.place(base, state, depth + 1)?;
                if projection == "Deref" {
                    let Ty::Ref(mutable, target) = base_ty else {
                        return Err(Reason::Type.into());
                    };
                    let Data::Reference(actual, actual_mutable) = state.data(&address)? else {
                        return Err(Reason::Alias.into());
                    };
                    if mutable != actual_mutable {
                        return Err(Reason::Alias.into());
                    }
                    (*target, actual)
                } else {
                    let ("Field", body) = tag(projection)? else {
                        return Err(Reason::Alias.into());
                    };
                    let [kind, field] = array(body)? else {
                        return Err(Reason::Type.into());
                    };
                    let ("Adt", ids) = tag(kind)? else {
                        return Err(Reason::Type.into());
                    };
                    let [id, variant] = array(ids)? else {
                        return Err(Reason::Type.into());
                    };
                    let Ty::Adt(actual, _) = &base_ty else {
                        return Err(Reason::Type.into());
                    };
                    if *actual != index(id)? {
                        return Err(Reason::Type.into());
                    }
                    let variant = if variant.is_null() {
                        None
                    } else {
                        Some(index(variant)?)
                    };
                    let field = index(field)?;
                    let ty = self.model.field_ty(&base_ty, variant, field)?;
                    if let Some(variant) = variant
                        && self.role == Role::Followup
                        && state.variant(&address, *actual)? != Some(variant)
                    {
                        return Err(Reason::ControlFlow.into());
                    }
                    address.fields.push(field);
                    (ty, address)
                }
            }
            _ => return Err(Reason::Alias.into()),
        };
        if !self.model.same(&self.model.ty(&v["ty"])?, &ty)? {
            return Err(Reason::Type.into());
        }
        Ok((ty, address))
    }

    fn operand(&self, v: &'a Value, state: &mut State) -> Result<(Ty, Data)> {
        let (kind, body) = tag(v)?;
        if kind == "Const" {
            fields(body, &["kind", "ty"])?;
            let ty = self.model.ty(&body["ty"])?;
            let valid = match &ty {
                Ty::U32 => body
                    .pointer("/kind/Literal/Scalar/Unsigned")
                    .and_then(Value::as_array)
                    .is_some_and(|a| {
                        a.len() == 2
                            && a[0] == "U32"
                            && a[1].as_str().is_some_and(|s| s.parse::<u32>().is_ok())
                    }),
                Ty::Bool => body
                    .pointer("/kind/Literal/Bool")
                    .is_some_and(Value::is_boolean),
                Ty::Unit => body["kind"] == serde_json::json!({"Adt":[null,[]]}),
                _ => false,
            };
            if !valid {
                return Err(if self.model.owned(&ty)? {
                    Reason::OwnerOrigin
                } else {
                    Reason::Operation
                }
                .into());
            }
            return Ok((ty, Data::Plain));
        }
        if !matches!(kind, "Copy" | "Move") {
            return Err(Reason::Operation.into());
        }
        if let Some(global) = body["kind"].get("Global") {
            if kind != "Copy" {
                return Err(Reason::Move.into());
            }
            if self.role != Role::Followup {
                return Err(Reason::Alias.into());
            }
            fields(body, &["kind", "ty"])?;
            fields(&body["kind"], &["Global"])?;
            return Ok((
                self.model.scalar_constant(global, &body["ty"])?,
                Data::Plain,
            ));
        }
        let (ty, address) = self.place(body, state, 0)?;
        if kind == "Copy" && !self.model.copyable(&ty)? {
            return Err(Reason::Move.into());
        }
        let data = if kind == "Move" {
            state.move_from(&address)?
        } else {
            state.data(&address)?
        };
        Ok((ty, data))
    }

    fn reference_allowed(
        &self,
        ty: &Ty,
        address: &Address,
        mutable: bool,
        state: &State,
    ) -> Result<bool> {
        Ok(match self.role {
            Role::Invoke => {
                let bound = self
                    .model
                    .same(ty, &Ty::Adt(self.model.ids.bounds, vec![]))?
                    && address.root == Root::Local(1)
                    && matches!(address.fields.as_slice(), [0] | [1]);
                bound
                    || (!mutable
                        && self.model.same(
                            ty,
                            &Ty::Adt(
                                self.model.ids.option,
                                vec![Ty::Adt(self.model.ids.reason, vec![])],
                            ),
                        )?)
            }
            Role::Update => {
                mutable
                    && matches!(ty, Ty::U32)
                    && address.root == Root::Parameter(1)
                    && matches!(address.fields.as_slice(), [0, 0] | [0, 1])
            }
            Role::Followup => {
                if mutable || state.calls != 1 || address.fields.is_empty() {
                    return Ok(false);
                }
                // Only a field of the first returned invocation can be borrowed.
                match state.data(address)? {
                    Data::Canonical(origin) => Some(origin) == state.reply_origin(0),
                    Data::CanonicalPayload(origin) if Some(origin) == state.reply_origin(0) => {
                        matches!(ty, Ty::U32)
                            || self
                                .model
                                .same(ty, &Ty::Adt(self.model.ids.refusal, vec![]))?
                    }
                    _ => false,
                }
            }
            _ => false,
        })
    }

    fn rvalue(&self, v: &'a Value, expected: &Ty, state: &mut State) -> Result<Data> {
        let (kind, body) = tag(v)?;
        match kind {
            "Use" => {
                let [operand, flag] = array(body)? else {
                    return Err(Reason::Operation.into());
                };
                if flag != "Yes" {
                    return Err(Reason::Operation.into());
                }
                let (ty, data) = self.operand(operand, state)?;
                if !self.model.same(&ty, expected)? {
                    return Err(Reason::Type.into());
                }
                Ok(data)
            }
            "Ref" => {
                fields(body, &["place", "kind", "ptr_metadata"])?;
                let (target, address) = self.place(&body["place"], state, 0)?;
                state.data(&address)?;
                let mutable = match body["kind"].as_str() {
                    Some("Mut" | "TwoPhaseMut") => true,
                    Some("Shared") => false,
                    _ => return Err(Reason::Alias.into()),
                };
                let Ty::Ref(expected_mutable, expected_target) = expected else {
                    return Err(Reason::Type.into());
                };
                if *expected_mutable != mutable || !self.model.same(expected_target, &target)? {
                    return Err(Reason::Type.into());
                }
                if !self.reference_allowed(&target, &address, mutable, state)? {
                    return Err(Reason::Alias.into());
                }
                if !matches!(self.operand(&body["ptr_metadata"], state)?.0, Ty::Unit) {
                    return Err(Reason::Type.into());
                }
                Ok(Data::Reference(address, mutable))
            }
            "BinaryOp" => {
                let [op, left, right] = array(body)? else {
                    return Err(Reason::Operation.into());
                };
                let left = self.operand(left, state)?.0;
                let right = self.operand(right, state)?.0;
                let comparison =
                    matches!(op.as_str(), Some("Eq" | "Ne" | "Gt" | "Ge" | "Lt" | "Le"));
                let subtraction = op == &serde_json::json!({"Sub":"Panic"});
                if !matches!(left, Ty::U32)
                    || !matches!(right, Ty::U32)
                    || (comparison && !matches!(expected, Ty::Bool))
                    || (subtraction && !matches!(expected, Ty::U32))
                    || (!comparison && !subtraction)
                {
                    return Err(Reason::Operation.into());
                }
                Ok(Data::Plain)
            }
            "Aggregate" => {
                let [kind, operands] = array(body)? else {
                    return Err(Reason::Operation.into());
                };
                let ("Adt", parts) = tag(kind)? else {
                    return Err(Reason::Operation.into());
                };
                let [adt, variant, extra] = array(parts)? else {
                    return Err(Reason::Operation.into());
                };
                if !extra.is_null() {
                    return Err(Reason::Operation.into());
                }
                fields(adt, &["id", "generics"])?;
                let ("Adt", id) = tag(&adt["id"])? else {
                    return Err(Reason::Type.into());
                };
                let id = index(id)?;
                let args = self.model.generics(&adt["generics"], 0)?;
                let ty = self.model.aggregate_ty(id, args)?;
                if !self.model.same(&ty, expected)? {
                    return Err(Reason::Type.into());
                }
                if self.model.owned(&ty)?
                    && id != self.model.ids.reply
                    && id != self.model.ids.two_reply
                {
                    return Err(Reason::OwnerOrigin.into());
                }
                let variant = if variant.is_null() {
                    None
                } else {
                    Some(index(variant)?)
                };
                let operands = array(operands)?;
                if operands.len() != self.model.adt_fields(id, variant)?.len() {
                    return Err(Reason::Type.into());
                }
                let mut values = Vec::new();
                for (field, operand) in operands.iter().enumerate() {
                    let (actual, data) = self.operand(operand, state)?;
                    if !self
                        .model
                        .same(&actual, &self.model.field_ty(&ty, variant, field)?)?
                    {
                        return Err(Reason::Type.into());
                    }
                    values.push(data);
                }
                if id == self.model.ids.reply {
                    if self.role != Role::Invoke {
                        return Err(Reason::OwnerOrigin.into());
                    }
                    let Some(Data::Owner(origin)) = values.get(1) else {
                        return Err(Reason::OwnerOrigin.into());
                    };
                    return Ok(Data::Reply(*origin));
                }
                if id == self.model.ids.two_reply {
                    if !matches!(self.role, Role::Twice | Role::Followup) {
                        return Err(Reason::OwnerOrigin.into());
                    }
                    let Some(Data::Owner(origin)) = values.get(2) else {
                        return Err(Reason::OwnerOrigin.into());
                    };
                    if self.role == Role::Followup
                        && !matches!(
                            values.as_slice(),
                            [Data::Invocation(first), Data::Invocation(second), Data::Owner(_)]
                                if Some(*first) == state.reply_origin(0)
                                    && Some(*second) == state.reply_origin(1)
                        )
                    {
                        return Err(Reason::OwnerOrigin.into());
                    }
                    return Ok(Data::TwoReply(*origin));
                }
                if self.role == Role::Followup
                    && let Some(variant) = variant
                {
                    return Ok(Data::ConstructedVariant {
                        declaration: id,
                        variant,
                    });
                }
                Ok(Data::Plain)
            }
            _ => Err(Reason::Operation.into()),
        }
    }

    fn write(&self, place: &'a Value, rvalue: &'a Value, state: &mut State) -> Result<()> {
        let (ty, address) = self.place(place, state, 0)?;
        let data = self.rvalue(rvalue, &ty, state)?;
        if let Root::Local(id) = address.root
            && address.fields.is_empty()
        {
            return state.set_local(id, data);
        }
        if self.model.owned(&ty)? {
            return Err(Reason::OwnerOrigin.into());
        }
        let allowed = match self.role {
            Role::Invoke => address.root == Root::Local(1) && address.fields == [2, 0],
            Role::Canonical => {
                matches!(address.root, Root::Parameter(1 | 2)) && address.fields.is_empty()
            }
            _ => false,
        };
        if !allowed || !matches!(ty, Ty::U32) {
            return Err(Reason::Footprint.into());
        }
        state.data(&address)?;
        state.moved.retain(|p| !p.overlaps(&address));
        Ok(())
    }

    fn call_id(&self, v: &'a Value) -> Result<usize> {
        fields(v, &["call", "on_unwind"])?;
        let call = &v["call"];
        fields(call, &["func", "args", "dest"])?;
        let ("Regular", function) = tag(&call["func"])? else {
            return Err(Reason::Call.into());
        };
        fields(function, &["kind", "generics"])?;
        let ("Fun", target) = tag(&function["kind"])? else {
            return Err(Reason::Call.into());
        };
        let ("Regular", id) = tag(target)? else {
            return Err(Reason::Call.into());
        };
        index(id)
    }

    fn call(&self, v: &'a Value, state: &mut State, block: usize, statement: usize) -> Result<()> {
        let id = self.call_id(v)?;
        if self.model.ids.mints.contains(&id) {
            return Err(Reason::OwnerOrigin.into());
        }
        let call = &v["call"];
        let generics = &call["func"]["Regular"]["generics"];
        let args = self.model.generics(generics, 0)?;
        let target = self.model.ids.functions.get(&id).copied();
        if self.role == Role::Followup
            && target == Some(Role::Invoke)
            && (!args.is_empty() || !array(&generics["regions"])?.is_empty())
        {
            return Err(Reason::Type.into());
        }
        let (inputs, output) = self.model.signature(id, &args)?;
        if self.model.owned(&output)? && !matches!(self.role, Role::Twice | Role::Followup) {
            return Err(Reason::OwnerOrigin.into());
        }
        let operands = array(&call["args"])?;
        if inputs.len() != operands.len() {
            return Err(Reason::Type.into());
        }
        let mut values = Vec::new();
        for (operand, expected) in operands.iter().zip(&inputs) {
            let (ty, value) = self.operand(operand, state)?;
            if !self.model.same(&ty, expected)? {
                return Err(Reason::Type.into());
            }
            values.push(value);
        }
        let data = match (self.role, target) {
            (Role::Twice | Role::Followup, Some(Role::Invoke)) => {
                let expected = match state.calls {
                    0 => Origin::Receiver,
                    1 => state.reply_origin(0).ok_or(Reason::Call)?,
                    _ => return Err(Reason::Call.into()),
                };
                if !matches!(values.first(), Some(Data::Owner(origin)) if *origin == expected) {
                    return Err(Reason::OwnerOrigin.into());
                }
                if self.role == Role::Followup
                    && state.calls == 0
                    && !matches!(values.get(1), Some(Data::EntryRequest))
                {
                    return Err(Reason::Call.into());
                }
                Data::Reply(Origin::AfterCall(statement))
            }
            (Role::Invoke, Some(Role::Lower | Role::Upper | Role::Update)) => {
                let Some(Data::Reference(address, mutable)) = values.first() else {
                    return Err(Reason::Alias.into());
                };
                if address.root != Root::Local(1) || !matches!(address.fields.as_slice(), [0] | [1])
                {
                    return Err(Reason::OwnerOrigin.into());
                }
                if self.model.ids.functions[&id] == Role::Update {
                    if !mutable || state.calls != 0 {
                        return Err(Reason::Footprint.into());
                    }
                    state.calls += 1;
                } else if *mutable {
                    return Err(Reason::Alias.into());
                }
                Data::Plain
            }
            (Role::Update, Some(Role::Canonical)) => {
                let expected = [
                    Address {
                        root: Root::Parameter(1),
                        fields: vec![0, 0],
                    },
                    Address {
                        root: Root::Parameter(1),
                        fields: vec![0, 1],
                    },
                ];
                for (value, expected) in values.iter().take(2).zip(expected) {
                    if !matches!(value, Data::Reference(actual, true) if actual == &expected) {
                        return Err(Reason::Footprint.into());
                    }
                }
                if state.calls != 0 {
                    return Err(Reason::Footprint.into());
                }
                state.calls += 1;
                Data::Plain
            }
            (Role::Invoke, None) if id == self.model.ids.is_none => {
                if !matches!(values.first(), Some(Data::Reference(_, false))) {
                    return Err(Reason::Alias.into());
                }
                Data::Plain
            }
            _ => {
                return Err(if self.model.owned(&output)? {
                    Reason::OwnerOrigin
                } else {
                    Reason::Call
                }
                .into());
            }
        };
        let (ty, destination) = self.place(&call["dest"], state, 0)?;
        if !self.model.same(&ty, &output)? {
            return Err(Reason::Type.into());
        }
        let Root::Local(local) = destination.root else {
            return Err(Reason::Footprint.into());
        };
        if !destination.fields.is_empty() {
            return Err(Reason::Footprint.into());
        }
        let invoked = matches!(data, Data::Reply(Origin::AfterCall(_)));
        state.set_local(local, data)?;
        if invoked {
            state.invoke_calls[state.calls] = Some(FollowupCall {
                block,
                statement,
                reply_local: local,
            });
            state.calls += 1;
        }
        Ok(())
    }

    fn normal_return(&mut self, state: &mut State, block: usize, statement: usize) -> Result<()> {
        let data = state.data(&Address::local(0))?;
        let valid = match self.role {
            Role::Invoke => matches!(data, Data::Reply(Origin::Receiver)) && state.calls == 1,
            Role::IntoOwner => matches!(data, Data::Owner(Origin::InputReply)) && state.calls == 0,
            Role::Twice | Role::Followup => {
                state.calls == 2
                    && matches!(data, Data::TwoReply(origin) if Some(origin) == state.reply_origin(1))
            }
            Role::Update => state.calls == 1 && matches!(data, Data::Plain),
            _ => state.calls == 0 && matches!(data, Data::Plain),
        };
        if !valid {
            return Err(Reason::OwnerOrigin.into());
        }
        if self.role == Role::Followup {
            let FollowupBranch::Selected {
                tag,
                canonical,
                side,
            } = state.followup_branch
            else {
                return Err(Reason::ControlFlow.into());
            };
            let [Some(first), Some(second)] = state.invoke_calls else {
                return Err(Reason::Call.into());
            };
            let slot = match tag {
                FollowupRouteTag::CanonicalOk => 0,
                FollowupRouteTag::CanonicalErrLeft => 1,
                FollowupRouteTag::CanonicalErrRight => 2,
            };
            let route = FollowupRoute {
                tag,
                first,
                canonical,
                side,
                second,
                return_block: block,
                return_statement: statement,
            };
            if self.followup_routes[slot].replace(route).is_some() {
                return Err(Reason::ControlFlow.into());
            }
        }
        self.returns += 1;
        if self.returns > MAX_PATHS {
            return Err(Reason::Limit.into());
        }
        state.returned = true;
        Ok(())
    }

    fn followup_certificate(
        &self,
        entry_block: usize,
        sha256: &str,
    ) -> Result<FollowupCertificate> {
        let [Some(ok), Some(left), Some(right)] = self.followup_routes else {
            return Err(Reason::ControlFlow.into());
        };
        if ok.first.block != entry_block || left.first != ok.first || right.first != ok.first {
            return Err(Reason::ControlFlow.into());
        }
        let ids = &self.model.ids;
        let (&callee, _) = ids
            .functions
            .iter()
            .find(|(_, role)| **role == Role::Invoke)
            .ok_or(Reason::Declaration)?;
        Ok(FollowupCertificate {
            document_sha256: sha256.to_owned(),
            caller: self.id,
            callee,
            entry_block,
            receiver_local: 1,
            request_local: 2,
            return_local: 0,
            owner_type: ids.owner,
            request_type: ids.request,
            reply_type: ids.reply,
            invocation_type: ids.invocation,
            canonical_type: ids.result,
            side_type: ids.side,
            two_reply_type: ids.two_reply,
            routes: [ok, left, right],
        })
    }

    // Census every actual instruction before following normal paths. Cleanup is
    // retained and syntactically checked, but is not an ownership custody proof.
    fn census(&mut self, block: &'a Value, cleanup: bool, depth: usize) -> Result<()> {
        if depth > MAX_DEPTH {
            return Err(Reason::Limit.into());
        }
        fields(block, &["span", "id", "statements"])?;
        if !self.blocks.insert(index(&block["id"])?) {
            return Err(Reason::ControlFlow.into());
        }
        let statements = array(&block["statements"])?;
        for (position, statement) in statements.iter().enumerate() {
            fields(statement, &["span", "id", "kind", "comments_before"])?;
            let id = index(&statement["id"])?;
            if !self.statements.insert(id) {
                return Err(Reason::ControlFlow.into());
            }
            if self.statements.len() > MAX_STATEMENTS {
                return Err(Reason::Limit.into());
            }
            let result = (|| {
                let kind = &statement["kind"];
                if cleanup {
                    if kind == "UnwindResume" && position + 1 == statements.len() {
                        return Ok(());
                    }
                    let ("StorageDead", local) = tag(kind)? else {
                        return Err(Reason::ControlFlow.into());
                    };
                    if index(local)? >= self.locals.len() {
                        return Err(Reason::Type.into());
                    }
                    return Ok(());
                }
                self.normal_statements.insert(id, statement);
                if kind == "Return" {
                    return Ok(());
                }
                if !kind.is_object() {
                    return Err(Reason::ControlFlow.into());
                }
                let (tag, payload) = super::tag(kind)?;
                match tag {
                    "StorageLive" | "StorageDead" => {
                        if index(payload)? >= self.locals.len() {
                            return Err(Reason::Type.into());
                        }
                    }
                    "PlaceMention" => {}
                    "Borrowck" => {
                        let ("FakeRead", _) = super::tag(payload)? else {
                            return Err(Reason::Operation.into());
                        };
                    }
                    "Assign" => {
                        if array(payload)?.len() != 2 {
                            return Err(Reason::Operation.into());
                        }
                    }
                    "Call" => {
                        let target = self.call_id(payload)?;
                        if self.reject_mints && self.model.ids.mints.contains(&target) {
                            return Err(Error {
                                reason: Reason::OwnerOrigin,
                                function: Some(self.id),
                                statement: Some(id),
                            });
                        }
                        self.census(&payload["on_unwind"], true, depth + 1)?;
                    }
                    "Switch" => {
                        let (kind, parts) = super::tag(payload)?;
                        let parts = array(parts)?;
                        match kind {
                            "If" if parts.len() == 3 => {
                                for arm in &parts[1..] {
                                    self.arms += 1;
                                    self.census(arm, false, depth + 1)?;
                                }
                            }
                            "Match" if parts.len() == 3 && parts[2].is_null() => {
                                let ty = self.model.ty(&parts[0]["ty"])?;
                                let variants = self.model.variant_count(&ty)?;
                                let mut labels = BTreeSet::new();
                                for arm in array(&parts[1])? {
                                    let [ids, block] = array(arm)? else {
                                        return Err(Reason::ControlFlow.into());
                                    };
                                    let ids = array(ids)?;
                                    if ids.is_empty() {
                                        return Err(Reason::ControlFlow.into());
                                    }
                                    for label in ids {
                                        let label = index(label)?;
                                        if label >= variants || !labels.insert(label) {
                                            return Err(Reason::ControlFlow.into());
                                        }
                                    }
                                    self.arms += 1;
                                    self.census(block, false, depth + 1)?;
                                }
                                if labels.len() != variants {
                                    return Err(Reason::ControlFlow.into());
                                }
                            }
                            _ => return Err(Reason::ControlFlow.into()),
                        }
                    }
                    _ => return Err(Reason::Operation.into()),
                }
                Ok(())
            })();
            self.location(id, result)?;
        }
        if cleanup
            && statements.last().map(|s| &s["kind"]) != Some(&Value::String("UnwindResume".into()))
        {
            return Err(Reason::ControlFlow.into());
        }
        Ok(())
    }

    fn switch(
        &self,
        payload: &'a Value,
        state: &mut State,
        block: usize,
        statement: usize,
    ) -> Result<Vec<(&'a Value, FollowupBranch)>> {
        let (kind, parts) = tag(payload)?;
        let parts = array(parts)?;
        if kind == "If" {
            if self.role == Role::Followup {
                return Err(Reason::ControlFlow.into());
            }
            if !matches!(self.operand(&parts[0], state)?.0, Ty::Bool) {
                return Err(Reason::Type.into());
            }
            return Ok(parts[1..]
                .iter()
                .map(|arm| (arm, state.followup_branch))
                .collect());
        }

        let (ty, address) = self.place(&parts[0], state, 0)?;
        let scrutinee = state.data(&address)?;
        let arms = array(&parts[1])?;
        if self.role != Role::Followup {
            return Ok(arms
                .iter()
                .map(|arm| (&arm[1], state.followup_branch))
                .collect());
        }

        // These provenance tags come only from typed projections of an actual
        // call's invocation. Match the current path's first call occurrence.
        if state.calls != 1 {
            return Err(Reason::ControlFlow.into());
        }
        let first = state.reply_origin(0).ok_or(Reason::ControlFlow)?;
        let enum_id = match (state.followup_branch, scrutinee) {
            (FollowupBranch::BeforeCanonical, Data::Canonical(origin)) if origin == first => {
                self.model.ids.result
            }
            (FollowupBranch::Err(_), Data::InvocationSide(origin)) if origin == first => {
                self.model.ids.side
            }
            _ => return Err(Reason::ControlFlow.into()),
        };
        if !matches!(ty, Ty::Adt(id, _) if id == enum_id) {
            return Err(Reason::Type.into());
        }

        arms.iter()
            .map(|arm| {
                let [variant] = array(&arm[0])? else {
                    return Err(Reason::ControlFlow.into());
                };
                let variant = index(variant)?;
                let arm_block = &arm[1];
                let arm = FollowupArm {
                    switch_block: block,
                    switch_statement: statement,
                    variant,
                    arm_block: index(&arm_block["id"])?,
                };
                let name = self.model.variant_name(enum_id, variant)?;
                let branch = match (state.followup_branch, name) {
                    (FollowupBranch::BeforeCanonical, "Ok") => FollowupBranch::Selected {
                        tag: FollowupRouteTag::CanonicalOk,
                        canonical: arm,
                        side: None,
                    },
                    (FollowupBranch::BeforeCanonical, "Err") => FollowupBranch::Err(arm),
                    (FollowupBranch::Err(canonical), "Left" | "Right") => {
                        FollowupBranch::Selected {
                            tag: if name == "Left" {
                                FollowupRouteTag::CanonicalErrLeft
                            } else {
                                FollowupRouteTag::CanonicalErrRight
                            },
                            canonical,
                            side: Some(arm),
                        }
                    }
                    _ => return Err(Reason::ControlFlow.into()),
                };
                Ok((arm_block, branch))
            })
            .collect()
    }

    fn block(
        &mut self,
        block: &'a Value,
        mut states: Vec<State>,
        depth: usize,
    ) -> Result<Vec<State>> {
        if depth > MAX_DEPTH {
            return Err(Reason::Limit.into());
        }
        let block_id = index(&block["id"])?;
        for statement in array(&block["statements"])? {
            let id = index(&statement["id"])?;
            if states.iter().all(|state| state.returned)
                && statement["kind"] != "Return"
                && statement["kind"].get("StorageDead").is_none()
            {
                return Err(Error {
                    reason: Reason::ControlFlow,
                    function: Some(self.id),
                    statement: Some(id),
                });
            }
            let mut next = Vec::new();
            for mut state in states {
                if state.returned {
                    next.push(state);
                    continue;
                }
                self.visits += 1;
                if self.visits > MAX_STATEMENTS * MAX_PATHS {
                    return Err(Reason::Limit.into());
                }
                let kind = &statement["kind"];
                if kind == "Return" {
                    let result = self.normal_return(&mut state, block_id, id);
                    self.location(id, result)?;
                    next.push(state);
                    continue;
                }
                let (kind, payload) = tag(kind)?;
                if kind == "Switch" {
                    let arms = self.location(id, self.switch(payload, &mut state, block_id, id))?;
                    for (arm, branch) in arms {
                        let mut path = state.clone();
                        path.followup_branch = branch;
                        next.extend(self.block(arm, vec![path], depth + 1)?);
                        if next.len() > MAX_PATHS {
                            return Err(Reason::Limit.into());
                        }
                    }
                    continue;
                }
                let result = (|| {
                    match kind {
                        "StorageLive" => {
                            let local = index(payload)?;
                            state.set_local(local, Data::Plain)?;
                            state.locals[local] = None;
                            Ok(())
                        }
                        "StorageDead" => {
                            let local = index(payload)?;
                            // Storage end is not a completion or unwind-custody claim.
                            state.locals[local] = None;
                            state.moved.retain(|p| p.root != Root::Local(local));
                            Ok(())
                        }
                        "PlaceMention" => self.place(payload, &state, 0).map(|_| ()),
                        "Borrowck" => {
                            let (_, place) = tag(payload)?;
                            let (_, address) = self.place(place, &state, 0)?;
                            state.data(&address).map(|_| ())
                        }
                        "Assign" => {
                            let parts = array(payload)?;
                            self.write(&parts[0], &parts[1], &mut state)
                        }
                        "Call" => self.call(payload, &mut state, block_id, id),
                        _ => Err(Reason::Operation.into()),
                    }
                })();
                self.location(id, result)?;
                next.push(state);
            }
            if next.len() > MAX_PATHS {
                return Err(Reason::Limit.into());
            }
            states = next;
        }
        Ok(states)
    }
}

fn body_locals(model: &Model<'_>, id: usize) -> Result<(Vec<Ty>, Vec<Ty>)> {
    let ("Structured", body) = tag(&model.functions[id]["body"])? else {
        return Err(Reason::Operation.into());
    };
    fields(
        body,
        &["span", "bound_body_regions", "locals", "body", "comments"],
    )?;
    fields(&body["locals"], &["arg_count", "locals"])?;
    let args = index(&body["locals"]["arg_count"])?;
    let raw_locals = array(&body["locals"]["locals"])?;
    if raw_locals.len() > MAX_LOCALS {
        return Err(Reason::Limit.into());
    }
    let locals = raw_locals
        .iter()
        .enumerate()
        .map(|(i, local)| {
            if index(&local["index"])? != i {
                return Err(Reason::Declaration.into());
            }
            model.ty(&local["ty"])
        })
        .collect::<Result<Vec<_>>>()?;
    let (inputs, output) = model.signature(id, &[])?;
    if args != inputs.len()
        || locals.len() <= args
        || !model.same(&locals[0], &output)?
        || !model.same_types(&locals[1..=args], &inputs)?
    {
        return Err(Reason::Type.into());
    }
    Ok((locals, inputs))
}

pub(super) fn inspect(
    model: &Model<'_>,
    document_sha256: &str,
) -> Result<(Vec<FunctionReport>, FollowupCertificate)> {
    let mut reports = Vec::new();
    let mut followup = None;
    // Establish scalar-only callee footprints before applying their call effects.
    for role in [
        Role::Canonical,
        Role::Lower,
        Role::Upper,
        Role::Update,
        Role::Invoke,
        Role::IntoOwner,
        Role::Twice,
        Role::Followup,
    ] {
        let (&id, _) = model
            .ids
            .functions
            .iter()
            .find(|(_, r)| **r == role)
            .ok_or(Reason::Declaration)?;
        let result = (|| {
            let decl = &model.functions[id];
            model.source_contact(decl, role)?;
            let ("Structured", body) = tag(&decl["body"])? else {
                return Err(Reason::Operation.into());
            };
            let (locals, inputs) = body_locals(model, id)?;
            let args = inputs.len();
            let mut state = State {
                locals: vec![None; locals.len()],
                parameters: vec![Data::Plain; args + 1],
                moved: BTreeSet::new(),
                calls: 0,
                invoke_calls: [None; 2],
                followup_branch: FollowupBranch::default(),
                returned: false,
            };
            for (i, ty) in inputs.iter().enumerate() {
                let data = match ty {
                    Ty::Ref(mutable, target) => {
                        state.parameters[i + 1] =
                            if model.same(target, &Ty::Adt(model.ids.bounds, vec![]))? {
                                Data::Bounds
                            } else {
                                Data::Plain
                            };
                        Data::Reference(
                            Address {
                                root: Root::Parameter(i + 1),
                                fields: vec![],
                            },
                            *mutable,
                        )
                    }
                    Ty::Adt(ty, _) if *ty == model.ids.owner => Data::Owner(Origin::Receiver),
                    Ty::Adt(ty, _) if *ty == model.ids.reply => Data::Reply(Origin::InputReply),
                    Ty::Adt(ty, _) if role == Role::Followup && *ty == model.ids.request => {
                        Data::EntryRequest
                    }
                    _ => Data::Plain,
                };
                state.locals[i + 1] = Some(data);
            }
            let mut context = Body {
                model,
                id,
                role,
                locals,
                statements: BTreeSet::new(),
                blocks: BTreeSet::new(),
                arms: 0,
                visits: 0,
                returns: 0,
                followup_routes: [None; 3],
                normal_statements: BTreeMap::new(),
                reject_mints: true,
            };
            context.census(&body["body"], false, 0)?;
            let states = context.block(&body["body"], vec![state], 0)?;
            if states.is_empty() || states.iter().any(|s| !s.returned) || context.returns == 0 {
                return Err(Reason::ControlFlow.into());
            }
            if role == Role::Followup {
                followup = Some(
                    context.followup_certificate(index(&body["body"]["id"])?, document_sha256)?,
                );
            }
            Ok(FunctionReport {
                declaration: id,
                name: role.name(),
                span: decl["item_meta"]["span"].clone(),
                body_sha256: hash(&serde_json::to_vec(body).map_err(|_| Reason::Encoding)?),
                instructions: context.statements.len(),
                branch_arms: context.arms,
                normal_returns: context.returns,
            })
        })();
        reports.push(result.map_err(|mut e: Error| {
            e.function.get_or_insert(id);
            e
        })?);
    }
    Ok((reports, followup.ok_or(Reason::Declaration)?))
}

pub(super) fn locate<'a>(
    model: &Model<'a>,
    rejection: &Error,
) -> Result<(usize, usize, &'a Value)> {
    let (&id, _) = model
        .ids
        .functions
        .iter()
        .find(|(_, role)| **role == Role::Invoke)
        .ok_or(Reason::Declaration)?;
    if rejection.reason != Reason::OwnerOrigin || rejection.function != Some(id) {
        return Err(Reason::Declaration.into());
    }
    let statement = rejection.statement.ok_or(Reason::Declaration)?;
    let decl = &model.functions[id];
    model.source_contact(decl, Role::Invoke)?;
    let ("Structured", body) = tag(&decl["body"])? else {
        return Err(Reason::Operation.into());
    };
    let (locals, _) = body_locals(model, id)?;
    let mut context = Body {
        model,
        id,
        role: Role::Invoke,
        locals,
        statements: BTreeSet::new(),
        blocks: BTreeSet::new(),
        arms: 0,
        visits: 0,
        returns: 0,
        followup_routes: [None; 3],
        normal_statements: BTreeMap::new(),
        reject_mints: false,
    };
    context.census(&body["body"], false, 0)?;
    let instruction = context
        .normal_statements
        .get(&statement)
        .copied()
        .ok_or(Reason::Declaration)?;
    Ok((id, statement, instruction))
}
