use std::collections::BTreeMap;

use serde_json::Value;

use super::input::{
    Crate, Fragment, Place, Ty, aggregate_adt, array, exact_fields, index, integer, parts, tag,
};
use super::{
    BODY, CHOOSE, Error, INDEX, MAX_DEPTH, MAX_OUTPUT_BYTES, RUN, Reason, Result, SELECT,
    SELECTION, require,
};

enum Operand {
    Constant(u64),
    Copy(Place),
    Move(Place),
}

enum Rvalue {
    Use(Operand),
    Reference(Place),
    Equal(Operand, Operand),
    Tuple(Vec<Operand>),
    Construct(String, Vec<Operand>),
}

enum Instruction {
    Assign(u64, Rvalue),
    Call(String, Vec<Operand>, u64),
    Storage(u64, bool),
    Observe(Place),
    Drop(u64),
}

enum Exit {
    Return,
    Branch(Operand, [Box<Code>; 2]),
}

struct Code {
    instructions: Vec<Instruction>,
    exit: Exit,
}

pub(super) struct Programs {
    definitions: Vec<(&'static str, Code)>,
}

fn append(output: &mut String, text: &str) -> Result<()> {
    require(
        output.len().saturating_add(text.len()) <= MAX_OUTPUT_BYTES,
        Reason::Limit,
        "reflected profile exceeds output bound",
    )?;
    output.push_str(text);
    Ok(())
}

fn literal(value: &str, output: &mut String) -> Result<()> {
    let encoded = super::encoding::bounded_json(
        &value,
        false,
        MAX_OUTPUT_BYTES.saturating_sub(output.len()),
    )?;
    append(output, &encoded)
}

fn place(value: &Place, output: &mut String) -> Result<()> {
    append(output, &format!("⟨{}, [", value.local))?;
    for (index, field) in value.path.iter().enumerate() {
        if index > 0 {
            append(output, ", ")?;
        }
        if field == "deref" {
            append(output, ".deref")?;
        } else if let Some(index) = field.strip_prefix("tuple.") {
            append(output, &format!(".tuple {index}"))?;
        } else {
            append(output, ".named ")?;
            literal(field, output)?;
        }
    }
    append(output, "]⟩")
}

impl Operand {
    fn render_into(&self, output: &mut String) -> Result<()> {
        match self {
            Self::Constant(value) => append(output, &format!(".constant {value}")),
            Self::Copy(value) => {
                append(output, ".copy ")?;
                place(value, output)
            }
            Self::Move(value) => {
                append(output, ".move ")?;
                place(value, output)
            }
        }
    }
}

fn operands(values: &[Operand], output: &mut String) -> Result<()> {
    append(output, "[")?;
    for (index, value) in values.iter().enumerate() {
        if index > 0 {
            append(output, ", ")?;
        }
        value.render_into(output)?;
    }
    append(output, "]")
}

impl Rvalue {
    fn render_into(&self, output: &mut String) -> Result<()> {
        match self {
            Self::Use(value) => {
                append(output, ".use (")?;
                value.render_into(output)?;
                append(output, ")")
            }
            Self::Reference(value) => {
                append(output, ".reference ")?;
                place(value, output)
            }
            Self::Equal(left, right) => {
                append(output, ".equal (")?;
                left.render_into(output)?;
                append(output, ") (")?;
                right.render_into(output)?;
                append(output, ")")
            }
            Self::Tuple(values) => {
                append(output, ".tuple ")?;
                operands(values, output)
            }
            Self::Construct(name, values) => {
                append(output, ".construct ")?;
                literal(name, output)?;
                append(output, " ")?;
                operands(values, output)
            }
        }
    }
}

impl Instruction {
    fn render_into(&self, output: &mut String) -> Result<()> {
        match self {
            Self::Assign(destination, value) => {
                append(output, &format!(".assign {destination} ("))?;
                value.render_into(output)?;
                append(output, ")")
            }
            Self::Call(name, values, destination) => {
                append(output, ".call ")?;
                literal(name, output)?;
                append(output, " ")?;
                operands(values, output)?;
                append(output, &format!(" {destination}"))
            }
            Self::Storage(local, live) => append(output, &format!(".storage {local} {live}")),
            Self::Observe(value) => {
                append(output, ".observe ")?;
                place(value, output)
            }
            Self::Drop(local) => append(output, &format!(".drop {local}")),
        }
    }
}

impl Code {
    fn render_into(&self, output: &mut String, indent: &str, depth: usize) -> Result<()> {
        require(
            depth <= MAX_DEPTH,
            Reason::Limit,
            "reflected output depth exceeded",
        )?;
        for instruction in &self.instructions {
            instruction.render_into(output)?;
            append(output, " <|\n")?;
            append(output, indent)?;
        }
        match &self.exit {
            Exit::Return => append(output, ".ret"),
            Exit::Branch(operand, children) => {
                append(output, ".branch (")?;
                operand.render_into(output)?;
                append(output, ")\n")?;
                let child_indent = format!("{indent}   ");
                for (index, child) in children.iter().enumerate() {
                    if index > 0 {
                        append(output, "\n")?;
                    }
                    append(output, indent)?;
                    append(output, "  (")?;
                    child.render_into(output, &child_indent, depth + 1)?;
                    append(output, ")")?;
                }
                Ok(())
            }
        }
    }
}

impl Programs {
    pub(super) fn render(&self, source_hash: &str) -> Result<String> {
        let mut output = String::from(
            "import Petri.CallFrameProfile\n\n/-! Generated by Horatio from admitted pinned LLBC. -/\n\nnamespace Petri.CallFrame.Reflected\n\n",
        );
        append(&mut output, "def sourceSha256 : String := ")?;
        literal(source_hash, &mut output)?;
        append(&mut output, "\n\n")?;
        for (index, (label, code)) in self.definitions.iter().enumerate() {
            if index > 0 {
                append(&mut output, "\n\n")?;
            }
            append(&mut output, &format!("def {label} : Code :=\n  "))?;
            code.render_into(&mut output, "  ", 0)?;
        }
        append(&mut output, "\n\nend Petri.CallFrame.Reflected")?;
        Ok(output)
    }
}

fn destination(krate: &Crate<'_, '_>, locals: &BTreeMap<u64, Ty>, value: &Value) -> Result<u64> {
    let place = krate.place(value, Some(locals))?;
    require(
        place.path.is_empty(),
        Reason::Place,
        "projected reflection destination",
    )?;
    Ok(place.local)
}

fn operand(krate: &Crate<'_, '_>, locals: &BTreeMap<u64, Ty>, value: &Value) -> Result<Operand> {
    let (kind, value) = tag(value)?;
    if kind == "Const" {
        return Ok(Operand::Constant(krate.reflected_constant(value)?));
    }
    require(
        matches!(kind, "Copy" | "Move"),
        Reason::Operation,
        "unreviewed reflected operand",
    )?;
    let place = krate.place(value, Some(locals))?;
    if kind == "Move" {
        require(
            !place.path.iter().any(|field| field == "deref"),
            Reason::Ownership,
            "reflected move through dereference",
        )?;
        Ok(Operand::Move(place))
    } else {
        Ok(Operand::Copy(place))
    }
}

fn project_operands(
    krate: &Crate<'_, '_>,
    locals: &BTreeMap<u64, Ty>,
    values: &Value,
) -> Result<Vec<Operand>> {
    array(values)?
        .iter()
        .map(|value| operand(krate, locals, value))
        .collect()
}

fn rvalue(krate: &Crate<'_, '_>, locals: &BTreeMap<u64, Ty>, value: &Value) -> Result<Rvalue> {
    let (kind, value) = tag(value)?;
    match kind {
        "Use" => {
            let [value, semantics] = parts(value)?;
            require(
                semantics == "Yes",
                Reason::Operation,
                "unreviewed reflected move semantics",
            )?;
            Ok(Rvalue::Use(operand(krate, locals, value)?))
        }
        "Ref" => {
            require(
                value["kind"] == "Shared",
                Reason::Operation,
                "unreviewed reflected borrow",
            )?;
            Ok(Rvalue::Reference(
                krate.place(&value["place"], Some(locals))?,
            ))
        }
        "BinaryOp" => {
            let [operation, left, right] = parts(value)?;
            require(
                operation == "Eq",
                Reason::Operation,
                "unreviewed reflected binary operation",
            )?;
            Ok(Rvalue::Equal(
                operand(krate, locals, left)?,
                operand(krate, locals, right)?,
            ))
        }
        "Aggregate" => {
            let [aggregate, operands] = parts(value)?;
            let [adt, variant, field] = aggregate_adt(aggregate)?;
            require(field.is_null(), Reason::Operation, "reflected union")?;
            let operands = project_operands(krate, locals, operands)?;
            if adt["id"] == "Tuple" {
                require(variant.is_null(), Reason::Type, "reflected tuple variant")?;
                return Ok(Rvalue::Tuple(operands));
            }
            let definition = krate.type_declaration(integer(&adt["id"]["Adt"])?)?;
            let mut name = krate.nominal_name(integer(&adt["id"]["Adt"])?)?;
            let (kind, payload) = tag(&definition["kind"])?;
            require(
                kind == if variant.is_null() { "Struct" } else { "Enum" },
                Reason::Type,
                "aggregate declaration kind differs",
            )?;
            if !variant.is_null() {
                let variant = index(variant)?;
                let variant = array(payload)?.get(variant).ok_or_else(|| {
                    Error::new(Reason::Type, "reflected variant outside declaration")
                })?;
                name = krate.concat_name(&[&name, "::", super::input::text(&variant["name"])?])?;
            }
            Ok(Rvalue::Construct(name, operands))
        }
        _ => Err(Error::new(Reason::Operation, "unreviewed reflected rvalue")),
    }
}

fn block(
    krate: &mut Crate<'_, '_>,
    locals: &BTreeMap<u64, Ty>,
    statements: &[&Value],
    continuation: &[&Value],
    depth: usize,
) -> Result<Code> {
    require(
        depth <= MAX_DEPTH,
        Reason::Limit,
        "reflected branch depth exceeded",
    )?;
    let mut instructions = Vec::new();
    for (position, statement) in statements.iter().enumerate() {
        krate.tick()?;
        let rest = &statements[position + 1..];
        let result = (|| {
            if statement["kind"] == "Return" {
                require(
                    rest.is_empty(),
                    Reason::Operation,
                    "statements after reflected return",
                )?;
                return Ok(Some(Exit::Return));
            }
            let (kind, value) = tag(&statement["kind"])?;
            let instruction = match kind {
                "Assign" => {
                    let [destination_value, value] = parts(value)?;
                    let ty = krate.rvalue_type(value, locals, Fragment::Reflection)?;
                    let destination_type = krate.place(destination_value, Some(locals))?.ty;
                    require(
                        ty == destination_type,
                        Reason::Type,
                        "assignment or call result type differs from destination",
                    )?;
                    Instruction::Assign(
                        destination(krate, locals, destination_value)?,
                        rvalue(krate, locals, value)?,
                    )
                }
                "Call" => {
                    let call = &value["call"];
                    exact_fields(&call["func"], &["Regular"], "indirect reflected call")?;
                    let types = array(&call["args"])?
                        .iter()
                        .map(|operand| krate.operand_type(operand, locals, Fragment::Reflection))
                        .collect::<Result<Vec<_>>>()?;
                    let destination = krate.place(&call["dest"], Some(locals))?;
                    require(
                        destination.path.is_empty(),
                        Reason::Place,
                        "projected reflection destination",
                    )?;
                    let (name, _) =
                        krate.call_contract(&call["func"]["Regular"], &types, &destination.ty)?;
                    Instruction::Call(
                        name,
                        project_operands(krate, locals, &call["args"])?,
                        destination.local,
                    )
                }
                "StorageLive" | "StorageDead" => {
                    let local = integer(value)?;
                    require(
                        locals.contains_key(&local),
                        Reason::Declaration,
                        "storage operation on undeclared local",
                    )?;
                    Instruction::Storage(local, kind == "StorageLive")
                }
                "Borrowck" => {
                    exact_fields(value, &["FakeRead"], "unreviewed reflected observation")?;
                    Instruction::Observe(krate.place(&value["FakeRead"], Some(locals))?)
                }
                "Drop" => {
                    krate.drop_target(value)?;
                    Instruction::Drop(destination(krate, locals, &value["place"])?)
                }
                "Switch" => {
                    let (mode, branch) = tag(value)?;
                    let mut tail = rest.to_vec();
                    tail.extend_from_slice(continuation);
                    if mode == "If" {
                        let [value, when_true, when_false] = parts(branch)?;
                        require(
                            krate.operand_type(value, locals, Fragment::Reflection)?
                                == Ty::Literal(serde_json::json!("Bool")),
                            Reason::Type,
                            "non-bool reflected condition",
                        )?;
                        let operand = operand(krate, locals, value)?;
                        let when_false: Vec<_> = array(&when_false["statements"])?.iter().collect();
                        let when_true: Vec<_> = array(&when_true["statements"])?.iter().collect();
                        return Ok(Some(Exit::Branch(
                            operand,
                            [
                                Box::new(block(krate, locals, &when_false, &tail, depth + 1)?),
                                Box::new(block(krate, locals, &when_true, &tail, depth + 1)?),
                            ],
                        )));
                    }
                    require(
                        mode == "Match",
                        Reason::Control,
                        "unreviewed reflected branch",
                    )?;
                    let [place, cases, otherwise] = parts(branch)?;
                    let discriminator = krate.place(place, Some(locals))?;
                    require(
                        krate.type_name(&place["ty"])? == "core::option::Option",
                        Reason::Control,
                        "non-option reflected match",
                    )?;
                    krate.option_layout(&discriminator.ty)?;
                    let mut children = BTreeMap::new();
                    for case in array(cases)? {
                        let [labels, child] = parts(case)?;
                        let [label] = parts(labels)?;
                        let label = integer(label)?;
                        require(
                            label <= 1 && children.insert(label, child).is_none(),
                            Reason::Control,
                            "unreviewed reflected option cases",
                        )?;
                    }
                    if !otherwise.is_null() {
                        let missing: Vec<_> = [0, 1]
                            .into_iter()
                            .filter(|label| !children.contains_key(label))
                            .collect();
                        require(
                            missing.len() == 1,
                            Reason::Control,
                            "unreviewed reflected default",
                        )?;
                        children.insert(missing[0], otherwise);
                    }
                    require(
                        children.len() == 2,
                        Reason::Control,
                        "non-exhaustive reflected gate",
                    )?;
                    let mut projected = Vec::new();
                    for label in [0, 1] {
                        let child = children.get(&label).ok_or_else(|| {
                            Error::new(Reason::Control, "non-exhaustive reflected gate")
                        })?;
                        let child: Vec<_> = array(&child["statements"])?.iter().collect();
                        projected.push(Box::new(block(krate, locals, &child, &tail, depth + 1)?));
                    }
                    let [left, right]: [Box<Code>; 2] = projected.try_into().map_err(|_| {
                        Error::new(Reason::Control, "non-exhaustive reflected gate")
                    })?;
                    return Ok(Some(Exit::Branch(
                        Operand::Copy(discriminator),
                        [left, right],
                    )));
                }
                _ => {
                    return Err(Error::new(
                        Reason::Operation,
                        "unreviewed reflected statement",
                    ));
                }
            };
            instructions.push(instruction);
            Ok(None)
        })()
        .map_err(|error: Error| error.at_statement(statement["id"].as_u64()))?;
        if let Some(exit) = result {
            return Ok(Code { instructions, exit });
        }
    }
    require(
        !continuation.is_empty(),
        Reason::Control,
        "reflected normal path without return",
    )?;
    let mut tail = block(krate, locals, continuation, &[], depth)?;
    instructions.append(&mut tail.instructions);
    Ok(Code {
        instructions,
        exit: tail.exit,
    })
}

/// Kept private so kernel controls can project mutants without normal-flow
/// validation. The public Context constructor always checks that validation.
pub(super) fn project(krate: &mut Crate<'_, '_>) -> Result<Programs> {
    let mut definitions = Vec::new();
    for (label, name) in [
        ("wrapper", RUN),
        ("body", BODY),
        ("choose", CHOOSE),
        ("index", INDEX),
        ("select", SELECT),
        ("selection", SELECTION),
    ] {
        let function = krate.function(name)?;
        let code = (|| {
            krate.root_signature(function, matches!(name, RUN | BODY))?;
            let locals = krate.local_types(function)?;
            let statements: Vec<_> = array(&function["body"]["Structured"]["body"]["statements"])?
                .iter()
                .collect();
            block(krate, &locals, &statements, &[], 0)
        })()
        .map_err(|error: Error| error.at_function(name))?;
        definitions.push((label, code));
    }
    Ok(Programs { definitions })
}
