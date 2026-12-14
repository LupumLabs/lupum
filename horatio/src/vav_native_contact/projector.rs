use super::*;

pub(super) struct Document<'a> {
    pub(super) raw: &'a Value,
    interned: BTreeMap<u64, &'a Value>,
}

impl<'a> Document<'a> {
    pub(super) fn new(raw: &'a Value) -> Result<Self> {
        need(
            raw["charon_version"] == "0.1.232" && raw["has_errors"] == false,
            Category::Provenance,
            "schema/errors",
        )?;
        need(
            raw["translated"]["crate_name"] == "vav",
            Category::Provenance,
            "crate",
        )?;
        let options = &raw["translated"]["options"];
        for key in [
            "ullbc",
            "skip_borrowck",
            "no_typecheck",
            "no_normalize",
            "precise_drops",
            "desugar_drops",
            "monomorphize",
        ] {
            need(
                options[key] == false,
                Category::Provenance,
                format!("lowering option {key}"),
            )?;
        }
        need(
            options["start_from"] == serde_json::json!(["crate::quiver::_::interpret"]),
            Category::Provenance,
            "selector",
        )?;
        need(
            options["rustc_args"] == serde_json::json!(["--cfg=potentia_direct_extraction"]),
            Category::Provenance,
            "rustc args",
        )?;
        let mut document = Self {
            raw,
            interned: BTreeMap::new(),
        };
        let mut count = 0;
        document.collect(raw, 0, &mut count)?;
        Ok(document)
    }
    // Visit each raw node once and retain payload references without materializing
    // overlapping subtrees. Resolution happens after complete provenance admission.
    fn collect(&mut self, value: &'a Value, depth: usize, count: &mut usize) -> Result<()> {
        *count += 1;
        need(
            depth <= MAX_DEPTH && *count <= MAX_NODES,
            Category::Limit,
            "JSON traversal bound",
        )?;
        if let Some(map) = value.as_object() {
            if let Some(item) = map.get("HashConsedValue") {
                need(
                    map.len() == 1,
                    Category::Unsupported,
                    "interned definition fields",
                )?;
                let (ident, payload) = pair(item)?;
                need(
                    self.interned.insert(natural(ident)?, payload).is_none(),
                    Category::Unsupported,
                    "duplicate interner ID",
                )?;
            }
            if let Some(item) = map.get("Deduplicated") {
                need(
                    map.len() == 1,
                    Category::Unsupported,
                    "interned reference fields",
                )?;
                natural(item)?;
            }
            for child in map.values() {
                self.collect(child, depth + 1, count)?;
            }
        } else if let Some(values) = value.as_array() {
            for child in values {
                self.collect(child, depth + 1, count)?;
            }
        }
        Ok(())
    }
    pub(super) fn resolved(&self, value: &Value) -> Result<Value> {
        self.resolve(value, 0, &mut 0, &mut BTreeSet::new())
    }
    fn resolve(
        &self,
        value: &Value,
        depth: usize,
        count: &mut usize,
        active: &mut BTreeSet<u64>,
    ) -> Result<Value> {
        *count += 1;
        need(
            depth <= MAX_DEPTH && *count <= MAX_NODES,
            Category::Limit,
            "resolved traversal bound",
        )?;
        if let Some(map) = value.as_object() {
            let ident = if let Some(item) = map.get("Deduplicated") {
                Some(natural(item)?)
            } else if let Some(item) = map.get("HashConsedValue") {
                Some(natural(pair(item)?.0)?)
            } else {
                None
            };
            if let Some(id) = ident {
                need(active.insert(id), Category::Unsupported, "cyclic interning")?;
                let payload = self
                    .interned
                    .get(&id)
                    .ok_or_else(|| error(Category::Unsupported, "missing interned reference"))?;
                let result = self.resolve(payload, depth + 1, count, active)?;
                active.remove(&id);
                return Ok(result);
            }
            let mut out = Map::new();
            for (key, child) in map {
                out.insert(key.clone(), self.resolve(child, depth + 1, count, active)?);
            }
            Ok(Value::Object(out))
        } else if let Some(values) = value.as_array() {
            values
                .iter()
                .map(|v| self.resolve(v, depth + 1, count, active))
                .collect::<Result<Vec<_>>>()
                .map(Value::Array)
        } else {
            Ok(value.clone())
        }
    }
    pub(super) fn function(&self, id: u64) -> Result<Value> {
        let declarations = array(&self.raw["translated"]["fun_decls"])?;
        let declaration = declarations
            .get(id as usize)
            .ok_or_else(|| error(Category::Unsupported, "missing function"))?;
        need(
            declaration["def_id"] == id,
            Category::Unsupported,
            "function ordinal/identity",
        )?;
        self.resolved(declaration)
    }
}

#[derive(Clone)]
struct TypedPlace {
    slot: u64,
    steps: Vec<String>,
    type_key: String,
}
impl TypedPlace {
    fn lean(&self) -> String {
        format!(
            "⟨{}, {}, {}⟩",
            self.slot,
            list(self.steps.clone()),
            quote(&self.type_key)
        )
    }
}

struct Decoder {
    locals: BTreeMap<u64, String>,
    count: usize,
    function: u64,
}

impl Decoder {
    fn new(function: &Value) -> Result<Self> {
        let mut locals = BTreeMap::new();
        for local in array(&function["body"]["Structured"]["locals"]["locals"])? {
            let id = natural(&local["index"])?;
            need(
                locals.insert(id, fingerprint(&local["ty"])?).is_none(),
                Category::Unsupported,
                "duplicate local",
            )?;
        }
        Ok(Self {
            locals,
            count: 0,
            function: natural(&function["def_id"])?,
        })
    }
    fn place(&self, value: &Value) -> Result<TypedPlace> {
        let ty = fingerprint(member(value, "ty")?)?;
        let (kind, payload) = only(member(value, "kind")?)?;
        match kind {
            "Local" => {
                let slot = natural(payload)?;
                need(
                    self.locals.get(&slot) == Some(&ty),
                    Category::Unsupported,
                    format!("function {} local {slot} type", self.function),
                )?;
                Ok(TypedPlace {
                    slot,
                    steps: Vec::new(),
                    type_key: ty,
                })
            }
            "Projection" => {
                let (base, projection) = pair(payload)?;
                let mut place = self.place(base)?;
                let operation = if projection == "Deref" {
                    ".deref".to_owned()
                } else {
                    let (kind, field) = only(projection)?;
                    need(kind == "Field", Category::Unsupported, "projection kind")?;
                    let (adt, index) = pair(field)?;
                    let (kind, payload) = only(adt)?;
                    let index = natural(index)?;
                    if kind == "Adt" {
                        let (adt, variant) = pair(payload)?;
                        format!(
                            "(.field (some {}) {} {index})",
                            natural(adt)?,
                            option_lean(option_nat(variant)?)
                        )
                    } else if kind == "Tuple" {
                        let arity = natural(payload)?;
                        need(
                            arity <= 4 && index < arity,
                            Category::Unsupported,
                            "tuple projection arity/index",
                        )?;
                        format!("(.tuple {arity} {index})")
                    } else {
                        return Err(error(Category::Unsupported, "projection ADT kind"));
                    }
                };
                place.steps.push(format!("({operation}, {})", quote(&ty)));
                place.type_key = ty;
                Ok(place)
            }
            _ => Err(error(Category::Unsupported, "place kind")),
        }
    }
    fn destination(&self, value: &Value) -> Result<TypedPlace> {
        let place = self.place(value)?;
        need(
            place.steps.is_empty(),
            Category::Unsupported,
            "projected assignment/call destination",
        )?;
        Ok(place)
    }
    fn operand(&self, value: &Value) -> Result<String> {
        let (kind, place) = only(value)?;
        need(
            kind == "Move" || kind == "Copy",
            Category::Unsupported,
            "operand kind",
        )?;
        Ok(format!(
            "⟨.{}, {}⟩",
            kind.to_lowercase(),
            self.place(place)?.lean()
        ))
    }
    fn rvalue(&self, value: &Value) -> Result<String> {
        let (kind, payload) = only(value)?;
        match kind {
            "Use" => {
                let (operand, flag) = pair(payload)?;
                need(
                    flag == "Yes" || flag == "No",
                    Category::Unsupported,
                    "use copy flag",
                )?;
                Ok(format!(
                    "(.use {} {})",
                    self.operand(operand)?,
                    flag == "Yes"
                ))
            }
            "Ref" => {
                let kind = payload["kind"]
                    .as_str()
                    .ok_or_else(|| error(Category::Unsupported, "borrow kind"))?;
                need(
                    ["Shared", "Mut", "TwoPhaseMut"].contains(&kind),
                    Category::Unsupported,
                    "borrow kind",
                )?;
                Ok(format!(
                    "(.borrow {} {} {})",
                    quote(kind),
                    self.place(&payload["place"])?.lean(),
                    quote(&json(&payload["ptr_metadata"])?)
                ))
            }
            "BinaryOp" => {
                let fields = array(payload)?;
                need(
                    fields.len() == 3 && fields[0] == serde_json::json!({"Sub":"Panic"}),
                    Category::Unsupported,
                    "binary operator (only Sub/Panic)",
                )?;
                for operand in &fields[1..] {
                    let (_, place) = only(operand)?;
                    need(
                        place["ty"] == serde_json::json!({"Literal":{"UInt":"Usize"}}),
                        Category::Unsupported,
                        "Sub/Panic operand type",
                    )?;
                }
                Ok(format!(
                    "(.subPanic {} {})",
                    self.operand(&fields[1])?,
                    self.operand(&fields[2])?
                ))
            }
            "Aggregate" => {
                let (aggregate, operands) = pair(payload)?;
                let (kind, payload) = only(aggregate)?;
                need(kind == "Adt", Category::Unsupported, "aggregate kind")?;
                let fields = array(payload)?;
                need(
                    fields.len() == 3 && fields[2].is_null(),
                    Category::Unsupported,
                    "aggregate union/arity",
                )?;
                let adt = &fields[0];
                let id = &adt["id"];
                let id = if id == "Tuple" {
                    None
                } else {
                    Some(natural(&id["Adt"])?)
                };
                let variant = option_nat(&fields[1])?;
                let operands = array(operands)?
                    .iter()
                    .map(|o| self.operand(o))
                    .collect::<Result<Vec<_>>>()?;
                Ok(format!(
                    "(.aggregate {} {} {} {})",
                    option_lean(id),
                    option_lean(variant),
                    quote(&json(&adt["generics"])?),
                    list(operands)
                ))
            }
            _ => Err(error(Category::Unsupported, format!("rvalue {kind}"))),
        }
    }
    fn callee(&self, value: &Value) -> Result<String> {
        let function = &value["Regular"]["kind"]["Fun"];
        let (kind, payload) = only(function)?;
        match kind {
            "Regular" => {
                let id = natural(payload)?;
                need(
                    FUNCTIONS.contains(&id),
                    Category::Unsupported,
                    format!("callee {id}"),
                )?;
                Ok(format!("(.regular {id})"))
            }
            "Builtin" => {
                need(
                    payload
                        == &serde_json::json!({"Index":{"is_array":true,"is_range":false,"mutability":"Shared"}}),
                    Category::Unsupported,
                    "builtin callee",
                )?;
                Ok(".arrayIndex".to_owned())
            }
            _ => Err(error(Category::Unsupported, "callee kind")),
        }
    }
    fn block(&mut self, value: &Value, depth: usize) -> Result<String> {
        need(depth <= 32, Category::Limit, "block depth")?;
        let mut out = Vec::new();
        for statement in array(member(value, "statements")?)? {
            self.count += 1;
            need(self.count <= MAX_STMTS, Category::Limit, "statement bound")?;
            let id = natural(member(statement, "id")?)?;
            let kind = member(statement, "kind")?;
            if kind == "Return" {
                out.push(format!("(.returnValue {id})"));
                continue;
            }
            if kind == "UnwindResume" {
                out.push(format!("(.unwindResume {id})"));
                continue;
            }
            let (kind, payload) = only(kind)?;
            let emitted = match kind {
                "StorageLive" | "StorageDead" => format!(
                    "(.storage {id} {} {})",
                    natural(payload)?,
                    kind == "StorageLive"
                ),
                "Borrowck" => {
                    let (kind, place) = only(payload)?;
                    need(
                        kind == "FakeRead",
                        Category::Unsupported,
                        "borrowck annotation",
                    )?;
                    format!("(.fakeRead {id} {})", self.place(place)?.lean())
                }
                "Assign" => {
                    let (destination, value) = pair(payload)?;
                    if value.get("BinaryOp").is_some() {
                        need(
                            destination["ty"] == serde_json::json!({"Literal":{"UInt":"Usize"}}),
                            Category::Unsupported,
                            "Sub/Panic destination type",
                        )?;
                    }
                    format!(
                        "(.assign {id} {} {})",
                        self.destination(destination)?.lean(),
                        self.rvalue(value)?
                    )
                }
                "Call" => {
                    let call = &payload["call"];
                    let operands = array(&call["args"])?
                        .iter()
                        .map(|o| self.operand(o))
                        .collect::<Result<Vec<_>>>()?;
                    format!(
                        "(.call {id} {} {} {} {} {})",
                        self.destination(&call["dest"])?.lean(),
                        self.callee(&call["func"])?,
                        quote(&json(&call["func"])?),
                        list(operands),
                        self.block(&payload["on_unwind"], depth + 1)?
                    )
                }
                "Drop" => {
                    need(
                        payload["kind"] == "Conditional",
                        Category::Unsupported,
                        "Drop kind",
                    )?;
                    format!(
                        "(.drop {id} {} {} {} {} {})",
                        quote("Conditional"),
                        self.place(&payload["place"])?.lean(),
                        quote(&json(&payload["fn_ptr"])?),
                        quote(&json(statement)?),
                        self.block(&payload["on_unwind"], depth + 1)?
                    )
                }
                "Switch" => {
                    let (kind, matched) = only(payload)?;
                    need(kind == "Match", Category::Unsupported, "switch kind")?;
                    let fields = array(matched)?;
                    need(
                        fields.len() == 3 && fields[2].is_null(),
                        Category::Unsupported,
                        "match exhaustiveness",
                    )?;
                    let place = self.place(&fields[0])?;
                    let adt = natural(&fields[0]["ty"]["Adt"]["id"]["Adt"])?;
                    need(
                        [5, 14, 15].contains(&adt),
                        Category::Unsupported,
                        "match ADT role",
                    )?;
                    let mut arms = Vec::new();
                    let mut seen_variants = BTreeSet::new();
                    for arm in array(&fields[1])? {
                        let (variants, body) = pair(arm)?;
                        let variants = array(variants)?;
                        need(
                            variants.len() == 1,
                            Category::Unsupported,
                            "match variant grouping",
                        )?;
                        let variant = natural(&variants[0])?;
                        need(
                            variant <= 1 && seen_variants.insert(variant),
                            Category::Unsupported,
                            "invalid/duplicate match variant",
                        )?;
                        let body = if self.function == 0 && id == 250 && variant == 0 {
                            format!(
                                "[(.outside {} {})]",
                                natural(&body["id"])?,
                                quote(&json(body)?)
                            )
                        } else {
                            self.block(body, depth + 1)?
                        };
                        arms.push(format!("({variant}, {body})"));
                    }
                    format!("(.switch {id} {} {adt} {})", place.lean(), list(arms))
                }
                "Break" => format!("(.breakLoop {id} {})", natural(payload)?),
                "Continue" => format!("(.continueLoop {id} {})", natural(payload)?),
                "Abort" => format!("(.abort {id} {})", quote(&json(statement)?)),
                _ => {
                    return Err(error(
                        Category::Unsupported,
                        format!("function {} statement {id}: {kind}", self.function),
                    ));
                }
            };
            out.push(emitted);
        }
        Ok(list(out))
    }
}

// The checker enumerates normal edges only. Bound their possible branch product
// and validate statement identities in the complete retained normal/unwind tree.
fn validate_statements(value: &Value, seen: &mut BTreeSet<u64>, depth: usize) -> Result<()> {
    need(
        depth <= MAX_DEPTH,
        Category::Limit,
        "statement validation depth",
    )?;
    match value {
        Value::Object(fields) => {
            if fields.contains_key("id") && fields.contains_key("kind") {
                let id = natural(&fields["id"])?;
                need(
                    seen.insert(id),
                    Category::Unsupported,
                    format!("duplicate statement {id}"),
                )?;
                need(seen.len() <= MAX_STMTS, Category::Limit, "statement count")?;
            }
            for child in fields.values() {
                validate_statements(child, seen, depth + 1)?;
            }
        }
        Value::Array(values) => {
            for child in values {
                validate_statements(child, seen, depth + 1)?;
            }
        }
        _ => {}
    }
    Ok(())
}

fn branch_bound(block: &Value, depth: usize) -> Result<usize> {
    need(depth <= 32, Category::Limit, "branch bound depth")?;
    let mut bound = 1usize;
    for statement in array(member(block, "statements")?)? {
        let kind = &statement["kind"];
        let mut multiplier = 1usize;
        if let Some(matched) = kind.get("Switch").and_then(|s| s.get("Match")) {
            let fields = array(matched)?;
            need(fields.len() == 3, Category::Unsupported, "branch shape")?;
            multiplier = 0;
            for arm in array(&fields[1])? {
                let (_, body) = pair(arm)?;
                multiplier = multiplier
                    .checked_add(branch_bound(body, depth + 1)?)
                    .ok_or_else(|| error(Category::Limit, "branch count overflow"))?;
            }
        } else if let Some(body) = kind.get("Loop") {
            branch_bound(body, depth + 1)?;
        } else if let Some(body) = kind.get("Call").or_else(|| kind.get("Drop")) {
            branch_bound(member(body, "on_unwind")?, depth + 1)?;
        }
        bound = bound
            .checked_mul(multiplier)
            .ok_or_else(|| error(Category::Limit, "branch count overflow"))?;
        need(
            bound <= MAX_PATHS,
            Category::Limit,
            "normal-edge path count exceeds 64",
        )?;
    }
    Ok(bound)
}

pub(super) struct Projected {
    pub(super) lean: String,
    pub(super) evidence: Value,
    fields: Vec<(&'static str, String)>,
}
impl Projected {
    // Compare every decoded field, including source/header and suffix fields.
    pub(super) fn compact_against(&self, base: &Self, name: &str) -> Result<String> {
        need(
            self.fields
                .iter()
                .map(|v| v.0)
                .eq(base.fields.iter().map(|v| v.0)),
            Category::Unsupported,
            "compact field layout",
        )?;
        let changed = self
            .fields
            .iter()
            .zip(&base.fields)
            .filter(|(value, original)| value.1 != original.1)
            .map(|(value, _)| format!(" {} := {}", value.0, value.1))
            .collect::<Vec<_>>();
        need(
            !changed.is_empty(),
            Category::Unsupported,
            "compact mutation unchanged",
        )?;
        let lean = format!(
            "def {name} : Slice := {{ production with\n{}\n}}\n",
            changed.join("\n")
        );
        need(
            lean.len() <= MAX_OUTPUT,
            Category::Limit,
            "compact render bound",
        )?;
        Ok(lean)
    }
}

pub(super) fn project(
    functions: &BTreeMap<u64, Value>,
    sources: &Value,
    name: &str,
) -> Result<Projected> {
    for id in [0, 11, 125] {
        let function = functions
            .get(&id)
            .ok_or_else(|| error(Category::Unsupported, "decoded function missing"))?;
        let body = &function["body"]["Structured"]["body"];
        validate_statements(body, &mut BTreeSet::new(), 0)?;
        branch_bound(body, 0)?;
    }
    let caller = functions
        .get(&0)
        .ok_or_else(|| error(Category::Unsupported, "caller missing"))?;
    let root = &caller["body"]["Structured"]["body"];
    let statements = array(&root["statements"])?;
    let loop_statement = statements
        .get(49)
        .ok_or_else(|| error(Category::Unsupported, "loop path"))?;
    need(
        loop_statement["id"] == 840,
        Category::Unsupported,
        "loop identity",
    )?;
    let loop_body = member(&loop_statement["kind"], "Loop")?;
    let suffix = serde_json::json!({"statements":statements[50..]});
    let mut decoder = Decoder::new(caller)?;
    let loop_lean = decoder.block(loop_body, 0)?;
    let suffix_lean = decoder.block(&suffix, 0)?;
    let mut bodies = Vec::new();
    for id in [11, 125] {
        let f = functions
            .get(&id)
            .ok_or_else(|| error(Category::Unsupported, "advance/owned composition missing"))?;
        bodies.push(Decoder::new(f)?.block(&f["body"]["Structured"]["body"], 0)?);
    }
    let mut source_entries = object(sources)?.iter().collect::<Vec<_>>();
    source_entries.sort_unstable_by(|a, b| a.0.cmp(b.0));
    let source_keys = source_entries
        .into_iter()
        .map(|(_, value)| quote(value.as_str().unwrap_or_default()))
        .collect::<Vec<_>>();
    let lean = format!(
        "def {name} : Slice := {{\n parentLoop := 840\n parentPath := \"body.statements[49].kind.Loop\"\n sourceKeys := {}\n loop := {loop_lean}\n suffix := {suffix_lean}\n advance := {}\n ownedComposition := {}\n}}\n",
        list(source_keys.clone()),
        bodies[0],
        bodies[1]
    );
    need(lean.len() <= MAX_OUTPUT, Category::Limit, "render bound")?;
    let render_hash = sha(lean.as_bytes());
    let fields = vec![
        ("parentLoop", "840".to_owned()),
        ("parentPath", quote("body.statements[49].kind.Loop")),
        ("sourceKeys", list(source_keys.clone())),
        ("loop", loop_lean),
        ("suffix", suffix_lean),
        ("advance", bodies[0].clone()),
        ("ownedComposition", bodies[1].clone()),
    ];
    Ok(Projected {
        lean,
        fields,
        evidence: serde_json::json!({"name":name,"parent":caller,"cut_path":"body.statements[49].kind.Loop","loop":loop_body,"suffix":suffix,"advance":functions[&11],"owned_composition":functions[&125],"complete_slice_render_sha256":render_hash}),
    })
}

fn find_mut(value: &mut Value, id: u64) -> Option<&mut Value> {
    match value {
        Value::Object(map) => {
            if map.get("id").and_then(Value::as_u64) == Some(id) && map.contains_key("kind") {
                return Some(value);
            }
            if let Value::Object(map) = value {
                for child in map.values_mut() {
                    if let Some(found) = find_mut(child, id) {
                        return Some(found);
                    }
                }
            }
            None
        }
        Value::Array(values) => values.iter_mut().find_map(|v| find_mut(v, id)),
        _ => None,
    }
}

fn remove_statement(value: &mut Value, id: u64) {
    if let Value::Object(map) = value {
        if let Some(Value::Array(statements)) = map.get_mut("statements") {
            statements.retain(|s| s["id"] != id);
        }
        for child in map.values_mut() {
            remove_statement(child, id);
        }
    } else if let Value::Array(values) = value {
        for child in values {
            remove_statement(child, id);
        }
    }
}

fn insert_before(value: &mut Value, id: u64, statement: &Value) -> bool {
    match value {
        Value::Object(map) => {
            if let Some(Value::Array(statements)) = map.get_mut("statements")
                && let Some(index) = statements.iter().position(|s| s["id"] == id)
            {
                statements.insert(index, statement.clone());
                return true;
            }
            map.values_mut()
                .any(|child| insert_before(child, id, statement))
        }
        Value::Array(values) => values
            .iter_mut()
            .any(|child| insert_before(child, id, statement)),
        _ => false,
    }
}

fn insert_after(value: &mut Value, id: u64, statement: &Value) -> bool {
    match value {
        Value::Object(map) => {
            if let Some(Value::Array(statements)) = map.get_mut("statements")
                && let Some(index) = statements.iter().position(|s| s["id"] == id)
            {
                statements.insert(index + 1, statement.clone());
                return true;
            }
            map.values_mut()
                .any(|child| insert_after(child, id, statement))
        }
        Value::Array(values) => values
            .iter_mut()
            .any(|child| insert_after(child, id, statement)),
        _ => false,
    }
}

fn declared_local(function: &Value, slot: u64) -> Result<Value> {
    let local = array(&function["body"]["Structured"]["locals"]["locals"])?
        .iter()
        .find(|local| local["index"] == slot)
        .ok_or_else(|| error(Category::Unsupported, "late-overwrite local"))?;
    Ok(serde_json::json!({"kind":{"Local":slot},"ty":local["ty"]}))
}

fn new_local(function: &mut Value, slot: u64, ty: Value) -> Result<Value> {
    let locals = function["body"]["Structured"]["locals"]["locals"]
        .as_array_mut()
        .ok_or_else(|| error(Category::Unsupported, "new local list"))?;
    need(
        !locals.iter().any(|local| local["index"] == slot),
        Category::Unsupported,
        "new local collision",
    )?;
    let span = locals
        .first()
        .map(|local| local["span"].clone())
        .unwrap_or(Value::Null);
    locals.push(serde_json::json!({"index":slot,"name":null,"span":span,"ty":ty}));
    declared_local(function, slot)
}

fn selector_mutant(function: &mut Value, call_id: u64, switch_id: u64) -> Result<()> {
    let mut call = find_mut(function, call_id)
        .ok_or_else(|| error(Category::Unsupported, "selector call"))?
        .clone();
    let place = new_local(
        function,
        78,
        call["kind"]["Call"]["call"]["dest"]["ty"].clone(),
    )?;
    call["id"] = 9000.into();
    call["kind"]["Call"]["call"]["dest"] = place.clone();
    call["kind"]["Call"]["on_unwind"]["statements"] = Value::Array(Vec::new());
    need(
        insert_before(function, call_id, &call),
        Category::Unsupported,
        "selector insertion",
    )?;
    find_mut(function, switch_id)
        .ok_or_else(|| error(Category::Unsupported, "selector switch"))?["kind"]["Switch"]["Match"]
        [0] = place;
    Ok(())
}

fn use_local(function: &mut Value, statement_id: u64, mode: &str, slot: u64) -> Result<()> {
    let local = declared_local(function, slot)?;
    find_mut(function, statement_id)
        .ok_or_else(|| error(Category::Unsupported, "use statement"))?["kind"]["Assign"][1]["Use"]
        [0] = serde_json::json!({mode:local});
    Ok(())
}

fn call_local(
    function: &mut Value,
    statement_id: u64,
    argument: usize,
    mode: &str,
    slot: u64,
) -> Result<()> {
    let local = declared_local(function, slot)?;
    find_mut(function, statement_id)
        .ok_or_else(|| error(Category::Unsupported, "call statement"))?["kind"]["Call"]["call"]["args"]
        [argument] = serde_json::json!({mode:local});
    Ok(())
}

fn late_assignment(
    function: &mut Value,
    assignment_id: u64,
    boundary: u64,
    slot: u64,
) -> Result<()> {
    let mut assignment = find_mut(function, assignment_id)
        .ok_or_else(|| error(Category::Unsupported, "late source assignment"))?
        .clone();
    assignment["id"] = 9001.into();
    assignment["kind"]["Assign"][1] =
        serde_json::json!({"Use":[{"Copy":declared_local(function, slot)?},"Yes"]});
    need(
        insert_before(function, boundary, &assignment),
        Category::Unsupported,
        "late assignment insertion",
    )
}

fn late_return_map(
    function: &mut Value,
    assignment_id: u64,
    boundary: u64,
    map_slot: u64,
) -> Result<()> {
    let mut assignment = find_mut(function, assignment_id)
        .ok_or_else(|| error(Category::Unsupported, "late return assignment"))?
        .clone();
    assignment["id"] = 9001.into();
    assignment["kind"]["Assign"][1]["Aggregate"][1][0] =
        serde_json::json!({"Move":declared_local(function, map_slot)?});
    need(
        insert_before(function, boundary, &assignment),
        Category::Unsupported,
        "late return insertion",
    )
}

pub(super) fn mutate(functions: &BTreeMap<u64, Value>, name: &str) -> Result<BTreeMap<u64, Value>> {
    let mut out = functions.clone();
    let id = if name.contains("Owned") || name == "wrongRetainedMap" || name == "projectedOwnedDrop"
    {
        125
    } else if name.contains("Compose")
        || name.contains("Charge")
        || name.starts_with("wrapper")
        || name == "chargeOld"
        || name == "refusalCharges"
    {
        11
    } else {
        0
    };
    let function = out
        .get_mut(&id)
        .ok_or_else(|| error(Category::Unsupported, "mutation function"))?;
    match name {
        "wrongGeneratorArray" => call_local(function, 3226, 1, "Copy", 24)?,
        "wrongAdvanceGenerator" => {
            let place = new_local(function, 78, declared_local(function, 31)?["ty"].clone())?;
            let mut assignment = find_mut(function, 307)
                .ok_or_else(|| error(Category::Unsupported, "generator borrow"))?
                .clone();
            assignment["id"] = 9000.into();
            assignment["kind"]["Assign"][0] = place;
            assignment["kind"]["Assign"][1]["Ref"]["place"] = declared_local(function, 10)?;
            need(
                insert_before(function, 365, &assignment),
                Category::Unsupported,
                "generator insertion",
            )?;
            call_local(function, 365, 0, "Move", 78)?;
        }
        "wrongAdvanceMap" => call_local(function, 365, 1, "Move", 28)?,
        "wrongAdvanceAllowance" => use_local(function, 311, "Copy", 3)?,
        "wrongAdvancePosition" => call_local(function, 365, 3, "Move", 36)?,
        "wrongAdvanceArrow" => call_local(function, 365, 4, "Move", 35)?,
        "wrongAdvanceMode" => call_local(function, 365, 2, "Copy", 34)?,
        "wrongTupleMap" => use_local(function, 372, "Move", 33)?,
        "wrongTupleStatus" => use_local(function, 374, "Copy", 40)?,
        "lateContinueMap" => late_assignment(function, 490, 839, 33)?,
        "lateBreakMap" => late_assignment(function, 490, 778, 33)?,
        "installAfterAdapter" => {
            let assignment = find_mut(function, 490)
                .ok_or_else(|| error(Category::Unsupported, "install"))?
                .clone();
            remove_statement(function, 490);
            need(
                insert_after(function, 595, &assignment),
                Category::Unsupported,
                "late install",
            )?;
        }
        "wrongAdapterSelector" => selector_mutant(function, 595, 781)?,
        "wrongResidual" => use_local(function, 602, "Copy", 42)?,
        "lateContinueAllowance" => late_assignment(function, 786, 839, 3)?,
        "lateBreakAllowance" => late_assignment(function, 786, 778, 3)?,
        "wrongComposeGenerator" => call_local(function, 1066, 0, "Copy", 24)?,
        "wrongComposeMap" => call_local(function, 1066, 1, "Move", 6)?,
        "wrongComposeAllowance" => use_local(function, 1039, "Copy", 4)?,
        "wrongComposeSelector" => selector_mutant(function, 1066, 1199)?,
        "chargeOld" => {
            let place = declared_local(function, 2)?;
            find_mut(function, 1265)
                .ok_or_else(|| error(Category::Unsupported, "terms borrow"))?["kind"]["Assign"]
                [1]["Ref"]["place"] = place;
        }
        "wrongChargeAllowance" => use_local(function, 1296, "Copy", 4)?,
        "wrongChargeSelector" => selector_mutant(function, 1323, 1354)?,
        "wrapperPosition" => use_local(function, 1081, "Copy", 5)?,
        "wrapperArrow" => use_local(function, 1083, "Copy", 4)?,
        "wrapperError" => use_local(function, 1085, "Copy", 28)?,
        "wrongChargeResidual" => use_local(function, 1330, "Copy", 3)?,
        "lateComposeReturn" => late_return_map(function, 1092, 1196, 11)?,
        "lateChargedReturn" => late_return_map(function, 1362, 1428, 2)?,
        "lateChargeOkStatus" | "lateChargeErrStatus" => {
            let original = if name == "lateChargeOkStatus" {
                1331
            } else {
                1348
            };
            let mut assignment = find_mut(function, original)
                .ok_or_else(|| error(Category::Unsupported, "charge status"))?
                .clone();
            assignment["id"] = 9001.into();
            assignment["kind"]["Assign"][1] =
                serde_json::json!({"Use":[{"Copy":declared_local(function, 15)?},"Yes"]});
            need(
                insert_after(function, original, &assignment),
                Category::Unsupported,
                "late charge status",
            )?;
        }
        "refusalCharges" => {
            let mut call = find_mut(function, 1323)
                .ok_or_else(|| error(Category::Unsupported, "refusal charge"))?
                .clone();
            call["id"] = 9002.into();
            call["kind"]["Call"]["on_unwind"]["statements"] = Value::Array(Vec::new());
            need(
                insert_before(function, 1196, &call),
                Category::Unsupported,
                "refusal charge insertion",
            )?;
        }
        "swappedOwnedCompose" => {
            let args =
                find_mut(function, 1534)
                    .ok_or_else(|| error(Category::Unsupported, "owned compose"))?["kind"]["Call"]
                    ["call"]["args"]
                    .as_array_mut()
                    .ok_or_else(|| error(Category::Unsupported, "owned args"))?;
            args.swap(0, 1);
        }
        "wrongOwnedAllowance" => {
            let ty = declared_local(function, 3)?["ty"].clone();
            let place = new_local(function, 78, ty)?;
            let mut assignment = find_mut(function, 1522)
                .ok_or_else(|| error(Category::Unsupported, "owned allowance"))?
                .clone();
            assignment["id"] = 9000.into();
            assignment["kind"]["Assign"][0] = place;
            let input = declared_local(function, 3)?;
            assignment["kind"]["Assign"][1] = serde_json::json!({"BinaryOp":[{"Sub":"Panic"},{"Copy":input.clone()},{"Copy":input}]});
            need(
                insert_before(function, 1534, &assignment),
                Category::Unsupported,
                "owned allowance insertion",
            )?;
            call_local(function, 1534, 2, "Move", 78)?;
        }
        "wrongOwnedSelector" => selector_mutant(function, 1534, 1647)?,
        "wrongRetainedMap" => {
            let place = declared_local(function, 9)?;
            find_mut(function, 1596)
                .ok_or_else(|| error(Category::Unsupported, "retained tuple"))?["kind"]["Assign"]
                [1]["Aggregate"][1][0] = serde_json::json!({"Move":place});
        }
        "lateOwnedOk" => {
            let mut assignment = find_mut(function, 1543)
                .ok_or_else(|| error(Category::Unsupported, "owned Ok"))?
                .clone();
            assignment["id"] = 9001.into();
            assignment["kind"]["Assign"][1]["Aggregate"][1][0] =
                serde_json::json!({"Move":declared_local(function, 2)?});
            need(
                insert_after(function, 1543, &assignment),
                Category::Unsupported,
                "late owned Ok",
            )?;
        }
        "lateOwnedErr" => {
            let mut tuple = find_mut(function, 1596)
                .ok_or_else(|| error(Category::Unsupported, "owned tuple"))?
                .clone();
            let place = new_local(function, 78, tuple["kind"]["Assign"][0]["ty"].clone())?;
            tuple["id"] = 9000.into();
            tuple["kind"]["Assign"][0] = place.clone();
            tuple["kind"]["Assign"][1]["Aggregate"][1][0] =
                serde_json::json!({"Move":declared_local(function, 9)?});
            let mut returned = find_mut(function, 1623)
                .ok_or_else(|| error(Category::Unsupported, "owned Err"))?
                .clone();
            returned["id"] = 9001.into();
            returned["kind"]["Assign"][1]["Aggregate"][1][0] = serde_json::json!({"Move":place});
            need(
                insert_after(function, 1623, &tuple),
                Category::Unsupported,
                "late tuple insertion",
            )?;
            need(
                insert_after(function, 9000, &returned),
                Category::Unsupported,
                "late Err insertion",
            )?;
        }
        "missingSomeArm"
        | "missingAdapterBreakArm"
        | "missingComposeErrArm"
        | "missingChargeOkArm"
        | "missingOwnedErrArm" => {
            let (statement, variant) = match name {
                "missingSomeArm" => (250, 1),
                "missingAdapterBreakArm" => (781, 1),
                "missingComposeErrArm" => (1199, 1),
                "missingChargeOkArm" => (1354, 0),
                _ => (1647, 1),
            };
            find_mut(function, statement).ok_or_else(|| error(Category::Unsupported, "missing arm switch"))?
                ["kind"]["Switch"]["Match"][1].as_array_mut().ok_or_else(|| error(Category::Unsupported, "arm list"))?
                .retain(|arm| arm[0][0] != variant);
        }
        "changedTupleArity" => {
            find_mut(function, 374).ok_or_else(|| error(Category::Unsupported, "tuple arity"))?["kind"]
                ["Assign"][1]["Use"][0]["Copy"]["kind"]["Projection"][1]["Field"][0]["Tuple"] =
                3.into();
        }
        "removedDrop" => remove_statement(function, 489),
        "changedDrop" => {
            let place = declared_local(function, 28)?;
            find_mut(function, 489).ok_or_else(|| error(Category::Unsupported, "drop"))?["kind"]
                ["Drop"]["place"] = place;
        }
        "removedRestoration" => remove_statement(function, 429),
        "changedRestoration" => {
            let place = declared_local(function, 28)?;
            find_mut(function, 429).ok_or_else(|| error(Category::Unsupported, "restoration"))?["kind"]
                ["Assign"][0] = place;
        }
        "projectedOwnedDrop" | "projectedSuffixDrop" => {
            let drop = if id == 125 { 1667 } else { 982 };
            let statement = find_mut(function, drop)
                .ok_or_else(|| error(Category::Unsupported, "projected drop"))?;
            let old = statement["kind"]["Drop"]["place"].clone();
            let region = old["ty"]["Adt"]["generics"]["regions"][0].clone();
            let ty = serde_json::json!({"Ref":[region,{"Adt":{"id":{"Adt":2},"generics":{"regions":[],"types":[],"const_generics":[],"trait_refs":[]}}},"Shared"]});
            statement["kind"]["Drop"]["place"] = serde_json::json!({"kind":{"Projection":[old,{"Field":[{"Adt":[3,null]},0]}]},"ty":ty});
        }
        _ => return Err(error(Category::Unsupported, "unknown mutation")),
    }
    Ok(out)
}

pub(super) const MUTANTS: &[&str] = &[
    "wrongGeneratorArray",
    "wrongAdvanceGenerator",
    "wrongAdvanceMap",
    "wrongAdvanceAllowance",
    "wrongAdvancePosition",
    "wrongAdvanceArrow",
    "wrongAdvanceMode",
    "wrongTupleMap",
    "wrongTupleStatus",
    "lateContinueMap",
    "lateBreakMap",
    "installAfterAdapter",
    "wrongAdapterSelector",
    "wrongResidual",
    "lateContinueAllowance",
    "lateBreakAllowance",
    "wrongComposeGenerator",
    "wrongComposeMap",
    "wrongComposeAllowance",
    "wrongComposeSelector",
    "chargeOld",
    "wrongChargeAllowance",
    "wrongChargeSelector",
    "wrapperPosition",
    "wrapperArrow",
    "wrapperError",
    "wrongChargeResidual",
    "lateComposeReturn",
    "lateChargedReturn",
    "lateChargeOkStatus",
    "lateChargeErrStatus",
    "refusalCharges",
    "swappedOwnedCompose",
    "wrongOwnedAllowance",
    "wrongOwnedSelector",
    "wrongRetainedMap",
    "lateOwnedOk",
    "lateOwnedErr",
    "missingSomeArm",
    "missingAdapterBreakArm",
    "missingComposeErrArm",
    "missingChargeOkArm",
    "missingOwnedErrArm",
    "changedTupleArity",
    "removedDrop",
    "changedDrop",
    "removedRestoration",
    "changedRestoration",
    "projectedOwnedDrop",
    "projectedSuffixDrop",
];

#[cfg(test)]
mod tests;
