use super::plan::{Info, Tree};
use super::*;

pub(super) fn emit(
    plan: &Plan,
    identities: &[String],
    primitives: &[String],
) -> Result<(String, Vec<String>)> {
    let templates: Value = serde_json::from_str(include_str!("../templates.json"))
        .map_err(|e| Error::new(Code::Internal, "templates", e.to_string()))?;
    let mut writer = Ranks {
        plan,
        facts: Vec::new(),
        helpers: Vec::new(),
        byte_defs: Vec::new(),
        lengths: BTreeMap::new(),
        byte_lists: BTreeMap::new(),
        cells: BTreeMap::new(),
        negatives: BTreeMap::new(),
        fields: BTreeMap::new(),
        field_cells: BTreeMap::new(),
    };
    let prelude = noncomputable_template(templates["nodup"].as_str().unwrap_or_default())
        .replace("%EMPTY%", &writer.string_name(""))
        .replace("%OPAQUE%", &writer.string_name("opaque"))
        .replace("%BUILTIN%", &writer.string_name("builtin"));
    writer.kind("identity", &plan.identity, identities)?;
    writer.kind("primitive", &plan.primitive, primitives)?;
    Ok((
        format!(
            "{}{}{}",
            batches(&writer.byte_defs, "\n"),
            batches(&[prelude], ""),
            batches(&writer.helpers, "")
        ),
        writer.facts,
    ))
}
struct Ranks<'a> {
    plan: &'a Plan,
    facts: Vec<String>,
    helpers: Vec<String>,
    byte_defs: Vec<String>,
    lengths: BTreeMap<String, String>,
    byte_lists: BTreeMap<String, String>,
    cells: BTreeMap<String, String>,
    negatives: BTreeMap<String, String>,
    fields: BTreeMap<String, String>,
    field_cells: BTreeMap<String, String>,
}
impl Ranks<'_> {
    fn string_name(&self, text: &str) -> String {
        self.plan
            .strings
            .iter()
            .position(|s| s == text)
            .map_or_else(|| quoted(text), |i| format!("sharedText_{i}"))
    }
    fn theorem(&mut self, label: &str, prop: &str, proof: &str) -> String {
        self.facts
            .push(format!("private theorem {label} : {prop} := {proof}\n"));
        label.to_owned()
    }
    fn length(&mut self, text: &str) -> String {
        if let Some(fact) = self.lengths.get(text) {
            return fact.clone();
        }
        let i = self
            .plan
            .strings
            .iter()
            .position(|s| s == text)
            .expect("selected literal");
        let fact=self.theorem(&format!("literalLength_{i}"),&format!("{}.utf8ByteSize = {}",self.string_name(text),text.len()),&format!("by\n  change (String.ofList characters_{i}).utf8ByteSize = _\n  rw [utf8SizeByFlatMap]\n  rfl"));
        self.lengths.insert(text.to_owned(), fact.clone());
        fact
    }
    fn bytes(&mut self, text: &str) -> String {
        if let Some(fact) = self.byte_lists.get(text) {
            return fact.clone();
        }
        let i = self
            .plan
            .strings
            .iter()
            .position(|s| s == text)
            .expect("selected literal");
        self.byte_defs.push(format!(
            "private noncomputable def bytes_{i} : List UInt8 := {}\n",
            list(text.bytes().map(|b| b.to_string()))
        ));
        let fact=self.theorem(&format!("literalBytes_{i}"),&format!("{}.toByteArray.data.toList = bytes_{i}",self.string_name(text)),&format!("by\n  change (String.ofList characters_{i}).toByteArray.data.toList = _\n  rw [utf8OfList]\n  rfl"));
        self.byte_lists.insert(text.to_owned(), fact.clone());
        fact
    }
    fn cell(&mut self, text: &str, offset: isize) -> Result<String> {
        let key = canonical(&json!([text, offset]))?;
        if let Some(fact) = self.cells.get(&key) {
            return Ok(fact.clone());
        }
        let label = format!("literalCell_{}", self.cells.len());
        let (prop, proof) = if offset == -1 {
            let proof = format!("congrArg some {}", self.length(text));
            (
                format!(
                    "(some {}.utf8ByteSize : Option Nat) = some {}",
                    self.string_name(text),
                    text.len()
                ),
                proof,
            )
        } else {
            let fact = self.bytes(text);
            (
                format!(
                    "{}.toByteArray.data.toList[{offset}]?.map UInt8.toNat = some {}",
                    self.string_name(text),
                    text.as_bytes()[offset as usize]
                ),
                format!("by\n  rw [{fact}]\n  rfl"),
            )
        };
        let fact = self.theorem(&label, &prop, &proof);
        self.cells.insert(key, fact.clone());
        Ok(fact)
    }
    fn negative(&mut self, value: usize, other: usize) -> Result<String> {
        let key = canonical(&json!([value, other]))?;
        if let Some(fact) = self.negatives.get(&key) {
            return Ok(fact.clone());
        }
        let label = format!("smallDifferent_{}", self.negatives.len());
        let fact = self.theorem(
            &label,
            &format!("(some {value} : Option Nat) ≠ some {other}"),
            "optionDifferent rfl",
        );
        self.negatives.insert(key, fact.clone());
        Ok(fact)
    }
    fn kind(&mut self, kind: &str, info: &Info, objects: &[String]) -> Result<()> {
        let ty = if kind == "identity" {
            "CallableIdentity"
        } else {
            "PrimitiveIdentity"
        };
        for tree in info.nodes.iter().rev() {
            if let Tree::Branch { branches, node, .. } = tree {
                let mut expression = "0".to_owned();
                for (value, child) in branches.iter().rev() {
                    expression = format!(
                        "if {} = some {value} then {} else ({expression})",
                        coordinate(kind, tree, "value"),
                        node_expression(kind, child, "value")
                    );
                }
                self.helpers.push(format!(
                    "private noncomputable def {kind}RankNode_{node} (value : {ty}) : Nat := {expression}\n"
                ));
            }
        }
        let constant = info
            .tree
            .as_ref()
            .is_none_or(|t| matches!(t, Tree::Leaf { .. }));
        let binder = if constant { "_value" } else { "value" };
        let root = if constant {
            "0".to_owned()
        } else {
            node_expression(kind, info.tree.as_ref().expect("rank tree"), "value")
        };
        self.helpers.push(format!(
            "private noncomputable def {kind}Rank ({binder} : {ty}) : Nat := {root}\n"
        ));
        let mut known = BTreeMap::new();
        for index in &info.order {
            let object = &objects[*index];
            let rank = info.ranks[index];
            let mut child_proof = "rfl".to_owned();
            for step in info.paths[index].iter().rev() {
                let column = step.field;
                let offset = step.offset;
                let tree = &info.nodes[step.node];
                let text = info.records[*index]
                    .get(column)
                    .map(String::as_str)
                    .unwrap_or_default();
                let fkey = canonical(&json!([kind, index, column]))?;
                if !self.fields.contains_key(&fkey) {
                    let fact = self.theorem(
                        &format!("{kind}ExactField_{index}_{column}"),
                        &format!(
                            "{} = {}",
                            getter(kind, column, object),
                            self.string_name(text)
                        ),
                        "by rfl",
                    );
                    self.fields.insert(fkey.clone(), fact);
                }
                let ckey = canonical(&json!([kind, index, column, offset]))?;
                if !self.field_cells.contains_key(&ckey) {
                    let cell = self.cell(text, offset)?;
                    let proof = format!("by\n  rw [{}]\n  exact {cell}", self.fields[&fkey]);
                    let fact = self.theorem(
                        &format!("{kind}ExactCell_{index}_{column}_{}", offset + 1),
                        &format!("{} = some {}", coordinate(kind, tree, object), step.value),
                        &proof,
                    );
                    self.field_cells.insert(ckey.clone(), fact);
                }
                let mut term = format!(
                    "(Eq.trans (if_pos {}) {child_proof})",
                    self.field_cells[&ckey]
                );
                if let Tree::Branch { branches, .. } = tree {
                    for (prior, _) in branches[..step.branch].iter().rev() {
                        let negative = self.negative(step.value, *prior)?;
                        term = format!(
                            "(Eq.trans (if_neg (coordinateDifferent {} {negative})) {term})",
                            self.field_cells[&ckey]
                        );
                    }
                }
                child_proof = self.theorem(
                    &format!("{kind}Known_{}_{index}", step.node),
                    &format!("{} = {rank}", node_expression(kind, tree, object)),
                    &term,
                );
            }
            let fact = self.theorem(
                &format!("{kind}RankKnown_{index}"),
                &format!("{kind}Rank {object} = {rank}"),
                &child_proof,
            );
            known.insert(*index, fact);
        }
        let getter = if kind == "identity" {
            "Callable.identity"
        } else {
            "PrimitiveContract.key"
        };
        let table = if kind == "identity" {
            "presented.callables"
        } else {
            "primitives.contracts"
        };
        let numbers = list(info.order.iter().map(|i| info.ranks[i].to_string()));
        let mut term = "rfl".to_owned();
        for index in info.order.iter().rev() {
            term = format!("(congrCons {} {term})", known[index]);
        }
        self.theorem(
            &format!("{kind}Observed"),
            &format!("(({table}.map {getter}).map {kind}Rank) = {numbers}"),
            &term,
        );
        let mut increasing = if info.order.is_empty() {
            "(List.Pairwise.nil)"
        } else {
            "(List.pairwise_singleton _ _)"
        }
        .to_owned();
        for i in (0..info.order.len().saturating_sub(1)).rev() {
            increasing = format!("(increasing_cons (Nat.lt_succ_self {i}) {increasing})");
        }
        self.theorem(
            &format!("{kind}Increasing"),
            &format!("({numbers} : List Nat).Pairwise (· < ·)"),
            &increasing,
        );
        self.theorem(&format!("{kind}Distinct"),&format!("({table}.map {getter}).Nodup"),&format!("by\n  apply nodup_of_observations {kind}Rank\n  rw [{kind}Observed]\n  exact List.Pairwise.imp Nat.ne_of_lt {kind}Increasing"));
        Ok(())
    }
}
fn getter(kind: &str, column: usize, object: &str) -> String {
    if kind == "primitive" {
        if column == 0 {
            format!("primitiveFamily {object}")
        } else {
            format!("primitiveField {object} {}", column - 1)
        }
    } else {
        format!("identityField {object} {column}")
    }
}
fn coordinate(kind: &str, tree: &Tree, object: &str) -> String {
    let Tree::Branch { field, offset, .. } = tree else {
        unreachable!("branch coordinate")
    };
    let text = getter(kind, *field, object);
    if *offset == -1 {
        format!("(some ({text}).utf8ByteSize : Option Nat)")
    } else {
        format!("({text}).toByteArray.data.toList[{offset}]?.map UInt8.toNat")
    }
}
fn node_expression(kind: &str, tree: &Tree, object: &str) -> String {
    match tree {
        Tree::Leaf { rank, .. } => rank.to_string(),
        Tree::Branch { node, .. } => format!("{kind}RankNode_{node} {object}"),
    }
}
