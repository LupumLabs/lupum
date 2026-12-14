use super::helpers::{array, canonical, variant, without};
use super::*;
use crate::proof_tooling::{ErrorCode as Code, MAX_OUTPUT, sha256};
use serde_json::{Value, json};
use std::collections::BTreeMap;

mod plan;
mod proofs;
mod rank;
use plan::{Plan, identity_fields};
#[cfg(test)]
mod tests;

/// Emits a certificate identifying the native Rust producer.
pub fn emit_lean(projection: &Projection) -> Result<String> {
    emit_lean_with_options(
        projection,
        "Intuitif.OperationalCapture",
        "Horatio proof-tooling intuitif operational",
    )
}

/// Emits a certificate with explicit namespace and honest producer label.
pub fn emit_lean_with_options(
    projection: &Projection,
    namespace: &str,
    producer_label: &str,
) -> Result<String> {
    helpers::need(
        regex::Regex::new(r"^[A-Za-z_][A-Za-z_0-9.]*$")
            .expect("namespace expression")
            .is_match(namespace),
        Code::OutputNamespace,
        "emitter",
        namespace,
    )?;
    let value = serde_json::to_value(projection)
        .map_err(|e| Error::new(Code::MalformedSyntax, "emitter", e.to_string()))?;
    Emitter::new(&value)?.render(namespace, producer_label)
}

fn list(items: impl IntoIterator<Item = String>) -> String {
    format!("[{}]", items.into_iter().collect::<Vec<_>>().join(", "))
}
fn batches(commands: &[String], separator: &str) -> String {
    let mut out = String::new();
    for (index, command) in commands.iter().enumerate() {
        if index % 64 == 0 {
            out.push_str("operational_batch {\n");
        }
        out.push_str(command);
        if index % 64 == 63 || index + 1 == commands.len() {
            out.push_str("\n}\n");
        }
        if index + 1 < commands.len() {
            out.push_str(separator);
        }
    }
    out
}
fn quoted(text: &str) -> String {
    serde_json::to_string(text).expect("valid Unicode string")
}
fn lean_char(character: char) -> String {
    if !(' '..'\u{7f}').contains(&character) {
        format!("Char.ofNat {}", character as u32)
    } else {
        format!(
            "'{}'",
            character
                .to_string()
                .replace('\\', "\\\\")
                .replace('\'', "\\'")
        )
    }
}

#[derive(Clone, Copy)]
struct PayloadRef(usize);

#[derive(Clone)]
enum CodePart {
    Text(String),
    Payload(PayloadRef),
}

/// Deferred payload references occupy owned positions, never caller text.
#[derive(Clone, Default)]
struct LeanCode(Vec<CodePart>);

impl LeanCode {
    fn push(&mut self, part: impl Into<Self>) {
        self.0.extend(part.into().0);
    }

    fn push_str(&mut self, text: &str) {
        self.push(text);
    }

    fn render(self, payloads: &[String]) -> Result<String> {
        let mut output = String::new();
        for part in self.0 {
            let text = match &part {
                CodePart::Text(text) => text,
                CodePart::Payload(PayloadRef(index)) => payloads.get(*index).ok_or_else(|| {
                    Error::new(Code::Internal, "emitter", "unallocated payload reference")
                })?,
            };
            helpers::need(
                output
                    .len()
                    .checked_add(text.len())
                    .is_some_and(|n| n <= MAX_OUTPUT),
                Code::ResourceLimit,
                "emitter",
                "Lean artifact exceeds output byte bound",
            )?;
            output.push_str(text);
        }
        Ok(output)
    }
}

impl From<String> for LeanCode {
    fn from(text: String) -> Self {
        Self(vec![CodePart::Text(text)])
    }
}
impl From<&str> for LeanCode {
    fn from(text: &str) -> Self {
        text.to_owned().into()
    }
}
impl From<PayloadRef> for LeanCode {
    fn from(payload: PayloadRef) -> Self {
        Self(vec![CodePart::Payload(payload)])
    }
}

macro_rules! code {
    ($($part:expr),* $(,)?) => {{
        let mut code = LeanCode::default();
        $(code.push($part);)*
        code
    }};
}

fn code_list<T: Into<LeanCode>>(items: impl IntoIterator<Item = T>) -> LeanCode {
    let mut code = code!("[");
    for (index, item) in items.into_iter().enumerate() {
        if index != 0 {
            code.push(", ");
        }
        code.push(item);
    }
    code.push("]");
    code
}

fn code_batches(commands: &[LeanCode], separator: &str) -> LeanCode {
    let mut out = LeanCode::default();
    for (index, command) in commands.iter().enumerate() {
        if index % 64 == 0 {
            out.push("operational_batch {\n");
        }
        out.push(command.clone());
        if index % 64 == 63 || index + 1 == commands.len() {
            out.push("\n}\n");
        }
        if index + 1 < commands.len() {
            out.push(separator);
        }
    }
    out
}

struct Emitter<'a> {
    projection: &'a Value,
    plan: Plan,
    definitions: Vec<LeanCode>,
    identities: BTreeMap<String, String>,
    primitives: BTreeMap<String, String>,
    payloads: Vec<(String, usize)>,
    payload_indices: BTreeMap<String, usize>,
    sites: BTreeMap<String, String>,
    operations: BTreeMap<String, String>,
    statements: BTreeMap<String, String>,
    proofs: Vec<String>,
    site_facts: BTreeMap<String, (String, String)>,
    operation_facts: BTreeMap<String, (String, String)>,
    good_facts: BTreeMap<String, (String, String)>,
    not_service: BTreeMap<String, String>,
    primitive_bounds: BTreeMap<String, String>,
    statement_bounds: BTreeMap<String, (String, String)>,
    contract_keys: BTreeMap<String, usize>,
}

impl<'a> Emitter<'a> {
    fn new(projection: &'a Value) -> Result<Self> {
        Ok(Self {
            projection,
            plan: Plan::new(projection)?,
            definitions: Vec::new(),
            identities: BTreeMap::new(),
            primitives: BTreeMap::new(),
            payloads: Vec::new(),
            payload_indices: BTreeMap::new(),
            sites: BTreeMap::new(),
            operations: BTreeMap::new(),
            statements: BTreeMap::new(),
            proofs: Vec::new(),
            site_facts: BTreeMap::new(),
            operation_facts: BTreeMap::new(),
            good_facts: BTreeMap::new(),
            not_service: BTreeMap::new(),
            primitive_bounds: BTreeMap::new(),
            statement_bounds: BTreeMap::new(),
            contract_keys: BTreeMap::new(),
        })
    }
    fn string_name(&self, text: &str) -> String {
        self.plan
            .strings
            .iter()
            .position(|s| s == text)
            .map_or_else(|| quoted(text), |i| format!("sharedText_{i}"))
    }
    fn payload(&mut self, value: &Value) -> Result<PayloadRef> {
        let serialized = canonical(value)?;
        let index = if let Some(index) = self.payload_indices.get(&serialized) {
            *index
        } else {
            let index = self.payloads.len();
            self.payload_indices.insert(serialized.clone(), index);
            self.payloads.push((serialized, 0));
            index
        };
        self.payloads[index].1 = self.payloads[index].1.checked_add(1).ok_or_else(|| {
            Error::new(
                Code::ResourceLimit,
                "emitter",
                "payload use count exceeds usize",
            )
        })?;
        Ok(PayloadRef(index))
    }
    fn signature(&mut self, value: &Value) -> Result<LeanCode> {
        let mut inputs = Vec::new();
        for value in array(&value["inputs"], None, "emitter")? {
            inputs.push(self.payload(value)?);
        }
        Ok(code!(
            "{ inputs := ",
            code_list(inputs),
            ", output := ",
            self.payload(&value["output"])?,
            " }"
        ))
    }
    fn identity(&mut self, value: &Value) -> Result<String> {
        let key = canonical(value)?;
        if let Some(id) = self.identities.get(&key) {
            return Ok(id.clone());
        }
        let id = format!("identity_{}", self.identities.len());
        self.identities.insert(key, id.clone());
        let name = self.string_name(value["name"].as_str().unwrap_or_default());
        let provenance = self.payload(&value["provenance"])?;
        let signature = self.signature(&value["signature"])?;
        let args = self.payload(&value["genericArgs"])?;
        let bindings = self.payload(&value["traitBindings"])?;
        self.definitions.push(code!(
            format!("private noncomputable def {id} : CallableIdentity := {{ name := {name}, provenance := "),
            provenance,
            ", signature := ",
            signature,
            ", genericArgs := ",
            args,
            ", traitBindings := ",
            bindings,
            " }\n"
        ));
        Ok(id)
    }
    fn primitive(&mut self, value: &Value) -> Result<String> {
        let key = canonical(value)?;
        if let Some(id) = self.primitives.get(&key) {
            return Ok(id.clone());
        }
        let id = format!("primitive_{}", self.primitives.len());
        self.primitives.insert(key, id.clone());
        let code = if let Some(identity) = value.get("opaque") {
            code!(format!(".opaque {}", self.identity(identity)?))
        } else {
            let v = &value["builtin"];
            let name = self.string_name(v["name"].as_str().unwrap_or_default());
            let signature = self.signature(&v["signature"])?;
            let args = self.payload(&v["instantiation"])?;
            code!(format!(".builtin {name} ("), signature, ") ", args)
        };
        self.definitions.push(code!(
            format!("private noncomputable def {id} : PrimitiveIdentity := "),
            code,
            "\n"
        ));
        Ok(id)
    }
    fn operand(&mut self, value: &Value) -> Result<LeanCode> {
        Ok(code!(
            "{ ty := ",
            self.payload(&value["ty"])?,
            ", payload := ",
            self.payload(&value["payload"])?,
            " }"
        ))
    }
    fn site(&mut self, value: &Value) -> Result<String> {
        let key = canonical(value)?;
        if let Some(id) = self.sites.get(&key) {
            return Ok(id.clone());
        }
        let id = format!("site_{}", self.sites.len());
        self.sites.insert(key, id.clone());
        let expected = self.identity(&value["expected"])?;
        let mut args = Vec::new();
        for arg in array(&value["arguments"], None, "emitter")? {
            args.push(self.operand(arg)?);
        }
        let destination = self.operand(&value["destination"])?;
        let payload = self.payload(&value["payload"])?;
        self.definitions.push(code!(format!("private noncomputable def {id} : CallSite := {{ target := {}, expected := {expected}, arguments := ",value["target"]),code_list(args),", destination := ",destination,", payload := ",payload," }\n"));
        Ok(id)
    }
    fn statement(&mut self, value: &Value) -> Result<String> {
        let key = canonical(value)?;
        if let Some(id) = self.statements.get(&key) {
            return Ok(id.clone());
        }
        let id = format!("statement_{}", self.statements.len());
        self.statements.insert(key, id.clone());
        let (tag, v) = variant(value, "emitter")?;
        let code = match tag {
            "block" | "switch" => {
                let mut children = Vec::new();
                for child in array(
                    &v[if tag == "block" {
                        "statements"
                    } else {
                        "branches"
                    }],
                    None,
                    "emitter",
                )? {
                    children.push(self.statement(child)?);
                }
                code!(
                    format!("(.{tag} "),
                    list(children),
                    " ",
                    self.payload(&v["payload"])?,
                    ")"
                )
            }
            "loop" => code!(
                "(.loop ",
                self.statement(&v["body"])?,
                " ",
                self.payload(&v["payload"])?,
                ")"
            ),
            "call" => code!(format!(
                "(.call {} {})",
                self.site(&v["site"])?,
                self.statement(&v["onUnwind"])?
            )),
            "atom" => {
                let key = canonical(v)?;
                let op = if let Some(id) = self.operations.get(&key) {
                    id.clone()
                } else {
                    let op = format!("operation_{}", self.operations.len());
                    self.operations.insert(key, op.clone());
                    let primitive = self.primitive(&v["primitive"])?;
                    let mut args = Vec::new();
                    for arg in array(&v["arguments"], None, "emitter")? {
                        args.push(self.operand(arg)?);
                    }
                    let destination = self.operand(&v["destination"])?;
                    let payload = self.payload(&v["payload"])?;
                    self.definitions.push(code!(format!("private noncomputable def {op} : Operation := {{ primitive := {primitive}, arguments := "),code_list(args),", destination := ",destination,", payload := ",payload," }\n"));
                    op
                };
                code!(format!("(.atom {op})"))
            }
            "break" | "continue" => {
                code!(
                    format!("(.{tag} {} ", v["depth"]),
                    self.payload(&v["payload"])?,
                    ")"
                )
            }
            "exit" => code!(
                format!("(.exit .{} ", v["kind"].as_str().unwrap_or_default(),),
                self.payload(&v["payload"])?,
                ")"
            ),
            _ => return Err(Error::new(Code::OutputStatement, "emitter", tag)),
        };
        self.definitions.push(code!(
            format!("private noncomputable def {id} : Statement := "),
            code,
            "\n"
        ));
        Ok(id)
    }
    fn theorem(&mut self, label: &str, prop: &str, proof: &str) -> String {
        self.proofs
            .push(format!("\nprivate theorem {label} : {prop} := {proof}\n"));
        label.to_owned()
    }
    fn render(mut self, namespace: &str, producer_label: &str) -> Result<String> {
        let p = self.projection;
        let mut callables = Vec::new();
        for callable in array(&p["callables"], None, "emitter")? {
            let i = &callable["instance"];
            let body = &callable["body"];
            let code = if body.get("structured").is_some() {
                format!(".structured {}", self.statement(&body["structured"])?)
            } else {
                format!(".opaque {}", self.primitive(&body["opaque"])?)
            };
            self.definitions
                .push(format!("private noncomputable def body_{i} : Body := {code}\n").into());
            let identity = self.identity(&callable["identity"])?;
            self.definitions.push(format!("private noncomputable def callable_{i} : Callable := {{ instanceId := {i}, declaration := {}, identity := {identity}, body := body_{i} }}\n",callable["declaration"]).into());
            callables.push(format!("callable_{i}"));
        }
        let mut contracts = Vec::new();
        for (i, contract) in array(&p["contracts"], None, "emitter")?.iter().enumerate() {
            self.contract_keys.insert(canonical(&contract["key"])?, i);
            let primitive = self.primitive(&contract["key"])?;
            let mut direct = Vec::new();
            for value in array(&contract["directEntries"], None, "emitter")? {
                direct.push(self.identity(value)?);
            }
            let mut callbacks = Vec::new();
            for value in array(&contract["callbacks"], None, "emitter")? {
                callbacks.push(self.site(value)?);
            }
            self.definitions.push(format!("private noncomputable def contract_{i} : PrimitiveContract := {{ key := {primitive}, directEntries := {}, callbacks := {} }}\n",list(direct),list(callbacks)).into());
            contracts.push(format!("contract_{i}"));
        }
        callables = self
            .plan
            .identity
            .order
            .iter()
            .map(|i| callables[*i].clone())
            .collect();
        contracts = self
            .plan
            .primitive
            .order
            .iter()
            .map(|i| contracts[*i].clone())
            .collect();
        let scope = &p["scope"];
        let root = &scope["root"];
        let root_identity = self.identity(&scope["rootIdentity"])?;
        let service = self.identity(&scope["service"])?;
        let scope_code = format!(
            "{{ root := {root}, rootIdentity := {root_identity}, phase := .{}, service := {service} }}",
            scope["phase"].as_str().unwrap_or_default()
        );
        let mut entries = Vec::new();
        for value in array(&p["summary"], None, "emitter")? {
            let i = &value["instance"];
            self.definitions.push(format!("private noncomputable def entry_{i} : SummaryEntry := {{ instanceId := {i}, phase := .{}, mayEnter := {} }}\n",value["phase"].as_str().unwrap_or_default(),value["mayEnter"]).into());
            entries.push(format!("entry_{i}"));
        }
        let mut manifest = without(
            &p["manifest"],
            &[
                "captureSha256",
                "serviceCaptureSha256",
                "inputManifestSha256",
            ],
        );
        manifest["canonicalProjectionSha256"]=json!(sha256(canonical(&json!({"callables":p["callables"],"contracts":p["contracts"],"scope":scope,"source":p["source"]}))?.as_bytes()));
        manifest["carrierOrdering"] = json!(
            "consecutive kernel-proved finite length/byte ranks; original instance IDs retained"
        );
        manifest["pathNormalization"] = json!([
            "options.dest_file/dest_dir cleared",
            "rustc -Zdump-mir-dir output path replaced",
            "source item paths use repository suffix"
        ]);
        let manifest_code = self.payload(&manifest)?;
        let source_code = self.payload(&p["source"])?;
        let mut output = LeanCode::default();
        // Definitions are allocated by source encounter order before proofs.
        output.push(code_batches(&self.definitions, "\n"));
        output.push(code!(format!("\nprivate noncomputable def captureScope : Scope := {scope_code}\n\n/-- Canonical source/instance binding; raw capture hashes remain in the run receipt. -/\nnoncomputable def manifest : Payload := "), manifest_code, format!("\n\nnoncomputable def presented : PresentedLLBC := {{ scope := captureScope, callables := {}, source := ", list(callables.clone())), source_code, format!(" }}\n\nnoncomputable def primitives : PrimitiveRegistry := {{ contracts := {} }}\n\nnoncomputable def certificate : SummaryCertificate := {{ scope := captureScope, entries := {} }}\n",list(contracts.clone()),list(entries.clone()))));
        let objects_identity = array(&p["callables"], None, "emitter")?
            .iter()
            .map(|c| canonical(&c["identity"]).map(|key| self.identities[&key].clone()))
            .collect::<Result<Vec<_>>>()?;
        let objects_primitive = array(&p["contracts"], None, "emitter")?
            .iter()
            .map(|c| canonical(&c["key"]).map(|key| self.primitives[&key].clone()))
            .collect::<Result<Vec<_>>>()?;
        let (rank_helpers, rank_facts) =
            rank::emit(&self.plan, &objects_identity, &objects_primitive)?;
        output.push_str(&rank_helpers);
        let templates: Value = serde_json::from_str(include_str!("templates.json"))
            .map_err(|e| Error::new(Code::Internal, "templates", e.to_string()))?;
        output.push_str(&batches(
            &[templates["proof"].as_str().unwrap_or_default().to_owned()],
            "",
        ));
        self.emit_proofs(&callables, &contracts, &entries, rank_facts)?;
        output.push_str(&batches(&self.proofs, "\n"));
        output.push_str("\n/-- Kernel checks every local constraint and complete presented dependency. -/\ntheorem certificateAccepted : (check presented primitives certificate).isOk = true := by\n  simp only [check, dif_pos scopeBinding, dif_pos callableTable, dif_pos primitiveRegistry,\n    dif_pos structuredBody, dif_pos summaryBinding, dif_pos postFixedInvariant]\n  rfl\n");
        let root_index = root.as_u64().unwrap_or_default() as usize;
        output.push_str(&format!("\n/-- False excludes entry; true is only a conservative may-enter bound. -/\ntheorem rootSummary : summary certificate presented.scope.root = {} := summary_{root}\n",p["summary"][root_index]["mayEnter"]));
        for name in [
            "manifest",
            "presented",
            "primitives",
            "certificate",
            "certificateAccepted",
            "rootSummary",
        ] {
            let ax = if name == "certificateAccepted" {
                "depends on axioms: [propext, Quot.sound]"
            } else {
                "does not depend on any axioms"
            };
            output.push_str(&format!("\n/-- info: '{namespace}.{name}' {ax} -/\n#guard_msgs in\n#print axioms {namespace}.{name}\n"));
        }
        output.push_str(&format!("\nend {namespace}\n"));
        let mut shared_payloads = Vec::new();
        let mut replacements = Vec::new();
        for (id, (serialized, count)) in self.payloads.iter().enumerate() {
            let expression = format!("(.string {})", self.string_name(serialized));
            let term = if *count >= 3 && serialized.chars().count() >= 128 {
                let name = format!("payload_{id}");
                shared_payloads.push(format!(
                    "private noncomputable def {name} : Payload := {expression}\n"
                ));
                name
            } else {
                expression
            };
            replacements.push(term);
        }
        let body = output.render(&replacements)?;
        let mut shared_texts = Vec::new();
        for (index, text) in self.plan.strings.iter().enumerate() {
            shared_texts.push(format!(
                "private noncomputable def characters_{index} : List Char := {}\n",
                list(text.chars().map(lean_char))
            ));
            shared_texts.push(format!(
                "private noncomputable def sharedText_{index} : String := String.ofList characters_{index}\n"
            ));
        }
        shared_texts.extend(shared_payloads);
        let mut output = format!(
            "-- Generated by {producer_label} from strictly decoded ordinary LLBC.\n-- Hashes bind identity. DecodeAdequate, PrefixEntryCoverage and PrimitiveAdequacy remain premises.\nimport Minerva.Verification.Intuitif.OperationalCore\n\nopen Minerva.Verification.Intuitif.OperationalCore\nset_option Elab.async false\nset_option maxRecDepth 32768\nset_option maxHeartbeats 4000000\n\nnamespace {namespace}\n\n"
        );
        output.push_str(templates["macro"].as_str().unwrap_or_default());
        output.push_str(&batches(&shared_texts, "\n"));
        output.push_str(&body);
        helpers::need(
            output.len() <= MAX_OUTPUT,
            Code::ResourceLimit,
            "emitter",
            "Lean artifact exceeds output byte bound",
        )?;
        Ok(output)
    }
}

// Only fixed owned template syntax enters here, before any data substitution.
fn noncomputable_template(source: &str) -> String {
    let mut result = String::with_capacity(source.len());
    let mut copied = 0;
    for start in helpers::ecma_line_starts(source) {
        let (prefix, replacement) = if source[start..].starts_with("private def ") {
            ("private def ", "private noncomputable def ")
        } else if source[start..].starts_with("def ") {
            ("def ", "noncomputable def ")
        } else {
            continue;
        };
        result.push_str(&source[copied..start]);
        result.push_str(replacement);
        copied = start + prefix.len();
    }
    result.push_str(&source[copied..]);
    result
}
