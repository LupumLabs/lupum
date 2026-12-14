use super::helpers::{array, ecma_line_starts, exact, name};
use super::*;
use crate::proof_tooling::{ErrorCode, JsonFormat, MAX_BYTES, encode_json, sha256};
use regex::Regex;
use serde_json::{Value, json};
use std::collections::BTreeMap;
#[cfg(test)]
mod tests;

/// Retained source bytes and path contacts supplied by the external boundary.
pub struct PreparationInputs<'a> {
    /// Canonical absolute repository directory.
    pub repository_root: &'a str,
    /// Exhaustive frozen input census, keyed by canonical repository paths.
    pub source_files: &'a BTreeMap<String, Vec<u8>>,
    /// Captured/generated source spellings resolved and admitted externally.
    pub source_resolutions: &'a BTreeMap<String, String>,
    /// Exact capture root/discriminant/body contract.
    pub contract: &'a Value,
    /// Exact generated and LLBC declaration inventory.
    pub inventory: &'a Value,
    /// Canonical provider type source bytes.
    pub canonical_types: &'a str,
    /// Canonical provider function source bytes.
    pub canonical_functions: &'a str,
}

/// Concrete source contacts checked against the capture and frozen sources.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CaptureCheck {
    /// Complete concrete declaration contacts in capture encounter order.
    pub contacts: Vec<Value>,
}

/// Hashes the supplied exhaustive retained source census.
pub fn freeze_inputs(source_files: &BTreeMap<String, Vec<u8>>) -> Value {
    json!({"schema":1,"sha256":source_files.iter().map(|(name,bytes)| (name.clone(),json!(sha256(bytes)))).collect::<serde_json::Map<_,_>>()})
}

/// Requires the complete initial manifest to equal the supplied current census.
pub fn check_inputs(initial: &Value, source_files: &BTreeMap<String, Vec<u8>>) -> Result<()> {
    helpers::need(
        *initial == freeze_inputs(source_files),
        ErrorCode::SourceManifest,
        "inputs",
        "capture inputs changed from the initial manifest",
    )
}

/// Checks selected source bodies, inventory and actual embedded source bytes.
pub fn check_capture(
    document: &Value,
    initial: &Value,
    inputs: &PreparationInputs<'_>,
) -> Result<CaptureCheck> {
    require(
        document["has_errors"] == false,
        "Charon capture reports errors",
    )?;
    let translated = &document["translated"];
    require(
        translated["crate_name"] == "intuitif_capture"
            && translated["ordered_decls"]
                .as_array()
                .is_some_and(|v| !v.is_empty()),
        "wrong or empty selected capture",
    )?;
    let mut files = BTreeMap::new();
    for file in array(&translated["files"], None, "capture files")?
        .iter()
        .filter(|v| !v.is_null())
    {
        require(
            file["contents"].is_null() || file["contents"].is_string(),
            "captured file contents must be null or text",
        )?;
        files.insert(file["id"].to_string(), file);
    }
    let mut contacts = Vec::new();
    let mut names = Vec::new();
    for kind in [
        "type_decls",
        "fun_decls",
        "global_decls",
        "trait_decls",
        "trait_impls",
    ] {
        let rows = array(&translated[kind], None, "capture declarations")?;
        let mut seen = std::collections::BTreeSet::new();
        for row in rows.iter().filter(|v| !v.is_null()) {
            require(
                seen.insert(row["def_id"].to_string()),
                "duplicate Charon declaration ID",
            )?;
            let meta = &row["item_meta"];
            let label = name(meta);
            names.push(format!("{kind}:{label}"));
            if !["intuit::", "intuitif::", "intuitif_capture::"]
                .iter()
                .any(|prefix| label.starts_with(prefix))
            {
                require(
                    label.starts_with("core::"),
                    &format!("unexpected foreign operation: {label}"),
                )?;
                continue;
            }
            require(
                meta["opacity"] == "Transparent",
                &format!("opaque selected source declaration: {label}"),
            )?;
            if kind == "fun_decls" {
                require(
                    row["body"].get("Structured").is_some(),
                    &format!("missing concrete selected body: {label}"),
                )?;
            }
            let span = &meta["span"]["data"];
            let file = files
                .get(&span["file_id"].to_string())
                .ok_or_else(|| refusal("selected source has no local file"))?;
            require(
                exact(&file["name"], &["Local"]) && file["name"]["Local"].is_string(),
                "selected source has no local file",
            )?;
            let relative = source_path(file["name"]["Local"].as_str().unwrap_or_default(), inputs)?;
            let hash = initial["sha256"]
                .get(&relative)
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    refusal(format!(
                        "selected source is absent from initial manifest: {relative}"
                    ))
                })?;
            require(
                file["contents"].is_null()
                    || file["contents"]
                        .as_str()
                        .is_some_and(|v| sha256(v.as_bytes()) == hash),
                &format!("Charon file contents differ from initial manifest: {relative}"),
            )?;
            contacts.push(json!({"kind":kind,"name":label,"source":relative,"source_sha256":hash,"span":span,"concrete":true}));
        }
    }
    require(
        counts(&names) == counts(&strings(&inputs.inventory["llbc_declarations"])?),
        "Charon selected-declaration inventory differs",
    )?;
    let actual = counts(&names);
    for required in strings(&inputs.contract["requiredBodies"])? {
        require(
            actual.contains_key(&format!("fun_decls:{required}")),
            &format!("missing concrete implementation body: {required}"),
        )?;
    }
    for root in strings(&inputs.contract["roots"])? {
        require(
            actual.get(&format!("fun_decls:intuitif_capture::{root}")) == Some(&1),
            &format!("missing selected caller root: {root}"),
        )?;
    }
    Ok(CaptureCheck { contacts })
}

/// Produces the six preparation artifacts from retained actual raw outputs.
pub fn prepare(
    raw_types: &str,
    raw_funs: &str,
    document: &Value,
    initial: &Value,
    inputs: &PreparationInputs<'_>,
) -> Result<BTreeMap<String, String>> {
    let capture = check_capture(document, initial, inputs)?;
    let transformed = transform(raw_types, raw_funs, initial, inputs)?;
    let mut artifacts = transformed.artifacts;
    let provider = "proofs/MinervaExtract/Desc/Discriminant.lean";
    let discriminants = strings(&inputs.contract["qualifiedDiscriminants"])?;
    let inventory = json!({
        "schema":1,"root_crate":"intuitif_capture","roots":inputs.contract["roots"],
        "captured_types":transformed.type_names,"captured_functions":transformed.function_names,
        "prepared_types":transformed.type_names.iter().filter(|name| !transformed.shared_types.contains(name)).collect::<Vec<_>>(),
        "prepared_functions":transformed.function_names.iter().filter(|name| !transformed.shared_functions.contains(name)).collect::<Vec<_>>(),
        "checked_provider_declarations":transformed.identities,
        "qualified_discriminant_provider":{"source":provider,"source_sha256":initial["sha256"][provider],"relationship":"pinned reader/body unchanged; anonymous instance qualified under complete type name"},
        "qualified_discriminants":discriminants.iter().map(|name| json!({"captured":name,"raw_attribute":"discriminant isize","prepared_attribute":"desc_discriminant isize","reader":format!("intuitif_capture.{name}.read_discriminant"),"instance":format!("intuitif_capture.{name}.instDiscriminantIsize")})).collect::<Vec<_>>(),
        "concrete_source_contacts":capture.contacts,
        "input_sha256":initial["sha256"],
        "relationship":"actual dependency MIR; canonical carriers/functions reused only after source identity and complete token equality",
        "target_information":document["translated"]["target_information"],
        "prepared_sha256":artifacts.iter().map(|(name,text)| (name.clone(),json!(sha256(text.as_bytes())))).collect::<serde_json::Map<_,_>>()
    });
    let mut serialized = String::from_utf8(encode_json(
        &inventory,
        JsonFormat::SortedAsciiPretty,
        MAX_BYTES,
    )?)
    .map_err(|_| refusal("manifest encoding"))?;
    serialized.push('\n');
    artifacts.insert("inventory.json".to_owned(), serialized);
    Ok(artifacts)
}

fn refusal(detail: impl Into<String>) -> Error {
    Error::new(ErrorCode::Preparation, "preparation", detail)
}
fn require(ok: bool, message: &str) -> Result<()> {
    if ok { Ok(()) } else { Err(refusal(message)) }
}
fn strings(value: &Value) -> Result<Vec<String>> {
    array(value, None, "preparation inventory")?
        .iter()
        .map(|v| {
            v.as_str()
                .map(str::to_owned)
                .ok_or_else(|| refusal("expected inventory text"))
        })
        .collect()
}
fn counts(names: &[String]) -> BTreeMap<String, usize> {
    let mut result = BTreeMap::new();
    for name in names {
        *result.entry(name.clone()).or_default() += 1;
    }
    result
}
fn source_path(source: &str, inputs: &PreparationInputs<'_>) -> Result<String> {
    if let Some(relative) = inputs.source_resolutions.get(source) {
        require(
            inputs.source_files.contains_key(relative),
            &format!("source outside snapshot: {source}"),
        )?;
        return Ok(relative.clone());
    }
    if inputs.source_files.contains_key(source) {
        return Ok(source.to_owned());
    }
    Err(refusal(format!("source outside snapshot: {source}")))
}
fn expression(pattern: &str) -> Regex {
    static EXPRESSIONS: std::sync::OnceLock<std::sync::Mutex<BTreeMap<String, Regex>>> =
        std::sync::OnceLock::new();
    let mut expressions = EXPRESSIONS
        .get_or_init(|| std::sync::Mutex::new(BTreeMap::new()))
        .lock()
        .expect("qualifier expression cache");
    expressions
        .entry(pattern.to_owned())
        .or_insert_with(|| Regex::new(pattern).expect("reviewed qualifier expression"))
        .clone()
}

#[derive(Clone, Debug)]
struct Declaration {
    name: String,
    origin: String,
    pattern: Option<String>,
    source: String,
    span: String,
    attrs: Vec<String>,
    code: String,
    original: String,
    start: usize,
    end: usize,
}

fn tokens(source: &str, strip: &str) -> Vec<String> {
    let mut result = Vec::new();
    let mut at = 0;
    while at < source.len() {
        let start = at;
        let character = source[at..].chars().next().expect("character boundary");
        at += character.len_utf8();
        if character == '"' {
            if let Some(end) = quoted_end(source, start) {
                at = end;
            }
        } else if character.is_ascii_alphabetic() || character == '_' {
            while at < source.len() {
                let c = source[at..].chars().next().expect("character boundary");
                if c != '_' && c != '.' && !letter_or_number(c) {
                    break;
                }
                at += c.len_utf8();
            }
        } else if character.is_ascii_digit() {
            while source.as_bytes().get(at).is_some_and(u8::is_ascii_digit) {
                at += 1;
            }
        } else if js_whitespace(character) {
            continue;
        }
        let token = &source[start..at];
        result.push(if character == '"' {
            token.to_owned()
        } else {
            token.strip_prefix(strip).unwrap_or(token).to_owned()
        });
    }
    result
}

fn js_whitespace(c: char) -> bool {
    matches!(
        c,
        '\t' | '\n' | '\u{b}' | '\u{c}' | '\r' | ' ' | '\u{a0}' | '\u{1680}' | '\u{2000}'
            ..='\u{200a}'
                | '\u{2028}'
                | '\u{2029}'
                | '\u{202f}'
                | '\u{205f}'
                | '\u{3000}'
                | '\u{feff}'
    )
}
fn js_trim(value: &str) -> &str {
    value.trim_matches(js_whitespace)
}
fn js_trim_start(value: &str) -> &str {
    value.trim_start_matches(js_whitespace)
}
fn js_trim_end(value: &str) -> &str {
    value.trim_end_matches(js_whitespace)
}
fn normalized_whitespace(value: &str) -> String {
    let mut out = String::new();
    let mut space = false;
    for c in js_trim(value).chars() {
        if js_whitespace(c) {
            space = true;
        } else {
            if space {
                out.push(' ');
                space = false;
            }
            out.push(c);
        }
    }
    out
}
fn quoted_end(source: &str, start: usize) -> Option<usize> {
    let mut at = start + 1;
    while at < source.len() {
        let c = source[at..].chars().next()?;
        at += c.len_utf8();
        if c == '"' {
            return Some(at);
        }
        if c == '\\' {
            let c = source[at..].chars().next()?;
            if matches!(c, '\n' | '\r' | '\u{2028}' | '\u{2029}') {
                return None;
            }
            at += c.len_utf8();
        }
    }
    None
}
fn letter_or_number(c: char) -> bool {
    static RANGES: std::sync::OnceLock<Vec<(u32, u32)>> = std::sync::OnceLock::new();
    let ranges = RANGES.get_or_init(|| {
        let data: Value = serde_json::from_str(include_str!("unicode-letter-number.json"))
            .expect("frozen Unicode classifier");
        data["ranges"]
            .as_array()
            .expect("classifier intervals")
            .iter()
            .map(|r| {
                (
                    r[0].as_u64().expect("lower scalar") as u32,
                    r[1].as_u64().expect("upper scalar") as u32,
                )
            })
            .collect()
    });
    let point = c as u32;
    let position = ranges.partition_point(|(_, end)| *end < point);
    ranges
        .get(position)
        .is_some_and(|(begin, _)| *begin <= point)
}

fn blocks(source: &str, namespace: &str) -> Result<Vec<Declaration>> {
    let marker = format!("namespace {namespace}\n");
    let suffix = format!("\nend {namespace}\n");
    require(
        source.matches(&marker).count() == 1 && source.ends_with(&suffix),
        "unexpected generated namespace",
    )?;
    let (prelude, tail) = source
        .split_once(&marker)
        .ok_or_else(|| refusal("unexpected generated namespace"))?;
    let body = tail
        .strip_suffix(&suffix)
        .ok_or_else(|| refusal("unexpected generated namespace"))?;
    let no_comments = expression(r"(?s)/-.*?-/|--[^\n]*").replace_all(prelude, "");
    let lines = no_comments
        .lines()
        .map(js_trim)
        .filter(|s| !s.is_empty())
        .collect::<Vec<_>>();
    let mut expected = vec!["import Aeneas".to_owned()];
    if prelude.contains("function definitions") {
        expected.push(format!(
            "import {}.Types",
            if namespace == "intuit" {
                "Intuit"
            } else {
                "Intuitif"
            }
        ));
    }
    expected.extend(
        [
            "open Aeneas Aeneas.Std Result ControlFlow Error",
            "set_option linter.dupNamespace false",
            "set_option linter.hashCommand false",
            "set_option linter.unusedVariables false",
            "set_option maxHeartbeats 1000000",
            "set_option maxRecDepth 2048",
        ]
        .into_iter()
        .map(str::to_owned),
    );
    require(
        lines == expected.iter().map(String::as_str).collect::<Vec<_>>(),
        "unexpected generated prelude",
    )?;
    let commands = expression(r"(?s)/-.*?-/").replace_all(body, "");
    let commands =
        expression(r#""(?:\\[^\n\r\u{2028}\u{2029}]|[^"\\])*""#).replace_all(&commands, "\"\"");
    require(
        !expression(r"(?:^|[^A-Za-z_0-9.:])(?:sorry|admit|axiom|unsafe|partial|opaque)(?-u:\b)")
            .is_match(&commands)
            && !ecma_line_starts(&commands).any(|start| commands[start..].starts_with('#')),
        "unexpected generated proof command",
    )?;
    require(!body.split('\n').any(|line|expression(r"^(?:namespace|import|set_option|open|attribute|abbrev|instance|class|private|theorem|lemma|example|macro|syntax|elab) ").is_match(line)), "unexpected generated command")?;
    let starts = ecma_line_starts(body)
        .filter(|start| body[*start..].starts_with("/-- "))
        .collect::<Vec<_>>();
    let mut result = Vec::new();
    let mut names = std::collections::BTreeSet::new();
    for (index, start) in starts.iter().copied().enumerate() {
        let end = starts.get(index + 1).copied().unwrap_or(body.len());
        let original = js_trim_end(&body[start..end]);
        let split = original
            .find("-/")
            .ok_or_else(|| refusal("missing generated Rust source contact"))?;
        let comment = &original[..split];
        let origin = expression(r"^/-- (?:Trait implementation: )?\[([^\]\n]+)\]")
            .captures(comment)
            .and_then(|c| c.get(1))
            .map(|m| m.as_str().to_owned());
        let contact = expression(r"\n    Source: '([^'\n]+)', lines ([0-9:]+-[0-9:]+)")
            .captures(comment)
            .map(|c| (c[1].to_owned(), c[2].to_owned()));
        require(
            origin.is_some() && contact.is_some(),
            "missing generated Rust source contact",
        )?;
        let pattern = expression(r"\n    Name pattern: \[([^\]\n]+)\]")
            .captures(comment)
            .map(|c| c[1].to_owned());
        let mut code = js_trim_start(&original[split + 2..]);
        let mut attrs = Vec::new();
        while code.starts_with("@[") {
            let matched =
                expression(r#"^@\[(?:[^\]"]|"(?:\\[^\n\r\u{2028}\u{2029}]|[^"\\])*")+\]\n"#)
                    .find(code)
                    .ok_or_else(|| refusal("unsupported generated attribute"))?;
            let attribute = &code[2..matched.end() - 2];
            let mut remaining_quotes = attribute.chars().filter(|c| *c == '"').count();
            let mut start = 0;
            for (offset, character) in attribute.char_indices() {
                if character == '"' {
                    remaining_quotes -= 1;
                }
                if character == ',' && remaining_quotes.is_multiple_of(2) {
                    attrs.push(normalized_whitespace(&attribute[start..offset]));
                    start = offset + 1;
                }
            }
            attrs.push(normalized_whitespace(&attribute[start..]));
            code = &code[matched.end()..];
        }
        let declaration =
            expression(r"^(?:def|impl_def|structure|inductive) ([A-Za-z_0-9.]+)(?-u:\b)")
                .captures(code)
                .map(|c| c[1].to_owned())
                .ok_or_else(|| {
                    refusal(format!(
                        "unrecognized generated declaration: {}",
                        origin.as_deref().unwrap_or_default()
                    ))
                })?;
        require(
            names.insert(declaration.clone()),
            &format!("duplicate generated declaration: {declaration}"),
        )?;
        let (source, span) = contact.expect("checked contact");
        result.push(Declaration {
            name: declaration,
            origin: origin.expect("checked origin"),
            pattern,
            source,
            span,
            attrs,
            code: js_trim_end(code).to_owned(),
            original: original.to_owned(),
            start: prelude.len() + marker.len() + start,
            end: prelude.len() + marker.len() + end,
        });
    }
    let declaration_pattern =
        expression(r"^(?:def|impl_def|structure|inductive) ([A-Za-z_0-9.]+)(?-u:\b)");
    let declared = ecma_line_starts(source)
        .filter_map(|start| {
            declaration_pattern
                .captures(&source[start..])
                .map(|c| c[1].to_owned())
        })
        .collect::<Vec<_>>();
    require(
        counts(&declared) == counts(&result.iter().map(|d| d.name.clone()).collect::<Vec<_>>()),
        "unexpected generated declaration inventory",
    )?;
    Ok(result)
}

fn normalized(source: &str, root: &str) -> String {
    format!(
        "{}\n",
        source
            .replace(&format!("    Source: '{root}/"), "    Source: '")
            .trim_end_matches('\n')
    )
}

fn shared_identity(
    raw: &Declaration,
    provider: &Declaration,
    initial: &Value,
    inputs: &PreparationInputs<'_>,
) -> Result<Value> {
    let relative = source_path(&raw.source, inputs)?;
    require(
        raw.origin == provider.origin && relative == source_path(&provider.source, inputs)?,
        &format!("Intuit source-item identity differs: {}", raw.name),
    )?;
    require(
        raw.span.split('-').next() == provider.span.split('-').next(),
        &format!("Intuit source-item start differs: {}", raw.name),
    )?;
    let identity = raw
        .attrs
        .iter()
        .filter(|a| {
            ["rust_type", "rust_fun", "rust_trait_impl"]
                .iter()
                .any(|prefix| {
                    a.strip_prefix(prefix)
                        .and_then(|tail| tail.chars().next())
                        .is_some_and(js_whitespace)
                })
        })
        .collect::<Vec<_>>();
    require(
        identity.len() == 1 && raw.pattern.is_some(),
        &format!("missing explicit Intuit Rust identity: {}", raw.name),
    )?;
    require(
        identity[0]
            .split(js_whitespace)
            .filter(|part| !part.is_empty())
            .skip(1)
            .collect::<Vec<_>>()
            .join(" ")
            == format!("\"{}\"", raw.pattern.as_deref().unwrap_or_default()),
        &format!("Intuit Rust identity attribute differs: {}", raw.name),
    )?;
    require(
        raw.attrs
            .iter()
            .filter(|a| !identity.contains(a))
            .collect::<Vec<_>>()
            == provider.attrs.iter().collect::<Vec<_>>(),
        &format!("Intuit declaration attributes differ: {}", raw.name),
    )?;
    require(
        tokens(&raw.code, "intuit.") == tokens(&provider.code, ""),
        &format!("Intuit declaration layout or body differs: {}", raw.name),
    )?;
    require(
        initial["sha256"].get(&relative).is_some(),
        "Intuit source is absent from the initial manifest",
    )?;
    // Token arrays are compact in the historical identity digest.
    let compact = super::helpers::canonical(&json!(tokens(&provider.code, "")))?;
    let ascii = compact
        .chars()
        .flat_map(|c| {
            if c >= '\u{80}' {
                c.encode_utf16(&mut [0; 2])
                    .iter()
                    .map(|u| format!("\\u{u:04x}"))
                    .collect::<Vec<_>>()
            } else {
                vec![c.to_string()]
            }
        })
        .collect::<String>();
    Ok(
        json!({"captured":raw.name,"canonical":format!("intuit.{}",provider.name),"rust_origin":raw.origin,"rust_pattern":raw.pattern,"source":relative,"source_sha256":initial["sha256"][&relative],"captured_span":raw.span,"canonical_span":provider.span,"body_tokens_sha256":sha256(ascii.as_bytes())}),
    )
}

struct Transformation {
    type_names: Vec<String>,
    function_names: Vec<String>,
    shared_types: Vec<String>,
    shared_functions: Vec<String>,
    identities: Vec<Value>,
    artifacts: BTreeMap<String, String>,
}

fn remove_shared(source: &str, parsed: &[Declaration], names: &[String]) -> String {
    let mut source = source.to_owned();
    let mut removed = parsed
        .iter()
        .filter(|d| names.contains(&d.name))
        .collect::<Vec<_>>();
    removed.sort_by_key(|d| std::cmp::Reverse(d.start));
    for declaration in removed {
        source.replace_range(declaration.start..declaration.end, "");
    }
    source
}

fn qualify(mut source: String, parsed: &[Declaration], names: &[String]) -> Result<String> {
    let selected = parsed
        .iter()
        .filter(|d| {
            d.attrs
                .iter()
                .any(|a| expression(r"^(?:discriminant|desc_discriminant) ").is_match(a))
        })
        .map(|d| d.name.clone())
        .collect::<Vec<_>>();
    require(
        counts(&selected) == counts(names),
        "qualified discriminant target inventory differs",
    )?;
    for name in names {
        let declaration = parsed
            .iter()
            .find(|d| &d.name == name)
            .ok_or_else(|| refusal("qualified discriminant target inventory differs"))?;
        let mut attributes = vec!["discriminant isize".to_owned()];
        if name.starts_with("intuitif.") {
            attributes.push(format!("rust_type \"{}\"", declaration.origin));
        }
        require(
            declaration.attrs == attributes
                && declaration
                    .code
                    .starts_with(&format!("inductive {name} where\n")),
            &format!("unsupported qualified discriminant declaration: {name}"),
        )?;
        require(
            source.matches(&declaration.original).count() == 1,
            "missing or repeated qualified discriminant block",
        )?;
        require(
            declaration.original.matches("@[discriminant isize").count() == 1,
            "unexpected qualified discriminant attribute spelling",
        )?;
        source = source.replacen(
            &declaration.original,
            &declaration
                .original
                .replacen("@[discriminant isize", "@[desc_discriminant isize", 1),
            1,
        );
    }
    require(
        source.matches("@[desc_discriminant isize").count() == names.len()
            && !ecma_line_starts(&source).any(|start| {
                source[start..]
                    .strip_prefix("@[")
                    .map(js_trim_start)
                    .and_then(|tail| tail.strip_prefix("discriminant"))
                    .is_some_and(|tail| {
                        tail.chars()
                            .next()
                            .is_none_or(|c| !c.is_ascii_alphanumeric() && c != '_')
                    })
            }),
        "prepared discriminant replacement inventory differs",
    )?;
    Ok(source)
}

fn transform(
    raw_types: &str,
    raw_funs: &str,
    initial: &Value,
    inputs: &PreparationInputs<'_>,
) -> Result<Transformation> {
    for file in [
        "Desc/Discriminant.lean",
        "Intuit/Types.lean",
        "Intuit/Funs.lean",
    ] {
        let relative = format!("proofs/MinervaExtract/{file}");
        let expected = inputs.source_files.get(&relative).map(|b| sha256(b));
        require(
            expected.as_deref() == initial["sha256"][&relative].as_str(),
            &if file == "Desc/Discriminant.lean" {
                "qualified discriminant provider differs from initial manifest".to_owned()
            } else {
                format!("canonical provider fingerprint differs from initial manifest: {relative}")
            },
        )?;
    }
    let types_text = normalized(raw_types, inputs.repository_root);
    let funs_text = normalized(raw_funs, inputs.repository_root);
    let types = blocks(&types_text, "intuitif_capture")?;
    let funs = blocks(&funs_text, "intuitif_capture")?;
    let provider_types = blocks(inputs.canonical_types, "intuit")?;
    let provider_funs = blocks(inputs.canonical_functions, "intuit")?;
    let shared_types = types
        .iter()
        .filter(|d| d.name.starts_with("intuit."))
        .map(|d| d.name.clone())
        .collect::<Vec<_>>();
    let shared_functions = funs
        .iter()
        .filter(|d| d.name.starts_with("intuit."))
        .map(|d| d.name.clone())
        .collect::<Vec<_>>();
    let mut identities = Vec::new();
    for (captured, providers, names) in [
        (&types, &provider_types, &shared_types),
        (&funs, &provider_funs, &shared_functions),
    ] {
        for name in names {
            let raw = captured
                .iter()
                .find(|d| &d.name == name)
                .expect("selected captured declaration");
            let canonical = providers.iter().find(|d|d.name == name["intuit.".len()..]).ok_or_else(||refusal(format!("captured Intuit declaration is not enrolled by canonical extraction: {name}")))?;
            identities.push(shared_identity(raw, canonical, initial, inputs)?);
        }
    }
    require(
        shared_functions
            .iter()
            .any(|n| n == "intuit.frontier.FrontierQuery.check"),
        "canonical sharing omits the concrete checker",
    )?;
    let type_names = types.iter().map(|d| d.name.clone()).collect::<Vec<_>>();
    let function_names = funs.iter().map(|d| d.name.clone()).collect::<Vec<_>>();
    for (kind, names) in [("types", &type_names), ("functions", &function_names)] {
        require(
            counts(names) == counts(&strings(&inputs.inventory[kind])?),
            &format!("generated selected-declaration inventory differs: {kind}"),
        )?;
    }
    let qualified = strings(&inputs.contract["qualifiedDiscriminants"])?;
    let kept_types = types
        .iter()
        .filter(|d| !shared_types.contains(&d.name))
        .cloned()
        .collect::<Vec<_>>();
    let output_types = qualify(
        remove_shared(&types_text, &types, &shared_types),
        &kept_types,
        &qualified,
    )?
    .replacen(
        "import Aeneas\n",
        "import Aeneas\nimport Desc.Discriminant\nimport Intuit.Types\n",
        1,
    );
    let output_funs = remove_shared(&funs_text, &funs, &shared_functions).replacen(
        "import Intuitif.Types\n",
        "import Intuitif.Types\nimport Intuit.Funs\n",
        1,
    );
    let mut shared = "-- Generated captured-to-canonical Intuit function equalities.\nimport Intuit.Funs\nopen Aeneas Aeneas.Std Result ControlFlow Error\nset_option maxHeartbeats 1000000\nset_option maxRecDepth 2048\nnoncomputable section\nnamespace Intuitif.Shared\n\n".to_owned();
    for (index, name) in shared_functions.iter().enumerate() {
        let axioms = strings(&inputs.inventory["shared_axioms"][name])?;
        require(
            axioms
                .iter()
                .all(|a| ["propext", "Classical.choice", "Quot.sound"].contains(&a.as_str())),
            &format!("nonfoundation sharing axiom footprint: {name}"),
        )?;
        let declaration = funs
            .iter()
            .find(|d| &d.name == name)
            .expect("shared function");
        let definition =
            declaration
                .code
                .replacen(&format!("def {name}"), &format!("def captured_{index}"), 1);
        let theorem = format!("Intuitif.Shared.agreement_{index}");
        let axiom_text = if axioms.is_empty() {
            "does not depend on any axioms".to_owned()
        } else {
            format!("depends on axioms: [{}]", axioms.join(", "))
        };
        shared.push_str(&format!("{definition}\n\ntheorem agreement_{index} : captured_{index} = _root_.{name} := by rfl\n\n/-- info: '{theorem}' {axiom_text} -/\n#guard_msgs in\n#print axioms {theorem}\n\n"));
    }
    shared.push_str("end Intuitif.Shared\n");
    Ok(Transformation {
        type_names,
        function_names,
        shared_types,
        shared_functions,
        identities,
        artifacts: BTreeMap::from([
            ("Types.lean".to_owned(), output_types),
            ("Funs.lean".to_owned(), output_funs),
            ("Shared.lean".to_owned(), shared),
            ("RawTypes.txt".to_owned(), types_text),
            ("RawFuns.txt".to_owned(), funs_text),
        ]),
    })
}
