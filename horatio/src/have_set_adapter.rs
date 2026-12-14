//! Exact-shape repair for the have-set adapter's promoted empty slice.

use serde_json::{Value, json};
use std::fmt;

use super::graph::has_name;
use super::{FunctionId, LlbcDocument, Refusal, StatementId, fmt_artifact, parse_exact};

const ROOT: &str = "crate::metis::dot_set::wire::dot_set_from_prefix_with_budget_extraction_root";
const SELECTED_ROOTS: [&str; 4] = [
    "crate::metis::dot_set::wire::dot_set_from_bytes_extraction_root",
    "crate::metis::dot_set::wire::dot_set_from_bytes_with_budget_extraction_root",
    "crate::metis::dot_set::wire::dot_set_from_prefix_extraction_root",
    ROOT,
];
const ROOT_PATH: [&str; 5] = [
    "minerva",
    "metis",
    "dot_set",
    "wire",
    "dot_set_from_prefix_with_budget_extraction_root",
];
const WRAPPER_ROOTS: [(&[&str], &str); 3] = [
    (
        &[
            "minerva",
            "metis",
            "dot_set",
            "wire",
            "dot_set_from_bytes_extraction_root",
        ],
        "pub(super) fn dot_set_from_bytes_extraction_root(",
    ),
    (
        &[
            "minerva",
            "metis",
            "dot_set",
            "wire",
            "dot_set_from_bytes_with_budget_extraction_root",
        ],
        "pub(super) fn dot_set_from_bytes_with_budget_extraction_root(",
    ),
    (
        &[
            "minerva",
            "metis",
            "dot_set",
            "wire",
            "dot_set_from_prefix_extraction_root",
        ],
        "pub(super) fn dot_set_from_prefix_extraction_root(",
    ),
];
const METHOD_MODULE: [&str; 4] = ["minerva", "metis", "dot_set", "wire"];
const METHOD: &str = "from_prefix_with_budget";
const UNWRAP_OR_MODULE: [&str; 2] = ["core", "option"];
const UNWRAP_OR: &str = "unwrap_or";
const SOURCE_PATH: &str = "minerva/src/metis/dot_set/wire/mod.rs";
// Keep the source commitment inside Horatio's package boundary. `build.rs`
// checks it against Minerva's live source whenever this crate is built from
// the repository checkout.
const SOURCE: &str = include_str!("../source-snapshots/metis-dot-set-wire.rs");
const ROOT_SOURCE: &str = r#"pub(super) fn dot_set_from_prefix_with_budget_extraction_root(
    bytes: &[u8],
    budget: HaveSetDecodeBudget,
) -> Result<(DotSet, &[u8]), HaveSetDecodeError> {
    DotSet::from_prefix_with_budget(bytes, budget)
}"#;

/// Repaired LLBC admitted for the have-set adapter proof.
#[derive(PartialEq, Eq)]
pub struct HaveSetAdapterLlbc(String);

impl HaveSetAdapterLlbc {
    /// Returns the source-derived graph after the reviewed fallback repair.
    pub fn as_str(&self) -> &str {
        &self.0
    }

    /// Returns the source-derived graph after the reviewed fallback repair.
    pub fn into_string(self) -> String {
        self.0
    }
}

impl fmt::Debug for HaveSetAdapterLlbc {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt_artifact("HaveSetAdapterLlbc", &self.0, formatter)
    }
}

/// A repaired have-set adapter graph and the census that admitted it.
#[derive(Debug, PartialEq, Eq)]
pub struct HaveSetAdapterBridge {
    llbc: HaveSetAdapterLlbc,
    report: HaveSetAdapterBridgeReport,
}

impl HaveSetAdapterBridge {
    /// Returns the admitted adapter graph.
    pub const fn llbc(&self) -> &HaveSetAdapterLlbc {
        &self.llbc
    }

    /// Returns the exact node identifiers established by the bridge.
    pub const fn report(&self) -> &HaveSetAdapterBridgeReport {
        &self.report
    }

    /// Separates the repaired graph from its census without discarding data.
    pub fn into_parts(self) -> (HaveSetAdapterLlbc, HaveSetAdapterBridgeReport) {
        (self.llbc, self.report)
    }
}

/// Stable identifiers established by the adapter bridge.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HaveSetAdapterBridgeReport {
    source_function_id: FunctionId,
    fallback_statement_id: StatementId,
}

impl HaveSetAdapterBridgeReport {
    /// Returns the shipped adapter method's Charon function identifier.
    pub const fn source_function_id(&self) -> FunctionId {
        self.source_function_id
    }

    /// Returns the repaired fallback's Charon statement identifier.
    pub const fn fallback_statement_id(&self) -> StatementId {
        self.fallback_statement_id
    }
}

/// Replaces the unreachable promoted `&[]` with a borrow of the source input.
///
/// The generated decoder proves `consumed <= bytes.len()` before this adapter
/// relation is used, so `slice::get(consumed..)` is `Some` on every admitted
/// success. The replacement changes only the unselected `unwrap_or` operand.
///
/// # Errors
///
/// Returns [`Refusal`] if the document, selected extraction roots, recorded
/// source, adapter graph, or repaired postconditions deviate.
pub fn bridge_have_set_adapter(input: LlbcDocument<'_>) -> Result<HaveSetAdapterBridge, Refusal> {
    let mut document = parse_exact(input.0)?;
    check_options(&document)?;
    check_source_file(&document)?;
    check_root(&document)?;

    let method_index = unique_method_index(&document)?;
    let unwrap_or_id =
        unique_inherent_method_id(&document, &UNWRAP_OR_MODULE, UNWRAP_OR, "Option::unwrap_or")?;
    let method = document
        .pointer_mut(&format!("/translated/fun_decls/{method_index}"))
        .ok_or(Refusal::HaveSetAdapterSource("adapter method disappeared"))?;
    let source_function_id =
        method
            .pointer("/def_id")
            .and_then(Value::as_u64)
            .ok_or(Refusal::HaveSetAdapterSource(
                "adapter function id is absent",
            ))?;
    let expected_method = source_function(SOURCE, "    pub fn from_prefix_with_budget(")?;
    if method
        .pointer("/item_meta/source_text")
        .and_then(Value::as_str)
        != Some(expected_method)
    {
        return Err(Refusal::HaveSetAdapterSource(
            "adapter method source text changed",
        ));
    }
    let input_type = method
        .pointer("/body/Structured/locals/locals/1/ty")
        .cloned()
        .ok_or(Refusal::HaveSetAdapterSource("bytes input type is absent"))?;
    if method
        .pointer("/body/Structured/locals/locals/1/name")
        .and_then(Value::as_str)
        != Some("bytes")
    {
        return Err(Refusal::HaveSetAdapterSource(
            "first adapter argument is not bytes",
        ));
    }

    let statements = method
        .pointer_mut("/body/Structured/body/statements")
        .and_then(Value::as_array_mut)
        .ok_or(Refusal::HaveSetAdapterSource(
            "adapter method has no structured statement list",
        ))?;
    let fallback_index = unique_fallback_index(statements)?;
    let fallback_statement_id = statements[fallback_index]
        .pointer("/id")
        .and_then(Value::as_u64)
        .ok_or(Refusal::HaveSetAdapterFallback(
            "fallback statement id is absent",
        ))?;
    let destination = statements[fallback_index]
        .pointer("/kind/Call/call/dest")
        .cloned()
        .ok_or(Refusal::HaveSetAdapterFallback(
            "fallback destination is absent",
        ))?;
    let destination_local = local_id(&destination).ok_or(Refusal::HaveSetAdapterFallback(
        "fallback destination is not a local",
    ))?;
    check_unwrap_or(statements, fallback_index, destination_local, unwrap_or_id)?;

    let slice_type = destination.pointer("/ty/Untagged/Ref/1").cloned().ok_or(
        Refusal::HaveSetAdapterFallback("fallback destination is not a slice reference"),
    )?;
    statements[fallback_index]["kind"] = json!({
        "Assign": [
            destination,
            {
                "Ref": {
                    "place": {
                        "kind": {
                            "Projection": [
                                { "kind": { "Local": 1 }, "ty": input_type.clone() },
                                "Deref"
                            ]
                        },
                        "ty": slice_type
                    },
                    "kind": "Shared",
                    "ptr_metadata": {
                        "Copy": {
                            "kind": {
                                "Projection": [
                                    { "kind": { "Local": 1 }, "ty": input_type },
                                    "PtrMetadata"
                                ]
                            },
                            "ty": { "Untagged": { "Literal": { "UInt": "Usize" } } }
                        }
                    }
                }
            }
        ]
    });

    if count_builtin(method, "ArrayToSliceShared") != 0 {
        return Err(Refusal::HaveSetAdapterFallback(
            "promoted empty-slice call survived repair",
        ));
    }
    let llbc =
        serde_json::to_string(&document).map_err(|error| Refusal::Document(error.to_string()))?;
    let reparsed = parse_exact(&llbc)?;
    if count_builtin(
        reparsed
            .pointer(&format!("/translated/fun_decls/{method_index}"))
            .ok_or(Refusal::HaveSetAdapterSource(
                "repaired adapter method disappeared",
            ))?,
        "ArrayToSliceShared",
    ) != 0
    {
        return Err(Refusal::HaveSetAdapterFallback(
            "serialized repair restored the promoted fallback",
        ));
    }

    Ok(HaveSetAdapterBridge {
        llbc: HaveSetAdapterLlbc(llbc),
        report: HaveSetAdapterBridgeReport {
            source_function_id: FunctionId(source_function_id),
            fallback_statement_id: StatementId(fallback_statement_id),
        },
    })
}

fn check_options(document: &Value) -> Result<(), Refusal> {
    let options = document
        .pointer("/translated/options")
        .ok_or(Refusal::HaveSetAdapterSource(
            "translation options are absent",
        ))?;
    let selected: Vec<Value> = SELECTED_ROOTS
        .iter()
        .map(|root| Value::String((*root).into()))
        .collect();
    if options.pointer("/start_from").and_then(Value::as_array) != Some(&selected) {
        return Err(Refusal::HaveSetAdapterSource(
            "extraction root selection changed",
        ));
    }
    if options
        .pointer("/no_dedup_serialized_ast")
        .and_then(Value::as_bool)
        != Some(true)
    {
        return Err(Refusal::HaveSetAdapterSource(
            "serialized graph is deduplicated",
        ));
    }
    if options.pointer("/preset").and_then(Value::as_str) != Some("Aeneas") {
        return Err(Refusal::HaveSetAdapterSource("translation preset changed"));
    }
    Ok(())
}

fn check_source_file(document: &Value) -> Result<(), Refusal> {
    let files = document
        .pointer("/translated/files")
        .and_then(Value::as_array)
        .ok_or(Refusal::HaveSetAdapterSource("source file table is absent"))?;
    let matches: Vec<_> = files
        .iter()
        .filter(|file| file.pointer("/name/Local").and_then(Value::as_str) == Some(SOURCE_PATH))
        .collect();
    if matches.len() != 1 {
        return Err(Refusal::HaveSetAdapterSource(
            "wire source file is not unique",
        ));
    }
    if matches[0].pointer("/contents").and_then(Value::as_str) != Some(SOURCE) {
        return Err(Refusal::HaveSetAdapterSource(
            "wire source file contents changed",
        ));
    }
    Ok(())
}

fn check_root(document: &Value) -> Result<(), Refusal> {
    let index = unique_function_index(document, &ROOT_PATH, "extraction root")?;
    let root = document
        .pointer(&format!("/translated/fun_decls/{index}"))
        .ok_or(Refusal::HaveSetAdapterSource("extraction root disappeared"))?;
    if root
        .pointer("/item_meta/source_text")
        .and_then(Value::as_str)
        != Some(ROOT_SOURCE)
    {
        return Err(Refusal::HaveSetAdapterSource(
            "extraction root source text changed",
        ));
    }
    for (path, marker) in WRAPPER_ROOTS {
        let index = unique_function_index(document, path, "wrapper extraction root")?;
        let root = document
            .pointer(&format!("/translated/fun_decls/{index}"))
            .ok_or(Refusal::HaveSetAdapterSource(
                "wrapper extraction root disappeared",
            ))?;
        let expected = source_function(SOURCE, marker)?;
        if root
            .pointer("/item_meta/source_text")
            .and_then(Value::as_str)
            != Some(expected)
        {
            return Err(Refusal::HaveSetAdapterSource(
                "wrapper extraction root source text changed",
            ));
        }
    }
    Ok(())
}

fn unique_function_index(
    document: &Value,
    path: &[&str],
    label: &'static str,
) -> Result<usize, Refusal> {
    let functions = document
        .pointer("/translated/fun_decls")
        .and_then(Value::as_array)
        .ok_or(Refusal::HaveSetAdapterSource("function table is absent"))?;
    let matches: Vec<_> = functions
        .iter()
        .enumerate()
        .filter(|(_, function)| has_name(function, path))
        .map(|(index, _)| index)
        .collect();
    match matches.as_slice() {
        [index] => Ok(*index),
        _ => Err(Refusal::HaveSetAdapterSource(label)),
    }
}

fn unique_method_index(document: &Value) -> Result<usize, Refusal> {
    let functions = document
        .pointer("/translated/fun_decls")
        .and_then(Value::as_array)
        .ok_or(Refusal::HaveSetAdapterSource("function table is absent"))?;
    let matches: Vec<_> = functions
        .iter()
        .enumerate()
        .filter(|(_, function)| has_inherent_method_name(function, &METHOD_MODULE, METHOD))
        .map(|(index, _)| index)
        .collect();
    match matches.as_slice() {
        [index] => Ok(*index),
        _ => Err(Refusal::HaveSetAdapterSource("adapter method")),
    }
}

fn unique_inherent_method_id(
    document: &Value,
    module: &[&str],
    method: &str,
    label: &'static str,
) -> Result<u64, Refusal> {
    let functions = document
        .pointer("/translated/fun_decls")
        .and_then(Value::as_array)
        .ok_or(Refusal::HaveSetAdapterSource("function table is absent"))?;
    let matches: Vec<_> = functions
        .iter()
        .filter(|function| has_inherent_method_name(function, module, method))
        .filter_map(|function| function.pointer("/def_id").and_then(Value::as_u64))
        .collect();
    match matches.as_slice() {
        [id] => Ok(*id),
        _ => Err(Refusal::HaveSetAdapterSource(label)),
    }
}

fn has_inherent_method_name(function: &Value, module: &[&str], method: &str) -> bool {
    let Some(name) = function
        .pointer("/item_meta/name")
        .and_then(Value::as_array)
    else {
        return false;
    };
    name.len() == module.len() + 2
        && name[..module.len()]
            .iter()
            .zip(module)
            .all(|(element, expected)| {
                element.pointer("/Ident/0").and_then(Value::as_str) == Some(expected)
                    && element.pointer("/Ident/1").and_then(Value::as_u64) == Some(0)
            })
        && name[module.len()].get("Impl").is_some()
        && name[module.len() + 1]
            .pointer("/Ident/0")
            .and_then(Value::as_str)
            == Some(method)
        && name[module.len() + 1]
            .pointer("/Ident/1")
            .and_then(Value::as_u64)
            == Some(0)
}

fn source_function<'a>(source: &'a str, start: &str) -> Result<&'a str, Refusal> {
    let start = source
        .find(start)
        .ok_or(Refusal::HaveSetAdapterSource("adapter source is absent"))?;
    let source = &source[start..];
    let mut depth = 0usize;
    let mut opened = false;
    for (offset, byte) in source.bytes().enumerate() {
        match byte {
            b'{' => {
                opened = true;
                depth += 1;
            }
            b'}' if opened => {
                depth -= 1;
                if depth == 0 {
                    return Ok(source[..=offset].trim_start());
                }
            }
            _ => {}
        }
    }
    Err(Refusal::HaveSetAdapterSource(
        "adapter source braces are unbalanced",
    ))
}

fn unique_fallback_index(statements: &[Value]) -> Result<usize, Refusal> {
    let matches: Vec<_> = statements
        .iter()
        .enumerate()
        .filter(|(_, statement)| count_builtin(statement, "ArrayToSliceShared") == 1)
        .map(|(index, _)| index)
        .collect();
    match matches.as_slice() {
        [index] => Ok(*index),
        _ => Err(Refusal::HaveSetAdapterFallback(
            "expected one promoted empty-slice call",
        )),
    }
}

fn check_unwrap_or(
    statements: &[Value],
    fallback_index: usize,
    destination: u64,
    unwrap_or_id: u64,
) -> Result<(), Refusal> {
    let next_call = statements
        .iter()
        .skip(fallback_index + 1)
        .find(|statement| statement.pointer("/kind/Call").is_some())
        .ok_or(Refusal::HaveSetAdapterFallback(
            "fallback has no consuming call",
        ))?;
    let arguments = next_call
        .pointer("/kind/Call/call/args")
        .and_then(Value::as_array)
        .ok_or(Refusal::HaveSetAdapterFallback(
            "fallback consumer arguments are absent",
        ))?;
    if next_call
        .pointer("/kind/Call/call/func/Regular/kind/Fun/Regular")
        .and_then(Value::as_u64)
        != Some(unwrap_or_id)
        || arguments.len() != 2
        || arguments[1]
            .pointer("/Move/kind/Local")
            .and_then(Value::as_u64)
            != Some(destination)
    {
        return Err(Refusal::HaveSetAdapterFallback(
            "promoted slice is not unwrap_or's fallback",
        ));
    }
    Ok(())
}

fn count_builtin(node: &Value, builtin: &str) -> usize {
    match node {
        Value::Object(object) => {
            usize::from(object.get("Builtin").and_then(Value::as_str) == Some(builtin))
                + object
                    .values()
                    .map(|value| count_builtin(value, builtin))
                    .sum::<usize>()
        }
        Value::Array(values) => values
            .iter()
            .map(|value| count_builtin(value, builtin))
            .sum(),
        _ => 0,
    }
}

fn local_id(place: &Value) -> Option<u64> {
    place.pointer("/kind/Local").and_then(Value::as_u64)
}

#[cfg(test)]
mod tests {
    use serde_json::{Value, json};

    use super::{
        METHOD_MODULE, ROOT_PATH, ROOT_SOURCE, SELECTED_ROOTS, SOURCE, UNWRAP_OR_MODULE,
        WRAPPER_ROOTS, bridge_have_set_adapter, source_function,
    };
    use crate::{LlbcDocument, Refusal};

    fn name(path: &[&str]) -> Vec<Value> {
        path.iter()
            .map(|segment| json!({ "Ident": [segment, 0] }))
            .collect()
    }

    fn document() -> Value {
        let input_type = json!({
            "Untagged": {
                "Ref": ["Erased", { "Untagged": { "Slice": "U8" } }, "Shared"]
            }
        });
        let slice_type = json!({ "Untagged": { "Slice": "U8" } });
        let destination = json!({ "kind": { "Local": 7 }, "ty": {
            "Untagged": { "Ref": ["Erased", slice_type, "Shared"] }
        }});
        let mut method_name = name(&METHOD_MODULE);
        method_name.push(json!({ "Impl": {} }));
        method_name.push(json!({ "Ident": ["from_prefix_with_budget", 0] }));
        let mut unwrap_or_name = name(&UNWRAP_OR_MODULE);
        unwrap_or_name.push(json!({ "Impl": {} }));
        unwrap_or_name.push(json!({ "Ident": ["unwrap_or", 0] }));

        json!({
            "translated": {
                "options": {
                    "start_from": SELECTED_ROOTS,
                    "no_dedup_serialized_ast": true,
                    "preset": "Aeneas"
                },
                "files": [{
                    "name": { "Local": "minerva/src/metis/dot_set/wire/mod.rs" },
                    "contents": SOURCE
                }],
                "fun_decls": [
                    {
                        "def_id": 3,
                        "item_meta": {
                            "name": name(&ROOT_PATH),
                            "source_text": ROOT_SOURCE
                        }
                    },
                    {
                        "def_id": 11,
                        "item_meta": {
                            "name": method_name,
                            "source_text": source_function(
                                SOURCE,
                                "    pub fn from_prefix_with_budget("
                            ).expect("fixture source remains balanced")
                        },
                        "body": { "Structured": {
                            "locals": { "locals": [
                                { "name": null, "ty": "Return" },
                                { "name": "bytes", "ty": input_type },
                                { "name": "budget", "ty": "Budget" }
                            ]},
                            "body": { "statements": [
                                {
                                    "id": 41,
                                    "kind": { "Call": { "call": {
                                        "func": { "Builtin": "ArrayToSliceShared" },
                                        "dest": destination
                                    }}}
                                },
                                {
                                    "id": 42,
                                    "kind": { "Call": { "call": {
                                        "func": { "Regular": { "kind": {
                                            "Fun": { "Regular": 15 }
                                        }}},
                                        "args": [
                                            { "Move": { "kind": { "Local": 6 } } },
                                            { "Move": { "kind": { "Local": 7 } } }
                                        ]
                                    }}}
                                }
                            ]}
                        }}
                    },
                    {
                        "def_id": 15,
                        "item_meta": { "name": unwrap_or_name }
                    },
                    {
                        "def_id": 16,
                        "item_meta": {
                            "name": name(WRAPPER_ROOTS[0].0),
                            "source_text": source_function(SOURCE, WRAPPER_ROOTS[0].1)
                                .expect("fixture source remains balanced")
                        }
                    },
                    {
                        "def_id": 17,
                        "item_meta": {
                            "name": name(WRAPPER_ROOTS[1].0),
                            "source_text": source_function(SOURCE, WRAPPER_ROOTS[1].1)
                                .expect("fixture source remains balanced")
                        }
                    },
                    {
                        "def_id": 18,
                        "item_meta": {
                            "name": name(WRAPPER_ROOTS[2].0),
                            "source_text": source_function(SOURCE, WRAPPER_ROOTS[2].1)
                                .expect("fixture source remains balanced")
                        }
                    }
                ]
            }
        })
    }

    fn bridge(value: &Value) -> Result<super::HaveSetAdapterBridge, Refusal> {
        let encoded = serde_json::to_string(value).expect("fixture serializes");
        bridge_have_set_adapter(
            LlbcDocument::try_from(encoded.as_str()).expect("fixture is bounded"),
        )
    }

    #[test]
    fn repairs_only_the_reviewed_fallback() {
        let repaired = bridge(&document()).expect("reviewed graph is admitted");
        assert_eq!(repaired.report().source_function_id().get(), 11);
        assert_eq!(repaired.report().fallback_statement_id().get(), 41);

        let graph: Value = serde_json::from_str(repaired.llbc().as_str()).unwrap();
        let statement = graph
            .pointer("/translated/fun_decls/1/body/Structured/body/statements/0")
            .unwrap();
        assert!(statement.pointer("/kind/Assign/1/Ref").is_some());
        assert_eq!(
            statement
                .pointer("/kind/Assign/1/Ref/place/kind/Projection/0/kind/Local")
                .and_then(Value::as_u64),
            Some(1)
        );
        assert_eq!(super::count_builtin(&graph, "ArrayToSliceShared"), 0);
    }

    #[test]
    fn refuses_changed_source() {
        let mut graph = document();
        graph["translated"]["fun_decls"][1]["item_meta"]["source_text"] = json!("changed");
        assert_eq!(
            bridge(&graph),
            Err(Refusal::HaveSetAdapterSource(
                "adapter method source text changed"
            ))
        );
    }

    #[test]
    fn requires_one_exact_workspace_source_file() {
        let mut graph = document();
        graph["translated"]["files"][0]["name"]["Local"] = json!("src/metis/dot_set/wire/mod.rs");
        assert_eq!(
            bridge(&graph),
            Err(Refusal::HaveSetAdapterSource(
                "wire source file is not unique"
            ))
        );

        let mut graph = document();
        let files = graph["translated"]["files"].as_array_mut().unwrap();
        files.push(files[0].clone());
        assert_eq!(
            bridge(&graph),
            Err(Refusal::HaveSetAdapterSource(
                "wire source file is not unique"
            ))
        );

        let mut graph = document();
        graph["translated"]["files"][0]["contents"] = json!("changed");
        assert_eq!(
            bridge(&graph),
            Err(Refusal::HaveSetAdapterSource(
                "wire source file contents changed"
            ))
        );
    }

    #[test]
    fn refuses_an_unrelated_consumer() {
        let mut graph = document();
        graph["translated"]["fun_decls"][1]["body"]["Structured"]["body"]["statements"][1]["kind"]
            ["Call"]["call"]["args"][1]["Move"]["kind"]["Local"] = json!(8);
        assert_eq!(
            bridge(&graph),
            Err(Refusal::HaveSetAdapterFallback(
                "promoted slice is not unwrap_or's fallback"
            ))
        );
    }

    #[test]
    fn refuses_a_different_two_argument_call() {
        let mut graph = document();
        graph["translated"]["fun_decls"][1]["body"]["Structured"]["body"]["statements"][1]["kind"]
            ["Call"]["call"]["func"]["Regular"]["kind"]["Fun"]["Regular"] = json!(16);
        assert_eq!(
            bridge(&graph),
            Err(Refusal::HaveSetAdapterFallback(
                "promoted slice is not unwrap_or's fallback"
            ))
        );
    }

    #[test]
    fn refuses_multiple_promoted_slices() {
        let mut graph = document();
        let duplicate =
            graph["translated"]["fun_decls"][1]["body"]["Structured"]["body"]["statements"][0]
                .clone();
        graph["translated"]["fun_decls"][1]["body"]["Structured"]["body"]["statements"]
            .as_array_mut()
            .unwrap()
            .insert(1, duplicate);
        assert_eq!(
            bridge(&graph),
            Err(Refusal::HaveSetAdapterFallback(
                "expected one promoted empty-slice call"
            ))
        );
    }
}
