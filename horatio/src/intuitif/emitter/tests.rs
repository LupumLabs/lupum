use super::*;
use crate::proof_tooling::{
    JsonFormat, JsonProfile, MAX_BYTES, decode_json, encode_json, resolve_sharing,
};

enum Answer {
    Value(Value),
    Text(String),
    Void,
}

fn corpus() -> &'static Value {
    static CORPUS: std::sync::OnceLock<Value> = std::sync::OnceLock::new();
    CORPUS.get_or_init(|| {
        decode_json(
            include_bytes!("../fixtures/core-controls.json"),
            JsonProfile::Intuitif,
        )
        .unwrap()
    })
}

fn fixture_projection(group: &str) -> Projection {
    let corpus = corpus();
    let group = corpus["groups"]
        .as_array()
        .unwrap()
        .iter()
        .find(|g| g["name"] == group)
        .unwrap();
    let call = group["calls"]
        .as_array()
        .unwrap()
        .iter()
        .map(|i| &corpus["calls"][i.as_u64().unwrap() as usize])
        .find(|c| c["op"] == "projection.produce")
        .unwrap();
    produce(
        &bytes(&call["args"][0]),
        call["args"].get(1).and_then(Value::as_str),
        None,
    )
    .unwrap()
}

fn minimal_document() -> Value {
    let corpus = corpus();
    let group = corpus["groups"]
        .as_array()
        .unwrap()
        .iter()
        .find(|g| g["name"] == "zero fragment remains conservative false")
        .unwrap();
    let call = &corpus["calls"][group["calls"][0].as_u64().unwrap() as usize];
    decode_json(&bytes(&call["args"][0]), JsonProfile::Intuitif).unwrap()
}

fn document_for(group: &str) -> Value {
    let corpus = corpus();
    let group = corpus["groups"]
        .as_array()
        .unwrap()
        .iter()
        .find(|g| g["name"] == group)
        .unwrap();
    let call = group["calls"]
        .as_array()
        .unwrap()
        .iter()
        .map(|i| &corpus["calls"][i.as_u64().unwrap() as usize])
        .find(|c| c["op"] == "projection.produce")
        .unwrap();
    decode_json(&bytes(&call["args"][0]), JsonProfile::Intuitif).unwrap()
}

fn encoded(value: &Value) -> Vec<u8> {
    encode_json(value, JsonFormat::CanonicalSorted, MAX_BYTES).unwrap()
}

fn insert_service_call(document: &mut Value) {
    let root = &mut document["translated"]["fun_decls"][0];
    let body = &mut root["body"]["Structured"];
    let locals = &body["locals"]["locals"];
    let span = &body["span"];
    let call = json!({"span":span,"id":111,"comments_before":[],"kind":{"Call":{"call":{"func":{"Regular":{"kind":{"Fun":{"Regular":1}},"generics":helpers::empty_args(0)}},"args":[{"Copy":{"kind":{"Local":1},"ty":locals[1]["ty"]}}],"dest":{"kind":{"Local":0},"ty":locals[0]["ty"]}},"on_unwind":{"span":span,"id":137,"statements":[]}}}});
    body["body"]["statements"]
        .as_array_mut()
        .unwrap()
        .insert(0, call);
}

fn repeated_service_calls(source_text_bytes: usize, calls: usize) -> Value {
    let mut document = minimal_document();
    document["translated"]["fun_decls"][1]["item_meta"]["source_text"] =
        json!("x".repeat(source_text_bytes));
    insert_service_call(&mut document);
    let statements =
        &mut document["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"];
    let call = statements[0].clone();
    for index in 1..calls {
        let mut next = call.clone();
        next["id"] = json!(10_000 + index);
        next["kind"]["Call"]["on_unwind"]["id"] = json!(20_000 + index);
        statements.as_array_mut().unwrap().insert(index, next);
    }
    document
}

#[test]
fn schema_traversal_auxiliary_storage_is_independent_of_width() {
    let depth = 380;
    for width in [1, 4096] {
        let mut text = "{\"Slice\":".repeat(depth);
        text.push('[');
        for index in 0..width {
            if index != 0 {
                text.push(',');
            }
            text.push('0');
        }
        text.push(']');
        text.push_str(&"}".repeat(depth));
        assert!(text.len() < 16 * 1024);
        let document = decode_json(text.as_bytes(), JsonProfile::Intuitif).unwrap();
        let stats = super::super::decoder::schema_envelopes_workspace(&document).unwrap();
        // These are allocated capacities for the actual cursor vector and path,
        // excluding the input DOM and fixed schema tables. The allowance depends
        // on depth/path length, so widening the array cannot multiply storage.
        let max_path_bytes = 1 + depth * ".Slice".len() + format!("[{}]", width - 1).len();
        assert_eq!(stats.max_path_bytes, max_path_bytes);
        assert!(stats.max_frames <= depth + 1);
        let auxiliary_bound = 512 * (depth + 1) + 4 * max_path_bytes + 4096;
        assert!(
            stats.max_auxiliary_bytes <= auxiliary_bound,
            "width {width}: {} retained auxiliary bytes exceed {auxiliary_bound}",
            stats.max_auxiliary_bytes,
        );
        eprintln!(
            "schema traversal width {width}: {} frames, {} path bytes, {} retained auxiliary bytes",
            stats.max_frames, stats.max_path_bytes, stats.max_auxiliary_bytes,
        );
        super::super::decoder::schema_envelopes(&document).unwrap();
        let error = validate_capture_document(&document).unwrap_err();
        assert_eq!(error.code, Code::Fields);
        assert_eq!(error.path, "$");
        assert_eq!(
            error.detail,
            "expected fields charon_version,translated,has_errors"
        );
    }
}

#[test]
fn schema_traversal_preserves_named_diagnostic_order() {
    let mut reverse_insertion = serde_json::Map::new();
    reverse_insertion.insert("line".to_owned(), json!({"lineBad":0}));
    reverse_insertion.insert("col".to_owned(), json!({"colBad":0}));
    let mut multi_digit = vec![json!({}); 14];
    multi_digit[12] = json!({"indexBad":0});
    for (case, document, path, detail) in [
        (
            "ancestor before descendant",
            json!({"unknownParent":{"unknownChild":0}}),
            "$",
            "unknownParent",
        ),
        (
            "array siblings in reverse index order",
            json!({"Slice":[{"firstBad":0},{"lastBad":0}]}),
            "$.Slice[1]",
            "lastBad",
        ),
        (
            "object siblings in reverse insertion order",
            Value::Object(reverse_insertion),
            "$.col",
            "colBad",
        ),
        (
            "descendant before earlier sibling",
            json!({"Slice":[{"leftBad":0},{"Slice":[{"deepBad":0}]}]}),
            "$.Slice[1].Slice[0]",
            "deepBad",
        ),
        (
            "restore after completed array sibling",
            json!([{"leftBad":0},{"Slice":[[],{},0]}]),
            "$[0]",
            "leftBad",
        ),
        (
            "restore after completed object sibling",
            json!({"start":{"startBad":0},"end":{"Slice":[null]}}),
            "$.start",
            "startBad",
        ),
        (
            "multi-digit array path",
            Value::Array(multi_digit),
            "$[12]",
            "indexBad",
        ),
        (
            "field detail remains sorted",
            json!({"Slice":{"z":0,"a":0}}),
            "$.Slice",
            "a,z",
        ),
    ] {
        let error = super::super::decoder::schema_envelopes(&document).unwrap_err();
        assert_eq!(error.code, Code::UnknownSemanticFields, "{case}");
        assert_eq!(error.path, path, "{case}");
        assert_eq!(error.detail, detail, "{case}");
        // Schema diagnostics must still precede the later root-envelope check.
        assert_eq!(
            validate_capture_document(&document).unwrap_err(),
            error,
            "{case}"
        );
    }
}

#[test]
fn projected_payload_refuses_repeated_callee_provenance_before_emission() {
    // A small input can retain over the entire JSON input allowance in expected
    // identities alone, without approaching the selected-statement allowance.
    let document = repeated_service_calls(1024 * 1024, 513);
    let raw = encoded(&document);
    assert!(raw.len() < 2 * 1024 * 1024);
    match produce(&raw, None, None) {
        Err(error) => assert_eq!(error.code, Code::ResourceLimit, "{error}"),
        Ok(_) => panic!("repeated callee provenance exceeded the projection payload budget"),
    }
}

#[test]
fn projected_payload_actual_fixture_construction_headroom() {
    let budget = helpers::ProjectionBudget::with_limits(usize::MAX, usize::MAX);
    let projection = super::super::projection::produce_with_budget(
        include_bytes!("../fixtures/intuitif-capture.json"),
        None,
        None,
        &budget,
    )
    .unwrap();
    eprintln!(
        "actual fixture projection construction bytes: {}, nodes: {}",
        budget.used(),
        budget.used_nodes()
    );
    assert!(budget.used() < helpers::PROJECTED_BYTES);
    assert!(budget.used_nodes() < helpers::PROJECTED_NODES);
    let retained = helpers::ProjectionBudget::with_limits(usize::MAX, usize::MAX);
    retained.reserve(&projection).unwrap();
    eprintln!(
        "actual fixture retained projection bytes: {}, tokens: {}",
        retained.used(),
        retained.used_nodes()
    );
}

#[test]
fn projected_payload_counts_small_repeated_provenance_nodes_independently() {
    let mut document = repeated_service_calls(0, 513);
    document["translated"]["fun_decls"][1]["item_meta"]["attr_info"]["attributes"] =
        json!(vec![json!({"DocComment":""}); 16_384]);
    let raw = encoded(&document);
    assert!(raw.len() < 1024 * 1024);
    let error = match produce(&raw, None, None) {
        Err(error) => error,
        Ok(_) => panic!("repeated small provenance nodes escaped the aggregate bound"),
    };
    assert_eq!(error.code, Code::ResourceLimit);
    assert_eq!(
        error.detail,
        "projected JSON construction exceeds node bound"
    );
}

#[test]
fn projected_payload_exact_boundaries_preserve_source_text_attributes_and_body_comments() {
    for field in [
        "source-text",
        "attribute",
        "local-name",
        "comments",
        "regions",
    ] {
        let mut document = repeated_service_calls(0, 4);
        let text = "é\"\\\n".repeat(1024);
        match field {
            "source-text" => {
                document["translated"]["fun_decls"][1]["item_meta"]["source_text"] = json!(text)
            }
            "attribute" => {
                document["translated"]["fun_decls"][1]["item_meta"]["attr_info"]["attributes"] =
                    json!([{"DocComment":text}])
            }
            "local-name" => {
                document["translated"]["fun_decls"][0]["body"]["Structured"]["locals"]["locals"]
                    [1]["name"] = json!(text)
            }
            "regions" => {
                for function in document["translated"]["fun_decls"].as_array_mut().unwrap() {
                    function["generics"]["regions"] = json!([{
                        "index":0,"name":"'a","variance":"Invariant","mutability":"Unknown"
                    }]);
                }
                for statement in document["translated"]["fun_decls"][0]["body"]["Structured"]["body"]
                    ["statements"].as_array_mut().unwrap()
                {
                    if let Some(call) = statement["kind"].get_mut("Call") {
                        call["call"]["func"]["Regular"]["generics"]["regions"] = json!(["Erased"]);
                    }
                }
            }
            _ => {
                document["translated"]["fun_decls"][0]["body"]["Structured"]["comments"] =
                    json!([text])
            }
        }
        let raw = encoded(&document);
        let budget = helpers::ProjectionBudget::new(helpers::PROJECTED_BYTES);
        let baseline =
            super::super::projection::produce_with_budget(&raw, None, None, &budget).unwrap();
        assert_eq!(baseline, produce(&raw, None, None).unwrap(), "{field}");
        let exact = helpers::ProjectionBudget::with_limits(budget.used(), budget.used_nodes());
        assert_eq!(
            super::super::projection::produce_with_budget(&raw, None, None, &exact).unwrap(),
            baseline,
            "{field}"
        );
        for (bytes, nodes, detail) in [
            (
                budget.used() - 1,
                budget.used_nodes(),
                "projected JSON construction exceeds byte bound",
            ),
            (
                budget.used(),
                budget.used_nodes() - 1,
                "projected JSON construction exceeds node bound",
            ),
        ] {
            let limited = helpers::ProjectionBudget::with_limits(bytes, nodes);
            let error = super::super::projection::produce_with_budget(&raw, None, None, &limited)
                .unwrap_err();
            assert_eq!(error.code, Code::ResourceLimit, "{field}");
            assert_eq!(error.detail, detail, "{field}");
        }
        let value = serde_json::to_value(&baseline).unwrap();
        assert_eq!(
            baseline.callables.len(),
            2,
            "repeated calls must share one concrete callee"
        );
        let calls = all_statements(&value)
            .into_iter()
            .filter_map(|s| s.get("call"))
            .collect::<Vec<_>>();
        assert_eq!(calls.len(), 4);
        for call in calls {
            assert_eq!(call["site"]["expected"], value["callables"][1]["identity"]);
        }
        assert_eq!(
            value["callables"][1]["identity"]["provenance"]["sourceText"],
            document["translated"]["fun_decls"][1]["item_meta"]["source_text"]
        );
        assert_eq!(
            value["callables"][1]["identity"]["provenance"]["attributes"],
            document["translated"]["fun_decls"][1]["item_meta"]["attr_info"]
        );
        assert_eq!(
            value["callables"][0]["body"]["retained"]["comments"],
            document["translated"]["fun_decls"][0]["body"]["Structured"]["comments"]
        );
    }
}

#[test]
fn projected_payload_preflights_keys_numbers_and_empty_nodes_before_copying() {
    use std::cell::Cell;
    struct Observed<'a> {
        visits: &'a Cell<usize>,
        value: &'a Value,
    }
    impl serde::Serialize for Observed<'_> {
        fn serialize<S: serde::Serializer>(
            &self,
            serializer: S,
        ) -> std::result::Result<S::Ok, S::Error> {
            self.visits.set(self.visits.get() + 1);
            self.value.serialize(serializer)
        }
    }
    let mut value = json!([{}, [], true, false, null, 0]);
    value
        .as_array_mut()
        .unwrap()
        .push(json!({"é\"\\\n".repeat(1024):Value::Number("9".repeat(4300).parse().unwrap())}));
    let encoded = serde_json::to_vec(&value).unwrap();
    let measured = helpers::ProjectionBudget::with_limits(usize::MAX, usize::MAX);
    measured.reserve(&value).unwrap();
    assert_eq!(measured.used(), encoded.len());
    // Array, six initial values, final object, its key and its number.
    assert_eq!(measured.used_nodes(), 10);
    for (bytes, nodes) in [(encoded.len() - 1, 10), (encoded.len(), 9)] {
        let visits = Cell::new(0);
        let limited = helpers::ProjectionBudget::with_limits(bytes, nodes);
        let error = limited
            .copy(&Observed {
                visits: &visits,
                value: &value,
            })
            .unwrap_err();
        assert_eq!(error.code, Code::ResourceLimit);
        assert_eq!(
            visits.get(),
            1,
            "refusal must precede the materializing second serialization"
        );
    }
    let exact = helpers::ProjectionBudget::with_limits(encoded.len(), 10);
    assert_eq!(exact.copy(&value).unwrap(), value);
    let exhausted = helpers::ProjectionBudget::with_limits(usize::MAX, usize::MAX);
    exhausted.charge(usize::MAX).unwrap();
    assert_eq!(exhausted.charge(1).unwrap_err().code, Code::ResourceLimit);
    exhausted.nodes(usize::MAX).unwrap();
    assert_eq!(exhausted.nodes(1).unwrap_err().code, Code::ResourceLimit);
    for limit in [15, 16] {
        let budget = helpers::ProjectionBudget::with_limits(limit, 4);
        let values = (0..3).map(|_| budget.copy(&Value::Null).unwrap()).collect();
        let result = budget.array(values);
        if limit == 16 {
            assert_eq!(result.unwrap(), json!([null, null, null]));
            assert_eq!(budget.used(), 16);
        } else {
            assert_eq!(result.unwrap_err().code, Code::ResourceLimit);
        }
    }
}

fn payload_tree() -> impl proptest::strategy::Strategy<Value = Value> {
    use proptest::prelude::*;
    let text = prop::collection::vec(
        prop_oneof![
            Just('é'),
            Just('"'),
            Just('\\'),
            Just('\n'),
            Just('\0'),
            any::<char>()
        ],
        0..24,
    )
    .prop_map(|characters| characters.into_iter().collect::<String>());
    prop_oneof![
        Just(Value::Null),
        any::<bool>().prop_map(Value::Bool),
        any::<i64>().prop_map(|n| json!(n)),
        any::<u64>().prop_map(|n| json!(n)),
        text.clone().prop_map(Value::String),
    ]
    .prop_recursive(4, 128, 8, move |inner| {
        prop_oneof![
            prop::collection::vec(inner.clone(), 0..8).prop_map(Value::Array),
            prop::collection::btree_map(text.clone(), inner, 0..8)
                .prop_map(|values| Value::Object(values.into_iter().collect())),
        ]
    })
}

proptest::proptest! {
    #![proptest_config(proptest::test_runner::Config::with_cases(128))]
    #[test]
    fn projected_payload_streaming_accounting_matches_independent_tree_counts(value in payload_tree()) {
        fn tokens(value: &Value) -> usize {
            match value {
                Value::Object(map) => 1 + map.len() + map.values().map(tokens).sum::<usize>(),
                Value::Array(values) => 1 + values.iter().map(tokens).sum::<usize>(),
                _ => 1,
            }
        }
        let encoded = serde_json::to_vec(&value).unwrap();
        let expected = (encoded.len(), tokens(&value));
        for chunk in [1, 2, 3, 7, 16, encoded.len()] {
            proptest::prop_assert_eq!(helpers::projection_stream_metrics(&encoded, chunk), expected);
        }
        let exact = helpers::ProjectionBudget::with_limits(expected.0, expected.1);
        proptest::prop_assert_eq!(exact.copy(&value).unwrap(), value.clone());
        proptest::prop_assert_eq!((exact.used(), exact.used_nodes()), expected);
        for (bytes, nodes) in [(expected.0 - 1, expected.1), (expected.0, expected.1 - 1)] {
            let bounded = helpers::ProjectionBudget::with_limits(bytes, nodes);
            proptest::prop_assert_eq!(bounded.copy(&value).unwrap_err().code, Code::ResourceLimit);
        }
    }
}

fn unpack(value: &Value) -> Value {
    if let Some(integer) = value.get("exactInteger").and_then(Value::as_str) {
        return Value::Number(integer.parse().unwrap());
    }
    match value {
        Value::Array(values) => Value::Array(values.iter().map(unpack).collect()),
        Value::Object(map) => {
            Value::Object(map.iter().map(|(k, v)| (k.clone(), unpack(v))).collect())
        }
        value => value.clone(),
    }
}
fn bytes(value: &Value) -> Vec<u8> {
    if let Some(repeat) = value.get("bytesRepeat").and_then(Value::as_array) {
        return vec![repeat[0].as_u64().unwrap() as u8; repeat[1].as_u64().unwrap() as usize];
    }
    let hex = value["bytesHex"].as_str().unwrap();
    hex.as_bytes()
        .as_chunks::<2>()
        .0
        .iter()
        .map(|pair| u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap())
        .collect()
}
fn units(value: &Value) -> Vec<u16> {
    value
        .as_str()
        .map(|s| s.encode_utf16().collect())
        .unwrap_or_else(|| {
            value["utf16Units"]
                .as_array()
                .unwrap()
                .iter()
                .map(|v| v.as_u64().unwrap() as u16)
                .collect()
        })
}
fn compare_text(a: &Value, b: &Value) -> isize {
    fn points(units: Vec<u16>) -> Vec<u32> {
        let mut out = Vec::new();
        let mut at = 0;
        while at < units.len() {
            let a = u32::from(units[at]);
            at += 1;
            if (0xd800..=0xdbff).contains(&a)
                && units.get(at).is_some_and(|b| (0xdc00..=0xdfff).contains(b))
            {
                out.push(0x10000 + ((a - 0xd800) << 10) + (u32::from(units[at]) - 0xdc00));
                at += 1;
            } else {
                out.push(a);
            }
        }
        out
    }
    let a = points(units(a));
    let b = points(units(b));
    for (a, b) in a.iter().zip(&b) {
        if a != b {
            return if a < b { -1 } else { 1 };
        }
    }
    a.len() as isize - b.len() as isize
}
fn execute(call: &Value) -> Result<Answer> {
    let op = call["op"].as_str().unwrap();
    let args = unpack(&call["args"]);
    let args = args.as_array().unwrap();
    let value = match op {
        "common.loadBytes" | "projection.loadBytes" => {
            decode_json(&bytes(&args[0]), JsonProfile::Intuitif)?
        }
        "common.resolveSharing" | "projection.resolveSharing" => resolve_sharing(&args[0])?,
        "common.schemaEnvelopes" => {
            super::super::decoder::schema_envelopes(&args[0])?;
            return Ok(Answer::Void);
        }
        "common.exact" => {
            let keys = args[1]
                .as_array()
                .unwrap()
                .iter()
                .map(|v| v.as_str().unwrap())
                .collect::<Vec<_>>();
            json!(helpers::exact(&args[0], &keys))
        }
        "common.obj" => {
            let keys = args[1]
                .as_array()
                .unwrap()
                .iter()
                .map(|v| v.as_str().unwrap())
                .collect::<Vec<_>>();
            helpers::object(&args[0], &keys, args[2].as_str().unwrap())?;
            args[0].clone()
        }
        "common.compareText" => json!(compare_text(&args[0], &args[1])),
        "common.canonical" => return Ok(Answer::Text(canonical(&args[0])?)),
        "projection.produce" => {
            let raw = bytes(&args[0]);
            let service = args
                .get(2)
                .filter(|v| v.get("bytesHex").is_some() || v.get("bytesRepeat").is_some())
                .map(bytes);
            serde_json::to_value(produce(
                &raw,
                args.get(1).and_then(Value::as_str),
                service.as_deref(),
            )?)
            .unwrap()
        }
        "projection.computeSummary" => {
            super::super::projection::summary_values(&args[0], &args[1], &args[2])?
        }
        "projection.candidateIsPostfixed" => json!(candidate_is_postfixed(
            &serde_json::from_value(args[0].clone()).map_err(|e| Error::new(
                Code::MalformedSyntax,
                "$",
                e.to_string()
            ))?,
            &args[1]
        )),
        "projection.substitute" => helpers::substitute(&args[0], &args[1])?,
        "projection.unbindReceiver" => helpers::unbind(&args[0])?,
        "decoder.canonicalType"
        | "decoder.nominalIdentity"
        | "decoder.namedNominal"
        | "decoder.canonicalArgs"
        | "decoder.canonicalTrait"
        | "decoder.identity"
        | "decoder.service"
        | "decoder.provenance" => {
            let decoder = super::super::decoder::Decoder::new(&unpack(&call["receiverDocument"]))?;
            match op {
                "decoder.canonicalType" => decoder.canonical_type(&args[0])?,
                "decoder.nominalIdentity" => decoder.nominal_identity(&args[0])?,
                "decoder.namedNominal" => decoder.named_nominal(args[0].as_str().unwrap())?,
                "decoder.canonicalArgs" => decoder.canonical_args(&args[0])?,
                "decoder.canonicalTrait" => decoder.canonical_trait(&args[0])?,
                "decoder.identity" => decoder.identity(&args[0], &args[1])?,
                "decoder.service" => decoder.service()?,
                _ => decoder.provenance(&args[0])?,
            }
        }
        "emitter.emitLean" => {
            let projection = serde_json::from_value(args[0].clone())
                .map_err(|e| Error::new(Code::MalformedSyntax, "$", e.to_string()))?;
            let namespace = args
                .get(1)
                .and_then(Value::as_str)
                .unwrap_or("Intuitif.OperationalCapture");
            let label = args
                .get(2)
                .and_then(|v| v["producerLabel"].as_str())
                .unwrap_or("intuitif-operational.cjs");
            return Ok(Answer::Text(emit_lean_with_options(
                &projection,
                namespace,
                label,
            )?));
        }
        "emitter.leanChar" => {
            return Ok(Answer::Text(lean_char(
                args[0].as_str().unwrap().chars().next().unwrap(),
            )));
        }
        "emitter.identityFields" => json!(identity_fields(&args[0])?),
        "emitter.primitiveFields" => {
            let fields = plan::primitive_fields(&args[0])?;
            json!([if fields[0] == "opaque" { 0 } else { 1 }, fields[1..]])
        }
        "emitter.callValidationKey" => proofs::call_validation_key(&args[0])?,
        "emitter.operationValidationKey" => proofs::operation_validation_key(&args[0])?,
        "emitter.statementValidationKey" => proofs::statement_validation_key(&args[0])?,
        "emitter.statementEntryKey" => proofs::statement_entry_key(&args[0])?,
        "emitter.emitCommandBatches" => {
            let commands = args[0]
                .as_array()
                .unwrap()
                .iter()
                .map(|v| v.as_str().unwrap().to_owned())
                .collect::<Vec<_>>();
            return Ok(Answer::Text(batches(
                &commands,
                args.get(1).and_then(Value::as_str).unwrap_or("\n"),
            )));
        }
        "emitter.observationPlan" => plan_value(&Plan::new(&args[0])?),
        _ => panic!("unmapped oracle operation {op}"),
    };
    Ok(Answer::Value(value))
}

fn tree_value(tree: &plan::Tree) -> Value {
    match tree {
        plan::Tree::Leaf { index, rank } => json!({"leaf":index,"rank":rank}),
        plan::Tree::Branch {
            field,
            offset,
            node,
            branches,
        } => {
            json!({"field":field,"offset":offset,"node":node,"branches":branches.iter().map(|(value,child)|json!([value,tree_value(child)])).collect::<Vec<_>>()})
        }
    }
}
fn info_value(info: &plan::Info) -> Value {
    json!({"records":info.records,"tree":info.tree.as_ref().map(tree_value),"nodes":info.nodes.iter().map(tree_value).collect::<Vec<_>>(),"order":info.order,"ranks":{"map":info.order.iter().map(|i|json!([i,info.ranks[i]])).collect::<Vec<_>>()},"paths":{"map":info.order.iter().map(|i|json!([i,info.paths[i].iter().map(|step|json!([tree_value(&info.nodes[step.node]),step.branch,step.value])).collect::<Vec<_>>()])).collect::<Vec<_>>()}})
}
fn plan_value(plan: &Plan) -> Value {
    json!({"identity":info_value(&plan.identity),"primitive":info_value(&plan.primitive),"strings":plan.strings})
}

#[test]
fn all_149_named_core_controls_match_the_saved_reference_observations() {
    let corpus = corpus();
    let groups = corpus["groups"].as_array().unwrap();
    assert_eq!(groups.len(), 149);
    let mut names = std::collections::BTreeSet::new();
    let mut failures = Vec::new();
    for group in groups {
        let name = group["name"].as_str().unwrap();
        assert!(names.insert(name));
        let calls = group["calls"].as_array().unwrap();
        assert!(!calls.is_empty(), "empty control {name}");
        for index in calls {
            let call = &corpus["calls"][index.as_u64().unwrap() as usize];
            let result = execute(call).map(|answer| match answer {
                Answer::Value(Value::String(text))
                    if call["expected"].get("stringSha256").is_some() =>
                {
                    Answer::Text(text)
                }
                answer => answer,
            });
            let mismatch = if let Some(error) = call.get("error") {
                match result {
                    Err(actual)
                        if actual.code.as_str() == error["code"].as_str().unwrap_or_default()
                            && actual.path == error["path"].as_str().unwrap_or_default() =>
                    {
                        None
                    }
                    other => Some(format!(
                        "expected {} at {}, got {}",
                        error["code"],
                        error["path"],
                        match other {
                            Err(e) => e.to_string(),
                            Ok(_) => "acceptance".to_owned(),
                        }
                    )),
                }
            } else {
                match result {
                    Err(error) => Some(error.to_string()),
                    Ok(answer) => match answer {
                        Answer::Text(text) => {
                            let expected = &call["expected"];
                            (sha256(text.as_bytes()) != expected["stringSha256"].as_str().unwrap()
                                || text.len() as u64 != expected["bytes"].as_u64().unwrap())
                            .then(|| {
                                format!(
                                    "text mismatch expected{} got{} bytes{}",
                                    expected["stringSha256"],
                                    sha256(text.as_bytes()),
                                    text.len()
                                )
                            })
                        }
                        Answer::Void => (call["expected"]["undefined"] != true)
                            .then(|| "unexpected void".to_owned()),
                        Answer::Value(value) => {
                            let source = call["expected"]["json"].as_str().unwrap_or_else(|| {
                                panic!("missing expected value for {name} {}", call["op"])
                            });
                            let expected = unpack(
                                &decode_json(source.as_bytes(), JsonProfile::Intuitif).unwrap(),
                            );
                            (value != expected).then(|| {
                                format!(
                                    "value mismatch expected{} got{}",
                                    sha256(
                                        &encode_json(
                                            &expected,
                                            JsonFormat::CanonicalSorted,
                                            MAX_BYTES
                                        )
                                        .unwrap()
                                    ),
                                    sha256(
                                        &encode_json(
                                            &value,
                                            JsonFormat::CanonicalSorted,
                                            MAX_BYTES
                                        )
                                        .unwrap()
                                    )
                                )
                            })
                        }
                    },
                }
            };
            if let Some(message) = mismatch {
                failures.push(format!("{name} /{} {}: {message}", index, call["op"]));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn source_operand_mutations_and_coherent_arbitrary_decimal_ids_are_checked_directly() {
    let mut document = minimal_document();
    let base = produce(&encoded(&document), None, None).unwrap();
    assert!(!base.summary[0].may_enter);
    insert_service_call(&mut document);
    let reached = produce(&encoded(&document), None, None).unwrap();
    assert!(reached.summary[0].may_enter);
    assert!(emit_lean(&reached).unwrap().starts_with("-- Generated by Horatio proof-tooling intuitif operational from strictly decoded ordinary LLBC.\n"));
    for invalid in [json!(0), json!(false), Value::Null, json!([])] {
        let mut bad = document.clone();
        bad["translated"]["options"]["rustc_args"] = json!([invalid]);
        assert_eq!(
            produce(&encoded(&bad), None, None).unwrap_err().code,
            Code::MalformedSyntax
        );
    }
    let mut stale = serde_json::to_value(&reached.summary).unwrap();
    for row in stale.as_array_mut().unwrap() {
        row["mayEnter"] = json!(false);
    }
    assert!(!candidate_is_postfixed(
        &reached,
        &json!({"scope":reached.scope,"entries":stale})
    ));
    for field in ["argument", "destination", "extra-place-field"] {
        let mut bad = document.clone();
        let call = &mut bad["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"]
            [0]["kind"]["Call"]["call"];
        match field {
            "argument" => call["args"][0]["Copy"]["ty"] = helpers::bool_ty(),
            "destination" => call["dest"]["ty"] = helpers::bool_ty(),
            _ => call["dest"]["unchecked"] = json!(true),
        }
        let error = produce(&encoded(&bad), None, None).unwrap_err();
        assert!(
            matches!(error.code, Code::TypeBinding | Code::UnknownSemanticFields),
            "{field}: {error}"
        );
    }
    fn replace_references(value: &mut Value, id: &Value) {
        if let Some(map) = value.as_object_mut() {
            for key in ["Fun", "Regular"] {
                if map.get(key) == Some(&json!(1)) {
                    map.insert(key.to_owned(), id.clone());
                }
            }
            for value in map.values_mut() {
                replace_references(value, id);
            }
        } else if let Some(values) = value.as_array_mut() {
            for value in values {
                replace_references(value, id);
            }
        }
    }
    let decimal = "18446744073709551617001";
    let id = Value::Number(decimal.parse().unwrap());
    replace_references(&mut document, &id);
    document["translated"]["fun_decls"][1]["def_id"] = id.clone();
    let large = produce(&encoded(&document), None, None).unwrap();
    assert!(large.summary[0].may_enter);
    assert_eq!(large.callables[1].declaration.as_decimal(), decimal);
    let decoded: DeclarationId = serde_json::from_value(id.clone()).unwrap();
    assert_eq!(decoded.as_decimal(), decimal);
    let boundary = Value::Number("9".repeat(4300).parse().unwrap());
    let boundary_id = DeclarationId::parse(&boundary, "ID boundary").unwrap();
    assert_eq!(serde_json::to_value(&boundary_id).unwrap(), boundary);
    let overflow = Value::Number("9".repeat(4301).parse().unwrap());
    assert!(DeclarationId::parse(&overflow, "ID boundary").is_err());
    assert!(
        emit_lean(&large)
            .unwrap()
            .contains(&format!("declaration := {decimal}"))
    );
    let two = DeclarationId::parse(&json!(2), "test").unwrap();
    let ten = DeclarationId::parse(&json!(10), "test").unwrap();
    assert!(two < ten);
    for invalid in [json!(-1), json!(decimal), json!([1]), json!({"value":1})] {
        let expected = if invalid.is_object() {
            Code::UnknownSemanticFields
        } else {
            Code::Index
        };
        let mut bad = document.clone();
        bad["translated"]["fun_decls"][1]["def_id"] = invalid;
        assert_eq!(
            produce(&encoded(&bad), None, None).unwrap_err().code,
            expected
        );
    }
}

#[test]
fn coherent_trait_references_and_retained_naturals_preserve_arbitrary_decimal_width() {
    let large = Value::Number("18446744073709551616".parse().unwrap());
    let mut document = document_for("exact typed From callback closes its source implementation");
    let original = produce(&encoded(&document), None, None).unwrap();
    let id = document["translated"]["trait_impls"]
        .as_array()
        .unwrap()
        .iter()
        .find(|v| !v.is_null())
        .unwrap()["def_id"]
        .clone();
    fn rename(value: &mut Value, old: &Value, new: &Value, names: &mut usize) {
        if let Some(map) = value.as_object_mut() {
            if let Some(implementation) = map.get_mut("Impl").and_then(Value::as_object_mut)
                && implementation.get("Trait") == Some(old)
            {
                implementation.insert("Trait".to_owned(), new.clone());
                *names += 1;
            }
            if let Some(reference) = map.get_mut("TraitImpl") {
                if reference == old {
                    *reference = new.clone();
                } else if let Some(reference) = reference.as_object_mut()
                    && reference.get("id") == Some(old)
                {
                    reference.insert("id".to_owned(), new.clone());
                }
            }
            if let Some(reference) = map.get_mut("impl_ref").and_then(Value::as_object_mut)
                && reference.get("id") == Some(old)
            {
                reference.insert("id".to_owned(), new.clone());
            }
            for value in map.values_mut() {
                rename(value, old, new, names);
            }
        } else if let Some(values) = value.as_array_mut() {
            for value in values {
                rename(value, old, new, names);
            }
        }
    }
    let mut names = 0;
    rename(&mut document, &id, &large, &mut names);
    for row in document["translated"]["trait_impls"]
        .as_array_mut()
        .unwrap()
    {
        if row["def_id"] == id {
            row["def_id"] = large.clone();
        }
    }
    assert!(names > 0, "fixture must exercise Impl.Trait name lookup");
    let renamed = produce(&encoded(&document), None, None).unwrap();
    assert_eq!(renamed.summary, original.summary);
    assert!(renamed.contracts.iter().any(|c| !c.callbacks.is_empty()));
    let mut retained = minimal_document();
    retained["translated"]["fun_decls"][0]["item_meta"]["name"][1]["Ident"][1] = large.clone();
    retained["translated"]["fun_decls"][0]["item_meta"]["span"]["data"]["beg"]["line"] =
        large.clone();
    retained["translated"]["fun_decls"][0]["item_meta"]["span"]["data"]["beg"]["col"] =
        large.clone();
    let body = &mut retained["translated"]["fun_decls"][0]["body"]["Structured"];
    body["body"]["id"] = large.clone();
    body["body"]["statements"][0]["id"] = large.clone();
    body["bound_body_regions"] = Value::Number("18446744073709551617".parse().unwrap());
    let local = json!({"index":2,"name":"unused","span":body["span"],"ty":{"Ref":[{"Body":large},body["locals"]["locals"][1]["ty"],"Shared"]}});
    body["locals"]["locals"].as_array_mut().unwrap().push(local);
    let accepted = produce(&encoded(&retained), None, None).unwrap();
    assert!(!accepted.summary[0].may_enter);
    let text = canonical(&serde_json::to_value(&accepted).unwrap()).unwrap();
    assert!(text.contains("18446744073709551616"));
    assert!(text.contains("18446744073709551617"));
    for invalid in [json!(-1), json!("18446744073709551616")] {
        let mut broken = retained.clone();
        broken["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["id"] = invalid;
        assert_eq!(
            produce(&encoded(&broken), None, None).unwrap_err().code,
            Code::Index
        );
    }
}

#[test]
fn emitter_owned_template_rewrite_uses_all_ecmascript_line_starts() {
    for separator in ["\n", "\r", "\u{2028}", "\u{2029}"] {
        let source =
            format!("def first := 0{separator}private def second := 1{separator}def third := 2");
        assert_eq!(
            noncomputable_template(&source),
            format!(
                "noncomputable def first := 0{separator}private noncomputable def second := 1{separator}noncomputable def third := 2"
            )
        );
    }
}

fn all_statements(projection: &Value) -> Vec<&Value> {
    fn visit<'a>(value: &'a Value, out: &mut Vec<&'a Value>) {
        out.push(value);
        let (tag, v) = variant(value, "test").unwrap();
        match tag {
            "block" | "switch" => {
                for child in v[if tag == "block" {
                    "statements"
                } else {
                    "branches"
                }]
                .as_array()
                .unwrap()
                {
                    visit(child, out)
                }
            }
            "loop" => visit(&v["body"], out),
            "call" => visit(&v["onUnwind"], out),
            _ => {}
        }
    }
    let mut out = Vec::new();
    for c in projection["callables"].as_array().unwrap() {
        if let Some(body) = c["body"].get("structured") {
            visit(body, &mut out);
        }
    }
    out
}
fn carriers(source: &str) -> BTreeMap<String, String> {
    let re =
        regex::Regex::new(r"^(?:private )?noncomputable def ([A-Za-z_][A-Za-z_0-9]*) : .* := ")
            .unwrap();
    let mut result = BTreeMap::new();
    for line in source.lines() {
        if let Some(c) = re.captures(line) {
            let name = &c[1];
            if [
                "characters_",
                "sharedText_",
                "payload_",
                "identity_",
                "primitive_",
                "site_",
                "operation_",
                "statement_",
                "body_",
                "callable_",
                "contract_",
                "entry_",
            ]
            .iter()
            .any(|p| name.starts_with(p))
                || ["captureScope", "presented", "primitives", "certificate"].contains(&name)
            {
                assert!(result.insert(name.to_owned(), line.to_owned()).is_none());
            }
        }
    }
    result
}

fn visit_mut(value: &mut Value, action: &mut impl FnMut(&mut Value)) {
    action(value);
    let tag = value.as_object().unwrap().keys().next().unwrap().clone();
    let v = &mut value[&tag];
    match tag.as_str() {
        "block" | "switch" => {
            for child in v[if tag == "block" {
                "statements"
            } else {
                "branches"
            }]
            .as_array_mut()
            .unwrap()
            {
                visit_mut(child, action)
            }
        }
        "loop" => visit_mut(&mut v["body"], action),
        "call" => visit_mut(&mut v["onUnwind"], action),
        _ => {}
    }
}
fn each_statement_mut(projection: &mut Value, mut action: impl FnMut(&mut Value)) {
    for callable in projection["callables"].as_array_mut().unwrap() {
        if let Some(statement) = callable["body"].get_mut("structured") {
            visit_mut(statement, &mut action);
        }
    }
}

#[test]
fn payload_identity_primitive_and_summary_mutations_change_actual_carriers() {
    let baseline = fixture_projection(
        "DeclaredFragment.test_emitted_data_changes_even_when_proof_views_and_root_summary_do_not",
    );
    let original = carriers(&emit_lean(&baseline).unwrap());
    let value = serde_json::to_value(&baseline).unwrap();
    for field in [
        "operation-source",
        "destination",
        "operand",
        "block-source",
        "identity",
        "primitive-key",
        "summary",
    ] {
        let mut changed = value.clone();
        match field {
            "identity" => {
                let target = all_statements(&changed)
                    .iter()
                    .find_map(|s| s.get("call"))
                    .unwrap()["site"]["target"]
                    .clone();
                let update = |identity: &mut Value| {
                    identity["genericArgs"] = json!({"fidelity-control":"generic"});
                    identity["traitBindings"] = json!({"fidelity-control":"trait"});
                    identity["provenance"] = json!({"fidelity-control":"provenance"});
                };
                for callable in changed["callables"].as_array_mut().unwrap() {
                    if callable["instance"] == target {
                        update(&mut callable["identity"]);
                    }
                }
                each_statement_mut(&mut changed, |s| {
                    if let Some(call) = s.get_mut("call")
                        && call["site"]["target"] == target
                    {
                        update(&mut call["site"]["expected"]);
                    }
                });
            }
            "primitive-key" => {
                let old = all_statements(&changed)
                    .iter()
                    .find_map(|s| s.get("atom"))
                    .unwrap()["primitive"]
                    .clone();
                each_statement_mut(&mut changed, |s| {
                    if let Some(atom) = s.get_mut("atom")
                        && atom["primitive"] == old
                    {
                        atom["primitive"]["builtin"]["instantiation"] =
                            json!({"fidelity-control":"key"});
                    }
                });
                for contract in changed["contracts"].as_array_mut().unwrap() {
                    if contract["key"] == old {
                        contract["key"]["builtin"]["instantiation"] =
                            json!({"fidelity-control":"key"});
                    }
                }
            }
            "summary" => {
                let root = changed["scope"]["root"].clone();
                let summary = changed["summary"]
                    .as_array_mut()
                    .unwrap()
                    .iter_mut()
                    .find(|s| s["instance"] != root)
                    .unwrap();
                summary["mayEnter"] = json!(true);
            }
            _ => {
                let mut done = false;
                each_statement_mut(&mut changed, |statement| {
                    if done {
                        return;
                    }
                    match field {
                        "operation-source" => {
                            if let Some(atom) = statement.get_mut("atom") {
                                atom["payload"] = json!({"fidelity-control":"operation"});
                                done = true;
                            }
                        }
                        "destination" => {
                            if let Some(atom) = statement.get_mut("atom") {
                                atom["destination"]["payload"] =
                                    json!({"fidelity-control":"destination"});
                                done = true;
                            }
                        }
                        "operand" => {
                            if let Some(call) = statement.get_mut("call") {
                                call["site"]["arguments"][0]["payload"] =
                                    json!({"fidelity-control":"operand"});
                                done = true;
                            }
                        }
                        "block-source" => {
                            if let Some(block) = statement.get_mut("block") {
                                block["payload"] = json!({"fidelity-control":"block"});
                                done = true;
                            }
                        }
                        _ => unreachable!(),
                    }
                });
                assert!(done);
            }
        }
        let projection = super::super::model::from_value(&changed).unwrap();
        assert!(!projection.summary[projection.scope.root.0].may_enter);
        assert_eq!(projection.source, baseline.source);
        let emitted = emit_lean(&projection).unwrap();
        assert!(emitted.contains("rootSummary : summary certificate presented.scope.root = false"));
        assert_ne!(carriers(&emitted), original, "{field}");
    }
    let corpus = corpus();
    let group = corpus["groups"]
        .as_array()
        .unwrap()
        .iter()
        .find(|g| g["name"] == "DeclaredFragment.test_equivalent_capture_output_path_relocation")
        .unwrap();
    let outputs = group["calls"]
        .as_array()
        .unwrap()
        .iter()
        .map(|i| &corpus["calls"][i.as_u64().unwrap() as usize])
        .filter(|c| c["op"] == "emitter.emitLean")
        .map(|c| match execute(c).unwrap() {
            Answer::Text(text) => text,
            _ => unreachable!(),
        })
        .collect::<Vec<_>>();
    assert_eq!(outputs.len(), 2);
    assert_eq!(outputs[0], outputs[1]);
}

#[test]
fn original_view_rank_witness_batch_and_payload_assertions_hold_directly() {
    let projection =
        fixture_projection("DeclaredFragment.test_views_preserve_all_validation_and_entry_inputs");
    let value = serde_json::to_value(&projection).unwrap();
    let statements = all_statements(&value);
    let atom = statements.iter().find_map(|s| s.get("atom")).unwrap();
    let site = statements.iter().find_map(|s| s.get("call")).unwrap()["site"].clone();
    let mut operation = atom.clone();
    operation["arguments"] = json!([{"ty":helpers::unit(),"payload":"operand"}]);
    let mut detail = operation.clone();
    detail["payload"] = json!("source");
    detail["arguments"][0]["payload"] = json!("changed");
    detail["destination"]["payload"] = json!("destination");
    assert_eq!(
        proofs::operation_validation_key(&operation).unwrap(),
        proofs::operation_validation_key(&detail).unwrap()
    );
    for field in ["primitive", "argument", "destination"] {
        let mut changed = operation.clone();
        match field {
            "primitive" => {
                changed["primitive"]["builtin"]["instantiation"] = json!({"changed":true})
            }
            "argument" => changed["arguments"][0]["ty"] = json!({"changed":true}),
            _ => changed["destination"]["ty"] = json!({"changed":true}),
        };
        assert_ne!(
            proofs::operation_validation_key(&operation).unwrap(),
            proofs::operation_validation_key(&changed).unwrap()
        );
    }
    for field in [
        "target",
        "provenance",
        "genericArgs",
        "traitBindings",
        "signature",
    ] {
        let mut changed = site.clone();
        if field == "target" {
            changed["target"] = json!(site["target"].as_u64().unwrap() + 1);
        } else {
            changed["expected"][field] = json!({"changed":true});
        }
        assert_ne!(
            proofs::call_validation_key(&site).unwrap(),
            proofs::call_validation_key(&changed).unwrap()
        );
    }
    let left = json!({"call":{"site":site,"onUnwind":{"exit":{"kind":"return","payload":null}}}});
    let mut right = json!({"loop":{"body":left,"payload":"different control"}});
    assert_ne!(
        proofs::statement_validation_key(&left).unwrap(),
        proofs::statement_validation_key(&right).unwrap()
    );
    assert_eq!(
        proofs::statement_entry_key(&left).unwrap(),
        proofs::statement_entry_key(&right).unwrap()
    );
    right["loop"]["body"]["call"]["site"]["target"] = json!(999);
    assert_ne!(
        proofs::statement_entry_key(&left).unwrap(),
        proofs::statement_entry_key(&right).unwrap()
    );
    let source = emit_lean(&projection).unwrap();
    let atoms = statements
        .iter()
        .filter_map(|s| s.get("atom"))
        .map(|a| canonical(a).unwrap())
        .collect::<std::collections::BTreeSet<_>>();
    assert!(atoms.len() > 1);
    assert_eq!(
        carriers(&source)
            .keys()
            .filter(|name| name.starts_with("operation_"))
            .count(),
        atoms.len()
    );
    assert_eq!(
        regex::Regex::new(r"private theorem operation_[0-9]+Valid :")
            .unwrap()
            .find_iter(&source)
            .count(),
        1
    );
    assert!(
        source.contains("StatementGood.of_validationViewEq")
            && source.contains("StatementBound.of_entryDependenciesEq")
    );
    let views = statements
        .iter()
        .map(|s| canonical(&proofs::statement_entry_key(s).unwrap()).unwrap())
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(
        regex::Regex::new(r"private theorem statement_[0-9]+Bound ")
            .unwrap()
            .find_iter(&source)
            .count(),
        views.len()
    );
    let mut reordered = projection.clone();
    let original = reordered.summary.clone();
    reordered.callables.reverse();
    reordered.contracts.reverse();
    assert_eq!(
        compute_summary(&reordered.callables, &reordered.contracts, &reordered.scope).unwrap(),
        original
    );
    assert!(candidate_is_postfixed(
        &reordered,
        &json!({"scope":reordered.scope,"entries":original})
    ));
    let plan = Plan::new(&serde_json::to_value(&reordered).unwrap()).unwrap();
    for info in [&plan.identity, &plan.primitive] {
        for (index, record) in info.records.iter().enumerate() {
            let mut tree = info.tree.as_ref().unwrap();
            let rank = loop {
                match tree {
                    plan::Tree::Leaf { rank, .. } => break *rank,
                    plan::Tree::Branch {
                        field,
                        offset,
                        branches,
                        ..
                    } => {
                        let bytes = record.get(*field).map(String::as_bytes).unwrap_or_default();
                        let coordinate = if *offset == -1 {
                            Some(bytes.len())
                        } else {
                            bytes.get(*offset as usize).map(|b| usize::from(*b))
                        };
                        if let Some((_, child)) = branches
                            .iter()
                            .find(|(value, _)| Some(*value) == coordinate)
                        {
                            tree = child;
                        } else {
                            break 0;
                        }
                    }
                }
            };
            assert_eq!(rank, info.ranks[&index]);
        }
    }
    let commands = (0..129)
        .map(|i| format!("private theorem item_{i} : {i} = {i} := by rfl\n"))
        .collect::<Vec<_>>();
    let batched = batches(&commands, "\n");
    assert_eq!(
        batched
            .replace("operational_batch {\n", "")
            .replace("\n}\n", ""),
        commands.join("\n")
    );
    assert_eq!(batched.matches("operational_batch {\n").count(), 3);
    assert!(batches(&[], "\n").is_empty());
    for source in [source, emit_lean(&reordered).unwrap()] {
        assert_eq!(source.matches("#guard_msgs in").count(), 6);
        assert!(!source.contains("native_decide") && !source.contains("acceptedFromInvariants"));
        for group in source.split("operational_batch {\n").skip(1) {
            let batch = group.split("\n}\n").next().unwrap();
            assert!(
                batch
                    .lines()
                    .filter(|s| s.starts_with("private noncomputable def ")
                        || s.starts_with("private theorem "))
                    .count()
                    <= 64
            );
            assert!(
                !batch.contains("#guard_msgs") && !batch.contains("theorem certificateAccepted")
            );
        }
    }
}

#[test]
fn whole_actual_pinned_llbc_projection_and_emission_are_byte_exact() {
    let raw = include_bytes!("../fixtures/intuitif-capture.json");
    let reference = decode_json(
        include_bytes!("../fixtures/actual-projection-reference.json"),
        JsonProfile::Intuitif,
    )
    .unwrap();
    let projection = produce(raw, None, None).unwrap();
    assert_eq!(
        projection.callables.len() as u64,
        reference["instances"].as_u64().unwrap()
    );
    assert_eq!(
        projection.contracts.len() as u64,
        reference["contracts"].as_u64().unwrap()
    );
    let value = serde_json::to_value(&projection).unwrap();
    assert_eq!(
        sha256(canonical(&value).unwrap().as_bytes()),
        reference["projectionSha256"].as_str().unwrap()
    );
    let lean = emit_lean_with_options(
        &projection,
        "Intuitif.OperationalCapture",
        "intuitif-operational.cjs",
    )
    .unwrap();
    assert_eq!(
        lean.len() as u64,
        reference["emittedBytes"].as_u64().unwrap()
    );
    assert_eq!(
        sha256(lean.as_bytes()),
        reference["emittedSha256"].as_str().unwrap()
    );
}

fn payload_marker_literals() -> [&'static str; 10] {
    [
        "%PAYLOAD_184467440737095516160%",
        "%PAYLOAD_999999999%",
        "%PAYLOAD_0%",
        "mixed %PAYLOAD_0% / %PAYLOAD_1% / %PAYLOAD_0%",
        "λ %PAYLOAD_0%\u{2028}終 %PAYLOAD_999999999%",
        "x\u{2028}def keep_literal := 0",
        "x\u{2028}private def keep_literal := 0",
        "x\u{2029}def keep_literal := 0",
        "x\u{2029}private def keep_literal := 0",
        "%PAYLOAD_0% x\u{2029}private def keep_literal := 0",
    ]
}

#[test]
fn emitter_repair_payload_markers_in_producer_labels_are_literal() {
    let projection = fixture_projection("zero fragment remains conservative false");
    for label in payload_marker_literals() {
        let source = emit_lean_with_options(&projection, "MarkerLabel", label).unwrap();
        assert!(source.starts_with(&format!(
            "-- Generated by {label} from strictly decoded ordinary LLBC.\n"
        )));
    }
}

#[test]
fn emitter_repair_payload_markers_in_identity_and_source_literals_are_opaque() {
    fn replace_identities(value: &mut Value, replacements: &[(Value, Value)]) {
        if let Some((_, replacement)) = replacements.iter().find(|(old, _)| value == old) {
            *value = replacement.clone();
            return;
        }
        match value {
            Value::Object(fields) => {
                for value in fields.values_mut() {
                    replace_identities(value, replacements);
                }
            }
            Value::Array(values) => {
                for value in values {
                    replace_identities(value, replacements);
                }
            }
            _ => {}
        }
    }
    for literal in payload_marker_literals() {
        let mut value = serde_json::to_value(fixture_projection(
            "zero fragment remains conservative false",
        ))
        .unwrap();
        let replacements = value["callables"]
            .as_array()
            .unwrap()
            .iter()
            .enumerate()
            .map(|(i, callable)| {
                let old = callable["identity"].clone();
                let mut new = old.clone();
                new["name"] = json!(literal);
                // Distinguish identities by short provenance, ensuring the name is
                // emitted as an actual quoted literal rather than shared characters.
                new["provenance"] = json!(i);
                (old, new)
            })
            .collect::<Vec<_>>();
        replace_identities(&mut value, &replacements);
        value["source"] = json!({"literal":literal});
        let projection: Projection = serde_json::from_value(value).unwrap();
        let source = emit_lean(&projection).unwrap();
        assert!(
            source.contains(&format!("name := {}", quoted(literal))),
            "{literal:?}"
        );
        assert!(source.contains(&format!(
            "source := (.string {})",
            quoted(&canonical(&projection.source).unwrap())
        )));
    }
}

#[test]
fn emitter_repair_unicode_payload_declaration_prefixes_remain_literal() {
    for literal in payload_marker_literals().into_iter().skip(5) {
        let mut projection = fixture_projection("zero fragment remains conservative false");
        projection.source = json!({"literal":literal});
        let source = emit_lean(&projection).unwrap();
        assert!(
            source.contains(&format!(
                "source := (.string {})",
                quoted(&canonical(&projection.source).unwrap())
            )),
            "{literal:?}"
        );
    }
}
