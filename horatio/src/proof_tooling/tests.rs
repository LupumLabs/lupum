use super::*;
use serde_json::json;

#[test]
fn declared_json_depth_boundaries_are_safe_on_an_ordinary_test_thread() {
    for (profile, limit) in [
        (JsonProfile::Intuitif, 384),
        (JsonProfile::CausalMerge, 512),
    ] {
        let text = format!("{}0{}", "[".repeat(limit), "]".repeat(limit));
        let value = decode_json(text.as_bytes(), profile).unwrap();
        assert_eq!(
            encode_json(&value, JsonFormat::InsertionCompact, MAX_BYTES).unwrap(),
            text.as_bytes()
        );
        for depth in [limit + 1, limit + 2, limit + 256] {
            let text = format!("{}0{}", "[".repeat(depth), "]".repeat(depth));
            assert_eq!(
                decode_json(text.as_bytes(), profile).unwrap_err().code,
                ErrorCode::ResourceLimit
            );
        }
    }
}

#[test]
fn sharing_expansion_is_arena_bounded_and_materialized_without_recursion() {
    let text = format!("{}0{}", "[".repeat(384), "]".repeat(384));
    let value = decode_json(text.as_bytes(), JsonProfile::Intuitif).unwrap();
    assert_eq!(resolve_sharing(&value).unwrap(), value);
    let mut definitions = vec![json!({"HashConsedValue":[0,null]})];
    for id in 1..=1024 {
        definitions.push(json!({"HashConsedValue":[id,[{"Deduplicated":id-1}]]}));
    }
    assert_eq!(
        resolve_sharing(&json!(definitions)).unwrap_err().code,
        ErrorCode::ResourceLimit
    );
}

fn shared_copies(payload: serde_json::Value, copies: usize) -> serde_json::Value {
    let mut values = vec![json!({"HashConsedValue": [0, payload]})];
    values.extend((1..copies).map(|_| json!({"Deduplicated": 0})));
    serde_json::Value::Array(values)
}

fn assert_payload_refusal(value: &serde_json::Value) {
    let error = resolve_sharing(value).unwrap_err();
    assert_eq!(error.code, ErrorCode::ResourceLimit);
    assert_eq!(error.path, "$");
    assert_eq!(error.detail, "sharing expansion exceeds payload byte bound");
}

#[test]
fn sharing_refuses_gibibyte_string_number_and_key_amplification_before_cloning() {
    let megabyte = 1024 * 1024;
    let mut object = serde_json::Map::new();
    object.insert("k".repeat(megabyte), serde_json::Value::Null);
    for payload in [
        serde_json::Value::String("s".repeat(megabyte)),
        serde_json::from_str(&"9".repeat(megabyte)).unwrap(),
        serde_json::Value::Object(object),
    ] {
        // The source owns one large payload, while its expanded result would
        // own 8193 MiB. Only the small source and arena are ever constructed.
        let value = shared_copies(payload, 8193);
        assert_payload_refusal(&value);
    }
}

#[test]
fn sharing_owned_payload_limit_admits_exact_boundary_and_refuses_one_more_byte() {
    let piece_bytes = MAX_EXPANDED_PAYLOAD_BYTES / 1024;
    assert_eq!(piece_bytes * 1024, MAX_EXPANDED_PAYLOAD_BYTES);
    let mut value = shared_copies(serde_json::Value::String("s".repeat(piece_bytes)), 1024);
    for short_by in [1, 0] {
        value.as_array_mut().unwrap()[1023] =
            serde_json::Value::String("s".repeat(piece_bytes - short_by));
        let expanded = resolve_sharing(&value).unwrap();
        assert_eq!(expanded.as_array().unwrap().len(), 1024);
        assert_eq!(
            expanded
                .as_array()
                .unwrap()
                .iter()
                .map(|v| v.as_str().unwrap().len())
                .sum::<usize>(),
            MAX_EXPANDED_PAYLOAD_BYTES - short_by
        );
    }
    value.as_array_mut().unwrap().push(json!("x"));
    assert_payload_refusal(&value);
}

#[test]
fn sharing_nested_definitions_charge_every_occurrence_without_expanding_them() {
    let mut values = vec![json!({"HashConsedValue": [0, "x".repeat(1024 * 1024)]})];
    for id in 1..=7 {
        values.push(json!({"HashConsedValue": [id, [
            {"Deduplicated": id - 1}, {"Deduplicated": id - 1}
        ]]}));
    }
    assert_payload_refusal(&serde_json::Value::Array(values));

    let mut values = vec![json!({"HashConsedValue": [0, null]})];
    for id in 1..=21 {
        values.push(json!({"HashConsedValue": [id, [
            {"Deduplicated": id - 1}, {"Deduplicated": id - 1}
        ]]}));
    }
    let error = resolve_sharing(&serde_json::Value::Array(values)).unwrap_err();
    assert_eq!(error.code, ErrorCode::ResourceLimit);
    assert_eq!(error.detail, "sharing expansion exceeds node bound");
}

#[test]
fn sharing_keeps_value_bytes_and_reference_refusals_with_bounded_diagnostic_paths() {
    let value = json!([
        {"HashConsedValue": [0, {"é": "😀", "number": 123456789012345678901234567890_u128}]},
        {"Deduplicated": 0}
    ]);
    let expanded = resolve_sharing(&value).unwrap();
    assert_eq!(expanded[0], expanded[1]);
    assert_eq!(
        encode_json(&expanded, JsonFormat::InsertionCompact, 1024).unwrap(),
        "[{\"é\":\"😀\",\"number\":123456789012345678901234567890},{\"é\":\"😀\",\"number\":123456789012345678901234567890}]".as_bytes()
    );

    let mut object = serde_json::Map::new();
    object.insert(
        "k".repeat(1024 * 1024),
        json!(vec![serde_json::Value::Null; 8192]),
    );
    let value = serde_json::Value::Object(object);
    // Copying this key into every pending child's path would itself amplify
    // memory before the payload checks, even without any sharing wrappers.
    assert_eq!(resolve_sharing(&value).unwrap(), value);

    for (value, code, path) in [
        (
            json!({"outer": {"HashConsedValue": [0, null], "extra": false}}),
            ErrorCode::Fields,
            "$.outer",
        ),
        (
            json!({"outer": [{"Deduplicated": 7}]}),
            ErrorCode::MissingSharingReference,
            "$",
        ),
        (
            json!([{ "HashConsedValue": [0, null] }, { "HashConsedValue": [0, true] }]),
            ErrorCode::DuplicateSharingId,
            "$[0]",
        ),
        (
            json!({"HashConsedValue": [0, {"Deduplicated": 0}]}),
            ErrorCode::CyclicSharing,
            "$",
        ),
    ] {
        let error = resolve_sharing(&value).unwrap_err();
        assert_eq!(error.code, code);
        assert_eq!(error.path, path);
    }
}

#[test]
fn retained_actual_capture_remains_within_the_expanded_payload_budget() {
    let raw = decode_json(
        include_bytes!("../intuitif/fixtures/intuitif-capture.json"),
        JsonProfile::Intuitif,
    )
    .unwrap();
    let expanded = resolve_sharing(&raw).unwrap();
    let mut pending = vec![&expanded];
    let mut payload = 0usize;
    while let Some(value) = pending.pop() {
        match value {
            serde_json::Value::String(text) => payload += text.len(),
            serde_json::Value::Number(number) => payload += number.as_str().len(),
            serde_json::Value::Array(values) => pending.extend(values),
            serde_json::Value::Object(values) => {
                payload += values.keys().map(String::len).sum::<usize>();
                pending.extend(values.values());
            }
            _ => {}
        }
    }
    assert!(payload <= MAX_EXPANDED_PAYLOAD_BYTES);
    println!(
        "retained real LLBC expanded payload: {payload}/{} bytes; headroom {} bytes",
        MAX_EXPANDED_PAYLOAD_BYTES,
        MAX_EXPANDED_PAYLOAD_BYTES - payload
    );
}

#[test]
fn serialization_profiles_keep_their_distinct_key_and_escape_domains() {
    let value = decode_json(
        r#"{"z":"😀","10":1,"2":2,"a":"é"}"#.as_bytes(),
        JsonProfile::Intuitif,
    )
    .unwrap();
    assert_eq!(
        String::from_utf8(encode_json(&value, JsonFormat::CanonicalSorted, 1024).unwrap()).unwrap(),
        "{\"10\":1,\"2\":2,\"a\":\"é\",\"z\":\"😀\"}"
    );
    assert_eq!(
        String::from_utf8(encode_json(&value, JsonFormat::InsertionCompact, 1024).unwrap())
            .unwrap(),
        "{\"2\":2,\"10\":1,\"z\":\"😀\",\"a\":\"é\"}"
    );
    // The maintained Node preparer sorts object construction, then stringify
    // enumerates array-index keys first. Preserve that actual manifest format.
    assert_eq!(
        String::from_utf8(encode_json(&value, JsonFormat::SortedAsciiPretty, 1024).unwrap())
            .unwrap(),
        "{\n  \"2\": 2,\n  \"10\": 1,\n  \"a\": \"\\u00e9\",\n  \"z\": \"\\ud83d\\ude00\"\n}"
    );
}

#[test]
fn malformed_json_syntax_stays_separate_from_excluded_numbers_and_surrogates() {
    for text in ["1.", "1e", "1e+", "1e-", r#""\ud800\uzzzz""#] {
        assert_eq!(
            decode_json(text.as_bytes(), JsonProfile::Intuitif)
                .unwrap_err()
                .code,
            ErrorCode::Json,
            "{text}"
        );
    }
    for text in ["1.0", "1e0", "1e-0"] {
        assert_eq!(
            decode_json(text.as_bytes(), JsonProfile::Intuitif)
                .unwrap_err()
                .code,
            ErrorCode::Number,
            "{text}"
        );
    }
    assert_eq!(
        decode_json(br#""\ud800""#, JsonProfile::Intuitif)
            .unwrap_err()
            .code,
        ErrorCode::Unicode
    );
}
