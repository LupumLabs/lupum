use super::*;
use proptest::prelude::*;
use serde_json::{Map, Value};
use std::collections::BTreeMap;

fn limits(depth: usize, nodes: usize, output_bytes: usize) -> JcsLimits {
    JcsLimits::new(
        depth,
        NonZeroUsize::new(nodes).expect("nonzero node limit"),
        NonZeroUsize::new(output_bytes).expect("nonzero output limit"),
    )
}

fn canonicalizer() -> Canonicalizer {
    Canonicalizer::new(limits(32, 1_024, 64 * 1_024))
}

fn text(value: Result<CanonicalJson, CanonicalizationError>) -> String {
    value.expect("canonical value").into_string()
}

#[test]
fn scalars_render_plainly() {
    let canonicalizer = canonicalizer();
    assert_eq!(text(canonicalizer.null()), "null");
    assert_eq!(text(canonicalizer.boolean(true)), "true");
    assert_eq!(text(canonicalizer.boolean(false)), "false");
    assert_eq!(
        text(canonicalizer.integer(0i64.try_into().expect("safe integer"))),
        "0"
    );
    assert_eq!(
        text(canonicalizer.integer((-42i64).try_into().expect("safe integer"))),
        "-42"
    );
    assert_eq!(
        text(canonicalizer.integer(9007199254740991u64.try_into().expect("safe integer"))),
        "9007199254740991"
    );
}

#[test]
fn integer_domain_is_checked_before_canonicalization() {
    assert_eq!(
        JcsInteger::try_from(9007199254740991u64),
        Ok(JcsInteger(9007199254740991))
    );
    assert_eq!(
        JcsInteger::try_from(-9007199254740991i64),
        Ok(JcsInteger(-9007199254740991))
    );
    assert_eq!(
        JcsInteger::try_from(9007199254740992u64),
        Err(IntegerRangeError)
    );
    assert_eq!(
        JcsInteger::try_from(-9007199254740992i64),
        Err(IntegerRangeError)
    );
    assert_eq!(
        JcsInteger::try_from(9007199254740991i128),
        Ok(JcsInteger(9007199254740991))
    );
    assert_eq!(
        JcsInteger::try_from(9007199254740992i128),
        Err(IntegerRangeError)
    );
    assert_eq!(
        JcsInteger::try_from(9007199254740991u128),
        Ok(JcsInteger(9007199254740991))
    );
    assert_eq!(
        JcsInteger::try_from(9007199254740992u128),
        Err(IntegerRangeError)
    );
}

#[test]
fn strings_escape_per_rfc_8785() {
    let canonicalizer = canonicalizer();
    assert_eq!(text(canonicalizer.string("plain")), "\"plain\"");
    assert_eq!(text(canonicalizer.string("a\"b\\c")), "\"a\\\"b\\\\c\"");
    assert_eq!(
        text(canonicalizer.string("\u{8}\t\n\u{c}\r")),
        "\"\\b\\t\\n\\f\\r\""
    );
    assert_eq!(
        text(canonicalizer.string("\u{1}\u{1f}")),
        "\"\\u0001\\u001f\""
    );
    assert_eq!(text(canonicalizer.string("δ")), "\"δ\"");
}

#[test]
fn objects_sort_by_utf16_code_units() {
    let canonicalizer = canonicalizer();
    let value = canonicalizer.object(vec![
        (
            "\u{e000}".into(),
            canonicalizer.string("Hebrew").expect("canonical string"),
        ),
        (
            "\u{1f600}".into(),
            canonicalizer.string("Emoji").expect("canonical string"),
        ),
        (
            "€".into(),
            canonicalizer.string("Euro").expect("canonical string"),
        ),
        (
            "ö".into(),
            canonicalizer.string("Latin").expect("canonical string"),
        ),
        (
            "\u{80}".into(),
            canonicalizer.string("Control").expect("canonical string"),
        ),
        (
            "1".into(),
            canonicalizer.string("One").expect("canonical string"),
        ),
        (
            "\r".into(),
            canonicalizer
                .string("Carriage Return")
                .expect("canonical string"),
        ),
    ]);
    assert_eq!(
        text(value),
        "{\"\\r\":\"Carriage Return\",\"1\":\"One\",\"\u{80}\":\"Control\",\"ö\":\"Latin\",\"€\":\"Euro\",\"\u{1f600}\":\"Emoji\",\"\u{e000}\":\"Hebrew\"}"
    );
}

#[test]
fn programmatic_objects_have_canonical_order_and_unique_names() {
    let canonicalizer = canonicalizer();
    let object = canonicalizer
        .object(vec![
            (
                "\u{e000}".into(),
                canonicalizer
                    .integer(1i64.try_into().expect("safe integer"))
                    .expect("canonical integer"),
            ),
            (
                "\u{10000}".into(),
                canonicalizer
                    .integer(2i64.try_into().expect("safe integer"))
                    .expect("canonical integer"),
            ),
            (
                "a".into(),
                canonicalizer.boolean(true).expect("canonical boolean"),
            ),
        ])
        .expect("canonical object");
    assert_eq!(
        object.as_str(),
        "{\"a\":true,\"\u{10000}\":2,\"\u{e000}\":1}"
    );

    assert_eq!(
        canonicalizer.object(vec![
            ("same".into(), canonicalizer.null().expect("canonical null")),
            ("same".into(), canonicalizer.null().expect("canonical null")),
        ]),
        Err(CanonicalizationError::DuplicateMemberName)
    );
}

#[test]
fn utf16_order_handles_supplementary_prefixes() {
    let canonicalizer = canonicalizer();
    let object = canonicalizer
        .object(vec![
            (
                "\u{10001}".into(),
                canonicalizer.null().expect("canonical null"),
            ),
            (
                "\u{10000}a".into(),
                canonicalizer.null().expect("canonical null"),
            ),
            (
                "\u{10000}".into(),
                canonicalizer.null().expect("canonical null"),
            ),
        ])
        .expect("canonical object");
    assert_eq!(
        object.as_str(),
        "{\"\u{10000}\":null,\"\u{10000}a\":null,\"\u{10001}\":null}"
    );
}

#[test]
fn arrays_and_nesting_compose() {
    let canonicalizer = canonicalizer();
    let pair = canonicalizer
        .array(vec![
            canonicalizer.boolean(true).expect("canonical boolean"),
            canonicalizer.null().expect("canonical null"),
        ])
        .expect("canonical array");
    let inner = canonicalizer
        .object(vec![
            (
                "z".into(),
                canonicalizer
                    .integer(1i64.try_into().expect("safe integer"))
                    .expect("canonical integer"),
            ),
            ("a".into(), pair),
        ])
        .expect("canonical object");
    let outer = canonicalizer
        .array(vec![
            inner,
            canonicalizer.string("x").expect("canonical string"),
        ])
        .expect("canonical array");
    let admitted = canonicalizer
        .object(vec![("outer".into(), outer)])
        .expect("canonical object");
    assert_eq!(
        admitted.as_str(),
        "{\"outer\":[{\"a\":[true,null],\"z\":1},\"x\"]}"
    );
    assert_eq!(admitted.usage().max_depth(), 4);
    assert_eq!(admitted.usage().nodes(), 8);
    assert_eq!(admitted.usage().output_bytes(), admitted.as_bytes().len());
}

#[test]
fn limits_are_exact_and_decision_oriented() {
    assert!(Canonicalizer::new(limits(0, 1, 4)).null().is_ok());
    assert_eq!(
        Canonicalizer::new(limits(0, 1, 3)).null(),
        Err(CanonicalizationError::Limit(LimitExceeded::new(
            Resource::OutputBytes,
            3
        )))
    );

    let null = canonicalizer().null().expect("canonical null");
    assert!(
        Canonicalizer::new(limits(1, 2, 6))
            .array(vec![null])
            .is_ok()
    );
    let null = canonicalizer().null().expect("canonical null");
    assert_eq!(
        Canonicalizer::new(limits(0, 2, 6)).array(vec![null]),
        Err(CanonicalizationError::Limit(LimitExceeded::new(
            Resource::NestingDepth,
            0
        )))
    );
    let null = canonicalizer().null().expect("canonical null");
    assert_eq!(
        Canonicalizer::new(limits(1, 1, 6)).array(vec![null]),
        Err(CanonicalizationError::Limit(LimitExceeded::new(
            Resource::Nodes,
            1
        )))
    );
    assert_eq!(
        Canonicalizer::new(limits(1, 1, 1)).array(Vec::new()),
        Err(CanonicalizationError::Limit(LimitExceeded::new(
            Resource::OutputBytes,
            1
        )))
    );
    assert_eq!(
        Canonicalizer::new(limits(1, 1, 1)).object(Vec::new()),
        Err(CanonicalizationError::Limit(LimitExceeded::new(
            Resource::OutputBytes,
            1
        )))
    );

    let null = canonicalizer().null().expect("canonical null");
    assert_eq!(
        Canonicalizer::new(limits(1, 2, 8)).object(vec![("long member name".into(), null)]),
        Err(CanonicalizationError::Limit(LimitExceeded::new(
            Resource::OutputBytes,
            8
        )))
    );

    let empty_array = Canonicalizer::new(limits(1, 1, 2))
        .array(Vec::new())
        .expect("bounded empty array");
    assert_eq!(empty_array.as_str(), "[]");
    assert_eq!(
        empty_array.usage(),
        JcsUsage {
            max_depth: 1,
            nodes: 1,
            output_bytes: 2
        }
    );

    let empty_object = Canonicalizer::new(limits(1, 1, 2))
        .object(Vec::new())
        .expect("bounded empty object");
    assert_eq!(empty_object.as_str(), "{}");
    assert_eq!(
        empty_object.usage(),
        JcsUsage {
            max_depth: 1,
            nodes: 1,
            output_bytes: 2
        }
    );
}

#[test]
fn diagnostics_do_not_expose_canonical_contents_or_rejected_inputs() {
    let builder = canonicalizer();
    let canonical = builder.string("ledger secret").expect("canonical string");
    assert!(!format!("{canonical:?}").contains("ledger secret"));

    let error = JcsInteger::try_from(9007199254740992u64).expect_err("unsafe integer");
    assert!(!error.to_string().contains("9007199254740992"));

    let duplicate = builder
        .object(vec![
            (
                "sensitive name".into(),
                builder.null().expect("canonical null"),
            ),
            (
                "sensitive name".into(),
                builder.null().expect("canonical null"),
            ),
        ])
        .expect_err("duplicate name");
    assert!(!duplicate.to_string().contains("sensitive name"));
}

#[test]
fn composition_rechecks_the_receiving_policy() {
    let liberal = canonicalizer();
    let nested = liberal
        .array(vec![liberal.null().expect("canonical null")])
        .expect("canonical array");
    assert_eq!(
        Canonicalizer::new(limits(0, 3, 8)).array(vec![nested]),
        Err(CanonicalizationError::Limit(LimitExceeded::new(
            Resource::NestingDepth,
            0
        )))
    );
}

#[test]
fn flat_composition_rejects_depth_without_recursive_drop() {
    let builder = Canonicalizer::new(limits(8, 16, 64));
    let mut value = builder.null().expect("canonical null");
    for _ in 0..8 {
        value = builder.array(vec![value]).expect("bounded nesting");
    }
    assert_eq!(
        builder.array(vec![value]),
        Err(CanonicalizationError::Limit(LimitExceeded::new(
            Resource::NestingDepth,
            8
        )))
    );
}

#[derive(Clone, Debug)]
enum TestValue {
    Null,
    Bool(bool),
    Integer(i64),
    String(String),
    Array(Vec<Self>),
    Object(Vec<(String, Self)>),
}

fn arbitrary_json() -> impl Strategy<Value = TestValue> {
    let leaf = prop_oneof![
        Just(TestValue::Null),
        any::<bool>().prop_map(TestValue::Bool),
        (-10_000i64..=10_000).prop_map(TestValue::Integer),
        ".{0,24}".prop_map(TestValue::String),
    ];

    leaf.prop_recursive(4, 64, 8, |inner| {
        prop_oneof![
            prop::collection::vec(inner.clone(), 0..5).prop_map(TestValue::Array),
            prop::collection::btree_map("[a-z]{0,8}", inner, 0..5).prop_map(
                |members: BTreeMap<_, _>| { TestValue::Object(members.into_iter().collect()) }
            ),
        ]
    })
}

fn compose(
    canonicalizer: Canonicalizer,
    value: &TestValue,
) -> Result<CanonicalJson, CanonicalizationError> {
    match value {
        TestValue::Null => canonicalizer.null(),
        TestValue::Bool(value) => canonicalizer.boolean(*value),
        TestValue::Integer(value) => {
            canonicalizer.integer(JcsInteger::try_from(*value).expect("generated integer is safe"))
        }
        TestValue::String(value) => canonicalizer.string(value),
        TestValue::Array(values) => {
            let values = values
                .iter()
                .map(|value| compose(canonicalizer, value))
                .collect::<Result<Vec<_>, _>>()?;
            canonicalizer.array(values)
        }
        TestValue::Object(values) => {
            let values = values
                .iter()
                .map(|(name, value)| {
                    compose(canonicalizer, value).map(|value| (name.clone(), value))
                })
                .collect::<Result<Vec<_>, _>>()?;
            canonicalizer.object(values)
        }
    }
}

fn expected_shape(value: &TestValue) -> (usize, usize) {
    match value {
        TestValue::Null | TestValue::Bool(_) | TestValue::Integer(_) | TestValue::String(_) => {
            (1, 0)
        }
        TestValue::Array(values) => container_shape(values.iter()),
        TestValue::Object(values) => container_shape(values.iter().map(|(_, value)| value)),
    }
}

fn container_shape<'a>(values: impl Iterator<Item = &'a TestValue>) -> (usize, usize) {
    let mut nodes = 1;
    let mut child_depth = 0;
    for value in values {
        let (child_nodes, depth) = expected_shape(value);
        nodes += child_nodes;
        child_depth = child_depth.max(depth);
    }
    (nodes, child_depth + 1)
}

fn as_json(value: &TestValue) -> Value {
    match value {
        TestValue::Null => Value::Null,
        TestValue::Bool(value) => Value::Bool(*value),
        TestValue::Integer(value) => Value::from(*value),
        TestValue::String(value) => Value::String(value.clone()),
        TestValue::Array(values) => Value::Array(values.iter().map(as_json).collect()),
        TestValue::Object(values) => {
            let mut object = Map::new();
            for (name, value) in values {
                object.insert(name.clone(), as_json(value));
            }
            Value::Object(object)
        }
    }
}

proptest! {
    #[test]
    fn admitted_values_round_trip_and_enforce_the_exact_output_limit(value in arbitrary_json()) {
        let broad = Canonicalizer::new(limits(16, 256, 64 * 1_024));
        let first = compose(broad, &value).expect("generated value is bounded");
        let reparsed: Value = serde_json::from_str(first.as_str()).expect("canonical JSON parses");
        prop_assert_eq!(reparsed, as_json(&value));

        let (nodes, max_depth) = expected_shape(&value);
        prop_assert_eq!(first.usage().nodes(), nodes);
        prop_assert_eq!(first.usage().max_depth(), max_depth);

        let output_bytes = first.as_bytes().len();
        let exact = Canonicalizer::new(limits(16, 256, output_bytes));
        prop_assert!(compose(exact, &value).is_ok());
        if output_bytes > 1 {
            let short = Canonicalizer::new(limits(16, 256, output_bytes - 1));
            prop_assert_eq!(
                compose(short, &value),
                Err(CanonicalizationError::Limit(LimitExceeded::new(
                    Resource::OutputBytes,
                    output_bytes - 1,
                )))
            );
        }
    }

    #[test]
    fn programmatic_strings_preserve_unicode(value in any::<String>()) {
        let canonical = Canonicalizer::new(limits(0, 1, 64 * 1_024))
            .string(&value)
            .expect("generated string is bounded");
        let decoded: String = serde_json::from_str(canonical.as_str()).expect("canonical string parses");
        prop_assert_eq!(decoded, value);
        prop_assert_eq!(canonical.usage().output_bytes(), canonical.as_bytes().len());
    }
}
