//! Source, complete-profile, refusal and supplied-payload controls.

use proptest::prelude::*;
use vav::{
    assignment, boolean,
    finite::{Budget, Code, Error as FiniteError, Value},
    owned::{self, sequence},
    record,
    sequence_family::{Error, Family},
};

fn function(arity: usize, body: &str) -> boolean::Program {
    let inputs = (0..arity)
        .map(|i| format!("p{i}: ::core::primitive::bool"))
        .collect::<Vec<_>>()
        .join(", ");
    boolean::Program::parse(
        format!("fn value({inputs}) -> ::core::primitive::bool {{ {body} }}")
            .parse()
            .unwrap(),
    )
    .unwrap()
}

fn quote(arity: usize, body: &str) -> boolean::Quotation {
    let term = function(arity, body).lower();
    let bytes = term.agda().unwrap().as_str().as_bytes().to_vec();
    boolean::Quotation::new(term, bytes).unwrap()
}

fn tail(parameters: usize, body: &str) -> sequence::Tail {
    let template = record::Program::new(
        assignment::Quotation::new(
            quote(parameters + 1, "p0"),
            assignment::Lengths {
                when_false: 1,
                when_true: 1,
            },
        )
        .unwrap(),
        record::Body::value(function(parameters + 1, body)).unwrap(),
    )
    .unwrap();
    sequence::Tail::new(
        owned::Operation::Append,
        template,
        record::continuation::Continuation::new(false, quote(2, "p0")).unwrap(),
    )
}

fn source(captures: Vec<bool>, bodies: &[&str]) -> sequence::Captured {
    sequence::Program::admit(
        sequence::Source {
            parameters: captures.len() as u8,
            // Every tail is included even though this first operation would stop.
            first: sequence::First {
                operation: owned::Operation::FaultAfterAppend,
                argument: owned::Pure::Constant(false),
            },
            tails: bodies
                .iter()
                .map(|body| tail(captures.len(), body))
                .collect(),
        },
        bodies.len() + 1,
    )
    .unwrap()
    .capture(captures)
    .unwrap()
}

fn fin(width: usize) -> Code {
    Code::fin(width, Budget::MAX).unwrap()
}

fn product(left: usize, right: usize) -> Code {
    Code::product(fin(left), fin(right), Budget::MAX).unwrap()
}

fn pair(left: usize, right: usize) -> Value {
    Value::Pair(Box::new(Value::Index(left)), Box::new(Value::Index(right)))
}

#[test]
fn complete_distinct_rows_retain_original_captures_and_bind_selected_payload() {
    let source = source(vec![true], &["p0 && p1", "!p0"]);
    let family = Family::new(&source, product(2, 3), fin(10), 4).unwrap();
    assert_eq!(family.rows(), (&[false, true][..], &[true, false][..]));
    assert!(!family.collapsed());
    assert!(core::ptr::eq(family.source(), &source));
    assert_eq!(family.source().captures(), &[true]);
    assert_eq!(family.source().program().source().tails.len(), 2);

    struct Witness {
        prefix: Vec<bool>,
        identity: String,
    }
    let witness = Witness {
        prefix: vec![true; 4],
        identity: String::from("supplied successful resource snapshot"),
    };
    let raw = pair(1, 0);
    let bound = family
        .normalize(&witness, witness.prefix.len(), &raw)
        .unwrap();
    assert!(core::ptr::eq(bound.family(), &family));
    assert!(core::ptr::eq(bound.source(), &source));
    assert!(core::ptr::eq(bound.witness(), &witness));
    assert_eq!(bound.witness().identity, witness.identity);
    assert_eq!(bound.count(), 4);
    assert_eq!((bound.normal().width(), bound.normal().rank()), (6, 3));
    assert_eq!(bound.decode(), Ok(raw));

    let odd = family.normalize(&witness, 5, &Value::Index(9)).unwrap();
    assert_eq!((odd.normal().width(), odd.normal().rank()), (10, 9));
    assert_eq!(odd.count(), 5);
    assert_eq!(odd.decode(), Ok(Value::Index(9)));
}

#[test]
fn original_capture_changes_complete_rows_without_becoming_a_profile_argument() {
    let yes_source = source(vec![true], &["p0 && p1"]);
    let no_source = source(vec![false], &["p0 && p1"]);
    let yes = Family::new(&yes_source, fin(1), fin(2), 2).unwrap();
    assert_eq!(yes.rows(), (&[false][..], &[true][..]));
    let refusal = Family::new(&no_source, fin(1), fin(2), 2).err().unwrap();
    assert_eq!(
        refusal.error(),
        Error::IncompatibleWidths { even: 1, odd: 2 }
    );
}

#[test]
fn equal_profiles_retain_distinct_sources_and_unused_captures() {
    let left_source = source(vec![true, false], &["p0"]);
    let right_source = source(vec![true, true], &["p0"]);
    let left = Family::new(&left_source, fin(6), fin(10), 2).unwrap();
    let right = Family::new(&right_source, fin(6), fin(10), 2).unwrap();
    assert_eq!(left.rows(), right.rows());
    assert!(!core::ptr::eq(left.source(), right.source()));
    assert_eq!(left.source().captures(), &[true, false]);
    assert_eq!(right.source().captures(), &[true, true]);
    let left_bound = left.normalize(&(), 1, &Value::Index(9)).unwrap();
    let right_bound = right.normalize(&(), 1, &Value::Index(9)).unwrap();
    assert_eq!(left_bound.normal(), right_bound.normal());
    assert!(core::ptr::eq(left_bound.source(), &left_source));
    assert!(core::ptr::eq(right_bound.source(), &right_source));
}

#[test]
fn collapsed_rows_accept_equal_widths_with_different_structures() {
    let source = source(vec![true], &["p1"]);
    let family = Family::new(&source, fin(6), product(2, 3), 2).unwrap();
    assert_eq!(family.rows(), (&[true][..], &[true][..]));
    assert!(family.collapsed());
    let even = family.normalize(&(), 0, &Value::Index(5)).unwrap();
    let odd = family.normalize(&(), 1, &pair(1, 2)).unwrap();
    assert_eq!(even.normal(), odd.normal());
    assert_eq!(even.decode(), Ok(Value::Index(5)));
    assert_eq!(odd.decode(), Ok(pair(1, 2)));
}

#[test]
fn collapsed_mismatch_returns_both_original_structured_codes() {
    let source = source(vec![true], &["p1"]);
    let even = Code::sum(fin(1), fin(2), Budget::MAX).unwrap();
    let odd = product(2, 3);
    let refusal = Family::new(&source, even, odd, 2).err().unwrap();
    assert_eq!(
        refusal.error(),
        Error::IncompatibleWidths { even: 3, odd: 6 }
    );
    let (error, even, odd) = refusal.into_parts();
    assert_eq!(error, Error::IncompatibleWidths { even: 3, odd: 6 });
    assert_eq!((even.width(), even.nodes(), even.depth()), (3, 3, 2));
    assert_eq!((odd.width(), odd.nodes(), odd.depth()), (6, 3, 2));
    assert_eq!(
        even.decode(&even.index(2).unwrap()),
        Ok(Value::Right(Box::new(Value::Index(1))))
    );
    assert_eq!(odd.decode(&odd.index(3).unwrap()), Ok(pair(1, 0)));
    assert_eq!(source.captures(), &[true]);
}

#[test]
fn entry_allowance_precedes_mismatch_and_preserves_operands() {
    let source = source(vec![true], &["p1", "p1"]);
    let refusal = Family::new(&source, product(1, 2), fin(3), 3)
        .err()
        .unwrap();
    assert_eq!(
        refusal.error(),
        Error::ProfileEntries {
            required: 4,
            limit: 3
        }
    );
    let (error, even, odd) = refusal.into_parts();
    assert_eq!(
        error,
        Error::ProfileEntries {
            required: 4,
            limit: 3
        }
    );
    assert_eq!(even.decode(&even.index(1).unwrap()), Ok(pair(0, 1)));
    assert_eq!(odd.decode(&odd.index(2).unwrap()), Ok(Value::Index(2)));
    let refusal = Family::new(&source, even, odd, 4).err().unwrap();
    assert_eq!(
        refusal.error(),
        Error::IncompatibleWidths { even: 2, odd: 3 }
    );
    let refusal = Family::new(&source, fin(0), fin(0), 0).err().unwrap();
    assert_eq!(
        refusal.error(),
        Error::ProfileEntries {
            required: 4,
            limit: 0
        }
    );
}

#[test]
fn zero_allowance_empty_profile_still_checks_widths_and_empty_fibres() {
    let source = source(vec![], &[]);
    let empty = Family::new(&source, fin(0), fin(0), 0).unwrap();
    assert_eq!(empty.rows(), (&[][..], &[][..]));
    assert!(empty.collapsed());
    assert_eq!(
        empty.normalize(&(), 0, &Value::Index(0)).err(),
        Some(FiniteError::Index)
    );
    assert_eq!(
        empty.normalize(&(), usize::MAX, &Value::Index(0)).err(),
        Some(FiniteError::Index)
    );
    let refusal = Family::new(&source, fin(1), fin(2), 0).err().unwrap();
    assert_eq!(
        refusal.error(),
        Error::IncompatibleWidths { even: 1, odd: 2 }
    );
    let one = Family::new(&source, fin(1), fin(1), 0).unwrap();
    let bound = one.normalize(&(), usize::MAX, &Value::Index(0)).unwrap();
    assert_eq!(bound.count(), usize::MAX);
    assert_eq!(bound.decode(), Ok(Value::Index(0)));
}

#[test]
fn selected_normalization_refusals_preserve_supplied_data() {
    let source = source(vec![], &["p0"]);
    let family = Family::new(&source, product(2, 3), fin(10), 2).unwrap();
    let witness = String::from("unchanged witness");
    let wrong_shape = Value::Index(1);
    assert_eq!(
        family.normalize(&witness, 0, &wrong_shape).err(),
        Some(FiniteError::Shape)
    );
    assert_eq!(wrong_shape, Value::Index(1));
    let wrong_index = pair(2, 0);
    assert_eq!(
        family.normalize(&witness, 0, &wrong_index).err(),
        Some(FiniteError::Index)
    );
    assert_eq!(wrong_index, pair(2, 0));
    assert_eq!(
        family.normalize(&witness, 1, &Value::Index(10)).err(),
        Some(FiniteError::Index)
    );
    assert_eq!(witness, "unchanged witness");
    let bound = family.normalize(&witness, 1, &Value::Index(9)).unwrap();
    assert_eq!(bound.decode(), Ok(Value::Index(9)));
}

fn selector_body(choice: u8) -> &'static str {
    match choice {
        0 => "false",
        1 => "true",
        2 => "p0",
        3 => "!p0",
        4 => "p1",
        5 => "p0 && p1",
        _ => "p0 || p1",
    }
}

fn selector(choice: u8, readout: bool, capture: bool) -> bool {
    match choice {
        0 => false,
        1 => true,
        2 => readout,
        3 => !readout,
        4 => capture,
        5 => readout && capture,
        _ => readout || capture,
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]

    #[test]
    fn complete_profile_derives_compatibility_from_each_ordered_selector(
        choices in prop::collection::vec(0u8..7, 0..=8),
        capture in any::<bool>(), unused in any::<bool>(),
        even_width in 0usize..=16, odd_width in 0usize..=16,
    ) {
        let bodies: Vec<_> = choices.iter().map(|choice| selector_body(*choice)).collect();
        let source = source(vec![capture, unused], &bodies);
        let even: Vec<_> = choices.iter().map(|choice| selector(*choice, false, capture)).collect();
        let odd: Vec<_> = choices.iter().map(|choice| selector(*choice, true, capture)).collect();
        let collapsed = even == odd;
        let result = Family::new(&source, fin(even_width), fin(odd_width), 2 * choices.len());
        match result {
            Ok(family) => {
                prop_assert!(!collapsed || even_width == odd_width);
                prop_assert_eq!(family.rows(), (even.as_slice(), odd.as_slice()));
                prop_assert_eq!(family.collapsed(), collapsed);
                prop_assert!(core::ptr::eq(family.source(), &source));
                prop_assert_eq!(family.source().captures(), &[capture, unused]);
            }
            Err(refusal) => {
                prop_assert!(collapsed && even_width != odd_width);
                let (error, even, odd) = refusal.into_parts();
                prop_assert_eq!(error, Error::IncompatibleWidths { even: even_width, odd: odd_width });
                prop_assert_eq!(even.width(), even_width);
                prop_assert_eq!(odd.width(), odd_width);
            }
        }
    }

    #[test]
    fn count_selected_normalization_preserves_witness_and_same_count_value(
        left in 1usize..=16, right in 1usize..=16,
        count in any::<usize>(), seed in any::<usize>(),
    ) {
        let source = source(vec![], &["p0"]);
        let family = Family::new(&source, product(left, right), fin(left + right), 2).unwrap();
        let width = if count.is_multiple_of(2) { left * right } else { left + right };
        let rank = seed % width;
        let raw = if count.is_multiple_of(2) { pair(rank / right, rank % right) } else { Value::Index(rank) };
        let witness = (String::from("supplied witness"), count);
        let bound = family.normalize(&witness, count, &raw).unwrap();
        prop_assert!(core::ptr::eq(bound.family(), &family));
        prop_assert!(core::ptr::eq(bound.source(), &source));
        prop_assert!(core::ptr::eq(bound.witness(), &witness));
        prop_assert_eq!(bound.count(), count);
        prop_assert_eq!((bound.normal().width(), bound.normal().rank()), (width, rank));
        prop_assert_eq!(bound.decode(), Ok(raw));
    }
}
