//! Complete source scopes, actual labels, and bounded dependent entry evaluation.

use proptest::prelude::*;
use vav::{assignment, boolean, owned, record};

fn boolean(arity: usize, body: &str) -> boolean::Program {
    let parameters = (0..arity)
        .map(|index| format!("p{index}: ::core::primitive::bool"))
        .collect::<Vec<_>>()
        .join(", ");
    let source = format!("fn subject({parameters}) -> ::core::primitive::bool {{ {body} }}");
    boolean::Program::parse(source.parse().unwrap()).unwrap()
}

fn assignment(
    parameters: usize,
    condition: &str,
    lengths: assignment::Lengths,
) -> assignment::Quotation {
    let term = boolean(parameters + 1, condition).lower();
    let bytes = term.agda().unwrap().as_str().as_bytes().to_vec();
    assignment::Quotation::new(boolean::Quotation::new(term, bytes).unwrap(), lengths).unwrap()
}

fn labelled(parameters: usize) -> record::Body {
    record::Body::branch(
        record::Body::value(boolean(parameters + 1, "p0")).unwrap(),
        record::Body::last(parameters + 1).unwrap(),
        record::Body::first(parameters + 1).unwrap(),
    )
    .unwrap()
}

fn continuation(empty: bool, body: &str) -> record::continuation::Continuation {
    let term = boolean(2, body).lower();
    let bytes = term.agda().unwrap().as_str().as_bytes().to_vec();
    record::continuation::Continuation::new(empty, boolean::Quotation::new(term, bytes).unwrap())
        .unwrap()
}

#[test]
fn boolean_binding_reads_and_retains_the_same_witness() {
    for parameters in 0..=7 {
        let program = record::Program::new(
            assignment(
                parameters,
                "p0",
                assignment::Lengths {
                    when_false: 0,
                    when_true: 2,
                },
            ),
            record::Body::value(boolean(parameters + 1, "p0")).unwrap(),
        )
        .unwrap();
        let captures = vec![false; parameters];
        for value in [false, true] {
            let witnesses = [value, value];
            let result = program.bind_boolean(&witnesses[0], &captures).unwrap();
            assert!(std::ptr::eq(result.witness(), &witnesses[0]));
            assert!(!std::ptr::eq(result.witness(), &witnesses[1]));
            assert_eq!(result.len(), if value { 2 } else { 0 });
            for index in 0..=2 {
                assert_eq!(result.get(index), (value && index < 2).then_some(true));
            }
            let wrong_captures = vec![true; parameters + 1];
            assert!(matches!(
                program.bind_boolean(&witnesses[0], &wrong_captures),
                Err(record::Error::Captures)
            ));
            assert_eq!(witnesses, [value, value]);
            assert_eq!(captures, vec![false; parameters]);
            assert_eq!(wrong_captures, vec![true; parameters + 1]);
        }
    }
}

#[test]
fn owned_continuation_requires_the_complete_capture_context() {
    for parameters in 0..=7 {
        let source = |argument| {
            owned::continuation::Program::new(
                owned::Operation::Append,
                argument,
                record::Program::new(
                    assignment(
                        parameters,
                        "p0",
                        assignment::Lengths {
                            when_false: 0,
                            when_true: 1,
                        },
                    ),
                    record::Body::last(parameters + 1).unwrap(),
                )
                .unwrap(),
                continuation(false, "p0"),
                owned::Operation::Append,
            )
        };
        for coordinate in 0..=8 {
            let result = source(owned::Pure::Parameter(coordinate));
            assert_eq!(result.is_ok(), usize::from(coordinate) < parameters);
        }
        for captures in 0..=8 {
            let result = source(owned::Pure::Constant(true))
                .unwrap()
                .capture(vec![false; captures]);
            assert_eq!(result.is_ok(), captures == parameters);
        }
    }
}

#[test]
fn captured_continuation_retains_its_producer_input_and_complete_record() {
    for captured in [false, true] {
        let source = owned::continuation::Program::new(
            owned::Operation::Append,
            owned::Pure::Parameter(0),
            record::Program::new(
                assignment(
                    1,
                    "p0",
                    assignment::Lengths {
                        when_false: 0,
                        when_true: 3,
                    },
                ),
                record::Body::value(boolean(2, "p1")).unwrap(),
            )
            .unwrap(),
            continuation(true, "p0 && p1"),
            owned::Operation::Append,
        )
        .unwrap()
        .capture(vec![captured])
        .unwrap();
        assert_eq!(source.first(), (owned::Operation::Append, captured));
        for readout in [false, true] {
            let witness = String::from("actual producer");
            let record = source.bind(&witness, readout);
            assert!(std::ptr::eq(record.witness(), &witness));
            assert_eq!(record.len(), if readout { 3 } else { 0 });
            for index in 0..=3 {
                assert_eq!(
                    record.get(index),
                    (readout && index < 3).then_some(captured)
                );
            }
            assert_eq!(source.select(&witness, readout), !readout || captured);
        }
    }
}

#[test]
fn continuation_requires_exactly_its_two_local_entry_binders() {
    for arity in 0..=8 {
        let term = boolean(arity, "true").lower();
        let bytes = term.agda().unwrap().as_str().as_bytes().to_vec();
        let quotation = boolean::Quotation::new(term, bytes).unwrap();
        let result = record::continuation::Continuation::new(false, quotation);
        assert_eq!(result.is_ok(), arity == 2);
    }
    let selected = continuation(false, "p0 && !p1");
    assert!(!selected.empty());
    assert_eq!(selected.nonempty().source().arity(), 2);
    selected
        .nonempty()
        .source()
        .lower()
        .check_bytes(2, selected.nonempty().checked_bytes().as_bytes())
        .unwrap();
}

#[test]
fn continuation_handles_empty_singleton_and_maximum_length_records() {
    let selected = continuation(true, "!p0 && p1");
    for length in [0, 1, 2, usize::MAX] {
        let program = record::Program::new(
            assignment(
                0,
                "p0",
                assignment::Lengths {
                    when_false: length,
                    when_true: length,
                },
            ),
            record::Body::last(1).unwrap(),
        )
        .unwrap();
        let witness = String::from("actual return");
        let record = program.bind(&witness, true, &[]).unwrap();
        assert_eq!(selected.apply(&record), length != 1);
        assert_eq!(record.len(), length);
        assert!(std::ptr::eq(record.witness(), &witness));
        assert_eq!(record.get(length), None);
    }
}

#[test]
fn continuation_uses_labelled_entries_when_lengths_coincide() {
    let selected = continuation(false, "p0 && !p1");
    for length in [3, usize::MAX] {
        let program = record::Program::new(
            assignment(
                0,
                "p0",
                assignment::Lengths {
                    when_false: length,
                    when_true: length,
                },
            ),
            labelled(0),
        )
        .unwrap();
        for readout in [false, true] {
            let witness = ("actual return", readout);
            let record = program.bind(&witness, readout, &[]).unwrap();
            assert_eq!(selected.apply(&record), !readout);
            assert!(std::ptr::eq(record.witness(), &witness));
        }
    }
}

#[test]
fn equal_lengths_keep_the_actual_label_and_every_entry() {
    let program = record::Program::new(
        assignment(
            1,
            "p1",
            assignment::Lengths {
                when_false: 3,
                when_true: 3,
            },
        ),
        labelled(1),
    )
    .unwrap();
    let witness = ("original", 17);
    let yes = program.bind(&witness, false, &[true]).unwrap();
    let no = program.bind(&witness, false, &[false]).unwrap();
    assert_eq!(
        (0..3).map(|i| yes.get(i)).collect::<Vec<_>>(),
        vec![Some(false), Some(false), Some(true)]
    );
    assert_eq!(
        (0..3).map(|i| no.get(i)).collect::<Vec<_>>(),
        vec![Some(true), Some(false), Some(false)]
    );
    assert!(std::ptr::eq(yes.witness(), &witness));
    assert_eq!(yes.get(3), None);
}

#[test]
fn empty_and_machine_maximum_lengths_need_no_vector_allocation() {
    let program = record::Program::new(
        assignment(
            0,
            "p0",
            assignment::Lengths {
                when_false: 0,
                when_true: usize::MAX,
            },
        ),
        record::Body::last(1).unwrap(),
    )
    .unwrap();
    let left = String::from("left");
    let right = String::from("right");
    let empty_left = program.bind(&left, false, &[]).unwrap();
    let empty_right = program.bind(&right, false, &[]).unwrap();
    assert!(empty_left.is_empty());
    assert_eq!(empty_left.get(0), None);
    assert!(std::ptr::eq(empty_left.witness(), &left));
    assert!(std::ptr::eq(empty_right.witness(), &right));
    let full = program.bind(&left, true, &[]).unwrap();
    assert_eq!(full.len(), usize::MAX);
    assert_eq!(full.get(0), Some(false));
    assert_eq!(full.get(usize::MAX - 1), Some(true));
    assert_eq!(full.get(usize::MAX), None);
}

#[test]
fn complete_scope_is_checked_before_binding() {
    assert!(matches!(record::Body::first(9), Err(record::Error::Arity)));
    assert!(matches!(
        record::Body::branch(
            record::Body::first(1).unwrap(),
            record::Body::last(1).unwrap(),
            record::Body::first(2).unwrap()
        ),
        Err(record::Error::Scope)
    ));
    assert!(matches!(
        record::Program::new(
            assignment(
                1,
                "p0",
                assignment::Lengths {
                    when_false: 1,
                    when_true: 1
                }
            ),
            record::Body::first(1).unwrap()
        ),
        Err(record::Error::Scope)
    ));
    let program = record::Program::new(
        assignment(
            0,
            "p0",
            assignment::Lengths {
                when_false: 1,
                when_true: 1,
            },
        ),
        labelled(0),
    )
    .unwrap();
    assert!(matches!(
        program.bind(&(), true, &[false]),
        Err(record::Error::Captures)
    ));
}

fn tree(branches: usize) -> Result<record::Body, record::Error> {
    if branches == 0 {
        return record::Body::first(1);
    }
    let remaining = branches - 1;
    let left = remaining / 3;
    let middle = (remaining - left) / 2;
    record::Body::branch(tree(left)?, tree(middle)?, tree(remaining - left - middle)?)
}

#[test]
fn syntax_budgets_include_all_branches_and_boolean_leaves() {
    assert!(tree(64).is_ok());
    assert!(matches!(tree(65), Err(record::Error::Nodes)));
    let mut body = record::Body::first(1).unwrap();
    for _ in 1..record::MAX_BODY_DEPTH {
        body = record::Body::branch(
            record::Body::first(1).unwrap(),
            body,
            record::Body::last(1).unwrap(),
        )
        .unwrap();
    }
    assert!(matches!(
        record::Body::branch(
            record::Body::first(1).unwrap(),
            body,
            record::Body::last(1).unwrap()
        ),
        Err(record::Error::Depth)
    ));
    let leaf = record::Body::value(boolean(1, "!p0")).unwrap();
    assert_eq!(leaf.leaf_source().unwrap().arity(), 1);
}

#[test]
fn substitution_preserves_the_label_binder_and_checks_unused_replacements() {
    let program = record::Program::new(
        assignment(
            2,
            "p0",
            assignment::Lengths {
                when_false: 3,
                when_true: 3,
            },
        ),
        record::Body::branch(
            record::Body::value(boolean(3, "p0")).unwrap(),
            record::Body::value(boolean(3, "p1")).unwrap(),
            record::Body::last(3).unwrap(),
        )
        .unwrap(),
    )
    .unwrap();
    let substituted = program
        .substitute(1, &[boolean(1, "!p0").lower(), boolean(1, "p0").lower()])
        .unwrap();
    let captures = [false];
    let result = substituted.bind(&"witness", true, &captures).unwrap();
    assert_eq!(
        (0..3).map(|index| result.get(index)).collect::<Vec<_>>(),
        vec![Some(true); 3]
    );
    let result = substituted.bind(&"witness", false, &captures).unwrap();
    assert_eq!(
        (0..3).map(|index| result.get(index)).collect::<Vec<_>>(),
        vec![Some(false), Some(false), Some(true)]
    );
    assert!(matches!(
        program.substitute(1, &[boolean(1, "p0").lower(), boolean(0, "false").lower()]),
        Err(record::SubstitutionError::Condition(
            assignment::SubstitutionError::ReplacementArity(1)
        ))
    ));
    assert!(matches!(
        program.substitute(1, &[]),
        Err(record::SubstitutionError::Condition(
            assignment::SubstitutionError::ReplacementCount
        ))
    ));
    assert!(matches!(
        program.substitute(8, &[boolean(8, "p0").lower(), boolean(8, "p1").lower()]),
        Err(record::SubstitutionError::Condition(
            assignment::SubstitutionError::ParameterArity
        ))
    ));
    assert!(program.bind(&(), true, &[false, true]).is_ok());
}

#[test]
fn closed_substitution_retains_empty_witnesses_and_labelled_entries() {
    let program = record::Program::new(
        assignment(
            2,
            "if p0 { p1 } else { p2 }",
            assignment::Lengths {
                when_false: 0,
                when_true: 3,
            },
        ),
        record::Body::branch(
            record::Body::value(boolean(3, "p0")).unwrap(),
            record::Body::last(3).unwrap(),
            record::Body::first(3).unwrap(),
        )
        .unwrap(),
    )
    .unwrap();
    let closed = program
        .substitute(
            0,
            &[boolean(0, "false").lower(), boolean(0, "true").lower()],
        )
        .unwrap();
    drop(program);
    assert_eq!(closed.assignment().declaration().parameters(), 0);
    let left = String::from("left");
    let right = String::from("right");
    let left_record = closed.bind(&left, true, &[]).unwrap();
    let right_record = closed.bind(&right, true, &[]).unwrap();
    assert!(left_record.is_empty());
    assert!(right_record.is_empty());
    assert!(std::ptr::eq(left_record.witness(), &left));
    assert!(std::ptr::eq(right_record.witness(), &right));
    let filled = closed.bind(&left, false, &[]).unwrap();
    assert_eq!(filled.len(), 3);
    assert_eq!(filled.get(0), Some(false));
    assert_eq!(filled.get(1), Some(false));
    assert_eq!(filled.get(2), Some(true));
    assert_eq!(filled.get(3), None);
}

#[test]
fn substitution_lifts_the_last_capture_without_replacing_the_label() {
    let program = record::Program::new(
        assignment(
            1,
            "p1",
            assignment::Lengths {
                when_false: 3,
                when_true: 3,
            },
        ),
        record::Body::branch(
            record::Body::value(boolean(2, "p0")).unwrap(),
            record::Body::value(boolean(2, "p1")).unwrap(),
            record::Body::first(2).unwrap(),
        )
        .unwrap(),
    )
    .unwrap();
    let substituted = program.substitute(7, &[boolean(7, "!p6").lower()]).unwrap();
    assert_eq!(substituted.body().arity(), 8);
    for last in [false, true] {
        for observed in [false, true] {
            let witness = (last, observed);
            let captures = [last, false, true, false, true, false, last];
            let original = [!last];
            let expected = program.bind(&witness, observed, &original).unwrap();
            let actual = substituted.bind(&witness, observed, &captures).unwrap();
            assert!(std::ptr::eq(actual.witness(), expected.witness()));
            assert_eq!(actual.len(), expected.len());
            for index in 0..=actual.len() {
                assert_eq!(actual.get(index), expected.get(index));
            }
        }
    }
}

#[test]
fn substitution_checks_complete_body_growth_before_publication() {
    fn body(branches: usize) -> record::Body {
        if branches == 0 {
            return record::Body::value(boolean(2, "p1")).unwrap();
        }
        let remaining = branches - 1;
        let left = remaining / 3;
        let middle = (remaining - left) / 2;
        record::Body::branch(body(left), body(middle), body(remaining - left - middle)).unwrap()
    }
    let lengths = assignment::Lengths {
        when_false: 0,
        when_true: usize::MAX,
    };
    let boundary = record::Program::new(assignment(1, "p0", lengths), body(21)).unwrap();
    assert!(boundary.substitute(1, &[boolean(1, "!p0").lower()]).is_ok());
    let program = record::Program::new(assignment(1, "p0", lengths), body(22)).unwrap();
    assert!(matches!(
        program.substitute(1, &[boolean(1, "!p0").lower()]),
        Err(record::SubstitutionError::Body(record::Error::Nodes))
    ));
    let identity = program.substitute(1, &[boolean(1, "p0").lower()]).unwrap();
    assert_eq!(identity.assignment().declaration().lengths(), lengths);
    assert_eq!(
        identity
            .bind(&(), true, &[true])
            .unwrap()
            .get(usize::MAX - 1),
        Some(true)
    );
    assert!(identity.bind(&(), false, &[true]).unwrap().is_empty());

    let mut deep = record::Body::value(boolean(2, "p1")).unwrap();
    for _ in 1..record::MAX_BODY_DEPTH {
        deep = record::Body::branch(
            record::Body::first(2).unwrap(),
            deep,
            record::Body::last(2).unwrap(),
        )
        .unwrap();
    }
    let program = record::Program::new(assignment(1, "p0", lengths), deep).unwrap();
    assert!(matches!(
        program.substitute(1, &[boolean(1, "!p0").lower()]),
        Err(record::SubstitutionError::Body(record::Error::Depth))
    ));
}

#[test]
fn substitution_distinguishes_leaf_expansion_from_complete_body_limits() {
    fn expression(branches: usize) -> String {
        if branches == 0 {
            return "p0".to_owned();
        }
        let remaining = branches - 1;
        let left = remaining / 3;
        let middle = (remaining - left) / 2;
        format!(
            "if {} {{ {} }} else {{ {} }}",
            expression(left),
            expression(middle),
            expression(remaining - left - middle)
        )
    }
    let program = record::Program::new(
        assignment(
            1,
            "p0",
            assignment::Lengths {
                when_false: 0,
                when_true: 1,
            },
        ),
        record::Body::value(boolean(2, "!(p1 && p1 && p1 && p1)")).unwrap(),
    )
    .unwrap();
    let replacement = boolean(1, &expression(16)).lower();
    assert!(matches!(
        program.substitute(1, &[replacement]),
        Err(record::SubstitutionError::Entry(
            assignment::SubstitutionError::Limit(assignment::Resource::Nodes)
        ))
    ));
    let result = {
        let replacement = boolean(1, "p0").lower();
        program.substitute(1, &[replacement]).unwrap()
    };
    drop(program);
    assert_eq!(result.bind(&(), true, &[false]).unwrap().get(0), Some(true));
}

#[derive(Clone, Debug)]
enum Entry {
    Label,
    Capture(usize),
    First,
    Last,
    Branch(Box<Entry>, Box<Entry>, Box<Entry>),
}

impl Entry {
    fn body(&self) -> record::Body {
        match self {
            Self::Label => record::Body::value(boolean(3, "p0")).unwrap(),
            Self::Capture(slot) => {
                record::Body::value(boolean(3, &format!("p{}", slot + 1))).unwrap()
            }
            Self::First => record::Body::first(3).unwrap(),
            Self::Last => record::Body::last(3).unwrap(),
            Self::Branch(c, y, n) => record::Body::branch(c.body(), y.body(), n.body()).unwrap(),
        }
    }

    fn eval(&self, label: bool, captures: [bool; 2], index: usize, length: usize) -> bool {
        match self {
            Self::Label => label,
            Self::Capture(slot) => captures[*slot],
            Self::First => index == 0,
            Self::Last => index == length - 1,
            Self::Branch(c, y, n) => {
                if c.eval(label, captures, index, length) {
                    y.eval(label, captures, index, length)
                } else {
                    n.eval(label, captures, index, length)
                }
            }
        }
    }
}

fn entries() -> impl Strategy<Value = Entry> {
    prop_oneof![
        Just(Entry::Label),
        (0..2usize).prop_map(Entry::Capture),
        Just(Entry::First),
        Just(Entry::Last)
    ]
    .prop_recursive(4, 50, 3, |inner| {
        (inner.clone(), inner.clone(), inner)
            .prop_map(|(c, y, n)| Entry::Branch(Box::new(c), Box::new(y), Box::new(n)))
    })
}

proptest! {
    #[test]
    fn application_matches_the_dependent_entry_model(
        body in entries(), captures in any::<[bool; 2]>(), observed in any::<bool>(),
        when_false in 0..24usize, when_true in 0..24usize,
    ) {
        let program = record::Program::new(
            assignment(2, "if p0 { p1 } else { !p2 }", assignment::Lengths { when_false, when_true }), body.body()
        ).unwrap();
        let witness = (91u32, observed);
        let record = program.bind(&witness, observed, &captures).unwrap();
        let label = if observed { captures[0] } else { !captures[1] };
        let length = if label { when_true } else { when_false };
        prop_assert_eq!(record.len(), length);
        prop_assert!(std::ptr::eq(record.witness(), &witness));
        for index in 0..length {
            prop_assert_eq!(record.get(index), Some(body.eval(label, captures, index, length)));
        }
        prop_assert_eq!(record.get(length), None);
    }

    #[test]
    fn substitution_identity_and_composition_preserve_the_complete_record(
        body in entries(), captures in any::<[bool; 2]>(), observed in any::<bool>(),
        sigma in prop::array::uniform2(0..4usize), tau in prop::array::uniform2(0..4usize),
        when_false in 0..24usize, when_true in 0..24usize,
        cases in any::<[bool; 5]>(),
    ) {
        fn value(code: usize, captures: [bool; 2]) -> bool {
            match code { 0 => captures[0], 1 => captures[1], 2 => false, _ => true }
        }
        fn term(code: usize) -> boolean::Term {
            boolean(2, ["p0", "p1", "false", "true"][code]).lower()
        }
        let program = record::Program::new(
            assignment(2, "if p0 { p1 } else { !p2 }", assignment::Lengths { when_false, when_true }), body.body()
        ).unwrap();
        let identity = program.substitute(2, &[term(0), term(1)]).unwrap();
        let first = program.substitute(2, &[term(sigma[0]), term(sigma[1])]).unwrap();
        let second = first.substitute(2, &[term(tau[0]), term(tau[1])]).unwrap();
        let composed = sigma.map(|code| if code < 2 { tau[code] } else { code });
        let direct = program.substitute(2, &[term(composed[0]), term(composed[1])]).unwrap();
        let intermediate = tau.map(|code| value(code, captures));
        let original = sigma.map(|code| value(code, intermediate));
        let witness = ("actual", observed);
        let expected = program.bind(&witness, observed, &original).unwrap();
        let selected = continuation(cases[0], &format!(
            "if p0 {{ if p1 {{ {} }} else {{ {} }} }} else {{ if p1 {{ {} }} else {{ {} }} }}",
            cases[4], cases[3], cases[2], cases[1],
        ));
        let expected_selection = if expected.is_empty() {
            cases[0]
        } else {
            let first = expected.get(0).unwrap();
            let last = expected.get(expected.len() - 1).unwrap();
            cases[1 + usize::from(first) * 2 + usize::from(last)]
        };
        for actual in [
            identity.bind(&witness, observed, &original).unwrap(),
            first.bind(&witness, observed, &intermediate).unwrap(),
            second.bind(&witness, observed, &captures).unwrap(),
            direct.bind(&witness, observed, &captures).unwrap(),
        ] {
            prop_assert_eq!(actual.len(), expected.len());
            prop_assert!(std::ptr::eq(actual.witness(), expected.witness()));
            prop_assert_eq!(selected.apply(&actual), expected_selection);
            for index in 0..=actual.len() {
                prop_assert_eq!(actual.get(index), expected.get(index));
            }
        }
        for output in [&identity, &first, &second, &direct] {
            prop_assert_eq!(output.assignment().declaration().parameters(), 2);
            prop_assert_eq!(output.assignment().declaration().lengths(), assignment::Lengths { when_false, when_true });
        }
    }
}
