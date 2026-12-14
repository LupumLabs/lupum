//! Named source binding, finite forcing, and whole-subject resource boundaries.

#![cfg(feature = "intuit")]

use belle::interpretation::{
    Error, Frame, LimitKind, Limits, Model, Node, Premises, Refusal, Rejection, Role, Subject,
    Truth, Vocabulary,
};
use belle::{Formula, MAX_ATOM_BYTES, Theorem};
use proptest::prelude::*;

fn limits() -> Limits {
    Limits {
        worlds: 4,
        atoms: 4,
        nodes: 1024,
        cells: 4096,
        work: 100_000,
    }
}

fn formula(source: &str) -> Formula {
    Formula::parse(source).unwrap()
}

fn model<'a>(
    names: &'a [&'a str],
    worlds: usize,
    access: &'a [bool],
    values: &'a [bool],
) -> Model<'a> {
    let vocabulary = Vocabulary::new(names, limits()).unwrap();
    let frame = Frame::new(worlds, access, limits()).unwrap();
    Model::new(vocabulary, frame, values, limits()).unwrap()
}

#[test]
fn vocabulary_checks_exact_unique_atom_spellings_and_its_whole_allowance() {
    let names = ["P", "p", "Q_1"];
    let vocabulary = Vocabulary::new(&names, limits()).unwrap();
    assert_eq!(vocabulary.names(), names);
    assert_eq!(vocabulary.work(), 11);
    assert!(Vocabulary::new(&[], limits()).is_ok());
    for invalid in ["", "_P", "0P", "P Q", "P=>Q", "é"] {
        assert_eq!(
            Vocabulary::new(&[invalid], limits()).unwrap_err(),
            Error::Bridge(Rejection::Atom { position: 0 })
        );
    }
    let longest = "P".repeat(MAX_ATOM_BYTES);
    assert!(Vocabulary::new(&[&longest], limits()).is_ok());
    let too_long = "P".repeat(MAX_ATOM_BYTES + 1);
    assert_eq!(
        Vocabulary::new(&[&too_long], limits()).unwrap_err(),
        Error::Bridge(Rejection::Atom { position: 0 })
    );
    assert_eq!(
        Vocabulary::new(&["P", "Q", "P"], limits()).unwrap_err(),
        Error::Bridge(Rejection::DuplicateAtom {
            first: 0,
            second: 2
        })
    );
    assert_eq!(
        Vocabulary::new(
            &["P"],
            Limits {
                atoms: 0,
                ..limits()
            }
        )
        .unwrap_err(),
        Error::Refused(Refusal::Budget(LimitKind::Atoms))
    );
    assert_eq!(
        Vocabulary::new(
            &["P", "Q"],
            Limits {
                work: 4,
                ..limits()
            }
        )
        .unwrap_err(),
        Error::Refused(Refusal::Budget(LimitKind::Work))
    );
    assert_eq!(
        Vocabulary::new(
            &["P", "Q"],
            Limits {
                work: 5,
                ..limits()
            }
        )
        .unwrap()
        .work(),
        5
    );
}

#[test]
fn named_model_rejects_nonpersistent_values_and_equal_length_vocabulary_swaps() {
    let p = formula("P");
    let vocabulary = Vocabulary::new(&["P", "Q"], limits()).unwrap();
    let frame = Frame::new(2, &[true, true, false, true], limits()).unwrap();
    assert_eq!(
        Model::new(vocabulary, frame, &[true, false, false, false], limits()).unwrap_err(),
        Error::Intuit(intuit::Rejection::Persistence {
            atom: 0,
            source: 0,
            target: 1
        })
    );
    let mut nodes = [Node::Top];
    let interpreted = Subject::Formula(&p)
        .interpret(vocabulary, &mut nodes, limits())
        .unwrap();
    let swapped = model(&["Q", "P"], 1, &[true], &[true, false]);
    assert_eq!(
        interpreted.query(swapped, 0, limits()).unwrap_err(),
        Error::Bridge(Rejection::Vocabulary)
    );
    let names_copy = [String::from("P"), String::from("Q")];
    let equal_names = [names_copy[0].as_str(), names_copy[1].as_str()];
    let compatible = model(&equal_names, 1, &[true], &[true, false]);
    assert_eq!(
        interpreted
            .query(compatible, 0, limits())
            .unwrap()
            .evaluate(&mut [false], limits())
            .unwrap()
            .truth(),
        Truth::Forced
    );
    assert_eq!(
        interpreted.query(compatible, 1, limits()).unwrap_err(),
        Error::Intuit(intuit::Rejection::World { world: 1 })
    );
    assert_eq!(
        interpreted
            .query(
                compatible,
                0,
                Limits {
                    work: 1,
                    ..limits()
                }
            )
            .unwrap_err(),
        Error::Refused(Refusal::Budget(LimitKind::Work))
    );
}

#[test]
fn lowering_reports_unknown_source_role_and_reuses_atom_meanings_without_reparsing() {
    let p = formula("(P ==> Q) ==> (P ==> P)");
    let vocabulary = Vocabulary::new(&["P", "Q"], limits()).unwrap();
    let mut nodes = [Node::Top; 9];
    let interpreted = Subject::Formula(&p)
        .interpret(vocabulary, &mut nodes, limits())
        .unwrap();
    assert_eq!(
        interpreted.formula().nodes(),
        &[
            Node::Atom(0),
            Node::Atom(1),
            Node::Imp(0, 1),
            Node::Atom(0),
            Node::Atom(0),
            Node::Imp(3, 4),
            Node::Imp(2, 5),
        ]
    );
    assert!(core::ptr::eq(interpreted.subject().conclusion(), &p));
    drop(interpreted);
    assert_eq!(&nodes[7..], &[Node::Top, Node::Top]);

    let q = formula("Q");
    let only_p = Vocabulary::new(&["P"], limits()).unwrap();
    assert_eq!(
        Subject::Formula(&q)
            .interpret(only_p, &mut nodes, limits())
            .unwrap_err(),
        Error::Bridge(Rejection::UnknownAtom {
            role: Role::Conclusion,
            atom: "Q".into()
        })
    );
    let assumption = Theorem::assume(q);
    assert_eq!(
        Subject::Theorem(&assumption)
            .interpret(only_p, &mut nodes, limits())
            .unwrap_err(),
        Error::Bridge(Rejection::UnknownAtom {
            role: Role::Hypothesis(0),
            atom: "Q".into()
        })
    );
}

#[test]
fn delayed_truth_and_forced_negation_are_distinct_and_identity_is_forced() {
    let vocabulary = Vocabulary::new(&["P"], limits()).unwrap();
    let delayed = model(&["P"], 2, &[true, true, false, true], &[false, true]);
    let absent = model(&["P"], 2, &[true, true, false, true], &[false, false]);
    let p = formula("P");
    let mut nodes = [Node::Top; 1];
    let interpreted = Subject::Formula(&p)
        .interpret(vocabulary, &mut nodes, limits())
        .unwrap();
    for (finite, world, expected) in [
        (delayed, 0, Truth::Neither),
        (delayed, 1, Truth::Forced),
        (absent, 0, Truth::NegationForced),
    ] {
        let answer = interpreted
            .query(finite, world, limits())
            .unwrap()
            .evaluate(&mut [false; 2], limits())
            .unwrap();
        assert_eq!(answer.truth(), expected);
        assert_eq!(answer.premises(), Premises::Empty);
    }
    let identity = Theorem::assume(p.clone()).introduce(&p).unwrap();
    let mut identity_nodes = [Node::Top; 3];
    let interpreted = Subject::Theorem(&identity)
        .interpret(vocabulary, &mut identity_nodes, limits())
        .unwrap();
    let answer = interpreted
        .query(delayed, 0, limits())
        .unwrap()
        .evaluate(&mut [false; 6], limits())
        .unwrap();
    assert_eq!(answer.truth(), Truth::Forced);
    assert!(answer.hypotheses().is_empty());
    assert_eq!(answer.premises(), Premises::Empty);
    assert!(
        matches!(answer.query().interpretation().subject(), Subject::Theorem(t) if core::ptr::eq(t, &identity))
    );
}

fn two_hypotheses() -> Theorem {
    let p = formula("P");
    let q = formula("Q");
    Theorem::assume(p)
        .introduce(&q)
        .unwrap()
        .eliminate(&Theorem::assume(q))
        .unwrap()
}

fn sentinel(position: usize) -> Node {
    match position % 4 {
        0 => Node::Atom(91 + position),
        1 => Node::Imp(position + 13, position + 29),
        2 => Node::Top,
        _ => Node::Bottom,
    }
}

#[test]
fn every_lowering_cutoff_preserves_the_exact_written_prefix_and_tail() {
    let source = formula("P ==> Q");
    let names = ["X", "Y", "P", "Q"];
    let vocabulary = Vocabulary::new(&names, limits()).unwrap();
    let expected = [Node::Atom(2), Node::Atom(3), Node::Imp(0, 1)];
    // Three source nodes, seven name comparisons, and three validation visits.
    for work in 0..=13 {
        let mut nodes: Vec<Node> = (0..5).map(sentinel).collect();
        let pointer = nodes.as_ptr();
        let result = Subject::Formula(&source).interpret(
            vocabulary,
            &mut nodes,
            Limits { work, ..limits() },
        );
        if work == 13 {
            let interpreted = result.unwrap();
            assert_eq!(interpreted.work(), 13);
            assert_eq!(interpreted.formula().nodes(), expected);
            assert_eq!(interpreted.formula().nodes().as_ptr(), pointer);
            assert_eq!(interpreted.vocabulary().names().as_ptr(), names.as_ptr());
            assert!(core::ptr::eq(interpreted.subject().conclusion(), &source));
        } else {
            assert_eq!(
                result.unwrap_err(),
                Error::Refused(Refusal::Budget(LimitKind::Work))
            );
        }
        let written = if work >= 10 {
            3
        } else if work >= 5 {
            1
        } else {
            0
        };
        let mut whole: Vec<Node> = (0..5).map(sentinel).collect();
        whole[..written].copy_from_slice(&expected[..written]);
        assert_eq!(nodes, whole, "work={work}");
    }

    let theorem = Theorem::assume(formula("Q ==> P"))
        .eliminate(&Theorem::assume(formula("Q")))
        .unwrap();
    let vocabulary = Vocabulary::new(&["P", "Q"], limits()).unwrap();
    let expected = [
        Node::Atom(1),
        Node::Atom(0),
        Node::Imp(0, 1),
        Node::Atom(1),
        Node::Atom(0),
    ];
    // Five source nodes, six name comparisons, and five validation visits.
    for work in 0..=16 {
        let mut nodes: Vec<Node> = (0..7).map(sentinel).collect();
        let result = Subject::Theorem(&theorem).interpret(
            vocabulary,
            &mut nodes,
            Limits { work, ..limits() },
        );
        if work == 16 {
            let interpreted = result.unwrap();
            assert_eq!(interpreted.work(), 16);
            assert_eq!(interpreted.formula().nodes(), expected);
        } else {
            assert_eq!(
                result.unwrap_err(),
                Error::Refused(Refusal::Budget(LimitKind::Work))
            );
        }
        let written = match work {
            0..=3 => 0,
            4..=5 => 1,
            6..=8 => 3,
            9..=10 => 4,
            _ => 5,
        };
        let mut whole: Vec<Node> = (0..7).map(sentinel).collect();
        whole[..written].copy_from_slice(&expected[..written]);
        assert_eq!(nodes, whole, "work={work}");
    }
}

#[test]
fn competing_prechecks_precede_work_and_unknown_atom_failures() {
    let source = formula("P ==> R");
    let vocabulary = Vocabulary::new(&["P", "Q"], limits()).unwrap();
    for (atoms, nodes, size, expected) in [
        (1, 0, 0, Refusal::Budget(LimitKind::Atoms)),
        (2, 2, 2, Refusal::Budget(LimitKind::Nodes)),
        (
            2,
            3,
            2,
            Refusal::Storage {
                required: 3,
                available: 2,
            },
        ),
        (2, 3, 5, Refusal::Budget(LimitKind::Work)),
    ] {
        let mut storage: Vec<Node> = (0..size).map(sentinel).collect();
        let before = storage.clone();
        assert_eq!(
            Subject::Formula(&source)
                .interpret(
                    vocabulary,
                    &mut storage,
                    Limits {
                        atoms,
                        nodes,
                        work: 0,
                        ..limits()
                    }
                )
                .unwrap_err(),
            Error::Refused(expected)
        );
        assert_eq!(storage, before);
    }
}

#[test]
fn unknown_atoms_keep_prior_writes_and_the_exact_later_source_role() {
    let source = formula("P ==> R");
    let later_hypothesis = two_hypotheses();
    let later_conclusion = Theorem::assume(formula("P"))
        .introduce(&formula("R"))
        .unwrap();
    let vocabulary = Vocabulary::new(&["P"], limits()).unwrap();
    for (subject, role, atom) in [
        (Subject::Formula(&source), Role::Conclusion, "R"),
        (
            Subject::Theorem(&later_hypothesis),
            Role::Hypothesis(1),
            "Q",
        ),
        (Subject::Theorem(&later_conclusion), Role::Conclusion, "R"),
    ] {
        let mut nodes: Vec<Node> = (0..subject.required_nodes() + 2).map(sentinel).collect();
        let mut expected = nodes.clone();
        expected[0] = Node::Atom(0);
        assert_eq!(
            subject
                .interpret(vocabulary, &mut nodes, limits())
                .unwrap_err(),
            Error::Bridge(Rejection::UnknownAtom {
                role,
                atom: atom.into()
            })
        );
        assert_eq!(nodes, expected);
    }
}

#[test]
fn last_vocabulary_entry_shares_the_exact_lowering_validation_allowance() {
    let source = formula("P31");
    let strings: Vec<String> = (0..32).map(|position| format!("P{position}")).collect();
    let names: Vec<&str> = strings.iter().map(String::as_str).collect();
    let limit = Limits {
        atoms: 32,
        ..limits()
    };
    let vocabulary = Vocabulary::new(&names, limit).unwrap();
    for work in [32, 33, 34] {
        let mut nodes = [Node::Top, Node::Bottom];
        let result =
            Subject::Formula(&source).interpret(vocabulary, &mut nodes, Limits { work, ..limit });
        if work == 34 {
            assert_eq!(result.unwrap().work(), 34);
        } else {
            assert_eq!(
                result.unwrap_err(),
                Error::Refused(Refusal::Budget(LimitKind::Work))
            );
        }
        assert_eq!(
            nodes,
            [
                if work == 32 {
                    Node::Top
                } else {
                    Node::Atom(31)
                },
                Node::Bottom
            ]
        );
    }
}

#[test]
fn a_distinct_last_hypothesis_cannot_replace_the_conclusion_root() {
    let theorem = Theorem::assume(formula("Q ==> P"))
        .eliminate(&Theorem::assume(formula("Q")))
        .unwrap();
    let vocabulary = Vocabulary::new(&["P", "Q"], limits()).unwrap();
    let mut nodes = [Node::Top; 7];
    let interpreted = Subject::Theorem(&theorem)
        .interpret(vocabulary, &mut nodes, limits())
        .unwrap();
    let finite = model(&["P", "Q"], 1, &[true], &[false, true]);
    let answer = interpreted
        .query(finite, 0, limits())
        .unwrap()
        .evaluate(&mut [false; 5], limits())
        .unwrap();
    assert_eq!(answer.truth(), Truth::NegationForced);
    assert_eq!(answer.hypotheses()[0].truth(), Truth::NegationForced);
    assert_eq!(answer.hypotheses()[1].truth(), Truth::Forced);
    assert_eq!(answer.premises(), Premises::Unmet);
    drop(answer);
    drop(interpreted);
    assert_eq!(&nodes[5..], &[Node::Top, Node::Top]);
}

#[test]
fn ordered_lookup_preserves_every_cutoff_across_split_boundaries() {
    let strings: Vec<String> = (0..33).map(|position| format!("P{position}")).collect();
    let complete: Vec<&str> = strings.iter().map(String::as_str).collect();
    let limit = Limits {
        atoms: 33,
        ..limits()
    };
    for length in [0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 31, 32, 33] {
        let vocabulary = Vocabulary::new(&complete[..length], limit).unwrap();
        let mut positions = vec![0, length / 2, length.saturating_sub(1)];
        positions.sort_unstable();
        positions.dedup();
        for position in positions.into_iter().filter(|position| *position < length) {
            let source = formula(complete[position]);
            let exact_work = position + 3;
            for work in 0..=exact_work + 1 {
                let mut nodes = [sentinel(0), sentinel(1)];
                let result = Subject::Formula(&source).interpret(
                    vocabulary,
                    &mut nodes,
                    Limits { work, ..limit },
                );
                if work >= exact_work {
                    assert_eq!(result.unwrap().work(), exact_work);
                } else {
                    assert_eq!(
                        result.unwrap_err(),
                        Error::Refused(Refusal::Budget(LimitKind::Work))
                    );
                }
                assert_eq!(
                    nodes,
                    [
                        if work >= exact_work - 1 {
                            Node::Atom(position)
                        } else {
                            sentinel(0)
                        },
                        sentinel(1),
                    ]
                );
            }
        }
        let missing = formula("Absent");
        for work in 0..=length + 2 {
            let mut nodes = [sentinel(0), sentinel(1)];
            assert_eq!(
                Subject::Formula(&missing)
                    .interpret(vocabulary, &mut nodes, Limits { work, ..limit },)
                    .unwrap_err(),
                if work <= length {
                    Error::Refused(Refusal::Budget(LimitKind::Work))
                } else {
                    Error::Bridge(Rejection::UnknownAtom {
                        role: Role::Conclusion,
                        atom: String::from("Absent"),
                    })
                }
            );
            assert_eq!(nodes, [sentinel(0), sentinel(1)]);
        }
    }
}

#[test]
fn hypothesis_traversal_preserves_order_and_prefix_at_native_context_bounds() {
    let strings: Vec<String> = (0..32).map(|position| format!("P{position}")).collect();
    let names: Vec<&str> = strings.iter().map(String::as_str).collect();
    let limit = Limits {
        atoms: 32,
        ..limits()
    };
    let vocabulary = Vocabulary::new(&names, limit).unwrap();
    let mut theorem = Theorem::assume(formula(names[0]));
    for length in 1..=32 {
        if length > 1 {
            let next = formula(names[length - 1]);
            theorem = theorem
                .introduce(&next)
                .unwrap()
                .eliminate(&Theorem::assume(next))
                .unwrap();
        }
        if ![1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 31, 32].contains(&length) {
            continue;
        }
        let required = length + 1;
        let lowering_work = length * (length + 3) / 2 + 2;
        let exact_work = lowering_work + required;
        for work in 0..=exact_work + 1 {
            let mut nodes: Vec<Node> = (0..required + 2).map(sentinel).collect();
            let result = Subject::Theorem(&theorem).interpret(
                vocabulary,
                &mut nodes,
                Limits { work, ..limit },
            );
            if work >= exact_work {
                let interpreted = result.unwrap();
                assert_eq!(interpreted.work(), exact_work);
                assert_eq!(interpreted.subject().hypotheses().len(), length);
                assert!(core::ptr::eq(
                    interpreted.subject().conclusion(),
                    theorem.conclusion()
                ));
            } else {
                assert_eq!(
                    result.unwrap_err(),
                    Error::Refused(Refusal::Budget(LimitKind::Work))
                );
            }
            let expected: Vec<Node> = (0..required + 2)
                .map(|position| {
                    if position < length && work >= (position + 1) * (position + 4) / 2 {
                        Node::Atom(position)
                    } else if position == length && work >= lowering_work {
                        Node::Atom(0)
                    } else {
                        sentinel(position)
                    }
                })
                .collect();
            assert_eq!(nodes, expected);
        }
        let short_vocabulary = Vocabulary::new(&names[..length - 1], limit).unwrap();
        let mut nodes: Vec<Node> = (0..required + 2).map(sentinel).collect();
        assert_eq!(
            Subject::Theorem(&theorem)
                .interpret(short_vocabulary, &mut nodes, limit)
                .unwrap_err(),
            Error::Bridge(Rejection::UnknownAtom {
                role: Role::Hypothesis(length - 1),
                atom: strings[length - 1].clone()
            })
        );
        for (position, node) in nodes.iter().copied().enumerate() {
            assert_eq!(
                node,
                if position < length - 1 {
                    Node::Atom(position)
                } else {
                    sentinel(position)
                }
            );
        }
    }
}

#[test]
fn native_formula_bounds_preserve_exact_storage_and_work() {
    let p = formula("P");
    let mut chain = p.clone();
    for _ in 1..belle::MAX_DEPTH {
        chain = p.implies(&chain).unwrap();
    }
    assert_eq!(p.implies(&chain).unwrap_err(), belle::FormulaLimit::Depth);
    let mut full = p;
    for _ in 0..7 {
        full = full.implies(&full).unwrap();
    }
    assert_eq!(full.implies(&full).unwrap_err(), belle::FormulaLimit::Nodes);
    let vocabulary = Vocabulary::new(&["P"], limits()).unwrap();
    for (source, required, exact_work) in [(&chain, 63, 158), (&full, 255, 638)] {
        assert_eq!(Subject::Formula(source).required_nodes(), required);
        for work in [exact_work - 1, exact_work] {
            let mut nodes: Vec<Node> = (0..required + 2).map(sentinel).collect();
            let result = Subject::Formula(source).interpret(
                vocabulary,
                &mut nodes,
                Limits { work, ..limits() },
            );
            if work == exact_work {
                assert_eq!(result.unwrap().work(), exact_work);
            } else {
                assert_eq!(
                    result.unwrap_err(),
                    Error::Refused(Refusal::Budget(LimitKind::Work))
                );
            }
            for (position, node) in nodes[..required].iter().copied().enumerate() {
                match node {
                    Node::Atom(atom) => assert_eq!(atom, 0),
                    Node::Imp(left, right) => assert!(left < position && right < position),
                    _ => panic!("expected a lowered atom or implication"),
                }
            }
            assert_eq!(
                &nodes[required..],
                &[sentinel(required), sentinel(required + 1)]
            );
        }
    }
}

#[test]
fn open_context_retains_all_roles_and_exposes_unmet_premises() {
    let theorem = two_hypotheses();
    let vocabulary = Vocabulary::new(&["P", "Q"], limits()).unwrap();
    let mut nodes = [Node::Top; 3];
    let interpreted = Subject::Theorem(&theorem)
        .interpret(vocabulary, &mut nodes, limits())
        .unwrap();
    let finite = model(&["P", "Q"], 1, &[true], &[false, true]);
    let answer = interpreted
        .query(finite, 0, limits())
        .unwrap()
        .evaluate(&mut [true; 3], limits())
        .unwrap();
    assert_eq!(answer.truth(), Truth::NegationForced);
    assert_eq!(answer.premises(), Premises::Unmet);
    assert_eq!(answer.hypotheses().len(), 2);
    for (position, hypothesis) in answer.hypotheses().iter().copied().enumerate() {
        assert_eq!(hypothesis.position(), position);
        assert!(core::ptr::eq(
            hypothesis.formula(),
            &theorem.hypotheses()[position]
        ));
    }
    assert_eq!(answer.hypotheses()[0].truth(), Truth::NegationForced);
    assert_eq!(answer.hypotheses()[1].truth(), Truth::Forced);
    assert_eq!(theorem.hypotheses().len(), 2);

    let satisfied = model(&["P", "Q"], 1, &[true], &[true, true]);
    let answer = interpreted
        .query(satisfied, 0, limits())
        .unwrap()
        .evaluate(&mut [false; 3], limits())
        .unwrap();
    assert_eq!(answer.premises(), Premises::Satisfied);
    assert_eq!(answer.truth(), Truth::Forced);
}

#[test]
fn delayed_open_identity_preserves_source_query_and_survives_scratch_reuse() {
    let theorem = Theorem::assume(formula("P"));
    let names = ["P"];
    let vocabulary = Vocabulary::new(&names, limits()).unwrap();
    let access = [true, true, false, true];
    let values = [false, true];
    let finite = model(&names, 2, &access, &values);
    let mut nodes = [Node::Top; 2];
    let interpreted = Subject::Theorem(&theorem)
        .interpret(vocabulary, &mut nodes, limits())
        .unwrap();
    let query = interpreted.query(finite, 0, limits()).unwrap();
    let mut scratch = [false; 4];
    let old = query.evaluate(&mut scratch, limits()).unwrap();
    assert_eq!(old.truth(), Truth::Neither);
    assert_eq!(old.hypotheses()[0].truth(), Truth::Neither);
    assert_eq!(old.premises(), Premises::Unmet);
    interpreted
        .query(finite, 1, limits())
        .unwrap()
        .evaluate(&mut scratch, limits())
        .unwrap();
    scratch.fill(false);
    assert_eq!(old.truth(), Truth::Neither);
    assert_eq!(old.hypotheses()[0].truth(), Truth::Neither);
    assert!(core::ptr::eq(old.query().interpretation(), &interpreted));
    assert_eq!(old.query().world(), 0);
    assert_eq!(old.query().model().vocabulary().names(), names);
    assert!(core::ptr::eq(
        old.query().model().finite().valuation().as_ptr(),
        values.as_ptr()
    ));
    assert!(core::ptr::eq(
        old.conclusion().query().formula().nodes().as_ptr(),
        interpreted.formula().nodes().as_ptr()
    ));
}

#[test]
fn whole_lowering_and_evaluation_respect_exact_aggregate_resources() {
    let theorem = two_hypotheses();
    let subject = Subject::Theorem(&theorem);
    let vocabulary = Vocabulary::new(&["P", "Q"], limits()).unwrap();
    assert_eq!(subject.required_nodes(), 3);
    let mut short = [Node::Bottom; 2];
    assert_eq!(
        subject
            .interpret(vocabulary, &mut short, limits())
            .unwrap_err(),
        Error::Refused(Refusal::Storage {
            required: 3,
            available: 2
        })
    );
    assert_eq!(short, [Node::Bottom; 2]);
    let mut nodes = [Node::Bottom; 4];
    assert_eq!(
        subject
            .interpret(
                vocabulary,
                &mut nodes,
                Limits {
                    nodes: 2,
                    ..limits()
                }
            )
            .unwrap_err(),
        Error::Refused(Refusal::Budget(LimitKind::Nodes))
    );
    assert_eq!(nodes, [Node::Bottom; 4]);
    assert_eq!(
        subject
            .interpret(
                vocabulary,
                &mut nodes,
                Limits {
                    work: 9,
                    ..limits()
                }
            )
            .unwrap_err(),
        Error::Refused(Refusal::Budget(LimitKind::Work))
    );
    let interpreted = subject
        .interpret(
            vocabulary,
            &mut nodes,
            Limits {
                work: 10,
                ..limits()
            },
        )
        .unwrap();
    assert_eq!(interpreted.work(), 10);
    let finite = model(&["P", "Q"], 1, &[true], &[false, true]);
    let query = interpreted.query(finite, 0, limits()).unwrap();
    assert_eq!(query.required_cells(), 3);
    assert_eq!(query.work(), 2);
    let mut short = [true; 2];
    assert_eq!(
        query.evaluate(&mut short, limits()).unwrap_err(),
        Refusal::Storage {
            required: 3,
            available: 2
        }
    );
    assert_eq!(short, [true; 2]);
    let mut scratch = [true; 4];
    assert_eq!(
        query
            .evaluate(
                &mut scratch,
                Limits {
                    cells: 2,
                    ..limits()
                }
            )
            .unwrap_err(),
        Refusal::Budget(LimitKind::Cells)
    );
    assert_eq!(scratch, [true; 4]);
    // Seven units finish Intuit's conclusion; every premise still must finish.
    for work in [0, 7, 8, 9] {
        assert_eq!(
            query
                .evaluate(&mut scratch, Limits { work, ..limits() })
                .unwrap_err(),
            Refusal::Budget(LimitKind::Work)
        );
    }
    let answer = query
        .evaluate(
            &mut scratch,
            Limits {
                work: 10,
                ..limits()
            },
        )
        .unwrap();
    assert_eq!(answer.work(), 10);
    assert_eq!(answer.hypotheses().len(), 2);
    assert!(scratch[3]);
    let mut exact = [true; 3];
    assert_eq!(
        query.evaluate(&mut exact, limits()).unwrap().truth(),
        answer.truth()
    );
    drop(answer);
    drop(interpreted);
    assert_eq!(nodes[3], Node::Bottom);
}

#[derive(Clone, Debug)]
enum Proposition {
    Atom(usize),
    Imp(Box<Self>, Box<Self>),
}

impl Proposition {
    fn belle(&self) -> Formula {
        match self {
            Self::Atom(atom) => formula(["P", "Q"][*atom]),
            Self::Imp(left, right) => left.belle().implies(&right.belle()).unwrap(),
        }
    }

    // This oracle recurses over its own tree, never the emitted DAG or scratch.
    fn forced(&self, world: usize, worlds: usize, access: &[bool], values: &[bool]) -> bool {
        match self {
            Self::Atom(atom) => values[2 * world + atom],
            Self::Imp(left, right) => (0..worlds).all(|future| {
                !access[world * worlds + future]
                    || !left.forced(future, worlds, access, values)
                    || right.forced(future, worlds, access, values)
            }),
        }
    }

    fn truth(&self, world: usize, worlds: usize, access: &[bool], values: &[bool]) -> Truth {
        if self.forced(world, worlds, access, values) {
            Truth::Forced
        } else if (0..worlds).any(|future| {
            access[world * worlds + future] && self.forced(future, worlds, access, values)
        }) {
            Truth::Neither
        } else {
            Truth::NegationForced
        }
    }
}

fn proposition() -> impl Strategy<Value = Proposition> {
    (0..2usize)
        .prop_map(Proposition::Atom)
        .prop_recursive(4, 40, 2, |inner| {
            (inner.clone(), inner)
                .prop_map(|(left, right)| Proposition::Imp(Box::new(left), Box::new(right)))
        })
}

#[test]
fn nested_implications_follow_transitive_futures_and_cyclic_information() {
    let proposition = Proposition::Imp(
        Box::new(Proposition::Imp(
            Box::new(Proposition::Atom(0)),
            Box::new(Proposition::Atom(1)),
        )),
        Box::new(Proposition::Imp(
            Box::new(Proposition::Atom(1)),
            Box::new(Proposition::Atom(0)),
        )),
    );
    let source = proposition.belle();
    let vocabulary = Vocabulary::new(&["P", "Q"], limits()).unwrap();
    let mut nodes = vec![Node::Top; Subject::Formula(&source).required_nodes()];
    let interpreted = Subject::Formula(&source)
        .interpret(vocabulary, &mut nodes, limits())
        .unwrap();
    for (worlds, access, values) in [
        (
            3,
            vec![true, true, true, false, true, true, false, false, true],
            vec![false, false, false, true, true, true],
        ),
        (2, vec![true; 4], vec![false, true, false, true]),
    ] {
        let finite = model(&["P", "Q"], worlds, &access, &values);
        for world in 0..worlds {
            let mut scratch = vec![false; interpreted.formula().nodes().len() * worlds];
            let actual = interpreted
                .query(finite, world, limits())
                .unwrap()
                .evaluate(&mut scratch, limits())
                .unwrap();
            assert_eq!(
                actual.truth(),
                proposition.truth(world, worlds, &access, &values)
            );
        }
    }
}

proptest! {
    #[test]
    fn finite_forcing_agrees_with_an_independent_recursive_oracle(
        proposition in proposition(),
        worlds in 1..=4usize,
        edges in prop::collection::vec(any::<bool>(), 16),
        seeds in prop::collection::vec(any::<bool>(), 8),
    ) {
        let mut access = vec![false; worlds * worlds];
        for source in 0..worlds {
            for target in 0..worlds {
                access[source * worlds + target] = source == target || edges[4 * source + target];
            }
        }
        for via in 0..worlds {
            for source in 0..worlds {
                for target in 0..worlds {
                    access[source * worlds + target] |= access[source * worlds + via] && access[via * worlds + target];
                }
            }
        }
        let mut values = vec![false; worlds * 2];
        for world in 0..worlds {
            for atom in 0..2 {
                values[world * 2 + atom] = (0..worlds).any(|origin| seeds[origin * 2 + atom] && access[origin * worlds + world]);
            }
        }
        let source = proposition.belle();
        let theorem = Theorem::assume(source);
        let subject = Subject::Theorem(&theorem);
        let vocabulary = Vocabulary::new(&["P", "Q"], limits()).unwrap();
        let mut nodes = vec![Node::Top; subject.required_nodes()];
        let interpreted = subject.interpret(vocabulary, &mut nodes, limits()).unwrap();
        let finite = model(&["P", "Q"], worlds, &access, &values);
        for world in 0..worlds {
            let query = interpreted.query(finite, world, limits()).unwrap();
            let mut scratch = vec![false; query.required_cells()];
            let answer = query.evaluate(&mut scratch, limits()).unwrap();
            let expected = proposition.truth(world, worlds, &access, &values);
            prop_assert_eq!(answer.truth(), expected);
            prop_assert_eq!(answer.hypotheses()[0].truth(), expected);
            prop_assert_eq!(answer.premises(), if expected == Truth::Forced { Premises::Satisfied } else { Premises::Unmet });
            prop_assert_eq!(answer.query().world(), world);
        }
    }
}
