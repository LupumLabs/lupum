//! Admission, context retention, and inference invariants.

use belle::{
    Formula, FormulaLimit, MAX_ATOM_BYTES, MAX_DEPTH, MAX_HYPOTHESES, MAX_SOURCE_BYTES,
    ParseErrorKind, RuleError, Theorem,
};
use proptest::prelude::*;

fn formula(source: &str) -> Formula {
    Formula::parse(source).unwrap()
}

#[test]
fn grammar_preserves_structure_and_associativity() {
    assert_eq!(formula(" P\t==> Q\r\n==> R "), formula("(P ==> (Q ==> R))"));
    assert_ne!(formula("P ==> Q ==> R"), formula("(P ==> Q) ==> R"));
    assert_ne!(formula("P"), formula("p"));
    for rejected in [
        "",
        "0",
        "P Q",
        "P => Q",
        "P ⟹ Q",
        "P --> Q",
        "P (* comment *)",
        "P ==> ",
        "(P",
        "P)",
        "P;",
        "é",
        "P\u{a0}",
    ] {
        assert!(Formula::parse(rejected).is_err(), "{rejected}");
    }
    let error = Formula::parse("P ==> )").unwrap_err();
    assert_eq!(error.kind(), ParseErrorKind::ExpectedProposition);
    assert_eq!(error.offset(), 6);
}

#[test]
fn admission_bounds_source_atoms_nesting_and_constructed_trees() {
    assert_eq!(
        Formula::parse(&" ".repeat(MAX_SOURCE_BYTES + 1))
            .unwrap_err()
            .kind(),
        ParseErrorKind::SourceLimit
    );
    assert!(Formula::parse(&format!("P{}", " ".repeat(MAX_SOURCE_BYTES - 1))).is_ok());
    assert!(Formula::parse(&"P".repeat(MAX_ATOM_BYTES)).is_ok());
    assert_eq!(
        Formula::parse(&"P".repeat(MAX_ATOM_BYTES + 1))
            .unwrap_err()
            .kind(),
        ParseErrorKind::AtomLimit
    );
    assert_eq!(
        Formula::parse(&"(".repeat(2 * MAX_DEPTH))
            .unwrap_err()
            .kind(),
        ParseErrorKind::NestingLimit
    );
    let atom = formula("P");
    let mut deep = atom.clone();
    for _ in 1..MAX_DEPTH {
        deep = atom.implies(&deep).unwrap();
    }
    assert_eq!(formula(&deep.to_string()), deep);
    assert_eq!(atom.implies(&deep), Err(FormulaLimit::Depth));
    let mut full = formula(&"P".repeat(MAX_ATOM_BYTES));
    for _ in 0..7 {
        full = full.implies(&full).unwrap();
    }
    assert_eq!(formula(&full.to_string()), full);
    assert_eq!(full.implies(&atom), Err(FormulaLimit::Nodes));
}

#[test]
fn rules_retain_discharge_and_merge_exact_hypotheses() {
    let p = formula("P");
    let q = formula("Q");
    let hp = Theorem::assume(p.clone());
    assert_eq!(hp.hypotheses(), std::slice::from_ref(&p));
    let identity = hp.introduce(&p).unwrap();
    assert!(identity.hypotheses().is_empty());
    assert_eq!(identity.eliminate(&hp).unwrap(), hp);
    let weakened = hp.introduce(&q).unwrap();
    assert_eq!(weakened.hypotheses(), std::slice::from_ref(&p));
    let result = weakened.eliminate(&Theorem::assume(q.clone())).unwrap();
    assert_eq!(result.hypotheses(), &[p.clone(), q]);
    let repeated = hp.introduce(&p).unwrap().eliminate(&hp).unwrap();
    assert_eq!(repeated.hypotheses(), &[p]);
    assert_eq!(hp.eliminate(&hp), Err(RuleError::NotImplication));
    assert_eq!(
        identity.eliminate(&Theorem::assume(formula("Q"))),
        Err(RuleError::PremiseMismatch)
    );
    // Equal truth functions do not establish equality of propositions.
    let expects_identity = Theorem::assume(formula("(P ==> P) ==> Q"));
    assert_eq!(
        expects_identity.eliminate(&Theorem::assume(formula("Q ==> Q"))),
        Err(RuleError::PremiseMismatch)
    );
}

#[test]
fn context_limit_refuses_only_new_hypotheses_and_preserves_inputs() {
    let p = formula("P");
    let mut theorem = Theorem::assume(p);
    for i in 1..MAX_HYPOTHESES {
        let premise = formula(&format!("A{i}"));
        theorem = theorem
            .introduce(&premise)
            .unwrap()
            .eliminate(&Theorem::assume(premise))
            .unwrap();
    }
    let snapshot = theorem.clone();
    let extra = formula("Extra");
    assert_eq!(
        theorem
            .introduce(&extra)
            .unwrap()
            .eliminate(&Theorem::assume(extra)),
        Err(RuleError::HypothesisLimit)
    );
    assert_eq!(theorem, snapshot);
    let present = theorem.hypotheses()[3].clone();
    let full_context = theorem.introduce(&formula("Unused")).unwrap();
    let argument = Theorem::assume(present)
        .introduce(&formula("Unused"))
        .unwrap();
    // Merge at capacity with a duplicate hypothesis still succeeds.
    let consumer = full_context.introduce(argument.conclusion()).unwrap();
    assert_eq!(consumer.eliminate(&argument).unwrap(), full_context);
    let discharged = theorem.introduce(&theorem.hypotheses()[0]).unwrap();
    assert_eq!(discharged.hypotheses().len(), MAX_HYPOTHESES - 1);
}

fn formulas() -> impl Strategy<Value = Formula> {
    prop_oneof![Just(formula("P")), Just(formula("Q")), Just(formula("R"))].prop_recursive(
        5,
        63,
        2,
        |inner| (inner.clone(), inner).prop_map(|(p, q)| p.implies(&q).unwrap()),
    )
}

fn truth(proposition: &Formula, bits: u8) -> bool {
    match proposition.implication() {
        Some((p, q)) => !truth(p, bits) || truth(q, bits),
        None => match proposition.to_string().as_str() {
            "P" => bits & 1 != 0,
            "Q" => bits & 2 != 0,
            "R" => bits & 4 != 0,
            _ => unreachable!(),
        },
    }
}

fn valid(theorem: &Theorem) -> bool {
    (0..8).all(|bits| {
        !theorem.hypotheses().iter().all(|p| truth(p, bits)) || truth(theorem.conclusion(), bits)
    })
}

proptest! {
    #[test]
    fn canonical_round_trip(p in formulas()) {
        prop_assert_eq!(formula(&p.to_string()), p);
    }

    #[test]
    fn arbitrary_text_is_total_and_diagnostics_are_bounded(source in any::<String>()) {
        match Formula::parse(&source) {
            Ok(p) => prop_assert_eq!(formula(&p.to_string()), p),
            Err(e) => { prop_assert!(e.offset() <= source.len()); prop_assert!(e.to_string().len() < 100); }
        }
    }

    #[test]
    fn inference_traces_preserve_conditional_truth(
        atoms in prop::collection::vec(formulas(), 1..6),
        steps in prop::collection::vec((0u8..3, any::<usize>(), any::<usize>()), 0..40),
    ) {
        let mut theorems: Vec<_> = atoms.iter().cloned().map(Theorem::assume).collect();
        for (rule, a, b) in steps {
            let left = &theorems[a % theorems.len()];
            let right = &theorems[b % theorems.len()];
            let result = match rule {
                0 => left.introduce(right.conclusion()),
                1 => left.eliminate(right),
                _ => left.introduce(left.conclusion()),
            };
            if let Ok(theorem) = result {
                prop_assert!(valid(&theorem));
                prop_assert!(theorem.hypotheses().len() <= MAX_HYPOTHESES);
                for (i, p) in theorem.hypotheses().iter().enumerate() {
                    prop_assert!(!theorem.hypotheses()[..i].contains(p));
                }
                theorems.push(theorem);
            }
        }
    }
}
