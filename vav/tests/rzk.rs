//! Exact source/target correspondence, bounded checking, and fresh quotation.

use proptest::prelude::*;
use vav::boolean::{
    Program,
    rzk::{ErrorKind, MAX_MODULE_BYTES},
};

fn program(arity: usize, body: &str) -> Program {
    let parameters = (0..arity)
        .map(|i| format!("a{i}: ::core::primitive::bool"))
        .collect::<Vec<_>>()
        .join(", ");
    Program::parse(
        format!("fn subject({parameters}) -> ::core::primitive::bool {{ {body} }}")
            .parse()
            .unwrap(),
    )
    .unwrap()
}

#[test]
fn every_scope_and_slot_roundtrips_through_checked_rzk_quotation() {
    for arity in 0..=8 {
        for body in ["false".to_owned(), "true".to_owned()]
            .into_iter()
            .chain((0..arity).map(|i| format!("a{i}")))
        {
            let source = program(arity, &body);
            let module = source.rzk().unwrap();
            let checked = source.check_rzk(module.as_str()).unwrap();
            assert!(std::ptr::eq(checked.program(), &source));
            assert_eq!(checked.as_str().as_ptr(), module.as_str().as_ptr());
            let quoted = checked.quote();
            assert_eq!(quoted.arity(), arity);
            assert_eq!(
                quoted.lower().agda().unwrap().as_str(),
                source.lower().agda().unwrap().as_str()
            );
            quoted.check_rzk(module.as_str()).unwrap();
        }
    }
}

#[test]
fn equal_meaning_does_not_allow_a_different_lowered_tree() {
    let source = program(2, "a0 && a1");
    let module = source.rzk().unwrap();
    let swapped = module.as_str().replace(
        "(vav-choose (a0) (a1) (vav-false))",
        "(vav-choose (a1) (a0) (vav-false))",
    );
    assert_ne!(swapped, module.as_str());
    assert_eq!(
        source.check_rzk(&swapped).err().unwrap().kind(),
        ErrorKind::Parameter
    );
    let wrong_constructor = module
        .as_str()
        .replacen("  := (vav-choose", "  := (vav-false", 1);
    assert_eq!(
        source.check_rzk(&wrong_constructor).err().unwrap().kind(),
        ErrorKind::Constructor
    );
    let wrong_literal = module.as_str().replacen("(vav-false)", "(vav-true)", 1);
    assert_eq!(
        source.check_rzk(&wrong_literal).err().unwrap().kind(),
        ErrorKind::Literal
    );
}

#[test]
fn support_binders_table_proof_and_geometric_applications_are_sealed() {
    let source = program(2, "a0 && a1");
    let module = source.rzk().unwrap();
    for (old, new, kind) in [
        ("#data VavBool", "#postulate VavBool", ErrorKind::Layout),
        (
            "#define vav-implementation (a0",
            "#define vav-implementation (a1",
            ErrorKind::Layout,
        ),
        (
            "vav-false ⇒ vav-false",
            "vav-false ⇒ vav-true",
            ErrorKind::Reference,
        ),
        ("⇒ refl", "⇒ ?", ErrorKind::Proof),
        (
            "vav-implementation (vav-endpoint-bool t0)",
            "vav-implementation (vav-endpoint-bool t1)",
            ErrorKind::Layout,
        ),
    ] {
        let changed = module.as_str().replacen(old, new, 1);
        assert_ne!(changed, module.as_str());
        assert_eq!(source.check_rzk(&changed).err().unwrap().kind(), kind);
    }
    let extra = format!("{}\n#define extra : VavBool := vav-true\n", module.as_str());
    assert_eq!(
        source.check_rzk(&extra).err().unwrap().kind(),
        ErrorKind::TrailingInput
    );
}

#[test]
fn byte_limit_precedes_syntax_and_candidate_nesting_does_not_drive_recursion() {
    let source = program(1, "!a0");
    let module = source.rzk().unwrap();
    let mut at_limit = module.as_str().to_owned();
    at_limit.extend(std::iter::repeat_n(' ', MAX_MODULE_BYTES - at_limit.len()));
    source.check_rzk(&at_limit).unwrap();
    at_limit.push(' ');
    let error = source.check_rzk(&at_limit).err().unwrap();
    assert_eq!(error.kind(), ErrorKind::ByteLimit);
    assert_eq!(error.offset(), 0);
    let nested = module.as_str().replacen(
        "  := (vav-choose",
        &format!("  := {}", "(".repeat(20_000)),
        1,
    );
    assert_eq!(
        source.check_rzk(&nested).err().unwrap().kind(),
        ErrorKind::Constructor
    );
}

fn expression() -> impl Strategy<Value = String> {
    prop_oneof![
        any::<bool>().prop_map(|x| x.to_string()),
        (0..8usize).prop_map(|i| format!("a{i}"))
    ]
    .prop_recursive(2, 5, 3, |inner| {
        prop_oneof![
            inner.clone().prop_map(|x| format!("!({x})")),
            (inner.clone(), inner.clone()).prop_map(|(x, y)| format!("({x}) && ({y})")),
            (inner.clone(), inner.clone()).prop_map(|(x, y)| format!("({x}) || ({y})")),
            (inner.clone(), inner.clone(), inner)
                .prop_map(|(c, t, u)| format!("if {c} {{ {t} }} else {{ {u} }}")),
        ]
    })
}

proptest! {
    #[test]
    fn checked_modules_preserve_the_lowering_through_fresh_quotation(body in expression()) {
        let source = program(8, &body);
        let module = match source.rzk() {
            Ok(module) => module,
            Err(error) => {
                prop_assert!(matches!(error.kind(), ErrorKind::ConditionalLimit | ErrorKind::CaseInputLimit));
                return Ok(());
            }
        };
        prop_assert!(module.as_str().len() < MAX_MODULE_BYTES);
        let quoted = source.check_rzk(module.as_str()).unwrap().quote();
        prop_assert!(quoted.check_rzk(module.as_str()).is_ok());
        let original = source.lower();
        let rebuilt = quoted.lower();
        let original_encoding = original.agda().unwrap();
        let rebuilt_encoding = rebuilt.agda().unwrap();
        prop_assert_eq!(original_encoding.as_str(), rebuilt_encoding.as_str());
    }

    #[test]
    fn a_candidate_suffix_is_bounded_and_cannot_panic(suffix in "[\\x00-\\x7f]{0,1024}") {
        let source = program(1, "!a0");
        let module = source.rzk().unwrap();
        let start = module.as_str().find("  := (vav-choose").unwrap() + 5;
        let candidate = format!("{}{}", &module.as_str()[..start], suffix);
        let _ = source.check_rzk(&candidate);
    }
}

#[test]
fn the_rzk_budget_is_separate_from_source_admission_and_agda() {
    let accepted = program(8, "!!!!a7");
    let module = accepted.rzk().unwrap();
    accepted.check_rzk(module.as_str()).unwrap();
    for body in [
        "!!!!!a7",
        "if a0 { a1 && a2 } else { if a3 { a4 || a5 } else { !a6 } }",
    ] {
        let source = program(8, body);
        source.lower().agda().unwrap();
        assert_eq!(
            source.rzk().err().unwrap().kind(),
            ErrorKind::ConditionalLimit
        );
        assert_eq!(
            source.check_rzk(module.as_str()).err().unwrap().kind(),
            ErrorKind::ConditionalLimit
        );
    }
}

#[test]
fn the_case_budget_counts_referenced_slots_without_contracting_declared_scope() {
    let source = program(8, "if a0 { a3 || a5 } else { a5 && !a7 }");
    let module = source.rzk().unwrap();
    let quoted = source.check_rzk(module.as_str()).unwrap().quote();
    assert_eq!(quoted.arity(), 8);
    quoted.check_rzk(module.as_str()).unwrap();
    for body in [
        "if a0 { a1 && a2 } else { a3 || a4 }",
        "if a0 { if a1 { a2 } else { a3 } } else { if a4 { a5 } else { a6 && a7 } }",
    ] {
        let source = program(8, body);
        source.lower().agda().unwrap();
        assert_eq!(
            source.rzk().err().unwrap().kind(),
            ErrorKind::CaseInputLimit
        );
        assert_eq!(
            source.check_rzk(module.as_str()).err().unwrap().kind(),
            ErrorKind::CaseInputLimit
        );
    }
}
