//! Statement boundaries and preservation of opaque proposition source.

use belle::isar::{ErrorKind, Expected, MAX_SOURCE_BYTES, StatementError, parse_statement};
use proptest::prelude::*;

#[test]
fn retains_source_and_decoded_proposition_separately() {
    let source = "(* café *) theorem (* nested (* comment *) *) update': \"p\\032=\r\np\" (**)";
    let statement = parse_statement(source).unwrap();
    assert_eq!(statement.source(), source);
    assert_eq!(statement.command().raw(), "theorem");
    assert_eq!(statement.name().raw(), "update'");
    assert_eq!(statement.proposition().content(), b"p =\np");
    for token in [
        statement.command(),
        statement.name(),
        statement.proposition(),
    ] {
        assert_eq!(&source[token.range()], token.raw());
    }
}

#[test]
fn embedded_commands_and_comments_are_not_outer_syntax() {
    let source = r"lemma property: \<open>theorem x: (* not trivia *) \<open>p\<close>\<close>";
    let statement = parse_statement(source).unwrap();
    assert_eq!(
        statement.proposition().content(),
        br"theorem x: (* not trivia *) \<open>p\<close>"
    );
    assert!(parse_statement(r#"lemma empty: """#).is_ok());
    assert_eq!(
        parse_statement(r#"lemma bytes: "\255""#)
            .unwrap()
            .proposition()
            .content(),
        &[255]
    );
}

#[test]
fn refuses_unsupported_headers_and_trailing_commands() {
    for (source, expected, offset) in [
        ("", Expected::Command, 0),
        ("(* α *)", Expected::Command, 8),
        ("term p", Expected::Command, 0),
        ("lemma", Expected::Name, 5),
        ("lemma theorem: \"p\"", Expected::Name, 6),
        ("lemma \"p\": \"p\"", Expected::Name, 6),
        ("lemma p :: \"p\"", Expected::Colon, 8),
        ("lemma p:", Expected::Proposition, 8),
        ("lemma p: p", Expected::Proposition, 9),
        ("lemma p: `p`", Expected::Proposition, 9),
        ("lemma p: \"p\" theorem q: \"q\"", Expected::End, 13),
        ("lemma p: \"p\" if \"q\"", Expected::End, 13),
        ("lemma p: \"p\" \"q\"", Expected::End, 13),
        ("lemma p: \"p\" by assumption", Expected::End, 13),
    ] {
        assert_eq!(
            parse_statement(source),
            Err(StatementError::Expected { expected, offset }),
            "{source}"
        );
    }
}

#[test]
fn lexical_errors_and_bounds_apply_to_the_entire_input() {
    for (source, kind) in [
        ("x".repeat(MAX_SOURCE_BYTES + 1), ErrorKind::SourceLimit),
        ("lemma p: \"p\" (*".into(), ErrorKind::Unclosed),
        ("not a statement \"\\256\"".into(), ErrorKind::Escape),
    ] {
        assert!(
            matches!(parse_statement(&source), Err(StatementError::Lexical(error)) if error.kind() == kind)
        );
    }
}

proptest! {
    #[test]
    fn trivia_does_not_change_statement_binding(
        name in "[a-z][a-z0-9_']{0,24}",
        payload in "[a-zA-Z0-9 =]{0,80}",
        trivia in prop::collection::vec(prop_oneof![Just(" "), Just("\r\n"), Just("(* λ *)")], 1..8),
    ) {
        prop_assume!(!belle::isar::COMMANDS.contains(&name.as_str()));
        prop_assume!(!belle::isar::KEYWORDS.contains(&name.as_str()));
        // Generated names use a non-keyword prefix; reserved names have dedicated controls.
        let name = format!("property_{name}");
        let gap = trivia.concat();
        let source = format!("{gap}lemma{gap}{name}{gap}:{gap}\"{payload}\"{gap}");
        let statement = parse_statement(&source).unwrap();
        prop_assert_eq!(statement.name().raw(), name);
        prop_assert_eq!(statement.proposition().content(), payload.as_bytes());
        prop_assert_eq!(statement.source(), &source);
    }
}

#[test]
fn pure_keywords_cannot_be_unquoted_bindings() {
    for name in [
        "assumes", "proof", "for", "if", "ML", "theory", "end", "and",
    ] {
        assert_eq!(
            parse_statement(&format!("lemma {name}: \"p\"")),
            Err(StatementError::Expected {
                expected: Expected::Name,
                offset: 6
            })
        );
    }
    for name in ["assumess", "proof'", "iffy", "theory_name"] {
        assert!(parse_statement(&format!("lemma {name}: \"p\"")).is_ok());
    }
}
