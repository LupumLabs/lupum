//! Source retention and lexical-profile boundaries.

use belle::isar::{ErrorKind, Kind, MAX_NESTING, MAX_SOURCE_BYTES, MAX_TOKENS, lex};
use proptest::prelude::*;

#[test]
fn keywords_use_longest_match_and_embedded_text_stays_opaque() {
    let source = r#"definition definition' definition_x where whereabouts = == :: : (x)
lemma name: \<open>if x then \<open>True\<close> else False\<close>"#;
    let tokens = lex(source).unwrap();
    let proper: Vec<_> = tokens.iter().filter(|t| t.kind() != Kind::Space).collect();
    assert_eq!(
        proper.iter().map(|t| t.kind()).collect::<Vec<_>>(),
        [
            Kind::Command,
            Kind::Ident,
            Kind::Ident,
            Kind::Keyword,
            Kind::Ident,
            Kind::Keyword,
            Kind::SymIdent,
            Kind::Keyword,
            Kind::Keyword,
            Kind::Keyword,
            Kind::Ident,
            Kind::Keyword,
            Kind::Command,
            Kind::Ident,
            Kind::Keyword,
            Kind::Cartouche,
        ]
    );
    assert_eq!(
        proper.last().unwrap().content(),
        br"if x then \<open>True\<close> else False"
    );
    assert_eq!(tokens.iter().map(|t| t.raw()).collect::<String>(), source);
}

#[test]
fn nested_delimiters_do_not_give_other_tokens_special_meaning() {
    for (source, content, kind) in [
        (
            r#"(* " (* nested *) " *)"#,
            r#" " (* nested *) " "#,
            Kind::Comment,
        ),
        (r"(* \<open> *)", r" \<open> ", Kind::Comment),
        (
            r"\<open>(* \<open>x\<close> *)\<close>",
            r"(* \<open>x\<close> *)",
            Kind::Cartouche,
        ),
        ("(* café 🦀 *)", " café 🦀 ", Kind::Comment),
    ] {
        let tokens = lex(source).unwrap();
        assert_eq!(tokens.len(), 1);
        assert_eq!(tokens[0].kind(), kind);
        assert_eq!(tokens[0].content(), content.as_bytes());
        assert_eq!(tokens[0].range(), 0..source.len());
    }
}

#[test]
fn string_decoding_preserves_raw_spelling_and_arbitrary_bytes() {
    for source in [r#""\000\255\034\\\<alpha>""#, r"`\000\255\034\\\<alpha>`"] {
        let tokens = lex(source).unwrap();
        assert_eq!(tokens[0].content(), b"\0\xff\"\\\\<alpha>");
        assert_eq!(tokens[0].raw(), source);
    }
    assert_eq!(
        lex(r#""\<open>x\<close>""#).unwrap()[0].content(),
        br"\<open>x\<close>"
    );
    for source in [
        r#""\n""#,
        r#""\256""#,
        r#""\12""#,
        r#""\\<alpha>""#,
        r#"`\"`"#,
    ] {
        assert_eq!(
            lex(source).unwrap_err().kind(),
            ErrorKind::Escape,
            "{source}"
        );
    }
}

#[test]
fn embedded_symbol_spelling_is_not_inner_syntax_validation() {
    for content in [r"\<", r"\<>", r"\<^", r"\<^>", r"\<alpha", r"\<alpha_1'>"] {
        let source = format!("\"{content}\"");
        let tokens = lex(&source).unwrap();
        assert_eq!(tokens[0].content(), content.as_bytes());
        assert_eq!(tokens[0].raw(), source);
    }
}

#[test]
fn whitespace_ends_at_each_newline_and_offsets_count_utf8_bytes() {
    let source = "(*é*) \t\r\n\n\u{b}\u{c}term";
    let tokens = lex(source).unwrap();
    assert_eq!(
        tokens.iter().map(|t| t.raw()).collect::<Vec<_>>(),
        ["(*é*)", " \t\r\n", "\n", "\u{b}\u{c}", "term"]
    );
    assert_eq!(
        tokens.last().unwrap().range(),
        source.len() - 4..source.len()
    );
    assert_eq!(lex("(*é*)é").unwrap_err().offset(), "(*é*)".len());
}

#[test]
fn line_endings_normalize_only_in_content() {
    for source in [
        "\"a\r\nb\rc\"",
        "(*a\r\nb\rc*)",
        "\\<open>a\r\nb\rc\\<close>",
    ] {
        let tokens = lex(source).unwrap();
        assert_eq!(tokens[0].raw(), source);
        assert_eq!(tokens[0].range(), 0..source.len());
        assert_eq!(tokens[0].content(), b"a\nb\nc");
    }
    let source = "\r\n\r\r\n";
    let tokens = lex(source).unwrap();
    assert_eq!(
        tokens.iter().map(|t| t.raw()).collect::<Vec<_>>(),
        ["\r\n", "\r", "\r\n"]
    );
    assert!(tokens.iter().all(|t| t.content() == b"\n"));
    assert_eq!(lex(r#""\013""#).unwrap()[0].content(), b"\r");
}

#[test]
fn supported_syntax_is_distinguished_from_bad_delimiters_and_resource_limits() {
    for source in [
        "123",
        "A.name",
        "?x",
        "?'a",
        "'a",
        "é",
        "‹text›",
        r"\<alpha>",
        r"\<^command>\<open>x\<close>",
    ] {
        assert_eq!(
            lex(source).unwrap_err().kind(),
            ErrorKind::Unsupported,
            "{source}"
        );
    }
    for source in ["(*", "(* nested (* *)", r"\<open>", "\"text", "`text"] {
        let error = lex(source).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Unclosed);
        assert_eq!(error.offset(), source.len());
    }
    for source in ["x\0", "(*\x7f*)", "\"\u{1}\""] {
        assert_eq!(lex(source).unwrap_err().kind(), ErrorKind::ControlCharacter);
    }
    assert!(lex(&"x".repeat(MAX_SOURCE_BYTES)).is_ok());
    assert_eq!(
        lex(&"x".repeat(MAX_SOURCE_BYTES + 1)).unwrap_err().kind(),
        ErrorKind::SourceLimit
    );
    assert!(lex(&"(".repeat(MAX_TOKENS)).is_ok());
    assert_eq!(
        lex(&"(".repeat(MAX_TOKENS + 1)).unwrap_err().kind(),
        ErrorKind::TokenLimit
    );
    for (open, close) in [("(*", "*)"), (r"\<open>", r"\<close>")] {
        assert!(lex(&(open.repeat(MAX_NESTING) + &close.repeat(MAX_NESTING))).is_ok());
        let input = open.repeat(MAX_NESTING + 1) + &close.repeat(MAX_NESTING + 1);
        assert_eq!(lex(&input).unwrap_err().kind(), ErrorKind::NestingLimit);
    }
}

proptest! {
    #[test]
    fn every_result_has_original_character_boundaries(source in ".{0,1024}") {
        match lex(&source) {
            Ok(tokens) => {
                let mut offset = 0;
                for token in tokens {
                    prop_assert_eq!(token.range().start, offset);
                    prop_assert!(!token.raw().is_empty());
                    prop_assert_eq!(&source[token.range()], token.raw());
                    offset = token.range().end;
                }
                prop_assert_eq!(offset, source.len());
            }
            Err(error) => {
                prop_assert!(source.is_char_boundary(error.offset()));
                prop_assert!(error.offset() <= source.len());
            }
        }
    }

    #[test]
    fn accepted_combinations_round_trip(parts in prop::collection::vec(
        prop_oneof![Just("definition"), Just(" (* nested (*é*) *) "),
            Just(r#""\034\255\<alpha>""#), Just(r"\<open>é\<close>"),
            Just("\n"), Just("(x)"), Just("::")], 0..100)) {
        let source = parts.join(" ");
        let tokens = lex(&source).unwrap();
        prop_assert_eq!(tokens.iter().map(|t| t.raw()).collect::<String>(), source);
    }
}
