use crate::{
    admission::{self, Binder, Depth, MAX_DEPTH, MAX_INPUTS, Spelling},
    assignment,
    boolean::{Program, Term, substitution},
    owned, record,
    syntax::{BoundedFunction, BoundedTokens, KEYWORDS, PARSER_STACK_BYTES},
};
use proc_macro2::{Delimiter, Group, TokenStream, TokenTree};
use proptest::prelude::*;
use quote::ToTokens;

#[test]
fn packaged_agda_modules_have_unique_names_and_matching_declarations() {
    let mut names = std::collections::BTreeSet::new();
    for module in crate::boolean::AGDA_MODULES {
        assert!(names.insert(module.name()));
        assert!(
            module
                .source()
                .starts_with("{-# OPTIONS --safe --cubical #-}\n")
        );
        assert!(
            module
                .source()
                .contains(&format!("\nmodule {} where\n", module.name()))
        );
    }
}

fn function(body: &str) -> String {
    format!(
        "fn f(x: ::core::primitive::bool, y: ::core::primitive::bool) -> ::core::primitive::bool {{ {body} }}"
    )
}

fn admit(source: &str) -> syn::Result<Program> {
    Program::parse(source.parse().unwrap())
}

#[test]
fn rejects_every_unclassified_boundary() {
    for body in [
        "call(x)",
        "x & y",
        "x == y",
        "x as bool",
        "return x",
        "let z = x; z",
        "x;",
        "{ let z = true; z }",
        "loop {}",
        "while x {}",
        "panic!()",
        "unsafe { x }",
        "{ #[cfg(any())] false; x }",
        "unknown",
        "1",
        "if x { y }",
        "'label: { x }",
        "match x { _ => y }",
    ] {
        assert!(admit(&function(body)).is_err(), "{body}");
    }
    for source in [
        "fn f(x: bool) -> bool { x }",
        "async fn f() -> ::core::primitive::bool { true }",
        "unsafe fn f() -> ::core::primitive::bool { true }",
        "extern \"C\" fn f() -> ::core::primitive::bool { true }",
        "fn f<T>() -> ::core::primitive::bool { true }",
        "fn f() -> ::core::primitive::bool where (): Sized { true }",
        "fn f() {}",
        "fn f(mut x: ::core::primitive::bool) -> ::core::primitive::bool { x }",
        "fn f(ref x: ::core::primitive::bool) -> ::core::primitive::bool { x }",
        "fn f(x: &::core::primitive::bool) -> ::core::primitive::bool { x }",
        "fn f((x,): (::core::primitive::bool,)) -> ::core::primitive::bool { x }",
        "fn f(&self) -> ::core::primitive::bool { true }",
        "#[cfg(test)] fn f() -> ::core::primitive::bool { true }",
        "#[inline] fn f() -> ::core::primitive::bool { true }",
        "#[issy::settle()] fn f() -> ::core::primitive::bool { true }",
        "fn f(x: ::core::primitive::bool, x: ::core::primitive::bool) -> ::core::primitive::bool { x }",
        "fn f(#[allow(unused)] x: ::core::primitive::bool) -> ::core::primitive::bool { x }",
    ] {
        assert!(admit(source).is_err(), "{source}");
    }
}

#[test]
fn accepts_const_zero_arity_and_raw_binders() {
    assert!(admit("const fn f() -> ::core::primitive::bool { true }").is_ok());
    assert!(
        admit("fn f(r#type: ::core::primitive::bool) -> ::core::primitive::bool { r#type }")
            .is_ok()
    );
    assert!(admit(&function("if x { y } else if y { x } else { false }")).is_ok());
}

#[test]
fn binder_identity_ignores_raw_spelling_and_uses_unicode_nfc() {
    for (declaration, reference) in [
        ("r#x", "x"),
        ("x", "r#x"),
        ("cafe\u{301}", "café"),
        ("café", "r#cafe\u{301}"),
    ] {
        let source = format!(
            "fn f({declaration}: ::core::primitive::bool) -> ::core::primitive::bool {{ {reference} }}"
        );
        assert!(
            admit(&source)
                .unwrap()
                .lower()
                .agda()
                .unwrap()
                .as_str()
                .eq("(param fzero)")
        );
    }
    for (first, second) in [("x", "r#x"), ("r#x", "x"), ("café", "r#cafe\u{301}")] {
        let source = format!(
            "fn f({first}: ::core::primitive::bool, {second}: ::core::primitive::bool) -> ::core::primitive::bool {{ true }}"
        );
        assert_eq!(
            admit(&source).err().unwrap().to_string(),
            "duplicate parameter"
        );
    }
}

#[test]
fn refuses_unbounded_syntax_before_parsing() {
    for body in [
        format!("{}x", "!".repeat(900)),
        format!("{}x{}", "(".repeat(40), ")".repeat(40)),
        format!("{}x", "!".repeat(40)),
    ] {
        assert!(admit(&function(&body)).is_err());
    }
    assert!(BoundedTokens::new("x ".repeat(1025).parse().unwrap()).is_err());
}

/// Far below [`PARSER_STACK_BYTES`]: admission runs on it, and only refusals
/// that come before syn would run are tested on it.
const SMALL_STACK: usize = 512 * 1024;

const OPERATOR_REFUSAL: &str = "syntax exceeds 64 operator/branch tokens";

// syn reads each keyword's operand, condition or iterator recursively. Without
// the budget, these chains overflow this small stack, as in a proc macro built
// at opt-level 0. A `while` or `match` link ends in a flat body group, and a
// `for` link adds a pattern and `in`; each chain stays under 1,024 tokens.
#[test]
fn chains_are_refused_before_recursive_parsing() {
    let refusals = std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(|| {
            [
                ("return", "return ", 950),
                ("break", "break ", 950),
                ("yield", "yield ", 950),
                ("become", "become ", 950),
                ("match", "match ", 470),
                ("while", "while ", 470),
                ("for", "for x in ", 240),
                ("box", "box ", 950),
                ("as", " as bool", 450),
                ("call", "()", 900),
                ("index", "[x]", 900),
                ("use", "x::", 300),
            ]
            .map(|(keyword, link, links)| {
                let chain = link.repeat(links);
                let bodies = if matches!(keyword, "match" | "while" | "for") {
                    "{} ".repeat(links)
                } else {
                    String::new()
                };
                let source = match keyword {
                    "box" => {
                        format!("fn f() -> ::core::primitive::bool {{ let {chain}x = true; x }}")
                    }
                    "as" | "call" | "index" => {
                        format!("fn f() -> ::core::primitive::bool {{ g{chain} }}")
                    }
                    "use" => format!("fn f() -> ::core::primitive::bool {{ use {chain}x; true }}"),
                    _ => format!("fn f() -> ::core::primitive::bool {{ {chain}true {bodies}}}"),
                };
                let tokens: proc_macro2::TokenStream = source.parse().unwrap();
                let whole = BoundedTokens::new(tokens.clone())
                    .err()
                    .map(|e| e.to_string());
                let function = BoundedFunction::new(tokens).err().map(|e| e.to_string());
                let program = admit(&source).err().map(|e| e.to_string());
                (keyword, [whole, function], program)
            })
        })
        .unwrap()
        .join()
        .unwrap();
    for (keyword, refusals, program) in refusals {
        for refusal in refusals {
            assert_eq!(refusal.as_deref(), Some(OPERATOR_REFUSAL), "{keyword}");
        }
        // The fragment counts no operators: it refuses the first link, the
        // statement it lies in, or the index chain, which exceeds 1,024 tokens.
        assert!(
            matches!(
                program.as_deref(),
                Some(EXPRESSION_REFUSAL | STATEMENT_REFUSAL | TOKEN_REFUSAL)
            ),
            "{keyword}: {program:?}"
        );
    }
}

const EXPRESSION_REFUSAL: &str = "unsupported Boolean expression";

const STATEMENT_REFUSAL: &str = "expected one Boolean tail expression without statements";

/// Every keyword and punctuation token, repeated to the token limit alone or
/// alternating with an identifier, bare or each in an invisible group.
pub(crate) fn runs() -> Vec<TokenStream> {
    use proc_macro2::{Ident, Punct, Spacing, Span};
    let identifier = TokenTree::Ident(Ident::new("x", Span::call_site()));
    let mut tokens = KEYWORDS
        .iter()
        .map(|&(keyword, _)| TokenTree::Ident(Ident::new(keyword, Span::call_site())))
        .collect::<Vec<_>>();
    for spacing in [Spacing::Alone, Spacing::Joint] {
        tokens.extend(
            "!#$%&'*+,-./:;<=>?@^|~"
                .chars()
                .map(|character| TokenTree::Punct(Punct::new(character, spacing))),
        );
    }
    let mut runs = Vec::new();
    for token in tokens {
        let hidden = TokenTree::Group(Group::new(Delimiter::None, token.clone().into()));
        runs.extend([
            vec![token.clone(); 1024],
            vec![hidden.clone(); 512],
            [hidden.clone(), identifier.clone()]
                .into_iter()
                .cycle()
                .take(682)
                .collect(),
            [token.clone(), identifier.clone()]
                .into_iter()
                .cycle()
                .take(1024)
                .collect(),
            [identifier.clone(), token.clone()]
                .into_iter()
                .cycle()
                .take(1024)
                .collect(),
        ]);
    }
    runs.into_iter()
        .map(|run: Vec<TokenTree>| run.into_iter().collect())
        .collect()
}

/// Admission: every run is admitted or refused on the small stack, alike by
/// both admissions, as no run holds a brace group. A run of a counted token
/// exceeds the operator allowance, so only runs of uncounted tokens are
/// admitted.
#[test]
fn admission_decides_every_keyword_and_punctuation_run_on_a_small_stack() {
    let (admitted, disagreements) = std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(|| {
            let decisions = runs()
                .into_iter()
                .map(|stream| {
                    (
                        BoundedTokens::new(stream.clone()).is_ok(),
                        BoundedFunction::new(stream).is_ok(),
                    )
                })
                .collect::<Vec<_>>();
            (
                decisions.iter().filter(|(whole, _)| *whole).count(),
                decisions
                    .iter()
                    .filter(|(whole, function)| whole != function)
                    .count(),
            )
        })
        .unwrap()
        .join()
        .unwrap();
    assert!(admitted > 0);
    assert_eq!(disagreements, 0);
}

/// Parsing: every run goes through every entry that runs syn, and every grammar
/// a closure or signature embeds, on a thread of exactly [`PARSER_STACK_BYTES`].
#[test]
fn parsing_every_keyword_and_punctuation_run_fits_parser_stack_bytes() {
    std::thread::Builder::new()
        .stack_size(PARSER_STACK_BYTES)
        .spawn(|| {
            for stream in runs() {
                let admit = || BoundedTokens::new(stream.clone());
                drop(admit().and_then(BoundedTokens::parse_closure));
                drop(admit().and_then(BoundedTokens::parse_signature));
                // The grammars that a closure or a signature embeds.
                if admit().is_ok() {
                    drop(syn::parse2::<syn::Expr>(stream.clone()));
                    drop(syn::parse2::<syn::Type>(stream.clone()));
                    drop(syn::parse2::<syn::Stmt>(stream.clone()));
                    drop(syn::parse2::<syn::Item>(stream.clone()));
                    drop(syn::parse2::<syn::File>(stream.clone()));
                    drop(syn::parse2::<Pattern>(stream.clone()));
                }
                drop(BoundedFunction::new(stream.clone()).and_then(BoundedFunction::parse));
                drop(crate::surface::Sequence::parse(stream));
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

/// A `use<..>` capture bound is no `use` declaration, so later path colons are free.
#[test]
fn a_capture_bound_does_not_start_a_use_declaration() {
    let path = vec!["x"; 40].join("::");
    let tokens = format!("fn f() -> impl Copy + use<> {{ {path} }}")
        .parse::<proc_macro2::TokenStream>()
        .unwrap();
    assert!(BoundedTokens::new(tokens.clone()).is_ok());
    assert!(BoundedFunction::new(tokens).is_ok());
}

/// Thirty-two nested groups are admitted and a thirty-third is refused, even empty.
#[test]
fn group_depth_counts_empty_groups() {
    let nested = |levels: usize| {
        format!("{}{}", "(".repeat(levels), ")".repeat(levels))
            .parse::<proc_macro2::TokenStream>()
            .unwrap()
    };
    assert!(BoundedTokens::new(nested(32)).is_ok());
    assert_eq!(
        BoundedTokens::new(nested(33))
            .err()
            .map(|e| e.to_string())
            .as_deref(),
        Some("syntax exceeds 1024 tokens or depth 32")
    );
}

/// Invisible groups hide neither a `use` declaration nor a chain link.
#[test]
fn invisible_groups_keep_the_parse_context() {
    let refusals = std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(|| {
            let hidden =
                |text: &str| TokenTree::Group(Group::new(Delimiter::None, text.parse().unwrap()));
            let mut declaration = TokenStream::from(hidden("use"));
            declaration.extend("x::".repeat(300).parse::<TokenStream>().unwrap());
            declaration.extend("x; true".parse::<TokenStream>().unwrap());
            let mut chain = "g".parse::<TokenStream>().unwrap();
            chain.extend((0..450).map(|_| hidden("()")));
            [("use", declaration), ("chain", chain)].map(|(stream, body)| {
                let mut tokens = "fn f() -> ::core::primitive::bool"
                    .parse::<TokenStream>()
                    .unwrap();
                tokens.extend([TokenTree::Group(Group::new(Delimiter::Brace, body))]);
                (
                    stream,
                    [
                        (
                            "new",
                            BoundedTokens::new(tokens.clone())
                                .err()
                                .map(|e| e.to_string()),
                        ),
                        (
                            "BoundedFunction::new",
                            BoundedFunction::new(tokens.clone())
                                .err()
                                .map(|e| e.to_string()),
                        ),
                        (
                            "Program::parse",
                            Program::parse(tokens).err().map(|e| e.to_string()),
                        ),
                    ],
                )
            })
        })
        .unwrap()
        .join()
        .unwrap();
    for (stream, entries) in refusals {
        for (entry, refusal) in entries {
            // The fragment refuses the `use` statement, and the invisible
            // group that follows an operand.
            let expected = match (entry, stream) {
                ("Program::parse", "use") => STATEMENT_REFUSAL,
                ("Program::parse", _) => EXPRESSION_REFUSAL,
                _ => OPERATOR_REFUSAL,
            };
            assert_eq!(
                refusal.as_deref(),
                Some(expected),
                "{entry} admitted the {stream} stream"
            );
        }
    }
}

/// Nested generic argument lists, each holding an array type beside the next:
/// `&×first A<[u8; 1], &×62 A<[u8; 1], … A<[u8; -×last 1]>…>`. No `<..>` list
/// is a token group, so every array lies at the top level.
fn generic_stack(head: &str, first: usize, levels: usize, last: usize) -> String {
    let mut stack = String::new();
    for level in 0..levels {
        stack += &"& ".repeat(if level == 0 { first } else { 62 });
        stack += if level == 0 { head } else { "A<" };
        stack += "[u8; ";
        if level + 1 == levels {
            stack += &"- ".repeat(last);
            stack += "1]";
        } else {
            stack += "1], ";
        }
    }
    stack + &" >".repeat(levels)
}

/// Closures whose parameters hold array types, each the operand of the
/// operators before it: `op×62 |a: [u8; 1]| op×61 |a: [u8; 1]| … op×last x`.
fn closure_stack(op: &str, levels: usize, last: usize) -> String {
    let mut stack = op.repeat(62);
    for level in 0..levels {
        stack += "|a: [u8; 1]| ";
        stack += &op.repeat(if level + 1 == levels { last } else { 61 });
    }
    stack + "x"
}

/// `text` as tokens.
fn text(text: &str) -> TokenStream {
    text.parse().unwrap()
}

/// `stream` in one group.
fn group(delimiter: Delimiter, stream: TokenStream) -> TokenStream {
    TokenTree::Group(Group::new(delimiter, stream)).into()
}

/// `n` negations.
fn negations(n: usize) -> String {
    "- ".repeat(n)
}

/// Each stream keeps every stretch between its semicolons within one operator
/// allowance, so a restart to zero at any of them would admit it; the
/// generic-argument stack would then hold 921 counted productions open. A `;`
/// outside a top-level brace group, or in a group within one, keeps the count,
/// and one directly in a top-level brace group returns it only to its value at
/// that group's brace. syn reads an invisible group in the body as one operand
/// and leaves its `;` unparsed, so the `return` chain stays open across it. All
/// are refused before syn runs, on the small stack.
#[test]
fn admission_refuses_every_bypass_shape_on_a_small_stack() {
    let refusals = std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(|| {
            let refs = |n| "& ".repeat(n);
            let joined = |parts: Vec<TokenStream>| parts.into_iter().collect::<TokenStream>();
            let block = |first| format!("{{ {}x; {}x }}", negations(first), negations(64));
            [
                (
                    "signature array",
                    format!("fn f() -> {}[u8; {}1] {{}}", refs(60), negations(64)),
                ),
                (
                    "where clause",
                    format!(
                        "fn f() where {}[u8; {}1]: Copy {{}}",
                        refs(61),
                        negations(64)
                    ),
                ),
                (
                    "attribute",
                    format!("#[a = {}x; {}x] fn f() {{}}", negations(62), negations(62)),
                ),
                (
                    "parameter list",
                    format!("fn f(a: {}T; b: {}T) {{}}", refs(62), refs(63)),
                ),
                (
                    "const argument before the body",
                    format!(
                        "fn f() -> {}A<{{ {}x; {}x }}> {{}}",
                        refs(30),
                        negations(29),
                        negations(63)
                    ),
                ),
                (
                    "const argument ending the item",
                    format!("fn f() -> {}A<{}", refs(30), block(29)),
                ),
                (
                    "macro ending the item",
                    format!("fn f() -> m! {}", block(59)),
                ),
                (
                    "group in the body",
                    format!("fn f() {{ {{ {}x; {}x }} }}", negations(61), negations(63)),
                ),
                (
                    "generic-argument stack",
                    format!("fn f() -> {} {{}}", generic_stack("A<", 59, 14, 42)),
                ),
                ("closure-parameter stack", closure_stack("- ", 14, 56)),
                (
                    "turbofish pattern stack",
                    format!("{}{}", "box ".repeat(62), generic_stack("A::<", 0, 14, 43)),
                ),
            ]
            .map(|(shape, source)| (shape, text(&source)))
            .into_iter()
            .chain([
                (
                    "invisible group in the body",
                    joined(vec![
                        text("fn f()"),
                        group(
                            Delimiter::Brace,
                            joined(vec![
                                text(&"return ".repeat(62)),
                                group(Delimiter::None, text("x;")),
                                text(&format!("+ {}y", negations(62))),
                            ]),
                        ),
                    ]),
                ),
                (
                    "const argument in an invisible group",
                    joined(vec![
                        text("fn f() -> A<"),
                        group(Delimiter::None, text(&block(59))),
                    ]),
                ),
                (
                    "const argument after an unparsed `>`",
                    joined(vec![
                        text("fn f() -> A<"),
                        group(Delimiter::None, text("B >")),
                        text(&format!(", {}", block(58))),
                    ]),
                ),
            ])
            .map(|(shape, tokens)| {
                let program = Program::parse(tokens.clone()).err().map(|e| e.to_string());
                let refusals = [
                    BoundedTokens::new(tokens.clone()).err(),
                    BoundedFunction::new(tokens.clone()).err(),
                    crate::surface::Sequence::parse(tokens).err(),
                ]
                .map(|refusal| refusal.map(|e| e.to_string()));
                (shape, refusals, program)
            })
            .collect::<Vec<_>>()
        })
        .unwrap()
        .join()
        .unwrap();
    assert_eq!(refusals.len(), 14);
    for (shape, refusals, program) in refusals {
        for refusal in refusals {
            assert_eq!(refusal.as_deref(), Some(OPERATOR_REFUSAL), "{shape}");
        }
        assert!(unsupported(program.as_deref()), "{shape}: {program:?}");
    }
}

/// A refusal of the fragment, which has no operator budget.
fn unsupported(refusal: Option<&str>) -> bool {
    refusal.is_some_and(|refusal| refusal != OPERATOR_REFUSAL)
}

/// The refusal is at the first token whose count exceeds the allowance. In
/// the const argument of `fn f() -> A<{ ; -×65 x }>`, the `;` returns to the
/// floor of four that `fn`, `->` and `<` set, so that token is the 61st
/// negation; without the restart it is the 60th.
#[test]
fn a_refusal_is_at_the_first_token_over_the_allowance() {
    let prefix = "fn f() -> A<{ ; ";
    let tokens = text(&format!("{prefix}{}x }}> {{}}", negations(65)));
    let start = |error: syn::Error| {
        let start = error.span().start();
        (start.line, start.column)
    };
    assert_eq!(
        BoundedFunction::new(tokens.clone()).err().map(start),
        Some((1, prefix.len() + 2 * 60))
    );
    assert_eq!(
        BoundedTokens::new(tokens).err().map(start),
        Some((1, prefix.len() + 2 * 59))
    );
}

/// A brace group's two statements, each at the operator limit after `floor`
/// operators precede the group, the second with `extra` more.
fn statements(floor: usize, extra: usize) -> TokenStream {
    text(&format!(
        "{{ {}x; {}x }}",
        negations(63 - floor),
        negations(64 - floor + extra)
    ))
}

/// Each statement reaches the operator limit from the count at its group's
/// brace, and one more operator is refused: in the body, also when invisible
/// groups wrap the body or the whole item, after a generic signature, one
/// forwarded in an invisible group or one whose `>` syn reads through an
/// invisible group. Whole-item admission refuses each.
#[test]
fn a_semicolon_in_a_top_level_brace_group_returns_to_its_floor() {
    let reports = std::thread::Builder::new()
        .stack_size(PARSER_STACK_BYTES)
        .spawn(|| {
            type Case = fn(usize) -> TokenStream;
            let cases: [(&str, Case); 6] = [
                ("body", |extra| {
                    [text("fn f()"), statements(1, extra)].into_iter().collect()
                }),
                ("body in invisible groups", |extra| {
                    let body = group(Delimiter::None, statements(1, extra));
                    [text("fn f()"), group(Delimiter::None, body)]
                        .into_iter()
                        .collect()
                }),
                ("item in invisible groups", |extra| {
                    let item = [text("fn f()"), statements(1, extra)].into_iter().collect();
                    group(Delimiter::None, group(Delimiter::None, item))
                }),
                // Sixteen operators precede the body.
                ("generic signature", |extra| {
                    [
                        text("fn f<T: Fn(A<B>) -> C<D>>() -> E<F> where G<H>: I"),
                        statements(16, extra),
                    ]
                    .into_iter()
                    .collect()
                }),
                ("forwarded return type", |extra| {
                    [
                        text("fn f() ->"),
                        group(Delimiter::None, text("A<B>")),
                        statements(5, extra),
                    ]
                    .into_iter()
                    .collect()
                }),
                ("`>` in an invisible group", |extra| {
                    [
                        text("fn f() -> A<B"),
                        group(Delimiter::None, text(">")),
                        statements(5, extra),
                    ]
                    .into_iter()
                    .collect()
                }),
            ];
            cases.map(|(shape, case)| {
                let (admitted, excess) = (case(0), case(1));
                let refusals = [
                    BoundedTokens::new(admitted.clone()).err(),
                    BoundedFunction::new(excess).err(),
                ]
                .map(|refusal| refusal.map(|e| e.to_string()));
                let parsed = BoundedFunction::new(admitted).is_ok_and(|item| item.parse().is_ok());
                (shape, refusals, parsed)
            })
        })
        .unwrap()
        .join()
        .unwrap();
    for (shape, refusals, parsed) in reports {
        assert!(parsed, "{shape}");
        for refusal in refusals {
            assert_eq!(refusal.as_deref(), Some(OPERATOR_REFUSAL), "{shape}");
        }
    }
}

/// The tokens before the body may total more than the limit across separate
/// const blocks, each of which returns to its own floor, while never holding
/// more than the limit open: floors of four and fifteen, then seventeen at the
/// body. Whole-item admission refuses the signature alone, and one more
/// operator in the second block is refused.
#[test]
fn const_blocks_before_the_body_may_total_more_than_the_limit() {
    let source = |extra: usize| {
        text(&format!(
            "fn f() -> A<{{ {}x; }}, {}B<{{ {}x; }}>> {{}}",
            negations(59),
            "& ".repeat(10),
            negations(48 + extra)
        ))
    };
    let (whole, parsed, excess) = std::thread::Builder::new()
        .stack_size(PARSER_STACK_BYTES)
        .spawn(move || {
            (
                BoundedTokens::new(source(0)).err().map(|e| e.to_string()),
                BoundedFunction::new(source(0)).is_ok_and(|item| item.parse().is_ok()),
                BoundedFunction::new(source(1)).err().map(|e| e.to_string()),
            )
        })
        .unwrap()
        .join()
        .unwrap();
    assert_eq!(whole.as_deref(), Some(OPERATOR_REFUSAL));
    assert!(parsed);
    assert_eq!(excess.as_deref(), Some(OPERATOR_REFUSAL));
}

/// A signature whose open productions would exceed the limit is refused before
/// syn runs: the references before a const block stay open across it, and its
/// `;` returns only to their count. Either run of references alone fits.
#[test]
fn a_signature_holding_more_than_the_limit_open_is_refused() {
    let refusals = std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(|| {
            let tokens = text(&format!(
                "fn f() -> {}A<{{ ; }}, {}T> {{}}",
                "& ".repeat(40),
                "& ".repeat(30)
            ));
            let program = Program::parse(tokens.clone()).err().map(|e| e.to_string());
            let refusals = [
                BoundedTokens::new(tokens.clone()).err(),
                BoundedFunction::new(tokens.clone()).err(),
                crate::surface::Sequence::parse(tokens).err(),
            ]
            .map(|refusal| refusal.map(|e| e.to_string()));
            (refusals, program)
        })
        .unwrap()
        .join()
        .unwrap();
    for refusal in refusals.0 {
        assert_eq!(refusal.as_deref(), Some(OPERATOR_REFUSAL));
    }
    assert_eq!(
        refusals.1.as_deref(),
        Some("expected ::core::primitive::bool")
    );
}

/// An expression of `class` with exactly `operators` counted tokens.
fn chain(class: &str, operators: usize) -> String {
    let links = |link: &str| link.repeat(operators);
    match class {
        "match" | "while" => format!("{}x {}", links(&format!("{class} ")), links("{} ")),
        "for" => format!(
            "{}{}y {}",
            "!".repeat(operators % 2),
            "for x in ".repeat(operators / 2),
            "{} ".repeat(operators / 2)
        ),
        "as" => format!("x{}", links(" as T")),
        "call" => format!("g(){}", links("()")),
        "index" => format!("g[x]{}", links("[x]")),
        operator => format!("{}x", links(&format!("{operator} "))),
    }
}

/// `links` copies of `link` spread over `groups` nested parenthesis groups.
fn nested(link: &str, links: usize, groups: usize, leaf: &str) -> String {
    let mut text = String::new();
    for slot in 0..=groups {
        text += &link.repeat(links / (groups + 1) + usize::from(slot < links % (groups + 1)));
        if slot < groups {
            text.push('(');
        }
    }
    text + leaf + &")".repeat(groups)
}

/// Every parenthesis group made invisible.
fn hide(stream: TokenStream) -> TokenStream {
    stream
        .into_iter()
        .map(|token| match token {
            TokenTree::Group(group) => {
                let delimiter = match group.delimiter() {
                    Delimiter::Parenthesis => Delimiter::None,
                    delimiter => delimiter,
                };
                TokenTree::Group(Group::new(delimiter, hide(group.stream())))
            }
            token => token,
        })
        .collect()
}

/// An entry that parses a stream completely.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Entry {
    Expr,
    Type,
    Stmt,
    Item,
    File,
    Pattern,
    Function,
    /// The complete `surface::Sequence::parse` elaboration.
    Sequence,
}

/// The largest admitted stream of one recursive class and form.
struct Limit {
    name: String,
    /// The stream with no or one counted token beyond the operator limit.
    source: Box<dyn Fn(usize) -> String>,
    /// Parenthesis groups become invisible groups.
    hidden: bool,
    /// Whole-item admission accepts it; function admission always does.
    whole: bool,
    parses: Entry,
}

impl Limit {
    fn new(
        name: String,
        parses: Entry,
        whole: bool,
        source: impl Fn(usize) -> String + 'static,
    ) -> Self {
        Self {
            name,
            source: Box::new(source),
            hidden: false,
            whole,
            parses,
        }
    }

    fn stream(&self, extra: usize) -> TokenStream {
        let tokens = (self.source)(extra).parse().unwrap();
        if self.hidden { hide(tokens) } else { tokens }
    }
}

/// Each class bare, in a function, and after an empty first statement, whose
/// `;` returns the count to the body's floor of one; only function admission
/// accepts that form. Last, a sequence statement that elaborates at the limit.
fn limits() -> Vec<Limit> {
    let mut limits = Vec::new();
    for class in [
        "return", "break", "yield", "become", "match", "while", "for", "as", "call", "index", "&",
        "*", "!", "-",
    ] {
        limits.extend([
            Limit::new(format!("{class}, bare"), Entry::Expr, true, move |extra| {
                chain(class, 64 + extra)
            }),
            Limit::new(
                format!("{class}, function"),
                Entry::Function,
                true,
                move |extra| format!("fn f() {{ {} }}", chain(class, 63 + extra)),
            ),
            Limit::new(
                format!("{class}, statement"),
                Entry::Function,
                false,
                move |extra| format!("fn f() {{ ; {} }}", chain(class, 63 + extra)),
            ),
        ]);
    }
    type Form = fn(usize) -> String;
    let forms: [(&str, Entry, [Form; 3]); 6] = [
        (
            "box patterns",
            Entry::Pattern,
            [
                |extra| format!("{}x", "box ".repeat(64 + extra)),
                |extra| format!("fn f({}x: T) {{}}", "box ".repeat(63 + extra)),
                |extra| format!("fn f() {{ ; let {}x; }}", "box ".repeat(61 + extra)),
            ],
        ),
        (
            "binding patterns",
            Entry::Pattern,
            [
                |extra| format!("{}x", "x @ ".repeat(64 + extra)),
                |extra| format!("fn f({}x: T) {{}}", "x @ ".repeat(63 + extra)),
                |extra| format!("fn f() {{ ; let {}x; }}", "x @ ".repeat(61 + extra)),
            ],
        ),
        (
            "use segments",
            Entry::Item,
            [
                |extra| format!("{}use {}x;", "pub ".repeat(extra), "x::".repeat(31)),
                |extra| {
                    format!(
                        "pub {}fn f() {{ use {}x; }}",
                        "unsafe ".repeat(extra),
                        "x::".repeat(30)
                    )
                },
                |extra| {
                    format!(
                        "fn f() {{ ; pub {}use {}x; }}",
                        "pub ".repeat(extra),
                        "x::".repeat(30)
                    )
                },
            ],
        ),
        (
            "reference types",
            Entry::Type,
            [
                |extra| format!("{}T", "& ".repeat(64 + extra)),
                |extra| format!("fn f() -> {}T {{}}", "& ".repeat(61 + extra)),
                |extra| format!("fn f() {{ ; let _: {}T; }}", "& ".repeat(61 + extra)),
            ],
        ),
        (
            "reference types in 32 groups",
            Entry::Type,
            [
                |extra| nested("& ", 64 + extra, 32, "T"),
                |extra| format!("fn f() -> {} {{}}", nested("& ", 61 + extra, 32, "T")),
                |extra| {
                    format!(
                        "fn f() {{ ; let _: {}; }}",
                        nested("& ", 61 + extra, 31, "T")
                    )
                },
            ],
        ),
        (
            "mixed",
            Entry::Type,
            [
                |extra| {
                    format!(
                        "{}[u8; {}{{ {}x as T }}]",
                        "& ".repeat(22),
                        "- ".repeat(20),
                        "return ".repeat(20 + extra)
                    )
                },
                |extra| {
                    format!(
                        "fn f() -> {}[u8; {}{{ {}x as T }}] {{}}",
                        "& ".repeat(20),
                        "- ".repeat(20),
                        "return ".repeat(19 + extra)
                    )
                },
                |extra| {
                    format!(
                        "fn f() {{ ; let _: {}[u8; {}{{ {}x as T }}]; }}",
                        "& ".repeat(20),
                        "- ".repeat(20),
                        "return ".repeat(19 + extra)
                    )
                },
            ],
        ),
    ];
    for (class, parses, [bare, function, statement]) in forms {
        limits.extend([
            Limit::new(format!("{class}, bare"), parses, true, bare),
            Limit::new(
                format!("{class}, function"),
                Entry::Function,
                true,
                function,
            ),
            Limit::new(
                format!("{class}, statement"),
                Entry::Function,
                false,
                statement,
            ),
        ]);
    }
    limits.push(Limit {
        hidden: true,
        ..Limit::new(
            "reference types in 32 invisible groups, bare".into(),
            Entry::Type,
            true,
            |extra| nested("& ", 64 + extra, 32, "T"),
        )
    });
    // The floor is three; `let`, `=`, `.`, `!`, twenty-eight `&&` and `;` are 61.
    limits.push(Limit::new(
        "sequence statement".into(),
        Entry::Sequence,
        false,
        |extra| {
            format!(
                "fn run(input: ::vav::owned::Owner, a: ::core::primitive::bool) -> \
                 ::vav::owned::Owner {{ let x = input.append(a); let y = x.append({}!a{}); y }}",
                "!".repeat(extra),
                " && a".repeat(28)
            )
        },
    ));
    limits
}

/// Parse, render and drop `tokens` as `T`, a grammar that a closure or a
/// signature embeds, reporting whether it parsed.
fn render<T: syn::parse::Parse + ToTokens>(tokens: TokenStream) -> bool {
    syn::parse2::<T>(tokens)
        .map(|tree| drop(tree.to_token_stream()))
        .is_ok()
}

/// Run `stream` through every entry that admits it, returning those that parse
/// it completely.
fn exercise(stream: &TokenStream) -> Vec<Entry> {
    let whole = |render: fn(TokenStream) -> bool| {
        BoundedTokens::new(stream.clone()).is_ok() && render(stream.clone())
    };
    let mut parsed = [
        (Entry::Expr, whole(render::<syn::Expr>)),
        (Entry::Type, whole(render::<syn::Type>)),
        (Entry::Stmt, whole(render::<syn::Stmt>)),
        (Entry::Item, whole(render::<syn::Item>)),
        (Entry::File, whole(render::<syn::File>)),
        (Entry::Pattern, whole(render::<Pattern>)),
    ]
    .into_iter()
    .filter_map(|(entry, complete)| complete.then_some(entry))
    .collect::<Vec<_>>();
    drop(Program::parse(stream.clone()));
    if BoundedFunction::new(stream.clone())
        .and_then(BoundedFunction::parse)
        .map(|item| drop(item.to_token_stream()))
        .is_ok()
    {
        parsed.push(Entry::Function);
    }
    if crate::surface::Sequence::parse(stream.clone()).is_ok() {
        parsed.push(Entry::Sequence);
    }
    parsed
}

/// Admission: the largest admitted stream of every recursive class is admitted
/// on the small stack, and one more counted token is refused there by every
/// entry that runs syn, `Sequence::parse` included, before syn runs. The
/// fragment refuses both streams by its grammar.
#[test]
fn admission_refuses_one_more_operator_on_a_small_stack() {
    let reports = std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(|| {
            limits()
                .into_iter()
                .map(|limit| {
                    let (admitted, excess) = (limit.stream(0), limit.stream(1));
                    let admissions = [
                        BoundedTokens::new(admitted.clone()).is_ok(),
                        BoundedFunction::new(admitted.clone()).is_ok(),
                    ];
                    let program = [admitted, excess.clone()]
                        .map(|stream| Program::parse(stream).err().map(|e| e.to_string()));
                    let refusals = [
                        BoundedTokens::new(excess.clone()).err(),
                        BoundedFunction::new(excess.clone()).err(),
                        crate::surface::Sequence::parse(excess).err(),
                    ]
                    .map(|refusal| refusal.map(|e| e.to_string()));
                    (
                        limit.name,
                        [limit.whole, true],
                        admissions,
                        refusals,
                        program,
                    )
                })
                .collect::<Vec<_>>()
        })
        .unwrap()
        .join()
        .unwrap();
    assert_eq!(reports.len(), 62);
    for (name, expected, admissions, refusals, program) in reports {
        assert_eq!(admissions, expected, "{name}");
        for refusal in refusals {
            assert_eq!(refusal.as_deref(), Some(OPERATOR_REFUSAL), "{name}");
        }
        for refusal in program {
            assert!(unsupported(refusal.as_deref()), "{name}: {refusal:?}");
        }
    }
}

/// Parsing: the largest admitted stream of every recursive class parses,
/// renders and drops through every entry that admits it, `Sequence::parse`
/// included, on a thread of exactly [`PARSER_STACK_BYTES`].
#[test]
fn parsing_the_largest_admitted_streams_fits_parser_stack_bytes() {
    let reports = std::thread::Builder::new()
        .stack_size(PARSER_STACK_BYTES)
        .spawn(|| {
            limits()
                .into_iter()
                .map(|limit| {
                    let parsed = exercise(&limit.stream(0));
                    (limit.name, limit.parses, parsed)
                })
                .collect::<Vec<_>>()
        })
        .unwrap()
        .join()
        .unwrap();
    assert_eq!(reports.len(), 62);
    for (name, parses, parsed) in reports {
        assert!(parsed.contains(&parses), "{name} parsed as {parsed:?}");
    }
}

const TOKEN_REFUSAL: &str = "syntax exceeds 1024 tokens or depth 32";

/// Recursion that the operator and group counts do not charge is bounded only
/// by the token limit. In syn 2.0.104 one production recurses on such tokens, a
/// `use` tree parsed without its keyword, once per path segment, which no
/// parse method of [`BoundedTokens`] reaches; paths, attributes, generic
/// parameters and where predicates are long but parsed in loops. Each shape at
/// its largest admitted size, at the token limit when uncharged and at the
/// operator limit when charged, parses, renders and drops on a thread of
/// exactly [`PARSER_STACK_BYTES`], and one more repetition is refused.
#[test]
fn parsing_shapes_at_the_token_and_operator_limits_fits_parser_stack_bytes() {
    type Shape = (
        &'static str,
        fn(usize) -> String,
        fn(TokenStream) -> bool,
        &'static str,
    );
    let path = |extra| format!("{}x", "x::".repeat(341 + extra));
    let reports = std::thread::Builder::new()
        .stack_size(PARSER_STACK_BYTES)
        .spawn(move || {
            let shapes: [Shape; 15] = [
                ("path", path, render::<syn::Path>, TOKEN_REFUSAL),
                ("path type", path, render::<syn::Type>, TOKEN_REFUSAL),
                ("path expression", path, render::<syn::Expr>, TOKEN_REFUSAL),
                ("path pattern", path, render::<Pattern>, TOKEN_REFUSAL),
                ("meta path", path, render::<syn::Meta>, TOKEN_REFUSAL),
                (
                    "visibility path",
                    |extra| format!("pub(in {}x)", "x::".repeat(340 + extra)),
                    render::<syn::Visibility>,
                    TOKEN_REFUSAL,
                ),
                (
                    "generic parameters",
                    |extra| format!("<x{}>", ", x".repeat(510 + extra)),
                    render::<syn::Generics>,
                    TOKEN_REFUSAL,
                ),
                (
                    "where predicates",
                    |extra| format!("where x: x{}", ", x: x".repeat(255 + extra)),
                    render::<syn::WhereClause>,
                    TOKEN_REFUSAL,
                ),
                (
                    "attributes on an expression",
                    |extra| format!("{}x", "#[x] ".repeat(341 + extra)),
                    render::<syn::Expr>,
                    TOKEN_REFUSAL,
                ),
                (
                    "attributes on an item",
                    |extra| format!("{}struct x;", "#[x] ".repeat(340 + extra)),
                    render::<syn::Item>,
                    TOKEN_REFUSAL,
                ),
                (
                    "else-if chain",
                    |extra| format!("if x {{}} {}else {{}}", "else if x {} ".repeat(31 + extra)),
                    render::<syn::Expr>,
                    OPERATOR_REFUSAL,
                ),
                (
                    "function pointer types",
                    |extra| format!("{}x", "fn() -> ".repeat(21 + extra)),
                    render::<syn::Type>,
                    OPERATOR_REFUSAL,
                ),
                (
                    "nested qualified paths",
                    |extra| {
                        format!(
                            "{}x{}",
                            "<".repeat(21 + extra),
                            " as x>::x".repeat(21 + extra)
                        )
                    },
                    render::<syn::Type>,
                    OPERATOR_REFUSAL,
                ),
                (
                    "binding patterns",
                    |extra| format!("{}x", "x @ ".repeat(64 + extra)),
                    render::<Pattern>,
                    OPERATOR_REFUSAL,
                ),
                (
                    "closure chain",
                    |extra| format!("{}x", "|x| ".repeat(32 + extra)),
                    render::<syn::Expr>,
                    OPERATOR_REFUSAL,
                ),
            ];
            shapes.map(|(name, source, parse, refusal)| {
                let admitted = text(&source(0));
                let parsed = BoundedTokens::new(admitted.clone()).is_ok() && parse(admitted);
                let excess = BoundedTokens::new(text(&source(1)))
                    .err()
                    .map(|e| e.to_string());
                (name, parsed, excess, refusal)
            })
        })
        .unwrap()
        .join()
        .unwrap();
    for (name, parsed, excess, refusal) in reports {
        assert!(parsed, "{name}");
        assert_eq!(excess.as_deref(), Some(refusal), "{name}");
    }
}

/// A pattern with optional leading `|` and alternatives.
struct Pattern(syn::Pat);

impl syn::parse::Parse for Pattern {
    fn parse(input: syn::parse::ParseStream) -> syn::Result<Self> {
        syn::Pat::parse_multi_with_leading_vert(input).map(Self)
    }
}

impl ToTokens for Pattern {
    fn to_tokens(&self, tokens: &mut TokenStream) {
        self.0.to_tokens(tokens);
    }
}

#[test]
fn lowering_keeps_the_whole_parameter_scope() {
    for arity in 0..=8 {
        let parameters = (0..arity)
            .map(|index| format!("a{index}: ::core::primitive::bool"))
            .collect::<Vec<_>>()
            .join(", ");
        let program = admit(&format!(
            "fn f({parameters}) -> ::core::primitive::bool {{ true }}"
        ))
        .unwrap();
        assert_eq!(program.arity(), arity);
        let term = program.lower();
        drop(program);
        assert_eq!(term.arity(), arity);
        assert_eq!(term.agda().unwrap().as_str(), "(lit true)");
    }
}

fn inputs(arity: usize) -> String {
    (0..arity)
        .map(|index| format!("a{index}: ::core::primitive::bool"))
        .collect::<Vec<_>>()
        .join(", ")
}

#[test]
fn every_fragment_admits_exactly_the_shared_input_limit() {
    let source = |arity| {
        format!(
            "fn f({}) -> ::core::primitive::bool {{ true }}",
            inputs(arity)
        )
    };
    assert_eq!(admit(&source(MAX_INPUTS)).unwrap().arity(), MAX_INPUTS);
    assert_eq!(
        admit(&source(MAX_INPUTS + 1)).err().unwrap().to_string(),
        "at most eight parameters are admitted"
    );
    // Extracted fragments keep literal limits; each must agree with the shared one.
    let lengths = assignment::Lengths {
        when_false: 0,
        when_true: 0,
    };
    for arity in [MAX_INPUTS, MAX_INPUTS + 1] {
        let admitted = arity <= MAX_INPUTS;
        let term = Term::closed(arity);
        let checked = term.check_bytes(arity, b"(lit true)").unwrap();
        assert_eq!(
            assignment::Declaration::new(checked, lengths).err(),
            (!admitted).then_some(assignment::Error::WitnessArity)
        );
        let replacements: Vec<_> = (1..arity).map(|_| Term::closed(0)).collect();
        assert_eq!(
            substitution::output_size(&term, 0, &replacements).err(),
            (!admitted).then_some(substitution::Error::WitnessArity)
        );
        for body in [record::Body::first(arity), record::Body::last(arity)] {
            assert_eq!(body.err(), (!admitted).then_some(record::Error::Arity));
        }
        let owned = owned::Source {
            arity: u8::try_from(arity).unwrap(),
            first: owned::Invocation {
                owner: owned::Owner::Input,
                operation: owned::Operation::Append,
                argument: owned::Argument::Constant(true),
            },
            then: owned::Invocation {
                owner: owned::Owner::AfterFirst,
                operation: owned::Operation::Append,
                argument: owned::Argument::Constant(false),
            },
            result: owned::Owner::AfterSecond,
            cursor: owned::Owner::AfterSecond,
        };
        assert_eq!(
            owned::Program::admit(owned).err(),
            (!admitted).then_some(owned::Error::Arity)
        );
        let target = owned::Program::admit(owned::Source { arity: 0, ..owned }).unwrap();
        assert_eq!(
            target.reindex(owned.arity, &[]).err(),
            (!admitted).then_some(owned::ReindexError::SourceArity)
        );
    }
}

#[test]
fn nesting_admits_exactly_the_shared_depth() {
    let mut depth = Depth::ROOT;
    for _ in 1..MAX_DEPTH {
        depth = depth.nested().unwrap();
    }
    assert_eq!(depth.nested(), None);
    // Each `!` is one level; the parameter leaf is the last.
    let body = |levels: usize| format!("{}x", "!".repeat(levels - 1));
    assert!(admit(&function(&body(MAX_DEPTH))).is_ok());
    assert_eq!(
        admit(&function(&body(MAX_DEPTH + 1)))
            .err()
            .unwrap()
            .to_string(),
        "Boolean expression exceeds depth 32"
    );
    let nested = format!(
        "{}x{}",
        "{".repeat(MAX_DEPTH - 1),
        "}".repeat(MAX_DEPTH - 1)
    );
    assert!(admit(&function(&nested)).is_ok());
    let nested = format!("{{{nested}}}");
    assert!(admit(&function(&nested)).is_err());
}

#[test]
fn primitive_recognition_reports_the_path_spelling() {
    for (source, spelling) in [
        ("bool", Some(Spelling::Bare)),
        ("::core::primitive::bool", Some(Spelling::Core)),
        ("::std::primitive::bool", Some(Spelling::Std)),
        ("core::primitive::bool", None),
        ("::alloc::primitive::bool", None),
        ("::core::other::bool", None),
        ("::core::primitive::u32", None),
        ("<T as Trait>::bool", None),
        ("bool<T>", None),
        ("&bool", None),
    ] {
        let ty: syn::Type = syn::parse_str(source).unwrap();
        assert_eq!(admission::boolean(&ty), spelling, "{source}");
    }
    let ty: syn::Type = syn::parse_str("::std::primitive::u32").unwrap();
    assert_eq!(admission::primitive(&ty, "u32"), Some(Spelling::Std));
    // Only the absolute core path cannot be shadowed without type resolution.
    for source in ["bool", "::std::primitive::bool"] {
        let function = format!("fn f(x: {source}) -> ::core::primitive::bool {{ x }}");
        assert!(admit(&function).is_err(), "{source}");
    }
}

#[test]
fn binder_identity_is_unraw_nfc_text() {
    let binder = |source: &str| Binder::from(&syn::parse_str::<syn::Ident>(source).unwrap());
    assert_eq!(binder("r#cafe\u{301}"), binder("café"));
    assert_eq!(binder("r#cafe\u{301}").as_str(), "café");
    assert_ne!(binder("x"), binder("y"));
}

proptest! {
    #[test]
    fn raw_spelling_preserves_binder_resolution(
        name in "p_[a-z0-9_]{1,8}", declaration_raw in any::<bool>(), reference_raw in any::<bool>(),
    ) {
        let declaration = if declaration_raw { format!("r#{name}") } else { name.clone() };
        let reference = if reference_raw { format!("r#{name}") } else { name };
        let source = format!("fn f({declaration}: ::core::primitive::bool) -> ::core::primitive::bool {{ {reference} }}");
        let program = admit(&source).unwrap();
        prop_assert_eq!(program.arity(), 1);
        let term = program.lower();
        let encoded = term.agda().unwrap();
        prop_assert_eq!(encoded.as_str(), "(param fzero)");
    }
}
