use proc_macro2::{Delimiter, Group, Punct, Spacing, Span, TokenStream, TokenTree};
use proptest::prelude::*;

use super::{Construct, Function, Kind, RESERVED, bound};
use crate::{
    admission::{self, Binder, MAX_DEPTH, Spelling},
    boolean::Program,
};

/// The stack of every parse below, about twice the largest need measured on
/// 5 December 2026: 160 KiB, at 1 KiB resolution, for the deepest frame chain
/// of the bound witnesses below, with vav at opt-level 0 on aarch64-apple-darwin. The syn
/// entries need [`PARSER_STACK_BYTES`](crate::syntax::PARSER_STACK_BYTES).
const SMALL_STACK: usize = 320 * 1024;

fn on_small_stack<T: Send + 'static>(run: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(run)
        .unwrap()
        .join()
        .unwrap()
}

const HEAD: &str = "fn f(x: ::core::primitive::bool) -> ::core::primitive::bool { ";

/// `body` as the tail of a function of `x`.
fn function(body: &str) -> TokenStream {
    format!("{HEAD}{body} }}").parse().unwrap()
}

/// The refusal's kind and its line and column.
fn refusal(tokens: TokenStream) -> Option<(Kind, (usize, usize))> {
    Function::parse(tokens).err().map(|refusal| {
        let start = refusal.span().start();
        (refusal.kind(), (start.line, start.column))
    })
}

/// Text in which `$(..)` is an invisible group and `$c` the punctuation `c`
/// with joint spacing, as harness.
fn invisible(text: &str) -> TokenStream {
    decode(text.parse().unwrap())
}

fn decode(stream: TokenStream) -> TokenStream {
    let mut tokens = stream.into_iter();
    let mut decoded = Vec::new();
    while let Some(token) = tokens.next() {
        decoded.push(match token {
            TokenTree::Punct(dollar) if dollar.as_char() == '$' => match tokens.next() {
                Some(TokenTree::Group(group)) => {
                    TokenTree::Group(Group::new(Delimiter::None, decode(group.stream())))
                }
                Some(TokenTree::Punct(punct)) => {
                    TokenTree::Punct(Punct::new(punct.as_char(), Spacing::Joint))
                }
                token => panic!("`$` before {token:?}"),
            },
            TokenTree::Group(group) => {
                let mut decoded = Group::new(group.delimiter(), decode(group.stream()));
                decoded.set_span(group.span());
                TokenTree::Group(decoded)
            }
            token => token,
        });
    }
    decoded.into_iter().collect()
}

/// `x` within `conditions` conditions and `levels` levels of `opener` and
/// `closer`, and the column of the innermost opener in [`function`].
fn nest(conditions: usize, opener: &str, closer: &str, levels: usize) -> (String, usize) {
    let body = format!(
        "{}{}x{}{}",
        "if ".repeat(conditions),
        opener.repeat(levels),
        closer.repeat(levels),
        " { x } else { x }".repeat(conditions)
    );
    let column = HEAD.len() + 3 * conditions + opener.len() * (levels - 1);
    (body, column)
}

/// For each recursive production, `x` at level `MAX_DEPTH - 1` parses and one
/// level more is refused at the production that would open it. A condition
/// nests without a group, so conditions alone reach the limit; the 32-group
/// scan leaves the others 31 levels within the body, and one condition carries
/// them past it.
#[test]
fn each_recursive_production_nests_exactly_max_depth_levels() {
    let reports = on_small_stack(|| {
        [
            ("condition", "if ", " { x } else { x }"),
            ("parenthesis", "(", ")"),
            ("block", "{ ", " }"),
        ]
        .map(|(production, opener, closer)| {
            let (limit, _) = nest(0, opener, closer, MAX_DEPTH - 1);
            let (past, column) = nest(1, opener, closer, MAX_DEPTH - 1);
            // Admission walks the same tree; its own depth may refuse it.
            drop(Program::parse(function(&limit)));
            let limit = Function::parse(function(&limit))
                .map(drop)
                .map_err(|refusal| refusal.to_string());
            (production, limit, refusal(function(&past)), column)
        })
    });
    for (production, limit, past, column) in reports {
        assert!(limit.is_ok(), "{production}: {limit:?}");
        assert_eq!(past, Some((Kind::Depth, (1, column))), "{production}");
    }
    let hidden = |condition: bool| {
        let mut nested: TokenStream = "x".parse().unwrap();
        for _ in 1..MAX_DEPTH {
            nested = TokenTree::Group(Group::new(Delimiter::None, nested)).into();
        }
        let body = if condition {
            let mut body: TokenStream = "if".parse().unwrap();
            body.extend(nested);
            body.extend("{ x } else { x }".parse::<TokenStream>().unwrap());
            body
        } else {
            nested
        };
        let mut item: TokenStream = HEAD.trim_end_matches(" { ").parse().unwrap();
        item.extend([TokenTree::Group(Group::new(Delimiter::Brace, body))]);
        item
    };
    let (limit, past) = on_small_stack(move || {
        (
            Program::parse(hidden(false)).is_ok(),
            Function::parse(hidden(true))
                .err()
                .map(|refusal| refusal.kind()),
        )
    });
    assert!(limit);
    assert_eq!(past, Some(Kind::Depth));
}

/// The longest stream that `build` makes within the token limit.
fn longest(build: impl Fn(usize) -> TokenStream) -> TokenStream {
    let (mut fits, mut over) = (1, 1024);
    while over - fits > 1 {
        let middle = (fits + over) / 2;
        if bound(&build(middle)).is_ok() {
            fits = middle;
        } else {
            over = middle;
        }
    }
    build(fits)
}

/// Flat streams at the token limit parse, or are refused, in constant stack:
/// runs, chains and the `else if` ladder are loops, and the fragment has no
/// calls, methods or statements. Program admission walks the same runs and
/// chains in loops before it refuses their depth.
#[test]
fn flat_streams_at_the_token_limit_parse_on_a_small_stack() {
    type Build = fn(usize) -> String;
    let flat: [(&str, Build, bool); 8] = [
        ("negations", |n| format!("{}x", "!".repeat(n)), true),
        ("conjunction", |n| format!("x{}", " && x".repeat(n)), true),
        ("disjunction", |n| format!("x{}", " || x".repeat(n)), true),
        (
            "mixed chain",
            |n| format!("x{}", " && !x || x".repeat(n)),
            true,
        ),
        (
            "else-if ladder",
            |n| format!("if x {{ x }}{} else {{ x }}", " else if x { x }".repeat(n)),
            true,
        ),
        ("call chain", |n| format!("x{}", "()".repeat(n)), false),
        ("method chain", |n| format!("x{}", ".m()".repeat(n)), false),
        (
            "statements",
            |n| format!("{}x", "let x = x; ".repeat(n)),
            false,
        ),
    ];
    let reports = on_small_stack(move || {
        flat.map(|(shape, build, parses)| {
            let stream = longest(|n| function(&build(n)));
            let parsed = Function::parse(stream.clone())
                .map(drop)
                .map_err(|refusal| refusal.kind());
            let program = Program::parse(stream).map(|program| program.lower());
            drop(program);
            (shape, parsed, parses)
        })
    });
    for (shape, parsed, parses) in reports {
        match parsed {
            Ok(()) => assert!(parses, "{shape}"),
            Err(refusal) => assert!(
                !parses && matches!(refusal, Kind::Unsupported(_)),
                "{shape}: {refusal:?}"
            ),
        }
    }
}

/// The deepest streams that Program admission accepts lower on the small
/// stack, and one level more is refused: 31 `!`, a 32-operand chain, 30
/// `else if` clauses, whose `else` tail is two levels below the last clause.
#[test]
fn the_deepest_admitted_programs_lower_on_a_small_stack() {
    type Build = fn(usize) -> String;
    let shapes: [(&str, Build, usize); 3] = [
        (
            "negations",
            |n| format!("{}x", "!".repeat(n)),
            MAX_DEPTH - 1,
        ),
        (
            "conjunction",
            |n| format!("x{}", " && x".repeat(n)),
            MAX_DEPTH - 1,
        ),
        (
            "else-if ladder",
            |n| format!("if x {{ x }}{} else {{ x }}", " else if x { x }".repeat(n)),
            MAX_DEPTH - 3,
        ),
    ];
    let reports = on_small_stack(move || {
        shapes.map(|(shape, build, deepest)| {
            let lowered = |n| {
                Program::parse(function(&build(n)))
                    .map(|program| program.lower().agda().map(drop).is_ok())
                    .map_err(|error| error.to_string())
            };
            (shape, lowered(deepest), lowered(deepest + 1))
        })
    });
    for (shape, deepest, excess) in reports {
        assert_eq!(deepest, Ok(true), "{shape}");
        assert_eq!(
            excess.err().as_deref(),
            Some("Boolean expression exceeds depth 32"),
            "{shape}"
        );
    }
}

/// `links` copies of `link` spread over `groups` nested `open`/`close` groups.
fn spread(link: &str, links: usize, groups: usize, open: &str, close: &str, leaf: &str) -> String {
    let mut text = String::new();
    for slot in 0..=groups {
        text += &link.repeat(links / (groups + 1) + usize::from(slot < links % (groups + 1)));
        if slot < groups {
            text += open;
        }
    }
    text + leaf + &close.repeat(groups)
}

/// The worst stream that the intake found for each entry, as bare
/// streams and as function bodies, parse or are refused on the small stack,
/// as do the keyword and punctuation runs of the syn admission tests. The
/// `signature` stream is the intake's search result for that entry.
#[test]
fn the_intake_worst_streams_and_runs_are_decided_on_a_small_stack() {
    let worst = |groups, links| spread("& ", links, groups, "$(", ")", "u8");
    let mut streams = vec![
        worst(32, 64),
        format!("x as {}", worst(32, 63)),
        format!("A::<{}>", worst(32, 62)),
        format!("|x: {}| x", worst(32, 62)),
        format!("let _: {};", worst(32, 62)),
        format!("type X = {};", worst(32, 61)),
        format!("fn f() -> {} {{}}", worst(32, 61)),
        format!("fn f() -> {} {{}}", worst(31, 58)),
        format!(
            "{}{}x{}",
            "x::{".repeat(30),
            "x::".repeat(301),
            "}".repeat(30)
        ),
        format!("term {}x", "if x then x else ".repeat(32)),
        concat!(
            "fn f $( ( ) where ) ( ( & & mut a :: A < $( A $:$( :< ) impl Fn ( a $:$( : ) ",
            "$( A < ) dyn A $( $( $( <<& & & A ) $( < ) ) x $( , ) ) A < ( [ ( $( $( ( $( ",
            "( $( $( impl Fn ( $( $( $( &$'a A < A :$:$( <<$<) * mut & A $( < $( x 1 ) , ) ",
            "& & & A < A < < [ * $( $( $( $( mut ) ) $&) ) &&$'a A $( < ) < ( & a $( $:) ",
            "$( : A ) $( < ) ( $( $( & & ( & & $( ( $( $&$( $( & A < x , &&& impl Fn ( a ",
            ":: A < ( ( && & A ::<<& u8 $>) ) $( $( , ) ) ) ) ) ) ) ) ) ) ) ) ) ] ) ) ) ) ) ",
            ") ) ) ) ) ) ) ] ) ) ) ) )"
        )
        .to_owned(),
    ];
    let bodies: Vec<String> = streams
        .iter()
        .map(|stream| format!("{HEAD}{stream} }}"))
        .collect();
    streams.extend(bodies);
    let decided = on_small_stack(move || {
        let mut decided = 0;
        let tokens = streams.iter().map(|text| invisible(text));
        for stream in tokens.chain(crate::tests::runs()) {
            drop(Function::parse(stream.clone()));
            drop(Program::parse(stream));
            decided += 1;
        }
        decided
    });
    assert_eq!(decided, 22 + crate::tests::runs().len());
}

/// Each refusal points at the offending token, or at the end of its group.
#[test]
fn refusals_point_at_the_offending_token() {
    let at = |source: &str, needle: &str| (1, source.find(needle).unwrap());
    for (source, needle, construct) in [
        ("async fn f() {}", "async", Construct::Qualifier),
        ("struct S;", "struct", Construct::Item),
        ("#[a = b] fn f() {}", "b]", Construct::Attribute),
        ("#![a] fn f() {}", "!", Construct::Attribute),
        ("pub(in) fn f() {}", ")", Construct::Visibility),
        ("fn f<T>() {}", "<", Construct::Qualifier),
        ("fn f() {}", "{", Construct::Output),
        ("fn f() -> bool where {}", "where", Construct::Qualifier),
        ("fn f(&self) -> bool {}", "&", Construct::Receiver),
        (
            "fn f(#[a] x: bool) -> bool {}",
            "#",
            Construct::ParameterAttribute,
        ),
        ("fn f(ref x: bool) -> bool {}", "ref", Construct::Binding),
        ("fn f(x @ y: bool) -> bool {}", "@", Construct::Binding),
        (
            "fn f(mut x: bool) -> bool {}",
            "mut",
            Construct::ParameterType,
        ),
        ("fn f(x: &bool) -> bool {}", "&", Construct::ParameterType),
        ("fn f(x::y: bool) -> bool {}", "::y", Construct::Parameter),
        ("fn f() -> &bool { x }", "&", Construct::OutputType),
        ("fn f() -> bool<x> { x }", "<", Construct::OutputType),
        ("fn f() -> bool x", "x", Construct::Block),
        ("fn f() -> bool;", ";", Construct::Block),
        (
            "fn f() -> bool { if x x else { x } }",
            "x else",
            Construct::Block,
        ),
        (
            "fn f() -> bool { if x { x } else y }",
            "y",
            Construct::ElseBlock,
        ),
        ("fn f() -> bool { x && y + z }", "y", Construct::Operator),
        ("fn f() -> bool { x = y }", "x", Construct::Expression),
        ("fn f() -> bool { !g(x) }", "g", Construct::Expression),
        (
            "fn f() -> bool { panic!() }",
            "panic",
            Construct::Expression,
        ),
        ("fn f() -> bool { 1 }", "1", Construct::Literal),
        ("fn f() -> bool { a::b }", "a", Construct::Name),
        ("fn f() -> bool { self }", "self", Construct::Name),
        (
            "fn f() -> bool { #[a] x }",
            "#",
            Construct::ExpressionAttribute,
        ),
        ("fn f() -> bool { #![a] x }", "#", Construct::InnerAttribute),
        ("fn f() -> bool { x; }", ";", Construct::Statement),
        (
            "fn f() -> bool { let y = x; y }",
            "let",
            Construct::Statement,
        ),
        ("fn f() -> bool {}", "{", Construct::Statement),
        ("fn f() -> bool { if x { x } }", "if", Construct::Else),
        (
            "fn f() -> bool { if x { x } else { x } && x }",
            "&&",
            Construct::Statement,
        ),
        (
            "fn f() -> bool { x } fn g() {}",
            "fn g",
            Construct::Trailing,
        ),
    ] {
        let tokens: TokenStream = source.parse().unwrap();
        let (line, column) = at(source, needle);
        assert_eq!(
            refusal(tokens.clone()),
            Some((Kind::Unsupported(construct), (line, column))),
            "{source}"
        );
        let error = syn::Error::from(Function::parse(tokens).unwrap_err());
        assert_eq!(error.span().start().column, column, "{source}");
    }
    // Policy refusals keep their positions too.
    for (source, needle) in [
        ("fn f(x: bool) -> ::core::primitive::bool { x }", "x:"),
        ("fn f() -> ::core::primitive::bool { y }", "y"),
        ("#[inline] fn f() -> ::core::primitive::bool { true }", "#"),
    ] {
        let error = Program::parse(source.parse().unwrap()).unwrap_err();
        assert_eq!(error.span().start().column, source.find(needle).unwrap());
    }
}

/// The reserved words are sorted, and they are exactly the words among Rust's
/// keywords that syn 2.0.104 refuses as identifiers; a syn release that
/// changes its list fails here rather than changing the grammar.
#[test]
fn reserved_words_are_sorted_and_agree_with_syn() {
    assert!(RESERVED.is_sorted());
    let candidates = crate::syntax::KEYWORDS
        .iter()
        .map(|&(keyword, _)| keyword)
        .chain(RESERVED)
        .chain(["auto", "builtin", "default", "x"]);
    for word in candidates {
        assert_eq!(
            RESERVED.contains(&word),
            syn::parse_str::<syn::Ident>(word).is_err(),
            "{word}"
        );
    }
}

/// The admission of the token stream by the syn path that `Program::parse`
/// replaced, without its operator budget: the lowered encoding, or `None`.
fn oracle(tokens: TokenStream) -> Option<String> {
    bound(&tokens).ok()?;
    let function: syn::ItemFn = syn::parse2(tokens).ok()?;
    let signature = admission::Signature::admit(&function.sig).ok()?;
    if function
        .attrs
        .iter()
        .any(|attribute| !attribute.path().is_ident("doc"))
    {
        return None;
    }
    let syn::ReturnType::Type(_, output) = &function.sig.output else {
        return None;
    };
    if admission::boolean(output) != Some(Spelling::Core) {
        return None;
    }
    let mut parameters = Vec::new();
    for parameter in signature.parameters() {
        if parameter.binding().mutability.is_some()
            || admission::boolean(parameter.ty()) != Some(Spelling::Core)
        {
            return None;
        }
        parameters.push(parameter.binder().clone());
    }
    let [syn::Stmt::Expr(tail, None)] = function.block.stmts.as_slice() else {
        return None;
    };
    let scope = |expression: &syn::Expr| {
        let syn::Expr::Path(value) = expression else {
            return Ok(None);
        };
        Ok(value
            .path
            .get_ident()
            .map(Binder::from)
            .and_then(|name| parameters.iter().position(|parameter| parameter == &name))
            .filter(|_| value.qself.is_none()))
    };
    let program = Program::admit_expression(tail, parameters.len(), &scope).ok()?;
    Some(program.lower().agda().ok()?.as_str().to_owned())
}

fn admitted(tokens: TokenStream) -> Option<String> {
    let program = Program::parse(tokens).ok()?;
    Some(program.lower().agda().ok()?.as_str().to_owned())
}

/// The deliberate narrowings: the syn path admits each, the fragment refuses
/// it. Everything else agrees, as the property below samples.
#[test]
fn the_narrowings_are_exactly_these() {
    for source in [
        "fn f<>() -> ::core::primitive::bool { true }",
        "fn f() -> ::core::primitive::bool { #![doc = \"inner\"] true }",
        "#[doc = concat!(\"a\")] fn f() -> ::core::primitive::bool { true }",
        "#[doc = true] fn f() -> ::core::primitive::bool { true }",
        "fn f() -> ::core::$(primitive)::bool { true }",
        "fn f($(x): ::core::primitive::bool) -> ::core::primitive::bool { x }",
        "fn f(x: ::core::primitive::bool) -> ::core::primitive::bool { x $(&& x) }",
        "fn f(x: ::core::primitive::bool) -> ::core::primitive::bool { \
         if x { x } else $(if x { x } else { x }) }",
    ] {
        let tokens = invisible(source);
        assert!(oracle(tokens.clone()).is_some(), "{source}");
        assert_eq!(admitted(tokens), None, "{source}");
    }
}

/// The tail exception removes invisible groups only: `C(N(P(C(x))) || x)` is
/// an `Or`, and in `C(N(N(C(x))) || x)` the block ends the tail, so `|| x` is a
/// second statement.
#[test]
fn a_leading_block_is_found_within_invisible_groups_only() {
    let parsed = Function::parse(invisible(&format!("{HEAD}$(({{ x }})) || x }}")));
    assert!(matches!(
        parsed.map(|function| function.body.tail),
        Ok(expression) if matches!(*expression, super::Expr::Or(_))
    ));
    let refused = Function::parse(invisible(&format!("{HEAD}$($({{ x }})) || x }}")));
    assert_eq!(
        refused.err().map(|refusal| refusal.kind()),
        Some(Kind::Unsupported(Construct::Statement))
    );
}

/// Nodes on the longest path of `expression`.
fn height(expression: &super::Expr) -> usize {
    use super::Expr;
    1 + match expression {
        Expr::Literal(..) | Expr::Name(_) => 0,
        Expr::Not { operand, .. } => height(operand),
        Expr::And(operands) | Expr::Or(operands) => operands.iter().map(height).max().unwrap_or(0),
        Expr::If { clauses, otherwise } => clauses
            .iter()
            .flat_map(|clause| [height(&clause.condition), height(&clause.then.tail)])
            .chain([height(&otherwise.tail)])
            .max()
            .unwrap_or(0),
        Expr::Group { inner, .. } => height(inner),
        Expr::Block(block) => height(&block.tail),
    }
}

/// Three bound witnesses, each within the scan's limits, on the small stack.
/// `C(frameTail 31)` is the deepest frame chain, ending in an `if` refused at
/// level 31. `C(ifCond 32)` reaches the depth limit within two nested groups.
/// `C(heightTail 31)` parses to a tree 128 nodes high, four per level.
#[test]
fn the_depth_bound_witnesses_on_a_small_stack() {
    let repeat = |seed: &str, levels: usize, wrap: fn(&str) -> String| {
        (0..levels).fold(seed.to_owned(), |inner, _| wrap(&inner))
    };
    let frames = repeat("x && if", 31, |inner| {
        format!("x && if x {{ {inner} }} else {{ x }}")
    });
    let conditions = repeat("x", 32, |inner| format!("if {inner} {{ x }} else {{ x }}"));
    let heights = repeat("!x && x || x", 31, |inner| format!("!({inner}) && x || x"));
    let sources = [frames, conditions, heights].map(|body| format!("{HEAD}{body} }}"));
    for source in &sources {
        assert!(bound(&source.parse().unwrap()).is_ok(), "{source}");
    }
    let columns = sources.clone().map(|source| source.rfind("if"));
    let reports = on_small_stack(move || {
        sources.map(|source| match Function::parse(source.parse().unwrap()) {
            Ok(function) => Ok(height(&function.body.tail)),
            Err(refusal) => {
                let start = refusal.span().start();
                Err((refusal.kind(), (start.line, start.column)))
            }
        })
    });
    let [frames, conditions, heights] = reports;
    for (refused, column) in [(frames, columns[0]), (conditions, columns[1])] {
        assert_eq!(refused, Err((Kind::Depth, (1, column.unwrap()))));
    }
    assert_eq!(heights, Ok(4 * MAX_DEPTH));
}

/// A leading `if` or block ends the tail, also within invisible groups but not
/// within parentheses, as syn's statement boundary has it.
#[test]
fn statement_boundaries_agree_with_the_syn_path() {
    for (body, admits) in [
        ("if x { x } else { x } && x", false),
        ("{ x } && x", false),
        ("$(if x { x } else { x }) && x", false),
        ("$($({ x })) || x", false),
        ("$((if x { x } else { x })) && x", true),
        ("(if x { x } else { x }) && x", true),
        ("!{ x } && x", true),
        ("$(x) && $(if x { x } else { x })", true),
    ] {
        let tokens = invisible(&format!("{HEAD}{body} }}"));
        let expected = oracle(tokens.clone());
        assert_eq!(expected.is_some(), admits, "{body}");
        assert_eq!(admitted(tokens), expected, "{body}");
    }
}

fn expression() -> impl Strategy<Value = String> {
    let leaf = prop_oneof![
        30 => prop::sample::select(vec!["true", "false", "a", "b", "c", "r#a"]),
        1 => prop::sample::select(vec!["x", "1", "a::b", "f(a)", "a.m()", "self", "-a", "a as T"]),
    ]
    .prop_map(str::to_owned);
    leaf.prop_recursive(5, 48, 3, |inner| {
        let operator = prop_oneof![10 => Just(" && "), 10 => Just(" || "), 1 => Just(" & "), 1 => Just(" == ")];
        prop_oneof![
            4 => inner.clone().prop_map(|e| format!("!{e}")),
            6 => (inner.clone(), operator, inner.clone()).prop_map(|(l, o, r)| format!("{l}{o}{r}")),
            2 => inner.clone().prop_map(|e| format!("({e})")),
            2 => inner.clone().prop_map(|e| format!("$({e})")),
            2 => inner.clone().prop_map(|e| format!("{{ {e} }}")),
            2 => (inner.clone(), inner.clone(), inner.clone())
                .prop_map(|(c, t, e)| format!("if {c} {{ {t} }} else {{ {e} }}")),
            2 => (inner.clone(), inner.clone(), inner.clone(), inner.clone()).prop_map(
                |(c, t, d, e)| format!("if {c} {{ {t} }} else if {d} {{ {e} }} else {{ {t} }}")
            ),
            1 => inner.clone().prop_map(|e| format!("if {e} {{ {e} }}")),
            1 => inner.clone().prop_map(|e| format!("{e}; {e}")),
        ]
    })
}

fn source() -> impl Strategy<Value = String> {
    let core = "::core::primitive::bool";
    let name = prop::sample::select(vec!["a", "b", "c", "r#a", "café", "cafe\u{301}", "r#type"]);
    let ty = prop::sample::select(vec![core, core, "bool", "::std::primitive::bool"]);
    let parameters = prop_oneof![
        12 => (0..=3_usize).prop_map(move |count| {
            ["a", "b", "c"][..count].iter().map(|name| format!("{name}: {core}")).collect()
        }),
        1 => prop::collection::vec((name, ty), 0..=9).prop_map(|parameters| {
            parameters.into_iter().map(|(name, ty)| format!("{name}: {ty}")).collect::<Vec<_>>()
        }),
    ];
    (
        prop_oneof![
            8 => prop::sample::select(vec!["", "#[doc = \"d\"] ", "#[doc(hidden)] "]),
            1 => Just("#[inline] "),
        ],
        prop::sample::select(vec![
            "",
            "pub ",
            "pub(crate) ",
            "pub(in self::a) ",
            "$() ",
            "$(pub) ",
        ]),
        prop::sample::select(vec!["", "const "]),
        parameters,
        prop_oneof![8 => Just(" -> ::core::primitive::bool"), 1 => Just(" -> bool"), 1 => Just("")],
        expression(),
    )
        .prop_map(
            |(attribute, visibility, constness, parameters, output, body)| {
                format!(
                    "{attribute}{visibility}{constness}fn f({}){output} {{ {body} }}",
                    parameters.join(", ")
                )
            },
        )
}

/// `item` without one token of its own stream or of its body's.
fn without(item: TokenStream, index: prop::sample::Index) -> TokenStream {
    let mut tokens: Vec<TokenTree> = item.into_iter().collect();
    let Some(TokenTree::Group(body)) = tokens.pop() else {
        return tokens.into_iter().collect();
    };
    let mut inner: Vec<TokenTree> = body.stream().into_iter().collect();
    let position = index.index(tokens.len() + inner.len());
    if position < tokens.len() {
        tokens.remove(position);
    } else {
        inner.remove(position - tokens.len());
    }
    let mut body = Group::new(body.delimiter(), inner.into_iter().collect());
    body.set_span(Span::call_site());
    tokens.push(TokenTree::Group(body));
    tokens.into_iter().collect()
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(4096))]

    /// The fragment and the syn path agree on admission and on the lowered
    /// encoding, with invisible groups around the item and with one token
    /// removed.
    #[test]
    fn the_fragment_agrees_with_the_syn_path(
        source in source(),
        wrap in any::<bool>(),
        removed in prop::option::weighted(0.25, any::<prop::sample::Index>()),
    ) {
        let mut tokens = invisible(&source);
        if let Some(index) = removed {
            tokens = without(tokens, index);
        }
        if wrap {
            tokens = TokenTree::Group(Group::new(Delimiter::None, tokens)).into();
        }
        prop_assert_eq!(admitted(tokens.clone()), oracle(tokens), "{} {:?}", source, removed);
    }
}
