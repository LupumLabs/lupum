use alloc::{
    boxed::Box,
    format,
    string::{String, ToString},
    vec::Vec,
};
use proc_macro2::{Delimiter, Group, Ident, Span, TokenStream, TokenTree};
use quote::{quote, quote_spanned};
use syn::{
    BinOp, Block, Expr, Lit, LitStr, Pat, ReturnType, Signature, Stmt, UnOp, ext::IdentExt,
    spanned::Spanned,
};

use super::{Error, MAX_EXPRESSION_DEPTH, bounded_identifier, bounded_reference};
use vav::admission::{self, Binder};

mod target;

use target::{Boolean, Carrier, Observation, Parameter, Profile, Target, reserved};

/// Attach a predicate to an admitted function and its complete return value.
///
/// `attribute` is `|returned| predicate` or a string containing a named Isar
/// statement with an optional native proof. Text travels with the compiler-linked
/// predicate; the pinned verification runner checks its truth separately.
/// The item is a safe, synchronous,
/// nongeneric free function with one to eight named Boolean parameters, at most
/// one `&mut bool`, and a `bool` or `Result<bool, bool>` return.
/// Isar statements also admit Boolean and U32 inputs with one or two `&mut u32` and
/// `Result<u32, u32>`; each cell's final value is an observation, in parameter order. They also admit `Option<u32>` and one-identifier named
/// inputs with no `&mut` input and a named return; such a statement observes entry
/// values and `returned` and has no proof body. A result is observed with exhaustive `Ok(value)` and
/// `Err(error)` arms. The mutable parameter denotes its final value;
/// `old(parameter)` denotes an entry value. Other
/// parameters denote entry values. Names bind to the annotated signature.
/// In Isar text, `returned` and identifiers that begin with `entry_` or `final_`
/// must name an observation that the signature offers.
///
/// The original body is retained. A separate lexical block contains the nested
/// Charon postcondition only under `cfg(issy_verify)`. Its observation types
/// are the signature's tokens, its `Ok` and `Err` arms go through the
/// signature's `Result` path, and it returns the bare `bool`; the expansion
/// writes no `::core` path. Source and predicate use no runtime snapshots,
/// calls, or proof objects. Annotation is not verification.
/// Predicate syntax and the signature use the shared Vav budget before parsing.
/// An Isar literal uses the 16 KiB decoded-source limit. Function attributes and
/// body tokens are retained without this syntax budget. Inner attributes stay
/// first; the remaining statements move into their own block, so items there
/// cannot shadow the names the predicate copies.
/// Enclosing transparent macro-fragment groups are bounded to 32 levels.
/// A second `post`, `issy::post`, or `::issy::post` attribute is refused.
///
/// Syn parses on the caller's thread, which must provide
/// [`vav::syntax::PARSER_STACK_BYTES`] of stack; stack exhaustion aborts the
/// process.
///
/// # Errors
/// Refuses unsupported signatures, unbound observations, Isar references to
/// observations the signature lacks, effectful predicate syntax, excessive
/// tokens, excessive expression depth, and stacked postcondition annotations.
pub fn expand_post(attribute: TokenStream, item: TokenStream) -> Result<TokenStream, Error> {
    let predicate = Post::admit(attribute)?;
    let item = Item::split(item)?;
    let target = Target::classify(&item.signature).map_err(Error::Syntax)?;
    let statement = attach(&predicate, &target, &item.signature).map_err(Error::Syntax)?;
    Ok(item.emit(&statement))
}

enum Post {
    Predicate(Box<syn::ExprClosure>),
    Isar(LitStr),
}

impl Post {
    fn admit(attribute: TokenStream) -> Result<Self, Error> {
        // A lone string literal is Isar source, bounded by its decoded bytes.
        let (tokens, _) = peel_transparent(attribute.clone())?;
        let mut tokens = tokens.into_iter();
        if let (Some(TokenTree::Literal(literal)), None) = (tokens.next(), tokens.next())
            && let Ok(statement) = syn::parse2::<LitStr>(TokenTree::Literal(literal).into())
        {
            if statement.value().len() > crate::isar::MAX_SOURCE_BYTES {
                return Err(Error::TokenBudget(syn::Error::new(
                    statement.span(),
                    "Isar statement exceeds 16384 bytes",
                )));
            }
            return Ok(Self::Isar(statement));
        }
        let attribute = vav::syntax::BoundedTokens::new(attribute).map_err(Error::TokenBudget)?;
        let predicate = attribute.parse_closure().map_err(Error::Syntax)?;
        Ok(Self::Predicate(Box::new(predicate)))
    }
}

/// An annotated function whose attributes and body are retained as tokens.
struct Item {
    attributes: TokenStream,
    head: TokenStream,
    signature: syn::Signature,
    body: Group,
    item_wrappers: Vec<Span>,
    body_wrappers: Vec<Span>,
}

impl Item {
    fn split(item: TokenStream) -> Result<Self, Error> {
        let (item, item_wrappers) = peel_transparent(item)?;
        let mut tokens: Vec<TokenTree> = item.into_iter().collect();
        let last = tokens.pop();
        let (body, body_wrappers) = peel_transparent(last.clone().into_iter().collect())?;
        let mut body = body.into_iter();
        let body = match (body.next(), body.next()) {
            (Some(TokenTree::Group(body)), None) if body.delimiter() == Delimiter::Brace => body,
            _ => {
                let span = last.map_or_else(Span::call_site, |token| token.span());
                return Err(Error::Syntax(syn::Error::new(
                    span,
                    "expected a function with a body",
                )));
            }
        };
        let mut start = 0;
        while let [TokenTree::Punct(pound), TokenTree::Group(attribute), ..] = &tokens[start..]
            && pound.as_char() == '#'
            && attribute.delimiter() == Delimiter::Bracket
        {
            if names_post(attribute) {
                return Err(Error::Syntax(syn::Error::new_spanned(
                    quote!(#pound #attribute),
                    "a function admits one postcondition annotation",
                )));
            }
            start += 2;
        }
        let head: TokenStream = tokens[start..].iter().cloned().collect();
        let signature = vav::syntax::BoundedTokens::new(head.clone())
            .map_err(Error::TokenBudget)?
            .parse_signature()
            .map_err(Error::Syntax)?;
        Ok(Self {
            attributes: tokens[..start].iter().cloned().collect(),
            head,
            signature,
            body,
            item_wrappers,
            body_wrappers,
        })
    }

    // Inner attributes must stay first; the rest of the body is not inspected.
    fn emit(self, statement: &Stmt) -> TokenStream {
        let Self {
            attributes,
            head,
            body,
            item_wrappers,
            body_wrappers,
            ..
        } = self;
        let tokens: Vec<TokenTree> = body.stream().into_iter().collect();
        let mut start = 0;
        while let [
            TokenTree::Punct(pound),
            TokenTree::Punct(bang),
            TokenTree::Group(group),
            ..,
        ] = &tokens[start..]
            && pound.as_char() == '#'
            && bang.as_char() == '!'
            && group.delimiter() == Delimiter::Bracket
        {
            start += 3;
        }
        let (inner, rest) = tokens.split_at(start);
        // Copied signature names must resolve outside any items in the original body.
        let mut original = Group::new(
            Delimiter::Brace,
            TokenStream::from_iter(rest.iter().cloned()),
        );
        original.set_span(body.span());
        let mut block = Group::new(Delimiter::Brace, quote!(#(#inner)* #statement #original));
        block.set_span(body.span());
        let block = wrap_transparent(TokenTree::Group(block).into(), body_wrappers);
        wrap_transparent(quote!(#attributes #head #block), item_wrappers)
    }
}

// Only enclosing singleton None groups are transparent. Never inspect body descendants.
pub(super) fn peel_transparent(mut tokens: TokenStream) -> Result<(TokenStream, Vec<Span>), Error> {
    let mut spans = Vec::new();
    loop {
        let mut stream = tokens.clone().into_iter();
        let Some(TokenTree::Group(group)) = stream.next() else {
            return Ok((tokens, spans));
        };
        if group.delimiter() != Delimiter::None || stream.next().is_some() {
            return Ok((tokens, spans));
        }
        if spans.len() == admission::MAX_DEPTH {
            return Err(Error::TokenBudget(syn::Error::new(
                group.span(),
                "transparent group depth exceeds 32",
            )));
        }
        spans.push(group.span());
        tokens = group.stream();
    }
}

fn wrap_transparent(mut tokens: TokenStream, spans: Vec<Span>) -> TokenStream {
    for span in spans.into_iter().rev() {
        let mut group = Group::new(Delimiter::None, tokens);
        group.set_span(span);
        tokens = TokenTree::Group(group).into();
    }
    tokens
}

// Matches `post`, `issy::post`, and `::issy::post`; a renamed import is not recognized.
fn names_post(attribute: &Group) -> bool {
    let mut path = Vec::new();
    for token in attribute.stream() {
        match token {
            TokenTree::Ident(segment) => path.push(segment),
            TokenTree::Punct(separator) if separator.as_char() == ':' => {}
            _ => break,
        }
    }
    match path.as_slice() {
        [name] => name == "post",
        [krate, name] => krate == "issy" && name == "post",
        _ => false,
    }
}

fn attach(predicate: &Post, target: &Target, signature: &Signature) -> syn::Result<Stmt> {
    let (body, metadata, span) = match (predicate, target.profile()) {
        (Post::Predicate(predicate), Profile::Boolean(profile)) => {
            let closure = Closure {
                target,
                profile,
                binder: return_binding(predicate, target)?,
            };
            let body = closure.expression(&predicate.body, 0, None)?;
            (body, None, Span::call_site())
        }
        (Post::Predicate(_), Profile::Word(_)) => {
            return Err(syn::Error::new_spanned(
                signature,
                "u32 observations require an Isar statement",
            ));
        }
        (Post::Predicate(_), Profile::Outcome) => {
            return Err(syn::Error::new_spanned(
                signature,
                "Option<u32> and named observations require an Isar statement",
            ));
        }
        (Post::Isar(statement), _) => {
            let metadata = isar(statement, target, signature)?;
            (quote!(true), Some(metadata), statement.span())
        }
    };
    let (bindings, types): (Vec<_>, Vec<_>) = target
        .observations()
        .map(|observation| (observation.binding(), target.ty(observation)))
        .unzip();
    // An isolated block prevents the generated item from shadowing source-body names.
    // Types come from the signature; the bare `bool` is the only name written here.
    let statement: Stmt = syn::parse2(quote_spanned! {span=>
        #[cfg(issy_verify)]
        {
            #[charon::postcondition]
            #metadata
            fn issy_postcondition(
                #(#bindings: #types,)*
            ) -> bool {
                #body
            }
        }
    })?;
    Ok(statement)
}

fn isar(statement: &LitStr, target: &Target, signature: &Signature) -> syn::Result<TokenStream> {
    if target
        .names()
        .iter()
        .any(|name| !name.unraw().to_string().is_ascii())
    {
        return Err(syn::Error::new_spanned(
            signature,
            "Isar observations require ASCII parameter names",
        ));
    }
    let source = statement.value();
    let obligation = crate::isar::parse_obligation(&source)
        .map_err(|error| syn::Error::new(statement.span(), error))?;
    // The intended outcome checker proves the statement in Lean, so a HOL proof
    // body would never be checked.
    if matches!(target.profile(), Profile::Outcome) && obligation.proof().is_some() {
        return Err(syn::Error::new(
            statement.span(),
            "an outcome statement admits no proof body",
        ));
    }
    // The header binds a lemma name; references start at the proposition.
    let start = obligation.statement().proposition().range().start;
    let offered: Vec<String> = target
        .observations()
        .map(|observation| target.spelling(observation))
        .collect();
    if let Some(offset) = unresolved(&offered, &source[start..]) {
        return Err(syn::Error::new(
            statement.span(),
            format!(
                "Isar reference at byte {} is not an observation of this target, which offers {}",
                start + offset,
                offered.join(", "),
            ),
        ));
    }
    // Hex keeps Rust token spelling out of the downstream metadata decoder.
    let mut encoded = String::with_capacity(source.len() * 2);
    const HEX: &[u8; 16] = b"0123456789abcdef";
    for byte in source.bytes() {
        encoded.push(char::from(HEX[usize::from(byte >> 4)]));
        encoded.push(char::from(HEX[usize::from(byte & 15)]));
    }
    let range = statement.span().byte_range();
    let encoded = format!("{}:{}:{encoded}", range.start, range.end);
    let payload = LitStr::new(&encoded, statement.span());
    Ok(quote!(#[charon::issy::isar_v2(#payload)]))
}

/// Offset of the first reserved-shape identifier that the target does not offer.
///
/// Isabelle owns the inner syntax, so this check only refuses; a text that
/// passes it gains no meaning, typing, or resolution.
fn unresolved(offered: &[String], text: &str) -> Option<usize> {
    crate::isar::identifiers(text)
        .find(|range| {
            let word = &text[range.clone()];
            reserved(word) && !offered.iter().any(|spelling| spelling == word)
        })
        .map(|range| range.start)
}

fn return_binding(predicate: &syn::ExprClosure, target: &Target) -> syn::Result<Ident> {
    if !predicate.attrs.is_empty()
        || predicate.lifetimes.is_some()
        || predicate.constness.is_some()
        || predicate.movability.is_some()
        || predicate.asyncness.is_some()
        || predicate.capture.is_some()
        || !matches!(predicate.output, ReturnType::Default)
        || predicate.inputs.len() != 1
    {
        return Err(syn::Error::new_spanned(
            predicate,
            "expected |returned| predicate",
        ));
    }
    let returned = binding(&predicate.inputs[0])?;
    if target.parameter(&returned).is_some() {
        return Err(syn::Error::new(
            returned.span(),
            "return binder shadows a parameter",
        ));
    }
    Ok(returned)
}

fn binding(pattern: &Pat) -> syn::Result<Ident> {
    let binding = admission::binding(pattern)?;
    bounded_identifier(&binding.ident)?;
    Ok(binding.ident.clone())
}

fn same_name(left: &Ident, right: &Ident) -> bool {
    Binder::from(left) == Binder::from(right)
}

/// Closure lowering. Only a Boolean profile has a closure form.
struct Closure<'a> {
    target: &'a Target,
    profile: Boolean,
    binder: Ident,
}

impl Closure<'_> {
    fn expression(
        &self,
        expression: &Expr,
        depth: usize,
        payload: Option<(&Ident, &Ident)>,
    ) -> syn::Result<TokenStream> {
        if depth > MAX_EXPRESSION_DEPTH {
            return Err(syn::Error::new(
                expression.span(),
                "postcondition depth exceeds 32",
            ));
        }
        let next = |expression: &Expr| self.expression(expression, depth + 1, payload);
        match expression {
            Expr::Lit(literal)
                if literal.attrs.is_empty() && matches!(literal.lit, Lit::Bool(_)) =>
            {
                Ok(quote!(#literal))
            }
            Expr::Path(path) if path.attrs.is_empty() && path.qself.is_none() => {
                let name = path.path.get_ident().ok_or_else(|| {
                    syn::Error::new_spanned(path, "expected a parameter or return binder")
                })?;
                bounded_reference(name)?;
                let value = if let Some((source, generated)) = payload
                    && same_name(name, source)
                {
                    generated.clone()
                } else if same_name(name, &self.binder) {
                    match self.profile.carrier() {
                        Carrier::Bool => Observation::Returned.binding(),
                        Carrier::Result => {
                            return Err(syn::Error::new(
                                name.span(),
                                "observe the result with exhaustive Ok and Err arms",
                            ));
                        }
                    }
                } else {
                    // A bare parameter name denotes the final value of the cell, else the entry value.
                    let parameter = self.parameter(name)?;
                    match self.profile.cell() {
                        Some(cell) if cell.parameter() == parameter => Observation::Final(cell),
                        _ => Observation::Entry(parameter),
                    }
                    .binding()
                };
                Ok(quote!(#value))
            }
            Expr::Call(call)
                if call.attrs.is_empty()
                    && call.args.len() == 1
                    && matches!(call.func.as_ref(), Expr::Path(path) if path.attrs.is_empty() && path.qself.is_none() && path.path.is_ident("old")) =>
            {
                let Expr::Path(path) = &call.args[0] else {
                    return Err(syn::Error::new_spanned(
                        &call.args[0],
                        "old expects a parameter name",
                    ));
                };
                let name = path
                    .path
                    .get_ident()
                    .filter(|_| path.attrs.is_empty() && path.qself.is_none())
                    .ok_or_else(|| syn::Error::new_spanned(path, "old expects a parameter name"))?;
                let value = Observation::Entry(self.parameter(name)?).binding();
                Ok(quote!(#value))
            }
            Expr::Paren(paren) if paren.attrs.is_empty() => {
                let body = next(&paren.expr)?;
                Ok(quote!((#body)))
            }
            Expr::Group(group) if group.attrs.is_empty() => next(&group.expr),
            Expr::Unary(unary) if unary.attrs.is_empty() && matches!(unary.op, UnOp::Not(_)) => {
                let body = next(&unary.expr)?;
                Ok(quote!(! (#body)))
            }
            Expr::Binary(binary)
                if binary.attrs.is_empty()
                    && matches!(
                        binary.op,
                        BinOp::And(_) | BinOp::Or(_) | BinOp::Eq(_) | BinOp::Ne(_)
                    ) =>
            {
                let left = next(&binary.left)?;
                let right = next(&binary.right)?;
                let operator = &binary.op;
                Ok(quote!((#left) #operator (#right)))
            }
            Expr::If(branch) if branch.attrs.is_empty() => {
                let condition = next(&branch.cond)?;
                let yes = self.block(&branch.then_branch, depth + 1, payload)?;
                let (_, otherwise) = branch.else_branch.as_ref().ok_or_else(|| {
                    syn::Error::new_spanned(branch, "postcondition if requires else")
                })?;
                let no = next(otherwise)?;
                Ok(quote!(if #condition { #yes } else { #no }))
            }
            Expr::Block(block) if block.attrs.is_empty() && block.label.is_none() => {
                self.block(&block.block, depth + 1, payload)
            }
            Expr::Match(branch) if branch.attrs.is_empty() && payload.is_none() => {
                self.result_match(branch, depth + 1)
            }
            _ => Err(syn::Error::new_spanned(
                expression,
                "unsupported postcondition expression",
            )),
        }
    }

    fn block(
        &self,
        block: &Block,
        depth: usize,
        payload: Option<(&Ident, &Ident)>,
    ) -> syn::Result<TokenStream> {
        let [Stmt::Expr(expression, None)] = block.stmts.as_slice() else {
            return Err(syn::Error::new_spanned(
                block,
                "expected one Boolean expression",
            ));
        };
        self.expression(expression, depth, payload)
    }

    fn result_match(&self, branch: &syn::ExprMatch, depth: usize) -> syn::Result<TokenStream> {
        if let Expr::Path(path) = branch.expr.as_ref()
            && let Some(name) = path.path.get_ident()
        {
            bounded_reference(name)?;
        }
        if !matches!(self.profile.carrier(), Carrier::Result)
            || !matches!(branch.expr.as_ref(), Expr::Path(path) if path.attrs.is_empty()
                && path.qself.is_none() && path.path.get_ident().is_some_and(|name| same_name(name, &self.binder)))
            || branch.arms.len() != 2
        {
            return Err(syn::Error::new_spanned(
                branch,
                "expected an exhaustive match on the returned Result",
            ));
        }
        // Variants are named through the signature's own `Result` path.
        let result = self
            .target
            .result_path()
            .ok_or_else(|| syn::Error::new_spanned(branch, "expected a Result return"))?;
        let mut seen = [false; 2];
        let mut arms = Vec::new();
        for arm in &branch.arms {
            let Pat::TupleStruct(pattern) = &arm.pat else {
                return Err(syn::Error::new_spanned(
                    &arm.pat,
                    "expected Ok(value) or Err(error)",
                ));
            };
            let variant = pattern.path.get_ident();
            let index = match variant.map(ToString::to_string).as_deref() {
                Some("Ok") => 0,
                Some("Err") => 1,
                _ => {
                    return Err(syn::Error::new_spanned(
                        pattern,
                        "expected Ok(value) or Err(error)",
                    ));
                }
            };
            if !arm.attrs.is_empty()
                || arm.guard.is_some()
                || !pattern.attrs.is_empty()
                || pattern.qself.is_some()
                || pattern.elems.len() != 1
                || seen[index]
            {
                return Err(syn::Error::new_spanned(
                    arm,
                    "expected distinct, unguarded Ok and Err arms",
                ));
            }
            seen[index] = true;
            let source = binding(&pattern.elems[0])?;
            if same_name(&source, &self.binder) || self.target.parameter(&source).is_some() {
                return Err(syn::Error::new(
                    source.span(),
                    "payload binder shadows an observation",
                ));
            }
            let generated = Ident::new("__issy_payload", Span::mixed_site());
            let body = self.expression(&arm.body, depth, Some((&source, &generated)))?;
            arms.push(quote!(#result::#variant(#generated) => { #body }));
        }
        let returned = Observation::Returned.binding();
        Ok(quote!(match #returned { #(#arms),* }))
    }

    fn parameter(&self, name: &Ident) -> syn::Result<Parameter> {
        bounded_reference(name)?;
        self.target
            .parameter(name)
            .ok_or_else(|| syn::Error::new(name.span(), "unknown postcondition parameter"))
    }
}

#[cfg(test)]
mod tests {
    extern crate std;

    use alloc::{
        collections::BTreeSet,
        format,
        string::{String, ToString},
        vec,
        vec::Vec,
    };
    use proptest::prelude::*;

    use super::{Target, reserved, unresolved};

    // Separators, and whether one glues a non-letter onto the next word, which
    // then starts no identifier.
    const SEPARATORS: &[(&str, bool)] = &[
        (" ", false),
        ("\n", false),
        ("(", false),
        (") ", false),
        (" = ", false),
        (".", false),
        ("?", false),
        ("\"", false),
        (" (* ", false),
        (" *)", false),
        ("\\<and>", false),
        ("\\<open>", false),
        ("\\<^sub>", false),
        ("\\<final_z>", false),
        ("é", false),
        (" 0", true),
        (" _", false),
        (" '", true),
    ];

    // An admitted signature source and its expected spellings, derived independently.
    fn signature() -> impl Strategy<Value = (String, Vec<String>)> {
        (1_usize..=8)
            .prop_flat_map(|arity| {
                (
                    prop::collection::btree_set("[a-z][a-z0-9_]{0,5}", arity),
                    prop::collection::vec(any::<bool>(), arity),
                    0..arity,
                    0..arity,
                    0_u8..6,
                    any::<u8>(),
                )
            })
            .prop_filter_map(
                "names must be Rust identifiers",
                |(names, raw, cell, other, class, words)| {
                    // Classes 0 to 3 are Boolean (pure/cell by bool/Result); 4 is Word;
                    // 5 is Word with a second cell at `other`.
                    if class == 5 && other == cell {
                        return None;
                    }
                    let cells: Vec<_> = match class {
                        0 | 1 => Vec::new(),
                        5 => vec![cell.min(other), cell.max(other)],
                        _ => vec![cell],
                    };
                    let mut inputs = Vec::new();
                    let mut spellings = Vec::new();
                    for (index, (name, raw)) in names.iter().zip(raw).enumerate() {
                        let word =
                            class >= 4 && (cells.contains(&index) || words & (1 << index) != 0);
                        inputs.push(format!(
                            "{}{name}: {}{}",
                            if raw { "r#" } else { "" },
                            if cells.contains(&index) { "&mut " } else { "" },
                            if word { "u32" } else { "bool" },
                        ));
                        spellings.push(format!("entry_{name}"));
                    }
                    spellings.push("returned".to_string());
                    spellings.extend(
                        cells
                            .iter()
                            .map(|index| format!("final_{}", names.iter().nth(*index).unwrap())),
                    );
                    let output = ["bool", "Result<bool, bool>"][usize::from(class % 2)];
                    let output = if class >= 4 {
                        "Result<u32, u32>"
                    } else {
                        output
                    };
                    let item = format!("fn f({}) -> {output} {{}}", inputs.join(", "));
                    syn::parse_str::<syn::ItemFn>(&item).ok()?;
                    Some((item, spellings))
                },
            )
    }

    fn spellings(item: &str) -> Vec<String> {
        let target = Target::classify(&syn::parse_str::<syn::ItemFn>(item).unwrap().sig).unwrap();
        target
            .observations()
            .map(|observation| target.spelling(observation))
            .collect()
    }

    #[test]
    fn identifier_runs_follow_the_lexer() {
        let text =
            "x_1 _entry_a 0entry_b 'entry_c Foo.entry_d \\<entry_e> y\\<^sub>entry_f entry_g'";
        let runs: Vec<_> = crate::isar::identifiers(text)
            .map(|range| &text[range])
            .collect();
        assert_eq!(
            runs,
            [
                "x_1", "entry_a", "Foo", "entry_d", "y", "entry_f", "entry_g'"
            ]
        );
    }

    proptest! {
        #[test]
        fn rendering_is_injective_and_reserved((item, expected) in signature()) {
            let spellings = spellings(&item);
            prop_assert_eq!(&spellings, &expected);
            let distinct: BTreeSet<_> = spellings.iter().collect();
            prop_assert_eq!(distinct.len(), spellings.len());
            for spelling in &spellings {
                prop_assert!(reserved(spelling));
                // A rendered name is one whole identifier to the scan.
                let mut runs = crate::isar::identifiers(spelling);
                prop_assert_eq!(runs.next(), Some(0..spelling.len()));
                prop_assert_eq!(runs.next(), None);
            }
        }

        #[test]
        fn scan_refuses_exactly_unoffered_reserved_words(
            (item, _) in signature(),
            words in prop::collection::vec(
                (0_usize..16, "(entry_|final_)?[a-z][a-z0-9_']{0,5}|returned", 0..SEPARATORS.len()),
                0..24,
            ),
        ) {
            let offered = spellings(&item);
            let mut text = String::new();
            let mut glued = false;
            let mut expected = None;
            for (choice, invented, separator) in words {
                // Choices below the offered count pick an offered spelling.
                let word = offered.get(choice).map_or(invented, ToString::to_string);
                if !glued && expected.is_none() && reserved(&word) && !offered.contains(&word) {
                    expected = Some(text.len());
                }
                text.push_str(&word);
                let (separator, glues) = SEPARATORS[separator];
                text.push_str(separator);
                glued = glues;
            }
            prop_assert_eq!(unresolved(&offered, &text), expected);
        }
    }
}
