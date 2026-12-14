//! Resource-bounded Rust token admission before recursive parsing.
//!
//! Two guarantees apply. Admission, [`BoundedTokens::new`] and
//! [`BoundedFunction::new`], does not recurse and runs on any stack. Parsing,
//! every entry that runs syn ([`BoundedTokens::parse_closure`],
//! [`BoundedTokens::parse_signature`], [`BoundedFunction::parse`] and
//! [`Sequence::parse`](crate::surface::Sequence::parse)), recurses on the
//! caller's stack, which must provide [`PARSER_STACK_BYTES`]; with less, an
//! admitted stream can exhaust it, and stack exhaustion aborts the process
//! instead of returning an error. [`Program::parse`](crate::boolean::Program::parse)
//! runs no syn: [`fragment`](crate::fragment) bounds its recursion by
//! [`MAX_DEPTH`](crate::admission::MAX_DEPTH).

use proc_macro2::{Delimiter, Span, TokenStream, TokenTree};
use syn::{ExprClosure, ItemFn, Result, Signature, Visibility, parse::Parser};

/// Stack that the caller of every entry that runs syn must provide.
///
/// A caller obligation, measured and not derived: about 1.8 times the largest
/// need found when parsing, rendering and dropping the largest admitted stream
/// of each recursive class the tests list as an expression, type, statement,
/// item, file, function or pattern, with syn 2.0.104 unoptimised and
/// proc-macro2 1.0.95 span locations on, on aarch64-apple-darwin. Another
/// parser version, target, optimisation level or feature set, or an unlisted
/// class can need more. rustc 1.98 ran procedural macro expansion with at least
/// 7.5 MiB in our measurement on that target.
pub const PARSER_STACK_BYTES: usize = 5 * 1024 * 1024;

/// Tokens checked against the shared syntax budget.
///
/// Construction bounds token count, group depth, operator count, and literal
/// size before a recursive parser sees the stream. Operators are punctuation
/// other than `:`, `,` and `#`, except that a `:` within a `use` declaration,
/// as distinct from a `use<..>` capture bound, counts; every Rust keyword (strict, reserved or weak, in any edition) except
/// the path segments and literals `_`, `self`, `Self`, `crate`, `super`, `true`
/// and `false`; and each parenthesis or bracket group directly after another
/// group, as in a call or index chain. An invisible group adds a nesting level
/// but continues its enclosing `use` declaration or chain, as syn reads it.
/// Tokenization itself is outside this boundary; file frontends must also
/// bound input bytes. Parsing an admitted stream still recurses as deep as the
/// operator allowance and the depth limit allow; see [`PARSER_STACK_BYTES`].
/// Only the grammars of its parse methods are offered, so recursion that the
/// counts do not charge, such as a `use` tree parsed without its keyword, is
/// not reachable through this type.
pub struct BoundedTokens(TokenStream);

impl BoundedTokens {
    /// Check at most 1,024 tokens, 32 group levels, 64 operator/branch tokens,
    /// and 1,024 bytes per literal.
    ///
    /// Admission: the check does not recurse and runs on any stack.
    ///
    /// # Errors
    /// Refuses the first exceeded limit at its source span.
    pub fn new(tokens: TokenStream) -> Result<Self> {
        bounded(tokens, Place::Elsewhere, true)
            .map(Self)
            .map_err(|(span, limit)| limit.error(span))
    }

    /// Parse the complete checked stream as one closure expression.
    ///
    /// Parsing: syn recurses on the caller's stack, which must provide
    /// [`PARSER_STACK_BYTES`]. Stack exhaustion aborts the process instead of
    /// returning an error.
    ///
    /// # Errors
    /// Returns the parser's diagnostic, including trailing tokens.
    pub fn parse_closure(self) -> Result<ExprClosure> {
        syn::parse2(self.0)
    }

    /// Parse the complete checked stream as an optional visibility, which is
    /// discarded, and a function signature.
    ///
    /// Parsing: as for [`BoundedTokens::parse_closure`].
    ///
    /// # Errors
    /// Returns the parser's diagnostic, including trailing tokens.
    pub fn parse_signature(self) -> Result<Signature> {
        let signature = |input: syn::parse::ParseStream<'_>| {
            input.parse::<Visibility>()?;
            input.parse()
        };
        signature.parse2(self.0)
    }
}

/// A function item checked statement by statement, parsed only as that item.
///
/// The token, depth, and literal limits are those of [`BoundedTokens`], and so
/// is the operator/branch count, but for one rule: a `;` directly in a brace
/// group at depth zero, in the item's own stream or an invisible group there,
/// sets the count back to its floor, its value at that group's opening brace. A
/// `;` anywhere else, also in an invisible group within the brace group, keeps
/// it. Each stretch from the brace or one such `;` through the next, or to the
/// group's end, thus has the allowance of 64 less the floor.
///
/// Every brace group at depth zero gets its floor, because parsed as an
/// [`ItemFn`] it is the body, a const block or a macro body, and all three
/// satisfy one invariant: syn reads a block's statements one after another and
/// keeps a macro body as tokens, so at such a `;` only what was open at the
/// opening brace is still open, which the floor bounds. The tokens before the
/// body may therefore total more than the limit across separate const blocks,
/// but never hold more than the limit open, and the token limit bounds their
/// total size.
pub struct BoundedFunction(TokenStream);

impl BoundedFunction {
    /// Check a function item whose body is a statement sequence.
    ///
    /// Admission: the check does not recurse and runs on any stack.
    ///
    /// # Errors
    /// Refuses the first exceeded limit at its source span.
    pub fn new(tokens: TokenStream) -> Result<Self> {
        bounded(tokens, Place::Item, true)
            .map(Self)
            .map_err(|(span, limit)| limit.error(span))
    }

    /// Parse the complete checked stream as one function item.
    ///
    /// Parsing: syn recurses on the caller's stack, which must provide
    /// [`PARSER_STACK_BYTES`]. Stack exhaustion aborts the process instead of
    /// returning an error.
    ///
    /// # Errors
    /// Returns the parser's diagnostic, including trailing tokens.
    pub fn parse(self) -> Result<ItemFn> {
        syn::parse2(self.0)
    }
}

/// How a keyword token weighs against the operator budget.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Keyword {
    /// A path segment or literal, which ends a parse rather than opening one.
    Leaf,
    /// Any other keyword, which can open syntax a parser reads recursively.
    Operator,
}

/// Every keyword of the Rust Reference for the 2015 to 2024 editions. The
/// weak `'static` is a lifetime whose identifier is the strict `static`.
pub(crate) const KEYWORDS: [(&str, Keyword); 57] = [
    // Strict, including `async`, `await` and `dyn` (2018; `dyn` weak in 2015).
    ("_", Keyword::Leaf),
    ("as", Keyword::Operator),
    ("async", Keyword::Operator),
    ("await", Keyword::Operator),
    ("break", Keyword::Operator),
    ("const", Keyword::Operator),
    ("continue", Keyword::Operator),
    ("crate", Keyword::Leaf),
    ("dyn", Keyword::Operator),
    ("else", Keyword::Operator),
    ("enum", Keyword::Operator),
    ("extern", Keyword::Operator),
    ("false", Keyword::Leaf),
    ("fn", Keyword::Operator),
    ("for", Keyword::Operator),
    ("if", Keyword::Operator),
    ("impl", Keyword::Operator),
    ("in", Keyword::Operator),
    ("let", Keyword::Operator),
    ("loop", Keyword::Operator),
    ("match", Keyword::Operator),
    ("mod", Keyword::Operator),
    ("move", Keyword::Operator),
    ("mut", Keyword::Operator),
    ("pub", Keyword::Operator),
    ("ref", Keyword::Operator),
    ("return", Keyword::Operator),
    ("self", Keyword::Leaf),
    ("Self", Keyword::Leaf),
    ("static", Keyword::Operator),
    ("struct", Keyword::Operator),
    ("super", Keyword::Leaf),
    ("trait", Keyword::Operator),
    ("true", Keyword::Leaf),
    ("type", Keyword::Operator),
    ("unsafe", Keyword::Operator),
    ("use", Keyword::Operator),
    ("where", Keyword::Operator),
    ("while", Keyword::Operator),
    // Reserved, including `try` (2018) and `gen` (2024).
    ("abstract", Keyword::Operator),
    ("become", Keyword::Operator),
    ("box", Keyword::Operator),
    ("do", Keyword::Operator),
    ("final", Keyword::Operator),
    ("gen", Keyword::Operator),
    ("macro", Keyword::Operator),
    ("override", Keyword::Operator),
    ("priv", Keyword::Operator),
    ("try", Keyword::Operator),
    ("typeof", Keyword::Operator),
    ("unsized", Keyword::Operator),
    ("virtual", Keyword::Operator),
    ("yield", Keyword::Operator),
    // Weak.
    ("macro_rules", Keyword::Operator),
    ("raw", Keyword::Operator),
    ("safe", Keyword::Operator),
    ("union", Keyword::Operator),
];

/// Parse context that syn carries across invisible groups.
#[derive(Clone, Copy, Default)]
struct Context {
    /// The previous token was a group, so a call or index group extends a chain.
    after_group: bool,
    /// The tokens belong to a `use` declaration.
    in_use: bool,
    /// The previous token was `use`, which a `<` makes a precise-capture bound.
    after_use: bool,
}

/// Where a stream lies in a [`BoundedFunction`] item.
#[derive(Clone, Copy)]
enum Place {
    /// The item's own stream, or an invisible group directly in one.
    Item,
    /// Directly in a brace group found there, whose opening brace came after
    /// `floor` operators.
    Block { floor: usize },
    /// Anywhere else, and every stream of [`BoundedTokens`].
    Elsewhere,
}

impl Place {
    /// The place of a group's tokens, the group being found directly in a
    /// stream of this place after `operators` operators.
    fn inside(self, delimiter: Delimiter, operators: usize) -> Self {
        match (self, delimiter) {
            (Self::Item, Delimiter::None) => Self::Item,
            (Self::Item, Delimiter::Brace) => Self::Block { floor: operators },
            _ => Self::Elsewhere,
        }
    }
}

/// One token stream being checked, with its nesting depth.
struct Level {
    stream: proc_macro2::token_stream::IntoIter,
    depth: usize,
    place: Place,
    context: Context,
    /// An invisible group, whose tokens syn reads as part of the enclosing stream.
    transparent: bool,
}

/// A limit that the shared scan refuses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Limit {
    /// More than 1,024 token trees.
    Tokens,
    /// More than 32 nested groups.
    Groups,
    /// A literal of more than 1,024 bytes.
    Literal,
    /// More than 64 operator/branch tokens.
    Operators,
}

impl Limit {
    fn error(self, span: Span) -> syn::Error {
        let message = match self {
            Self::Tokens | Self::Groups => "syntax exceeds 1024 tokens or depth 32",
            Self::Literal => "literal exceeds 1024 bytes",
            Self::Operators => "syntax exceeds 64 operator/branch tokens",
        };
        syn::Error::new(span, message)
    }
}

/// The token, group and literal limits alone, for parsers that bound their
/// own recursion.
pub(crate) fn limits(tokens: &TokenStream) -> core::result::Result<(), (Span, Limit)> {
    bounded(tokens.clone(), Place::Elsewhere, false).map(drop)
}

// Prefix operators and keywords can make syn recurse once per token, so they
// can exhaust its stack without nesting token groups, as a `use` tree does once
// per path segment. Casts and call or index chains parse iteratively but build
// one nested node per link, which rendering and dropping then traverse
// recursively. `weigh` adds the operator count to the other limits.
fn bounded(
    tokens: TokenStream,
    top: Place,
    weigh: bool,
) -> core::result::Result<TokenStream, (Span, Limit)> {
    let mut pending = vec![Level {
        stream: tokens.clone().into_iter(),
        depth: 0,
        place: top,
        context: Context::default(),
        transparent: false,
    }];
    let mut count = 0;
    let mut operators = 0;
    while let Some(level) = pending.last_mut() {
        let Some(token) = level.stream.next() else {
            if let Some(Level {
                context,
                transparent: true,
                ..
            }) = pending.pop()
                && let Some(parent) = pending.last_mut()
            {
                parent.context = context;
            }
            continue;
        };
        let invisible =
            matches!(&token, TokenTree::Group(group) if group.delimiter() == Delimiter::None);
        let link = level.context.after_group && postfix(&token);
        if !invisible {
            level.context.after_group = matches!(token, TokenTree::Group(_));
        }
        let spelling = match &token {
            TokenTree::Ident(identifier) => Some(identifier.to_string()),
            _ => None,
        };
        match &token {
            TokenTree::Ident(_) if spelling.as_deref() == Some("use") => {
                level.context.in_use = true;
            }
            TokenTree::Punct(punctuation)
                if punctuation.as_char() == ';'
                    || punctuation.as_char() == '<' && level.context.after_use =>
            {
                level.context.in_use = false;
            }
            _ => {}
        }
        if !invisible {
            level.context.after_use = spelling.as_deref() == Some("use");
        }
        count += 1;
        if count > 1024 {
            return Err((token.span(), Limit::Tokens));
        }
        if level.depth > 32 {
            return Err((token.span(), Limit::Groups));
        }
        operators += usize::from(
            weigh
                && match &token {
                    TokenTree::Punct(punctuation) => match punctuation.as_char() {
                        ':' => level.context.in_use,
                        ',' | '#' => false,
                        _ => true,
                    },
                    TokenTree::Ident(_) => KEYWORDS.iter().any(|&(keyword, weight)| {
                        weight == Keyword::Operator && spelling.as_deref() == Some(keyword)
                    }),
                    TokenTree::Group(_) => link,
                    TokenTree::Literal(_) => false,
                },
        );
        if operators > 64 {
            return Err((token.span(), Limit::Operators));
        }
        match token {
            // Only what was open at the block's opening brace is still open.
            TokenTree::Punct(punctuation) if punctuation.as_char() == ';' => {
                if let Place::Block { floor } = level.place {
                    operators = floor;
                }
            }
            TokenTree::Group(group) => {
                // An empty group still opens a level.
                if level.depth == 32 {
                    return Err((group.span(), Limit::Groups));
                }
                // An invisible group continues the enclosing context; others
                // start a fresh one that keeps only the `use` declaration.
                let context = if invisible {
                    level.context
                } else {
                    Context {
                        after_group: false,
                        in_use: level.context.in_use,
                        after_use: false,
                    }
                };
                let depth = level.depth + 1;
                let place = level.place.inside(group.delimiter(), operators);
                pending.push(Level {
                    stream: group.stream().into_iter(),
                    depth,
                    place,
                    context,
                    transparent: invisible,
                });
            }
            TokenTree::Literal(literal) if literal.to_string().len() > 1024 => {
                return Err((literal.span(), Limit::Literal));
            }
            _ => {}
        }
    }
    Ok(tokens)
}

// A call argument list or an index, as distinct from a block.
fn postfix(token: &TokenTree) -> bool {
    matches!(
        token,
        TokenTree::Group(group)
            if matches!(group.delimiter(), Delimiter::Parenthesis | Delimiter::Bracket)
    )
}
