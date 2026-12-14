//! The Boolean function fragment as a typed syntax tree, parsed without syn.
//!
//! [`Function::parse`] checks the limits of [`bound`], then reads one function
//! item. Every recursive production takes a [`Depth`] and nests only through
//! [`Depth::nested`], whose failure is [`Kind::Depth`], so for any token
//! stream native recursion is at most a fixed number of frames per level over
//! [`MAX_DEPTH`] levels. Runs of `!`, chains of `&&` and `||`, `else if`
//! clauses, lists and paths are loops. Dropping the tree recurses at most a
//! fixed number of nodes per level. The parser judges no policy: names, types,
//! attribute paths and counts are left to admission, such as
//! [`Program::admit`](crate::boolean::Program::admit).
//!
//! The grammar, over `proc_macro2` token trees. `"ab"` is the punctuation `a`
//! with joint spacing followed by `b`. `Ident` is an identifier not in
//! [`RESERVED`], or any raw identifier; `Any` is any identifier and `Lit` a
//! literal. `P(x)`, `B(x)`, `C(x)` and `N(x)` are a parenthesis, bracket,
//! brace or invisible group whose whole stream is `x`, and `H(x)` is `x` or
//! `N(H(x))`.
//!
//! ```text
//! Function = H(Item)
//! Item     = {Attr} [Vis] ["const"] "fn" Ident P(Params) "->" Path H(Block)
//! Attr     = "#" B(H(Meta))
//! Meta     = ["::"] Any {"::" Any} ["=" H(Lit) | P(..) | B(..) | C(..)]
//! Vis      = Pub | N(H([Pub]))
//! Pub      = "pub" [P("crate" | "self" | "super" | "in" ModPath)]
//! ModPath  = ["::"] Seg {"::" Seg}
//! Seg      = Ident | "crate" | "self" | "super" | "Self"
//! Params   = [Param {"," Param} [","]]
//! Param    = Ident ":" Path                (that ":" not joint before ":")
//! Path     = ["::"] Ident {"::" Ident}
//! Block    = C(Tail)
//! Tail     = Expr                          (see below)
//! Expr     = Conj {"||" Conj}
//! Conj     = Unary {"&&" Unary}
//! Unary    = {"!"} Atom
//! Atom     = "true" | "false" | Ident | P(Expr) | N(Expr) | Block | If
//! If       = "if" Expr H(Block) {"else" "if" Expr H(Block)} "else" H(Block)
//! ```
//!
//! A tail that begins with `if`, a brace group, or an `N(e)` whose `e`, with
//! invisible groups removed, is an `If` or a `Block`, is that one atom, as a
//! Rust statement ends there. The body's tail is at level zero. The contents
//! of `P`, `N` and a `Block` atom are one level deeper than the group, and an
//! `If`'s conditions and block tails one level deeper than the `If`.

use core::fmt;

use proc_macro2::{Delimiter, Group, Ident, Spacing, Span, TokenStream, TokenTree};

use crate::{
    admission::{Depth, MAX_DEPTH, Spelling},
    syntax::{self, Limit},
};

/// The words that cannot be a fragment identifier, sorted.
pub const RESERVED: [&str; 52] = [
    "Self", "_", "abstract", "as", "async", "await", "become", "box", "break", "const", "continue",
    "crate", "do", "dyn", "else", "enum", "extern", "false", "final", "fn", "for", "if", "impl",
    "in", "let", "loop", "macro", "match", "mod", "move", "mut", "override", "priv", "pub", "ref",
    "return", "self", "static", "struct", "super", "trait", "true", "try", "type", "typeof",
    "unsafe", "unsized", "use", "virtual", "where", "while", "yield",
];

/// Where and why the fragment refused a token stream.
#[derive(Clone, Debug)]
pub struct Refusal {
    span: Span,
    kind: Kind,
}

impl Refusal {
    /// The offending token, or the end of its group.
    pub fn span(&self) -> Span {
        self.span
    }

    /// What was refused.
    pub fn kind(&self) -> Kind {
        self.kind
    }
}

/// What the fragment refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// More than 1,024 token trees.
    Tokens,
    /// More than 32 nested groups.
    Groups,
    /// A literal of more than 1,024 bytes.
    Literal,
    /// A production nested deeper than [`MAX_DEPTH`] levels.
    Depth,
    /// A token outside the fragment, met while reading the construct.
    Unsupported(Construct),
}

/// The construct a refused token begins or continues.
///
/// Each has one message; where the syn path refused the same case, the
/// message is its message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Construct {
    /// The item around the signature and body.
    Item,
    /// A token after the complete item.
    Trailing,
    /// An outer attribute.
    Attribute,
    /// An inner attribute.
    InnerAttribute,
    /// A visibility.
    Visibility,
    /// An `async`, `unsafe` or `extern` qualifier, generics, a `where` clause
    /// or a variadic parameter.
    Qualifier,
    /// The name or the parameter group.
    Signature,
    /// A missing return type.
    Output,
    /// A return type other than a path.
    OutputType,
    /// A receiver.
    Receiver,
    /// A parameter attribute.
    ParameterAttribute,
    /// A parameter pattern other than a name.
    Parameter,
    /// A `ref` binding or a subpattern.
    Binding,
    /// A `mut` binding, or a parameter type other than a path.
    ParameterType,
    /// A missing block.
    Block,
    /// A token after `else` other than `if` or a block.
    ElseBlock,
    /// A statement, or a block without a tail expression.
    Statement,
    /// An expression.
    Expression,
    /// A literal other than `true` or `false`.
    Literal,
    /// A path or `self` where a parameter name stands.
    Name,
    /// A binary operator other than `&&` and `||`.
    Operator,
    /// An `if` without `else`.
    Else,
    /// An attribute on an expression.
    ExpressionAttribute,
}

impl Construct {
    fn message(self) -> &'static str {
        match self {
            Self::Item => "unsupported item",
            Self::Trailing => "unexpected token",
            Self::Attribute => "unsupported attribute",
            Self::InnerAttribute => "inner attributes are not admitted",
            Self::Visibility => "unsupported visibility",
            Self::Qualifier => "expected a safe, synchronous, monomorphic Rust function",
            Self::Signature => "unsupported signature",
            Self::Output => "explicit Boolean return type required",
            Self::OutputType => "expected ::core::primitive::bool",
            Self::Receiver => "receivers are not admitted",
            Self::ParameterAttribute => "parameter attributes are not admitted",
            Self::Parameter => "expected a named parameter",
            Self::Binding => "expected a plain parameter binding",
            Self::ParameterType => {
                "expected an immutable by-value ::core::primitive::bool parameter"
            }
            Self::Block => "expected curly braces",
            Self::ElseBlock => "expected `if` or curly braces",
            Self::Statement => "expected one Boolean tail expression without statements",
            Self::Expression => "unsupported Boolean expression",
            Self::Literal => "expected a Boolean literal",
            Self::Name => "expected a function parameter",
            Self::Operator => "only && and || are admitted",
            Self::Else => "Boolean if requires else",
            Self::ExpressionAttribute => "expression attributes are not admitted",
        }
    }
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self.kind {
            Kind::Tokens | Kind::Groups => "syntax exceeds 1024 tokens or depth 32",
            Kind::Literal => "literal exceeds 1024 bytes",
            Kind::Depth => "Boolean expression exceeds depth 32",
            Kind::Unsupported(construct) => construct.message(),
        })
    }
}

impl core::error::Error for Refusal {}

impl From<Refusal> for syn::Error {
    fn from(refusal: Refusal) -> Self {
        syn::Error::new(refusal.span, refusal)
    }
}

/// Check at most 1,024 token trees, 32 nested groups and 1,024 bytes per
/// literal, the limits [`Function::parse`] checks first.
///
/// The check does not recurse and runs on any stack.
///
/// # Errors
/// Refuses the first exceeded limit at its source span.
pub fn bound(tokens: &TokenStream) -> Result<(), Refusal> {
    syntax::limits(tokens).map_err(|(span, limit)| Refusal {
        span,
        kind: match limit {
            Limit::Groups => Kind::Groups,
            Limit::Literal => Kind::Literal,
            // The unweighted scan counts no operators.
            Limit::Tokens | Limit::Operators => Kind::Tokens,
        },
    })
}

/// One function item of the fragment.
///
/// Its visibility, `const` and name are checked and not kept; emission reuses
/// the source tokens.
#[derive(Debug)]
pub struct Function {
    pub(crate) attributes: Vec<Attribute>,
    pub(crate) parameters: Vec<Parameter>,
    pub(crate) output: Path,
    pub(crate) body: Block,
}

impl Function {
    /// Parse one complete function item.
    ///
    /// Parsing: at most seven parser functions per level over [`MAX_DEPTH`]
    /// levels, as each recursive production descends only through
    /// [`Depth::nested`].
    ///
    /// # Errors
    /// Refuses the first exceeded limit, the first token outside the grammar,
    /// or the first production nested too deep, at its span.
    pub fn parse(tokens: TokenStream) -> Result<Self, Refusal> {
        bound(&tokens)?;
        let tokens = unwrap(tokens);
        let end = tokens
            .clone()
            .into_iter()
            .last()
            .map_or_else(Span::call_site, |token| token.span());
        let mut input = Cursor::new(tokens, end);
        let attributes = attributes(&mut input)?;
        visibility(&mut input)?;
        input.eat_word("const");
        if !input.eat_word("fn") {
            let qualified = ["async", "unsafe", "extern"]
                .iter()
                .any(|word| input.word(word));
            return Err(input.refuse(if qualified {
                Construct::Qualifier
            } else {
                Construct::Item
            }));
        }
        input.ident(Construct::Signature)?;
        if input.punct('<') {
            return Err(input.refuse(Construct::Qualifier));
        }
        let parameters = parameters(&mut input)?;
        if !input.eat_joint('-', '>') {
            let construct = match input.peek() {
                _ if input.word("where") => Construct::Qualifier,
                Some(TokenTree::Group(group))
                    if matches!(group.delimiter(), Delimiter::Brace | Delimiter::None) =>
                {
                    Construct::Output
                }
                _ => Construct::Signature,
            };
            return Err(input.refuse(construct));
        }
        let output = path(&mut input, Construct::OutputType, Cursor::ident)?;
        if input.word("where") {
            return Err(input.refuse(Construct::Qualifier));
        }
        // Generic arguments, a bound or a macro call continue the type.
        if ['<', '+', '!']
            .iter()
            .any(|&character| input.punct(character))
        {
            return Err(input.refuse(Construct::OutputType));
        }
        let body = block(&mut input, Depth::ROOT, Construct::Block)?;
        input.finish(Construct::Trailing)?;
        Ok(Self {
            attributes,
            parameters,
            output,
            body,
        })
    }

    /// The spelled parameter types in declaration order, then the return type.
    pub fn types(&self) -> impl Iterator<Item = &Path> {
        self.parameters
            .iter()
            .map(|parameter| &parameter.ty)
            .chain(core::iter::once(&self.output))
    }
}

/// A path without generic arguments, as a type or an attribute name.
#[derive(Debug)]
pub struct Path {
    pub(crate) leading: bool,
    pub(crate) segments: Vec<Ident>,
    tokens: Vec<TokenTree>,
}

impl Path {
    /// The span of the first token.
    pub fn span(&self) -> Span {
        self.tokens
            .first()
            .map_or_else(Span::call_site, TokenTree::span)
    }

    /// The source tokens, with their spans.
    pub fn tokens(&self) -> TokenStream {
        self.tokens.iter().cloned().collect()
    }

    /// The single identifier `name`, without a leading `::`.
    pub(crate) fn is(&self, name: &str) -> bool {
        !self.leading && matches!(self.segments.as_slice(), [only] if only == name)
    }

    /// The spelling of a path to the primitive `name`, as
    /// [`admission::primitive`](crate::admission::primitive) recognizes it.
    pub(crate) fn primitive(&self, name: &str) -> Option<Spelling> {
        let spelling = match (self.leading, self.segments.as_slice()) {
            (false, [_]) => Spelling::Bare,
            (true, [root, primitive, _]) if primitive == "primitive" => {
                if root == "core" {
                    Spelling::Core
                } else if root == "std" {
                    Spelling::Std
                } else {
                    return None;
                }
            }
            _ => return None,
        };
        (self.segments.last()? == name).then_some(spelling)
    }
}

/// An outer attribute; its arguments are checked and not kept.
#[derive(Debug)]
pub(crate) struct Attribute {
    /// The `#`.
    pub(crate) span: Span,
    pub(crate) path: Path,
}

#[derive(Debug)]
pub(crate) struct Parameter {
    pub(crate) name: Ident,
    pub(crate) ty: Path,
}

#[derive(Debug)]
pub(crate) struct Block {
    /// The brace group.
    pub(crate) span: Span,
    pub(crate) tail: Box<Expr>,
}

/// One `if` or `else if` clause; `span` is its `if`.
#[derive(Debug)]
pub(crate) struct Clause {
    pub(crate) span: Span,
    pub(crate) condition: Expr,
    pub(crate) then: Block,
}

#[derive(Debug)]
pub(crate) enum Expr {
    Literal(bool, Span),
    Name(Ident),
    /// A run of one or more `!`, one span each.
    Not {
        operators: Vec<Span>,
        operand: Box<Expr>,
    },
    /// Two or more operands joined by `&&`.
    And(Vec<Expr>),
    /// Two or more operands joined by `||`.
    Or(Vec<Expr>),
    /// One or more clauses and the final `else` block.
    If {
        clauses: Vec<Clause>,
        otherwise: Block,
    },
    /// A parenthesis group, or an invisible one.
    Group {
        span: Span,
        invisible: bool,
        inner: Box<Expr>,
    },
    Block(Block),
}

impl Expr {
    /// The span of the first token.
    pub(crate) fn span(&self) -> Span {
        match self {
            Self::Literal(_, span) | Self::Group { span, .. } | Self::Block(Block { span, .. }) => {
                *span
            }
            Self::Name(name) => name.span(),
            Self::Not { operators, .. } => operators[0],
            Self::And(operands) | Self::Or(operands) => operands[0].span(),
            Self::If { clauses, .. } => clauses[0].span,
        }
    }

    /// An `If` or a `Block`, within invisible groups only.
    fn leads(&self) -> bool {
        let mut expression = self;
        while let Self::Group {
            invisible: true,
            inner,
            ..
        } = expression
        {
            expression = inner;
        }
        matches!(expression, Self::If { .. } | Self::Block(_))
    }
}

/// `stream` without the invisible groups that enclose all of it.
fn unwrap(mut stream: TokenStream) -> TokenStream {
    loop {
        let mut tokens = stream.clone().into_iter();
        match (tokens.next(), tokens.next()) {
            (Some(TokenTree::Group(group)), None) if group.delimiter() == Delimiter::None => {
                stream = group.stream();
            }
            _ => return stream,
        }
    }
}

fn nested(depth: Depth, span: Span) -> Result<Depth, Refusal> {
    depth.nested().ok_or(Refusal {
        span,
        kind: Kind::Depth,
    })
}

/// One group's tokens, read left to right.
struct Cursor {
    tokens: Vec<TokenTree>,
    next: usize,
    /// Where a missing token is reported.
    end: Span,
}

impl Cursor {
    fn new(stream: TokenStream, end: Span) -> Self {
        Self {
            tokens: stream.into_iter().collect(),
            next: 0,
            end,
        }
    }

    fn group(group: &Group) -> Self {
        Self::new(group.stream(), group.span_close())
    }

    fn peek(&self) -> Option<&TokenTree> {
        self.tokens.get(self.next)
    }

    fn bump(&mut self) {
        self.next = (self.next + 1).min(self.tokens.len());
    }

    fn span(&self) -> Span {
        self.peek().map_or(self.end, TokenTree::span)
    }

    fn refuse(&self, construct: Construct) -> Refusal {
        Refusal {
            span: self.span(),
            kind: Kind::Unsupported(construct),
        }
    }

    fn finish(&self, construct: Construct) -> Result<(), Refusal> {
        match self.peek() {
            Some(_) => Err(self.refuse(construct)),
            None => Ok(()),
        }
    }

    fn word(&self, word: &str) -> bool {
        matches!(self.peek(), Some(TokenTree::Ident(identifier)) if identifier == word)
    }

    fn eat_word(&mut self, word: &str) -> bool {
        let found = self.word(word);
        if found {
            self.bump();
        }
        found
    }

    fn punct(&self, character: char) -> bool {
        matches!(self.peek(), Some(TokenTree::Punct(punct)) if punct.as_char() == character)
    }

    fn eat_punct(&mut self, character: char) -> bool {
        let found = self.punct(character);
        if found {
            self.bump();
        }
        found
    }

    /// `first` with joint spacing, then `second`.
    fn joint(&self, first: char, second: char) -> bool {
        matches!(self.peek(), Some(TokenTree::Punct(punct))
            if punct.as_char() == first && punct.spacing() == Spacing::Joint)
            && matches!(self.tokens.get(self.next + 1), Some(TokenTree::Punct(punct))
                if punct.as_char() == second)
    }

    fn eat_joint(&mut self, first: char, second: char) -> bool {
        let found = self.joint(first, second);
        if found {
            self.bump();
            self.bump();
        }
        found
    }

    fn ident(&mut self, construct: Construct) -> Result<Ident, Refusal> {
        match self.peek() {
            Some(TokenTree::Ident(identifier))
                if RESERVED
                    .binary_search(&identifier.to_string().as_str())
                    .is_err() =>
            {
                let identifier = identifier.clone();
                self.bump();
                Ok(identifier)
            }
            _ => Err(self.refuse(construct)),
        }
    }

    fn any(&mut self, construct: Construct) -> Result<Ident, Refusal> {
        match self.peek() {
            Some(TokenTree::Ident(identifier)) => {
                let identifier = identifier.clone();
                self.bump();
                Ok(identifier)
            }
            _ => Err(self.refuse(construct)),
        }
    }

    fn module(&mut self, construct: Construct) -> Result<Ident, Refusal> {
        if ["crate", "self", "super", "Self"]
            .iter()
            .any(|word| self.word(word))
        {
            self.any(construct)
        } else {
            self.ident(construct)
        }
    }

    /// The next token with enclosing invisible groups removed, if it is a
    /// group of `delimiter`; it is consumed.
    fn hidden(&mut self, delimiter: Delimiter) -> Option<Group> {
        let mut tokens = unwrap(self.peek()?.clone().into()).into_iter();
        match (tokens.next(), tokens.next()) {
            (Some(TokenTree::Group(group)), None) if group.delimiter() == delimiter => {
                self.bump();
                Some(group)
            }
            _ => None,
        }
    }
}

type Segment = fn(&mut Cursor, Construct) -> Result<Ident, Refusal>;

fn path(input: &mut Cursor, construct: Construct, segment: Segment) -> Result<Path, Refusal> {
    let start = input.next;
    let leading = input.eat_joint(':', ':');
    let mut segments = vec![segment(input, construct)?];
    while input.eat_joint(':', ':') {
        segments.push(segment(input, construct)?);
    }
    Ok(Path {
        leading,
        segments,
        tokens: input.tokens[start..input.next].to_vec(),
    })
}

fn attributes(input: &mut Cursor) -> Result<Vec<Attribute>, Refusal> {
    let mut attributes = Vec::new();
    while input.punct('#') {
        let span = input.span();
        input.bump();
        let group = match input.peek() {
            Some(TokenTree::Group(group)) if group.delimiter() == Delimiter::Bracket => {
                group.clone()
            }
            _ => return Err(input.refuse(Construct::Attribute)),
        };
        input.bump();
        let mut meta = Cursor::new(unwrap(group.stream()), group.span_close());
        let path = path(&mut meta, Construct::Attribute, Cursor::any)?;
        if meta.eat_punct('=') {
            let literal = meta.peek().map(|token| unwrap(token.clone().into()));
            let mut literal = literal.into_iter().flatten();
            if !matches!(
                (literal.next(), literal.next()),
                (Some(TokenTree::Literal(_)), None)
            ) {
                return Err(meta.refuse(Construct::Attribute));
            }
            meta.bump();
        } else if matches!(meta.peek(), Some(TokenTree::Group(group))
            if group.delimiter() != Delimiter::None)
        {
            meta.bump();
        }
        meta.finish(Construct::Attribute)?;
        attributes.push(Attribute { span, path });
    }
    Ok(attributes)
}

fn visibility(input: &mut Cursor) -> Result<(), Refusal> {
    match input.peek() {
        Some(TokenTree::Group(group)) if group.delimiter() == Delimiter::None => {
            let mut inner = Cursor::new(unwrap(group.stream()), group.span_close());
            input.bump();
            if inner.peek().is_some() {
                public(&mut inner)?;
            }
            inner.finish(Construct::Visibility)
        }
        _ if input.word("pub") => public(input),
        _ => Ok(()),
    }
}

/// `Pub`. A parenthesis group that restricts nothing is left in place, as a
/// following token that the item refuses.
fn public(input: &mut Cursor) -> Result<(), Refusal> {
    if !input.eat_word("pub") {
        return Err(input.refuse(Construct::Visibility));
    }
    let mut inner = match input.peek() {
        Some(TokenTree::Group(group)) if group.delimiter() == Delimiter::Parenthesis => {
            Cursor::group(group)
        }
        _ => return Ok(()),
    };
    if inner.eat_word("crate") || inner.eat_word("self") || inner.eat_word("super") {
        if inner.peek().is_some() {
            return Ok(());
        }
    } else if inner.eat_word("in") {
        path(&mut inner, Construct::Visibility, Cursor::module)?;
        inner.finish(Construct::Visibility)?;
    } else {
        return Ok(());
    }
    input.bump();
    Ok(())
}

fn parameters(input: &mut Cursor) -> Result<Vec<Parameter>, Refusal> {
    let mut inner = match input.peek() {
        Some(TokenTree::Group(group)) if group.delimiter() == Delimiter::Parenthesis => {
            Cursor::group(group)
        }
        _ => return Err(input.refuse(Construct::Signature)),
    };
    input.bump();
    let mut parameters = Vec::new();
    while inner.peek().is_some() {
        let name = inner
            .ident(Construct::Parameter)
            .map_err(|_| inner.refuse(pattern(&inner)))?;
        if inner.punct('@') {
            return Err(inner.refuse(Construct::Binding));
        }
        // `name::` would begin a path pattern.
        if inner.joint(':', ':') || !inner.eat_punct(':') {
            return Err(inner.refuse(Construct::Parameter));
        }
        let ty = path(&mut inner, Construct::ParameterType, Cursor::ident)?;
        parameters.push(Parameter { name, ty });
        if inner.peek().is_some() && !inner.eat_punct(',') {
            return Err(inner.refuse(Construct::ParameterType));
        }
    }
    Ok(parameters)
}

/// What a parameter that does not begin with a name begins.
fn pattern(input: &Cursor) -> Construct {
    let word = |at: usize, word: &str| matches!(input.tokens.get(at), Some(TokenTree::Ident(found)) if found == word);
    let punct = |at: usize, character: char| matches!(input.tokens.get(at), Some(TokenTree::Punct(found)) if found.as_char() == character);
    let at = input.next;
    if punct(at, '#') {
        Construct::ParameterAttribute
    } else if punct(at, '.') {
        Construct::Qualifier
    } else if word(at, "ref") {
        Construct::Binding
    } else if word(at, "mut") {
        if word(at + 1, "self") {
            Construct::Receiver
        } else {
            Construct::ParameterType
        }
    } else if word(at, "self") {
        Construct::Receiver
    } else if punct(at, '&') {
        // `&'a mut self`, with the lifetime and `mut` optional.
        let after = if punct(at + 1, '\'') { at + 3 } else { at + 1 };
        let after = if word(after, "mut") { after + 1 } else { after };
        if word(after, "self") {
            Construct::Receiver
        } else {
            Construct::Parameter
        }
    } else {
        Construct::Parameter
    }
}

/// `H(C(Tail))`, its tail at `depth`; without one, `missing` is refused.
fn block(input: &mut Cursor, depth: Depth, missing: Construct) -> Result<Block, Refusal> {
    let Some(group) = input.hidden(Delimiter::Brace) else {
        return Err(input.refuse(missing));
    };
    let mut inner = Cursor::group(&group);
    // Tokens after a leading `if` or block are a second statement.
    let tail = tail(&mut inner, depth)
        .and_then(|tail| {
            let after = if tail.leads() {
                Construct::Statement
            } else {
                Construct::Expression
            };
            inner.finish(after).map(|()| tail)
        })
        .map_err(|refusal| statement(refusal, &inner, &group))?;
    Ok(Block {
        span: group.span(),
        tail: Box::new(tail),
    })
}

/// A refusal within a block that holds a statement, or no tail, reported as
/// that, at its `let`, its first `;` or the empty block. A depth refusal stays.
fn statement(refusal: Refusal, block: &Cursor, group: &Group) -> Refusal {
    if refusal.kind == Kind::Depth {
        return refusal;
    }
    let span = match block.tokens.first() {
        None => Some(group.span()),
        Some(TokenTree::Ident(word)) if word == "let" => Some(word.span()),
        _ => block
            .tokens
            .iter()
            .find(|token| matches!(token, TokenTree::Punct(punct) if punct.as_char() == ';'))
            .map(TokenTree::span),
    };
    span.map_or(refusal, |span| Refusal {
        span,
        kind: Kind::Unsupported(Construct::Statement),
    })
}

fn tail(input: &mut Cursor, depth: Depth) -> Result<Expr, Refusal> {
    let first = match input.peek() {
        Some(TokenTree::Ident(word)) if word == "if" => return conditional(input, depth),
        Some(TokenTree::Group(group)) if group.delimiter() == Delimiter::Brace => {
            return atom(input, depth);
        }
        Some(TokenTree::Group(group)) if group.delimiter() == Delimiter::None => {
            let atom = atom(input, depth)?;
            if atom.leads() {
                return Ok(atom);
            }
            atom
        }
        _ => return expression(input, depth),
    };
    chains(input, depth, first)
}

fn expression(input: &mut Cursor, depth: Depth) -> Result<Expr, Refusal> {
    let first = unary(input, depth)?;
    chains(input, depth, first)
}

/// The `&&` and `||` chains that continue from `first`, both as loops.
fn chains(input: &mut Cursor, depth: Depth, first: Expr) -> Result<Expr, Refusal> {
    let mut disjuncts = Vec::new();
    let mut conjuncts = vec![first];
    loop {
        if input.eat_joint('&', '&') {
            conjuncts.push(unary(input, depth)?);
        } else if input.eat_joint('|', '|') {
            disjuncts.push(chain(core::mem::take(&mut conjuncts), Expr::And));
            conjuncts.push(unary(input, depth)?);
        } else {
            // Any other binary operator binds its preceding operand.
            let operand = conjuncts.last().map_or_else(|| input.span(), Expr::span);
            let operator = match input.peek() {
                Some(TokenTree::Punct(punct)) => match punct.as_char() {
                    '+' | '-' | '*' | '/' | '%' | '^' | '<' | '>' | '&' | '|' => {
                        Some(Construct::Operator)
                    }
                    '=' | '!' if input.joint(punct.as_char(), '=') => Some(Construct::Operator),
                    '=' => Some(Construct::Expression),
                    _ => None,
                },
                _ => None,
            };
            if let Some(construct) = operator {
                return Err(Refusal {
                    span: operand,
                    kind: Kind::Unsupported(construct),
                });
            }
            disjuncts.push(chain(conjuncts, Expr::And));
            return Ok(chain(disjuncts, Expr::Or));
        }
    }
}

fn chain(operands: Vec<Expr>, node: fn(Vec<Expr>) -> Expr) -> Expr {
    match <[Expr; 1]>::try_from(operands) {
        Ok([operand]) => operand,
        Err(operands) => node(operands),
    }
}

fn unary(input: &mut Cursor, depth: Depth) -> Result<Expr, Refusal> {
    let mut operators = Vec::new();
    while input.punct('!') {
        operators.push(input.span());
        input.bump();
    }
    let operand = atom(input, depth)?;
    // A call, method, field, index, cast, `?`, range or macro starts at its operand.
    let postfix = match input.peek() {
        Some(TokenTree::Group(group)) => {
            matches!(
                group.delimiter(),
                Delimiter::Parenthesis | Delimiter::Bracket
            )
        }
        Some(TokenTree::Punct(punct)) => match punct.as_char() {
            '.' | '?' => true,
            '!' => !input.joint('!', '='),
            _ => false,
        },
        Some(TokenTree::Ident(word)) => word == "as",
        _ => false,
    };
    if postfix {
        return Err(Refusal {
            span: operand.span(),
            kind: Kind::Unsupported(Construct::Expression),
        });
    }
    Ok(if operators.is_empty() {
        operand
    } else {
        Expr::Not {
            operators,
            operand: Box::new(operand),
        }
    })
}

fn atom(input: &mut Cursor, depth: Depth) -> Result<Expr, Refusal> {
    match input.peek() {
        Some(TokenTree::Ident(word)) if word == "if" => conditional(input, depth),
        Some(TokenTree::Ident(word)) if word == "true" || word == "false" => {
            let literal = Expr::Literal(word == "true", word.span());
            input.bump();
            Ok(literal)
        }
        Some(TokenTree::Ident(word))
            if ["self", "Self", "super", "crate"]
                .iter()
                .any(|path| word == path) =>
        {
            Err(input.refuse(Construct::Name))
        }
        Some(TokenTree::Ident(_)) => {
            let name = input.ident(Construct::Expression)?;
            if input.joint(':', ':') {
                return Err(Refusal {
                    span: name.span(),
                    kind: Kind::Unsupported(Construct::Name),
                });
            }
            Ok(Expr::Name(name))
        }
        Some(TokenTree::Literal(_)) => Err(input.refuse(Construct::Literal)),
        Some(TokenTree::Punct(punct)) if punct.as_char() == '#' => {
            let inner = matches!(input.tokens.get(input.next + 1),
                Some(TokenTree::Punct(bang)) if bang.as_char() == '!');
            Err(input.refuse(if inner {
                Construct::InnerAttribute
            } else {
                Construct::ExpressionAttribute
            }))
        }
        Some(TokenTree::Punct(punct)) if punct.as_char() == '<' || input.joint(':', ':') => {
            Err(input.refuse(Construct::Name))
        }
        Some(TokenTree::Group(group))
            if matches!(group.delimiter(), Delimiter::Parenthesis | Delimiter::None) =>
        {
            let span = group.span();
            let invisible = group.delimiter() == Delimiter::None;
            let mut inner = Cursor::group(group);
            let depth = nested(depth, span)?;
            input.bump();
            let expression = expression(&mut inner, depth)?;
            inner.finish(Construct::Expression)?;
            Ok(Expr::Group {
                span,
                invisible,
                inner: Box::new(expression),
            })
        }
        Some(TokenTree::Group(group)) if group.delimiter() == Delimiter::Brace => {
            let depth = nested(depth, group.span())?;
            block(input, depth, Construct::Block).map(Expr::Block)
        }
        _ => Err(input.refuse(Construct::Expression)),
    }
}

/// `If`, its `else if` clauses as a loop, all one level below the first `if`.
fn conditional(input: &mut Cursor, depth: Depth) -> Result<Expr, Refusal> {
    let inner = nested(depth, input.span())?;
    let mut clauses = Vec::new();
    loop {
        // The `if` that the caller or the previous clause found.
        let span = input.span();
        input.bump();
        let condition = expression(input, inner)?;
        let then = block(input, inner, Construct::Block)?;
        clauses.push(Clause {
            span,
            condition,
            then,
        });
        if !input.eat_word("else") {
            return Err(Refusal {
                span,
                kind: Kind::Unsupported(Construct::Else),
            });
        }
        if !input.word("if") {
            let otherwise = block(input, inner, Construct::ElseBlock)?;
            return Ok(Expr::If { clauses, otherwise });
        }
    }
}

// The refusal messages spell this limit.
const _: () = assert!(MAX_DEPTH == 32);

#[cfg(test)]
mod tests;
