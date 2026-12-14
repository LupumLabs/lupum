//! Admission and lowering of pure, total Boolean Rust functions.

use proc_macro2::{Span, TokenStream};
use syn::{BinOp, Block, Expr, Lit, Result as ParseResult, Stmt, UnOp};

use crate::{
    admission::{Binder, Depth, MAX_INPUTS, Spelling},
    fragment::{self, Function},
};

mod agda;
mod check;
mod core;
mod encoding;
mod program;
pub mod rzk;
pub(crate) mod substitution;
mod term;

pub use agda::{AGDA_MODULES, AgdaModule};
pub use check::{EncodingError, EncodingErrorKind, MAX_ENCODING_BYTES};
pub use encoding::{CheckedBytes, Encoding, Quotation};
pub use program::Program;
pub use term::{ArityError, Term};

use core::Expression;

impl Program {
    /// Admit one complete, unannotated Boolean function.
    ///
    /// Functions are safe, synchronous, monomorphic, optionally `const`, and
    /// take at most eight immutable `::core::primitive::bool` values. Bodies
    /// contain literals, parameters, `!`, `&&`, `||`, and total conditionals.
    /// Only documentation attributes are accepted.
    ///
    /// Parsing: [`Function::parse`], whose native recursion is bounded by
    /// [`MAX_DEPTH`](crate::admission::MAX_DEPTH) levels; no syn runs.
    ///
    /// # Errors
    /// Refuses excessive or unsupported syntax, unsupported signatures, and
    /// unresolved or duplicate binders with source-spanned diagnostics.
    pub fn parse(item: TokenStream) -> ParseResult<Self> {
        Self::admit(&Function::parse(item)?)
    }

    /// Admit a parsed function under the policy of [`Program::parse`].
    ///
    /// # Errors
    /// Refuses excess or duplicate parameters, other attributes than `doc`,
    /// types other than `::core::primitive::bool`, unresolved names, and
    /// expressions nested deeper than 32 levels.
    pub fn admit(function: &Function) -> ParseResult<Self> {
        if let Some(excess) = function.parameters.get(MAX_INPUTS) {
            return Err(syn::Error::new(
                excess.name.span(),
                "at most eight parameters are admitted",
            ));
        }
        let mut parameters: Vec<Binder> = Vec::with_capacity(function.parameters.len());
        for parameter in &function.parameters {
            let binder = Binder::from(&parameter.name);
            if parameters.contains(&binder) {
                return Err(syn::Error::new(
                    parameter.name.span(),
                    "duplicate parameter",
                ));
            }
            parameters.push(binder);
        }
        if let Some(attribute) = function
            .attributes
            .iter()
            .find(|attribute| !attribute.path.is("doc"))
        {
            return Err(syn::Error::new(
                attribute.span,
                "only documentation attributes may accompany an admitted function",
            ));
        }
        // Without type resolution, only the absolute path cannot be shadowed.
        if function.output.primitive("bool") != Some(Spelling::Core) {
            return Err(syn::Error::new(
                function.output.span(),
                "expected ::core::primitive::bool",
            ));
        }
        if let Some(parameter) = function
            .parameters
            .iter()
            .find(|parameter| parameter.ty.primitive("bool") != Some(Spelling::Core))
        {
            return Err(syn::Error::new(
                parameter.name.span(),
                "expected an immutable by-value ::core::primitive::bool parameter",
            ));
        }
        Ok(Self {
            arity: parameters.len(),
            body: Expression::admit(&function.body.tail, &parameters, Depth::ROOT)?,
        })
    }

    /// Admit one expression whose leaves the caller resolves to slots below `arity`.
    ///
    /// `scope` sees every path and call leaf: `Ok(Some(slot))` binds it,
    /// `Ok(None)` leaves it to the ordinary refusal, and `Err` refuses it with
    /// the caller's diagnostic. A slot outside `arity` is refused here, so the
    /// returned scope invariant does not depend on the resolver.
    pub(crate) fn admit_expression(
        expression: &Expr,
        arity: usize,
        scope: &Scope<'_>,
    ) -> ParseResult<Self> {
        let bounded = |leaf: &Expr| match scope(leaf)? {
            Some(slot) if slot >= arity => Err(syn::Error::new_spanned(
                leaf,
                "resolved slot lies outside the expression scope",
            )),
            resolved => Ok(resolved),
        };
        Ok(Self {
            arity,
            body: Expression::parse(expression, &bounded, Depth::ROOT)?,
        })
    }

    /// The constant function of `arity` inputs.
    pub(crate) fn literal(arity: usize, value: bool) -> Self {
        Self {
            arity,
            body: Expression::Literal(value),
        }
    }

    /// The projection of `slot`, when it lies below `arity`.
    pub(crate) fn projection(arity: usize, slot: usize) -> Option<Self> {
        (slot < arity).then_some(Self {
            arity,
            body: Expression::Parameter(slot),
        })
    }
}

/// Leaf resolution for one admitted expression: a slot, no claim, or a refusal.
pub(crate) type Scope<'a> = dyn Fn(&Expr) -> ParseResult<Option<usize>> + 'a;

/// The level below `depth`, or the refusal at `span`.
fn deeper(depth: Depth, span: Span) -> ParseResult<Depth> {
    depth
        .nested()
        .ok_or_else(|| syn::Error::new(span, "Boolean expression exceeds depth 32"))
}

impl Expression {
    // Levels are charged as in syn's nested tree, in its order: one per `!`,
    // per link of a `&&` or `||` chain on its left spine, and per `else if`,
    // and two to an `else` block's tail. Runs and chains are walked in loops,
    // and each case has its own function, so the recursive frame stays small.
    fn admit(
        expression: &fragment::Expr,
        parameters: &[Binder],
        depth: Depth,
    ) -> ParseResult<Self> {
        use fragment::Expr as Node;
        match expression {
            Node::Literal(value, _) => Ok(Self::Literal(*value)),
            Node::Name(name) => Self::name(name, parameters),
            Node::Not { operators, operand } => {
                Self::negation(operators, operand, parameters, depth)
            }
            Node::And(operands) => Self::chain(operands, Self::And, parameters, depth),
            Node::Or(operands) => Self::chain(operands, Self::Or, parameters, depth),
            Node::If { clauses, otherwise } => Self::branch(clauses, otherwise, parameters, depth),
            Node::Group { inner, .. } => Self::child(inner, parameters, depth),
            Node::Block(block) => Self::child(&block.tail, parameters, depth),
        }
    }

    /// `expression` one level below `depth`.
    fn child(
        expression: &fragment::Expr,
        parameters: &[Binder],
        depth: Depth,
    ) -> ParseResult<Self> {
        Self::admit(expression, parameters, deeper(depth, expression.span())?)
    }

    fn name(name: &proc_macro2::Ident, parameters: &[Binder]) -> ParseResult<Self> {
        let binder = Binder::from(name);
        parameters
            .iter()
            .position(|parameter| *parameter == binder)
            .map(Self::Parameter)
            .ok_or_else(|| syn::Error::new(name.span(), "expected a function parameter"))
    }

    fn negation(
        operators: &[Span],
        operand: &fragment::Expr,
        parameters: &[Binder],
        depth: Depth,
    ) -> ParseResult<Self> {
        let mut level = depth;
        for &operator in &operators[1..] {
            level = deeper(level, operator)?;
        }
        let mut node = Self::child(operand, parameters, level)?;
        for _ in operators {
            node = Self::Not(Box::new(node));
        }
        Ok(node)
    }

    fn chain(
        operands: &[fragment::Expr],
        constructor: fn(Box<Self>, Box<Self>) -> Self,
        parameters: &[Binder],
        depth: Depth,
    ) -> ParseResult<Self> {
        // `levels[j]` is the depth of the link that joins all but the last `j` operands.
        let links = operands.len() - 1;
        let mut levels = Vec::with_capacity(links);
        let mut level = depth;
        levels.push(level);
        for _ in 1..links {
            level = deeper(level, operands[0].span())?;
            levels.push(level);
        }
        let mut node = Self::child(&operands[0], parameters, level)?;
        for (index, operand) in operands.iter().enumerate().skip(1) {
            let right = Self::child(operand, parameters, levels[links - index])?;
            node = constructor(Box::new(node), Box::new(right));
        }
        Ok(node)
    }

    fn branch(
        clauses: &[fragment::Clause],
        otherwise: &fragment::Block,
        parameters: &[Binder],
        depth: Depth,
    ) -> ParseResult<Self> {
        let mut level = depth;
        let mut branches = Vec::with_capacity(clauses.len());
        for (index, clause) in clauses.iter().enumerate() {
            if index > 0 {
                level = deeper(level, clause.span)?;
            }
            let condition = Self::child(&clause.condition, parameters, level)?;
            branches.push((
                condition,
                Self::child(&clause.then.tail, parameters, level)?,
            ));
        }
        let mut node = Self::child(&otherwise.tail, parameters, deeper(level, otherwise.span)?)?;
        for (condition, then) in branches.into_iter().rev() {
            node = Self::If(Box::new(condition), Box::new(then), Box::new(node));
        }
        Ok(node)
    }

    fn tail(block: &Block) -> ParseResult<&Expr> {
        match block.stmts.as_slice() {
            [Stmt::Expr(expression, None)] => Ok(expression),
            _ => Err(syn::Error::new_spanned(
                block,
                "expected one Boolean tail expression without statements",
            )),
        }
    }

    // The function body's tail is the root; each subexpression and nested block tail is one level deeper.
    fn parse(expression: &Expr, scope: &Scope<'_>, depth: Depth) -> ParseResult<Self> {
        let parse = |child: &Expr| {
            let depth = depth.nested().ok_or_else(|| {
                syn::Error::new_spanned(child, "Boolean expression exceeds depth 32")
            })?;
            Self::parse(child, scope, depth)
        };
        let (attributes, node) = match expression {
            Expr::Lit(value) => match &value.lit {
                Lit::Bool(value_bool) => (&value.attrs, Self::Literal(value_bool.value)),
                _ => return Err(syn::Error::new_spanned(value, "expected a Boolean literal")),
            },
            Expr::Path(value) => {
                let Some(index) = scope(expression)? else {
                    return Err(syn::Error::new_spanned(
                        value,
                        "expected a function parameter",
                    ));
                };
                (&value.attrs, Self::Parameter(index))
            }
            // Fragment intrinsics use call syntax; a plain function claims none.
            Expr::Call(syn::ExprCall { attrs, .. })
            | Expr::MethodCall(syn::ExprMethodCall { attrs, .. }) => {
                let Some(index) = scope(expression)? else {
                    return Err(syn::Error::new_spanned(
                        expression,
                        "unsupported Boolean expression",
                    ));
                };
                (attrs, Self::Parameter(index))
            }
            Expr::Unary(value) if matches!(value.op, UnOp::Not(_)) => {
                (&value.attrs, Self::Not(Box::new(parse(&value.expr)?)))
            }
            Expr::Binary(value) => {
                let constructor: fn(Box<Self>, Box<Self>) -> Self = match value.op {
                    BinOp::And(_) => Self::And,
                    BinOp::Or(_) => Self::Or,
                    _ => {
                        return Err(syn::Error::new_spanned(
                            value,
                            "only && and || are admitted",
                        ));
                    }
                };
                (
                    &value.attrs,
                    constructor(
                        Box::new(parse(&value.left)?),
                        Box::new(parse(&value.right)?),
                    ),
                )
            }
            Expr::If(value) => {
                let Some((_, otherwise)) = &value.else_branch else {
                    return Err(syn::Error::new_spanned(value, "Boolean if requires else"));
                };
                (
                    &value.attrs,
                    Self::If(
                        Box::new(parse(&value.cond)?),
                        Box::new(parse(Self::tail(&value.then_branch)?)?),
                        Box::new(parse(otherwise)?),
                    ),
                )
            }
            Expr::Paren(value) if value.attrs.is_empty() => return parse(&value.expr),
            Expr::Group(value) if value.attrs.is_empty() => return parse(&value.expr),
            Expr::Block(value) if value.attrs.is_empty() && value.label.is_none() => {
                return parse(Self::tail(&value.block)?);
            }
            _ => {
                return Err(syn::Error::new_spanned(
                    expression,
                    "unsupported Boolean expression",
                ));
            }
        };
        if !attributes.is_empty() {
            return Err(syn::Error::new_spanned(
                expression,
                "expression attributes are not admitted",
            ));
        }
        Ok(node)
    }
}

#[cfg(test)]
impl Term {
    // `Program` admission cannot produce these scopes; fragment guards still refuse them.
    pub(crate) fn closed(arity: usize) -> Self {
        Self {
            arity,
            body: core::Term::Literal(true),
        }
    }
}
