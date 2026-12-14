//! Concrete syntax for finite owned sequences.
//!
//! One Rust function names the exclusive owner and the immutable Boolean
//! inputs, threads that owner through `let` invocations and returns the final
//! owner. The function is syntax for this crate, never compiled as Rust.
//!
//! ```
//! use vav::{owned::Operation, surface::Sequence};
//!
//! let sequence = Sequence::parse(quote::quote! {
//!     fn run(input: ::vav::owned::Owner, a: ::core::primitive::bool) -> ::vav::owned::Owner {
//!         let x = input.append(a);
//!         let y = x.append(x.cursor_is_odd() && a);
//!         let z = y.refuse_after_append({
//!             let label = y.cursor_is_odd() || a;
//!             match [if is_first() { label } else { a }; if label { 3 } else { 0 }] {
//!                 [] => false,
//!                 [first, .., last] => first && !last,
//!             }
//!         });
//!         z
//!     }
//! })?;
//! assert_eq!(sequence.bound(2).map(|owner| owner.as_str()), Some("z"));
//! let source = sequence.admit(3)?.capture(vec![true])?;
//! assert_eq!(source.first(), (Operation::Append, true));
//! // `y` consumes `x`, so it observes the cursor that `x` returned.
//! let tail = source.tail(0).ok_or("the tail that binds y")?;
//! assert!(tail.select(&(), true) && !tail.select(&(), false));
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```
//!
//! Elaboration resolves every name and builds an unadmitted
//! [`sequence::Source`] through the existing checked constructors only, so the
//! result carries exactly their invariants. The lexical rules are the
//! fragment's: an owner is consumed once, by the next invocation; a tail
//! observes only the return it consumes; the readout is observed by the record
//! label alone; a consumer reads only the two endpoint entries.
//!
//! The second rule is a scope policy: each returning invocation appends one
//! bit, so an earlier owner's parity is the consumed owner's, negated once per
//! intervening statement, and naming it would add no program.
//!
//! A tail argument is a Boolean expression over the readout and the inputs,
//! or a record `match`. The first form denotes the one-entry record whose
//! label and entry are that expression. An entry may test its position with
//! `is_first()` and `is_last()` under `!`, `&&`, `||` and `if`.

use core::fmt;

use proc_macro2::{Span, TokenStream};
use syn::{
    BinOp, Block, Expr, ExprCall, ExprLit, ExprMatch, Lit, Local, Pat, Result, ReturnType, Stmt,
    Type, UnOp, spanned::Spanned,
};

use crate::{
    admission::{self, Binder, Depth, Signature, Spelling},
    assignment::{self, Lengths},
    boolean,
    owned::{
        Operation, Pure,
        sequence::{self, First, Source, Tail},
    },
    record::{self, continuation::Continuation},
    syntax::BoundedFunction,
};

mod named;
use named::PhaseNames;
pub use named::{
    JoinError, JoinFailure, Joined, JoinedCaptureFailure, JoinedCaptured, JoinedNames,
    NamedAdmissionFailure, NamedSequence, Phase, Stage,
};

/// The readout intrinsic: parity of the consumed owner's returned cursor.
const READOUT: &str = "cursor_is_odd";
/// Entry intrinsics testing the first and last positions of the record.
const POSITIONS: [&str; 2] = ["is_first", "is_last"];

/// An elaborated sequence: unadmitted source syntax with its resolved names.
///
/// The source is what the elaborator resolved the text to; its agreement with
/// the stated meaning is tested by two property suites, not proved.
pub struct Sequence {
    source: Source,
    phase: PhaseNames,
    inputs: Vec<Binder>,
}

impl Sequence {
    /// Elaborate one complete function in the sequence syntax.
    ///
    /// The first parameter is the exclusive `::vav::owned::Owner`; up to seven
    /// immutable `::core::primitive::bool` inputs follow, and the function
    /// returns `::vav::owned::Owner`. Each statement is
    /// `let next = current.operation(argument);` with `append`,
    /// `refuse_after_append` or `fault_after_append`. The first argument is a
    /// Boolean literal or input. The tail expression is the final owner.
    ///
    /// Parsing: syn recurses on the caller's stack, which must provide
    /// [`PARSER_STACK_BYTES`](crate::syntax::PARSER_STACK_BYTES). Stack
    /// exhaustion aborts the process instead of returning an error.
    ///
    /// # Errors
    /// Refuses excessive syntax, unsupported shapes, unresolved, stale or
    /// rebound names, and every component the checked constructors refuse,
    /// with source-spanned diagnostics.
    pub fn parse(item: TokenStream) -> Result<Self> {
        let function = BoundedFunction::new(item)?.parse()?;
        let signature = Signature::admit(&function.sig)?;
        if function
            .attrs
            .iter()
            .any(|attribute| !attribute.path().is_ident("doc"))
        {
            return Err(syn::Error::new_spanned(
                &function,
                "only documentation attributes may accompany an admitted function",
            ));
        }
        match &function.sig.output {
            ReturnType::Type(_, output) if owner_type(output) => {}
            _ => {
                return Err(syn::Error::new_spanned(
                    &function.sig,
                    "expected the return type ::vav::owned::Owner",
                ));
            }
        }
        let mut parameters = signature.parameters().iter();
        let input = match parameters.next() {
            Some(parameter)
                if parameter.binding().mutability.is_none() && owner_type(parameter.ty()) =>
            {
                parameter.binder().clone()
            }
            _ => {
                return Err(syn::Error::new_spanned(
                    &function.sig.inputs,
                    "the first parameter is the exclusive, immutable ::vav::owned::Owner",
                ));
            }
        };
        let mut inputs = Vec::with_capacity(admission::MAX_INPUTS - 1);
        for parameter in parameters {
            if parameter.binding().mutability.is_some()
                || admission::boolean(parameter.ty()) != Some(Spelling::Core)
            {
                return Err(syn::Error::new_spanned(
                    parameter.argument(),
                    "expected an immutable by-value ::core::primitive::bool parameter",
                ));
            }
            inputs.push(parameter.binder().clone());
        }
        let mut names = Names {
            inputs,
            owners: vec![input],
        };

        let statements = &function.block.stmts;
        let count = statements
            .iter()
            .take_while(|statement| matches!(statement, Stmt::Local(_)))
            .count();
        let (invocations, rest) = statements.split_at(count);
        let mut first = None;
        let mut tails = Vec::with_capacity(count.saturating_sub(1));
        for statement in invocations {
            let invocation = Invocation::parse(statement, &names)?;
            if first.is_none() {
                first = Some(First {
                    operation: invocation.operation,
                    argument: first_argument(invocation.argument, &names)?,
                });
            } else {
                tails.push(tail(invocation.operation, invocation.argument, &names)?);
            }
            names.owners.push(invocation.binder);
        }
        let returned = match rest {
            [] if first.is_none() => {
                return Err(syn::Error::new_spanned(
                    &function.block,
                    "expected invocations followed by the final owner",
                ));
            }
            [] => None,
            [Stmt::Expr(expression, None)] => Some(expression),
            [statement, ..] => return Err(Invocation::shape(statement)),
        };
        let Some(first) = first else {
            return Err(syn::Error::new_spanned(
                &function.block,
                "a sequence has at least one invocation",
            ));
        };
        if returned
            .and_then(|expression| plain(peel(expression)))
            .as_ref()
            != Some(names.current())
        {
            let span = returned.map_or_else(|| function.block.span(), Spanned::span);
            return Err(syn::Error::new(
                span,
                format!(
                    "the sequence returns its final owner `{}`",
                    names.current().as_str()
                ),
            ));
        }
        // The signature admits eight inputs, one of them the owner.
        let parameters = u8::try_from(names.inputs.len()).map_err(|_| {
            syn::Error::new_spanned(&function.sig.inputs, "at most seven Boolean inputs")
        })?;
        Ok(Self {
            source: Source {
                parameters,
                first,
                tails,
            },
            phase: PhaseNames {
                function: Binder::from(&function.sig.ident),
                owners: names.owners,
            },
            inputs: names.inputs,
        })
    }

    /// The elaborated source, in statement order.
    pub fn source(&self) -> &Source {
        &self.source
    }

    /// The exclusive input owner's name.
    pub fn input(&self) -> &Binder {
        &self.phase.owners[0]
    }

    /// The owner bound by the zero-based invocation, when it exists.
    pub fn bound(&self, invocation: usize) -> Option<&Binder> {
        self.phase.owners.get(invocation.checked_add(1)?)
    }

    /// The Boolean inputs, in capture order.
    pub fn inputs(&self) -> &[Binder] {
        &self.inputs
    }

    /// Release the source without its names.
    pub fn into_source(self) -> Source {
        self.source
    }

    /// Admit the source under the caller's invocation bound.
    ///
    /// # Errors
    /// Returns [`sequence::Program::admit`]'s refusal with the complete source.
    pub fn admit(
        self,
        max_invocations: usize,
    ) -> core::result::Result<sequence::Program, sequence::AdmissionFailure> {
        sequence::Program::admit(self.source, max_invocations)
    }
}

impl fmt::Debug for Sequence {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Sequence")
            .field("function", &self.phase.function)
            .field("owners", &self.phase.owners)
            .field("inputs", &self.inputs)
            .finish_non_exhaustive()
    }
}

/// Names visible to one statement: the inputs and every owner bound so far.
struct Names {
    inputs: Vec<Binder>,
    owners: Vec<Binder>,
}

impl Names {
    /// The only live owner: the input, or the latest invocation's return.
    fn current(&self) -> &Binder {
        // `owners` starts with the input and only grows.
        &self.owners[self.owners.len() - 1]
    }

    fn input(&self, name: &Binder) -> Option<usize> {
        self.inputs.iter().position(|input| input == name)
    }

    fn owner(&self, name: &Binder) -> bool {
        self.owners.contains(name)
    }

    /// Invocations between the return an earlier owner names and the live one.
    fn distance(&self, name: &Binder) -> Option<usize> {
        let index = self.owners.iter().position(|owner| owner == name)?;
        Some(self.owners.len() - 1 - index)
    }

    /// Refuse a new binder that would shadow a visible name.
    fn fresh(&self, name: &Binder, also: &[&Binder], span: Span) -> Result<()> {
        if self.owner(name) || self.input(name).is_some() || also.contains(&name) {
            return Err(syn::Error::new(
                span,
                format!("`{}` is already bound in this scope", name.as_str()),
            ));
        }
        Ok(())
    }

    /// The refusal for a name that is no Boolean value here.
    fn unavailable(&self, name: &Binder, span: Span) -> syn::Error {
        let reason = if self.owner(name) {
            format!(
                "owner `{}` is not a Boolean value; the consuming tail observes it with `.{READOUT}()`",
                name.as_str()
            )
        } else {
            format!("`{}` is not in scope", name.as_str())
        };
        syn::Error::new(span, reason)
    }
}

/// One `let next = current.operation(argument);` statement.
struct Invocation<'a> {
    binder: Binder,
    operation: Operation,
    argument: &'a Expr,
}

impl<'a> Invocation<'a> {
    fn shape(statement: &Stmt) -> syn::Error {
        syn::Error::new_spanned(
            statement,
            "expected `let owner = owner.operation(argument);`",
        )
    }

    fn parse(statement: &'a Stmt, names: &Names) -> Result<Self> {
        let shape = || Self::shape(statement);
        let Stmt::Local(local) = statement else {
            return Err(shape());
        };
        let binder = bound(local)?;
        names.fresh(&binder, &[], local.pat.span())?;
        let call = match local.init.as_ref() {
            Some(init) if init.diverge.is_none() => match &*init.expr {
                Expr::MethodCall(call) if call.attrs.is_empty() && call.turbofish.is_none() => call,
                _ => return Err(shape()),
            },
            _ => return Err(shape()),
        };
        let receiver = plain(&call.receiver).ok_or_else(shape)?;
        if &receiver != names.current() {
            let reason = if names.owner(&receiver) {
                format!(
                    "owner `{}` was consumed by an earlier invocation; the live owner is `{}`",
                    receiver.as_str(),
                    names.current().as_str()
                )
            } else {
                format!(
                    "`{}` is not an owner; the live owner is `{}`",
                    receiver.as_str(),
                    names.current().as_str()
                )
            };
            return Err(syn::Error::new_spanned(&call.receiver, reason));
        }
        let operation = if call.method == "append" {
            Operation::Append
        } else if call.method == "refuse_after_append" {
            Operation::RefuseAfterAppend
        } else if call.method == "fault_after_append" {
            Operation::FaultAfterAppend
        } else {
            return Err(syn::Error::new_spanned(
                &call.method,
                "expected append, refuse_after_append or fault_after_append",
            ));
        };
        let mut arguments = call.args.iter();
        let (Some(argument), None) = (arguments.next(), arguments.next()) else {
            return Err(syn::Error::new_spanned(
                &call.args,
                "an operation takes exactly one Boolean argument",
            ));
        };
        Ok(Self {
            binder,
            operation,
            argument,
        })
    }
}

/// The plain immutable binder of a `let`, without a type or attributes.
fn bound(local: &Local) -> Result<Binder> {
    if !local.attrs.is_empty() {
        return Err(syn::Error::new_spanned(
            local,
            "statement attributes are not admitted",
        ));
    }
    named(&local.pat)?
        .ok_or_else(|| syn::Error::new_spanned(&local.pat, "expected a plain immutable binder"))
}

/// A plain immutable binder, or `None` for the wildcard.
fn named(pattern: &Pat) -> Result<Option<Binder>> {
    match pattern {
        Pat::Wild(wild) if wild.attrs.is_empty() => Ok(None),
        Pat::Ident(binding)
            if binding.attrs.is_empty()
                && binding.by_ref.is_none()
                && binding.mutability.is_none()
                && binding.subpat.is_none() =>
        {
            Ok(Some(Binder::from(&binding.ident)))
        }
        _ => Err(syn::Error::new_spanned(
            pattern,
            "expected a plain immutable binder",
        )),
    }
}

/// Recognize exactly `::vav::owned::Owner`, which no local type can shadow.
fn owner_type(ty: &Type) -> bool {
    let Type::Path(path) = ty else { return false };
    let segments = &path.path.segments;
    path.qself.is_none()
        && path.path.leading_colon.is_some()
        && segments.len() == 3
        && segments.iter().all(|segment| segment.arguments.is_none())
        && segments[0].ident == "vav"
        && segments[1].ident == "owned"
        && segments[2].ident == "Owner"
}

/// The identity of a bare, unqualified, unattributed name.
fn plain(expression: &Expr) -> Option<Binder> {
    match expression {
        Expr::Path(value) if value.attrs.is_empty() && value.qself.is_none() => {
            value.path.get_ident().map(Binder::from)
        }
        _ => None,
    }
}

/// Remove unattributed parentheses and invisible groups.
fn peel(mut expression: &Expr) -> &Expr {
    loop {
        expression = match expression {
            Expr::Paren(value) if value.attrs.is_empty() => &value.expr,
            Expr::Group(value) if value.attrs.is_empty() => &value.expr,
            _ => return expression,
        };
    }
}

/// The single tail expression of a statement-free block.
fn tail_expression(block: &Block) -> Result<&Expr> {
    match block.stmts.as_slice() {
        [Stmt::Expr(expression, None)] => Ok(expression),
        _ => Err(syn::Error::new_spanned(
            block,
            "expected one tail expression without statements",
        )),
    }
}

/// The first argument precedes every return, so it is Cartesian.
fn first_argument(argument: &Expr, names: &Names) -> Result<Pure> {
    let argument = peel(argument);
    match argument {
        Expr::Lit(ExprLit {
            attrs,
            lit: Lit::Bool(value),
        }) if attrs.is_empty() => return Ok(Pure::Constant(value.value)),
        _ => {}
    }
    let index = plain(argument)
        .and_then(|name| names.input(&name))
        .and_then(|index| u8::try_from(index).ok());
    match index {
        Some(index) => Ok(Pure::Parameter(index)),
        None => Err(syn::Error::new_spanned(
            argument,
            "the first argument is a Boolean literal or input; no return exists to observe",
        )),
    }
}

/// Elaborate one tail from its Boolean or record argument.
fn tail(operation: Operation, argument: &Expr, names: &Names) -> Result<Tail> {
    // Slot zero is the readout in the condition and the label in the entry.
    let arity = names.inputs.len() + 1;
    let mut argument = peel(argument);
    let (template, consumer) = loop {
        match argument {
            Expr::Match(matched) if matched.attrs.is_empty() => {
                break record(None, matched, arity, names)?;
            }
            Expr::Block(block) if block.attrs.is_empty() && block.label.is_none() => {
                match block.block.stmts.as_slice() {
                    [Stmt::Expr(inner, None)] => argument = peel(inner),
                    [Stmt::Local(label), Stmt::Expr(inner, None)] => {
                        let Expr::Match(matched) = peel(inner) else {
                            return Err(syn::Error::new_spanned(
                                inner,
                                "a labeled block ends in a record match",
                            ));
                        };
                        if !matched.attrs.is_empty() {
                            return Err(attributes(inner));
                        }
                        break record(Some(label), matched, arity, names)?;
                    }
                    _ => {
                        return Err(syn::Error::new_spanned(
                            block,
                            "expected a Boolean argument, a record match, or a label and a record match",
                        ));
                    }
                }
            }
            _ => break direct(argument, arity, names)?,
        }
    };
    Ok(Tail::new(operation, template, consumer))
}

/// A Boolean argument is the one-entry record whose label and entry are itself.
fn direct(argument: &Expr, arity: usize, names: &Names) -> Result<(record::Program, Continuation)> {
    let span = argument.span();
    let condition = boolean::Program::admit_expression(argument, arity, &condition_scope(names))?;
    direct_record(&condition, span)
}

fn direct_record(
    condition: &boolean::Program,
    span: Span,
) -> Result<(record::Program, Continuation)> {
    let assignment = assignment::Quotation::new(
        quote(condition, span)?,
        Lengths {
            when_false: 1,
            when_true: 1,
        },
    )
    .map_err(|error| syn::Error::new(span, error))?;
    let label = boolean::Program::projection(condition.arity(), 0)
        .ok_or_else(|| syn::Error::new(span, "a tail scope has a label slot"))?;
    let entry = record::Body::value(label).map_err(|error| refused(span, error))?;
    let template = record::Program::new(assignment, entry).map_err(|error| refused(span, error))?;
    let first = boolean::Program::projection(2, 0)
        .ok_or_else(|| syn::Error::new(span, "a consumer has a first entry slot"))?;
    let consumer = Continuation::new(false, quote(&first, span)?)
        .map_err(|error| syn::Error::new(span, error))?;
    Ok((template, consumer))
}

/// `match [entry; length] { [] => empty, [first, .., last] => body }`.
fn record(
    label: Option<&Local>,
    matched: &ExprMatch,
    arity: usize,
    names: &Names,
) -> Result<(record::Program, Continuation)> {
    let label = match label {
        Some(local) => {
            let binder = bound(local)?;
            names.fresh(&binder, &[], local.pat.span())?;
            let condition = match local.init.as_ref() {
                Some(init) if init.diverge.is_none() => &*init.expr,
                _ => {
                    return Err(syn::Error::new_spanned(
                        local,
                        "expected `let label = condition;`",
                    ));
                }
            };
            Some((binder, condition))
        }
        None => None,
    };
    let scrutinee = peel(&matched.expr);
    let Expr::Repeat(repeat) = scrutinee else {
        return Err(syn::Error::new_spanned(
            scrutinee,
            "expected the record `[entry; length]`",
        ));
    };
    if !repeat.attrs.is_empty() {
        return Err(attributes(scrutinee));
    }

    let length = Length::parse(peel(&repeat.len))?;
    let condition = match (&label, length.condition) {
        (Some((binder, condition)), Some(branch)) => {
            if plain(peel(branch)).as_ref() != Some(binder) {
                return Err(syn::Error::new_spanned(
                    branch,
                    format!(
                        "the record length branches on its label `{}`",
                        binder.as_str()
                    ),
                ));
            }
            Some(*condition)
        }
        (Some((_, condition)), None) => Some(*condition),
        (None, branch) => branch,
    };
    let (program, span) = match condition {
        Some(condition) => (
            boolean::Program::admit_expression(condition, arity, &condition_scope(names))?,
            condition.span(),
        ),
        // A constant length without a label observes nothing.
        None => (boolean::Program::literal(arity, false), repeat.len.span()),
    };
    let assignment = assignment::Quotation::new(quote(&program, span)?, length.lengths)
        .map_err(|error| syn::Error::new(span, error))?;

    let binder = label.as_ref().map(|(binder, _)| binder);
    let body = entry(
        &repeat.expr,
        arity,
        &entry_scope(names, binder),
        Depth::ROOT,
    )?;
    let template = record::Program::new(assignment, body)
        .map_err(|error| refused(repeat.expr.span(), error))?;
    Ok((template, consumer(matched, names, binder)?))
}

/// A literal length, or two literal lengths selected by the label.
struct Length<'a> {
    condition: Option<&'a Expr>,
    lengths: Lengths,
}

impl<'a> Length<'a> {
    fn parse(expression: &'a Expr) -> Result<Self> {
        let shape = || {
            syn::Error::new_spanned(
                expression,
                "expected a length literal or `if label { n } else { m }`",
            )
        };
        if let Some(length) = literal_length(expression)? {
            return Ok(Self {
                condition: None,
                lengths: Lengths {
                    when_false: length,
                    when_true: length,
                },
            });
        }
        let Expr::If(branch) = expression else {
            return Err(shape());
        };
        if !branch.attrs.is_empty() {
            return Err(attributes(expression));
        }
        let Some((_, otherwise)) = &branch.else_branch else {
            return Err(shape());
        };
        let Expr::Block(otherwise) = peel(otherwise) else {
            return Err(shape());
        };
        let when_true = literal_length(peel(tail_expression(&branch.then_branch)?))?;
        let when_false = literal_length(peel(tail_expression(&otherwise.block)?))?;
        let (Some(when_true), Some(when_false)) = (when_true, when_false) else {
            return Err(shape());
        };
        Ok(Self {
            condition: Some(&branch.cond),
            lengths: Lengths {
                when_false,
                when_true,
            },
        })
    }
}

/// An unsuffixed or `usize` integer literal that fits the machine length.
fn literal_length(expression: &Expr) -> Result<Option<usize>> {
    match expression {
        Expr::Lit(ExprLit {
            attrs,
            lit: Lit::Int(value),
        }) if attrs.is_empty() && matches!(value.suffix(), "" | "usize") => {
            value.base10_parse().map(Some)
        }
        _ => Ok(None),
    }
}

/// Elaborate an entry: Boolean leaves stay whole; position tests split the tree.
fn entry(
    expression: &Expr,
    arity: usize,
    scope: &boolean::Scope<'_>,
    depth: Depth,
) -> Result<record::Body> {
    let mut expression = peel(expression);
    while let Expr::Block(block) = expression {
        if !block.attrs.is_empty() || block.label.is_some() {
            break;
        }
        expression = peel(tail_expression(&block.block)?);
    }
    let span = expression.span();
    let built = |body: core::result::Result<record::Body, record::Error>| {
        body.map_err(|error| refused(span, error))
    };
    if !positional(expression) {
        return built(record::Body::value(boolean::Program::admit_expression(
            expression, arity, scope,
        )?));
    }
    let nested = |child: &Expr| {
        let depth = depth
            .nested()
            .ok_or_else(|| syn::Error::new_spanned(child, "record entry exceeds depth 32"))?;
        entry(child, arity, scope, depth)
    };
    let constant = |value| built(record::Body::value(boolean::Program::literal(arity, value)));
    // The operators split exactly as the Boolean lowering does.
    let (attrs, body) = match expression {
        Expr::Call(call) => match position(call) {
            Some(true) => (&call.attrs, record::Body::first(arity)),
            Some(false) => (&call.attrs, record::Body::last(arity)),
            None => return Err(syn::Error::new_spanned(call, "unsupported record entry")),
        },
        Expr::If(value) => {
            let Some((_, otherwise)) = &value.else_branch else {
                return Err(syn::Error::new_spanned(value, "Boolean if requires else"));
            };
            (
                &value.attrs,
                record::Body::branch(
                    nested(&value.cond)?,
                    nested(tail_expression(&value.then_branch)?)?,
                    nested(otherwise)?,
                ),
            )
        }
        Expr::Unary(value) if matches!(value.op, UnOp::Not(_)) => (
            &value.attrs,
            record::Body::branch(nested(&value.expr)?, constant(false)?, constant(true)?),
        ),
        Expr::Binary(value) if matches!(value.op, BinOp::And(_)) => (
            &value.attrs,
            record::Body::branch(
                nested(&value.left)?,
                nested(&value.right)?,
                constant(false)?,
            ),
        ),
        Expr::Binary(value) if matches!(value.op, BinOp::Or(_)) => (
            &value.attrs,
            record::Body::branch(nested(&value.left)?, constant(true)?, nested(&value.right)?),
        ),
        _ => {
            return Err(syn::Error::new_spanned(
                expression,
                "unsupported record entry",
            ));
        }
    };
    if !attrs.is_empty() {
        return Err(attributes(expression));
    }
    built(body)
}

/// `Some(true)` for `is_first()`, `Some(false)` for `is_last()`.
fn position(call: &ExprCall) -> Option<bool> {
    if !call.args.is_empty() {
        return None;
    }
    let Expr::Path(function) = &*call.func else {
        return None;
    };
    if !function.attrs.is_empty() || function.qself.is_some() {
        return None;
    }
    let name = function.path.get_ident()?;
    if name == POSITIONS[0] {
        Some(true)
    } else if name == POSITIONS[1] {
        Some(false)
    } else {
        None
    }
}

/// Whether a position test occurs under the admitted Boolean operators.
fn positional(expression: &Expr) -> bool {
    let block = |block: &Block| match block.stmts.as_slice() {
        [Stmt::Expr(expression, None)] => positional(expression),
        _ => false,
    };
    match expression {
        Expr::Call(call) => position(call).is_some(),
        Expr::Unary(value) => positional(&value.expr),
        Expr::Binary(value) => positional(&value.left) || positional(&value.right),
        Expr::If(value) => {
            positional(&value.cond)
                || block(&value.then_branch)
                || value
                    .else_branch
                    .as_ref()
                    .is_some_and(|(_, otherwise)| positional(otherwise))
        }
        Expr::Paren(value) => positional(&value.expr),
        Expr::Group(value) => positional(&value.expr),
        Expr::Block(value) => block(&value.block),
        _ => false,
    }
}

/// The two arms of a record match, in either order.
fn consumer(matched: &ExprMatch, names: &Names, label: Option<&Binder>) -> Result<Continuation> {
    let shape = || {
        syn::Error::new_spanned(
            matched,
            "expected the arms `[] => literal` and `[first, .., last] => body`",
        )
    };
    let mut empty = None;
    let mut nonempty = None;
    for arm in &matched.arms {
        if !arm.attrs.is_empty() || arm.guard.is_some() {
            return Err(syn::Error::new_spanned(
                arm,
                "arm attributes and guards are not admitted",
            ));
        }
        let Pat::Slice(slice) = &arm.pat else {
            return Err(shape());
        };
        if !slice.attrs.is_empty() {
            return Err(shape());
        }
        let elements: Vec<&Pat> = slice.elems.iter().collect();
        match elements.as_slice() {
            [] if empty.is_none() => {
                let Expr::Lit(ExprLit {
                    attrs,
                    lit: Lit::Bool(value),
                }) = peel(&arm.body)
                else {
                    return Err(syn::Error::new_spanned(
                        &arm.body,
                        "the empty case is a Boolean literal",
                    ));
                };
                if !attrs.is_empty() {
                    return Err(attributes(&arm.body));
                }
                empty = Some(value.value);
            }
            [first, Pat::Rest(rest), last] if nonempty.is_none() && rest.attrs.is_empty() => {
                let first_name = named(first)?;
                let last_name = named(last)?;
                let visible: Vec<&Binder> = label.into_iter().collect();
                if let Some(name) = &first_name {
                    names.fresh(name, &visible, first.span())?;
                }
                if let Some(name) = &last_name {
                    let mut visible = visible.clone();
                    visible.extend(first_name.as_ref());
                    names.fresh(name, &visible, last.span())?;
                }
                let scope = |leaf: &Expr| {
                    let Some(name) = plain(leaf) else {
                        // Readouts and position tests are not entries either.
                        return Err(syn::Error::new_spanned(
                            leaf,
                            "a consumer reads only its two entries",
                        ));
                    };
                    if first_name.as_ref() == Some(&name) {
                        Ok(Some(0))
                    } else if last_name.as_ref() == Some(&name) {
                        Ok(Some(1))
                    } else if names.input(&name).is_some() || label == Some(&name) {
                        Err(syn::Error::new_spanned(
                            leaf,
                            format!(
                                "a consumer reads only its two entries; use `{}` in the entry",
                                name.as_str()
                            ),
                        ))
                    } else if names.owner(&name) {
                        Err(syn::Error::new_spanned(
                            leaf,
                            "a consumer reads only its two entries",
                        ))
                    } else {
                        Err(names.unavailable(&name, leaf.span()))
                    }
                };
                let body = boolean::Program::admit_expression(&arm.body, 2, &scope)?;
                nonempty = Some((body, arm.body.span()));
            }
            _ => return Err(shape()),
        }
    }
    let (Some(empty), Some((body, span))) = (empty, nonempty) else {
        return Err(shape());
    };
    Continuation::new(empty, quote(&body, span)?).map_err(|error| syn::Error::new(span, error))
}

/// Condition leaves: the consumed owner's readout at slot zero, then the inputs.
fn condition_scope(names: &Names) -> impl Fn(&Expr) -> Result<Option<usize>> + '_ {
    move |leaf| match leaf {
        Expr::MethodCall(call) if call.method == READOUT => {
            if !call.args.is_empty() || call.turbofish.is_some() {
                return Ok(None);
            }
            let Some(receiver) = plain(&call.receiver) else {
                return Ok(None);
            };
            if &receiver == names.current() {
                Ok(Some(0))
            } else if let Some(distance) = names.distance(&receiver) {
                // Each returning invocation appends one bit, so the parities alternate.
                let negation = if distance.is_multiple_of(2) { "" } else { "!" };
                Err(syn::Error::new_spanned(
                    &call.receiver,
                    format!(
                        "`{earlier}` is not the consumed owner `{current}`; a tail observes only the \
                         return it consumes; here `{earlier}.{READOUT}()` equals \
                         `{negation}{current}.{READOUT}()`",
                        earlier = receiver.as_str(),
                        current = names.current().as_str()
                    ),
                ))
            } else {
                Err(names.unavailable(&receiver, call.receiver.span()))
            }
        }
        Expr::Call(call) if position(call).is_some() => Err(syn::Error::new_spanned(
            leaf,
            "position tests belong to a record entry",
        )),
        _ => match plain(leaf) {
            Some(name) => match names.input(&name) {
                Some(index) => Ok(Some(index + 1)),
                None => Err(names.unavailable(&name, leaf.span())),
            },
            None => Ok(None),
        },
    }
}

/// Entry leaves: the label at slot zero when named, then the inputs.
fn entry_scope<'a>(
    names: &'a Names,
    label: Option<&'a Binder>,
) -> impl Fn(&Expr) -> Result<Option<usize>> + 'a {
    move |leaf| match leaf {
        Expr::MethodCall(call) if call.method == READOUT => Err(syn::Error::new_spanned(
            leaf,
            "the readout is observed once, by the record label",
        )),
        _ => match plain(leaf) {
            Some(name) if label == Some(&name) => Ok(Some(0)),
            Some(name) => match names.input(&name) {
                Some(index) => Ok(Some(index + 1)),
                None => Err(names.unavailable(&name, leaf.span())),
            },
            None => Ok(None),
        },
    }
}

/// Lower a source and retain it with its checked canonical bytes.
fn quote(program: &boolean::Program, span: Span) -> Result<boolean::Quotation> {
    let term = program.lower();
    let bytes = term
        .agda()
        .map_err(|error| syn::Error::new(span, error))?
        .as_str()
        .as_bytes()
        .to_vec();
    boolean::Quotation::new(term, bytes).map_err(|error| syn::Error::new(span, error))
}

fn refused(span: Span, error: record::Error) -> syn::Error {
    let reason = match error {
        record::Error::Arity => "record scope exceeds eight Boolean slots",
        record::Error::Scope => "record components have different scopes",
        record::Error::Overflow => "record size arithmetic overflows",
        record::Error::Nodes => "record entry exceeds 193 nodes",
        record::Error::Depth => "record entry exceeds depth 32",
        record::Error::Captures => "record captures differ from its declaration",
    };
    syn::Error::new(span, reason)
}

fn attributes(expression: &Expr) -> syn::Error {
    syn::Error::new_spanned(expression, "expression attributes are not admitted")
}
