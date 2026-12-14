//! Owned length/entry source with immutable, witness-preserving application.
//!
//! A body reads the observed label at slot zero and captures in the remaining
//! slots. Binding computes that label once. Entries are evaluated on demand;
//! even a machine-maximum length allocates no output vector.

use core::fmt;

use crate::{assignment, boolean};
pub mod continuation;

/// Maximum Boolean, branch, and position-test nodes in one body.
pub const MAX_BODY_NODES: usize = 193;
/// Maximum body depth, including the lowered Boolean leaves.
pub const MAX_BODY_DEPTH: usize = 32;

/// A refused source construction or application.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// A body scope exceeds eight Boolean inputs.
    Arity,
    /// Children or the length condition have different retained scopes.
    Scope,
    /// Syntax size arithmetic overflowed.
    Overflow,
    /// The complete body exceeds its node budget.
    Nodes,
    /// The complete body exceeds its depth budget.
    Depth,
    /// Application requires exactly the declared immutable captures.
    Captures,
}

/// A refused complete record substitution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SubstitutionError {
    /// The length condition or replacement context was refused.
    Condition(assignment::SubstitutionError),
    /// A Boolean entry leaf could not be substituted.
    Entry(assignment::SubstitutionError),
    /// The complete entry body violates its scope or resource bounds.
    Body(Error),
}

enum Expression {
    Value {
        source: boolean::Program,
        lowered: boolean::Term,
    },
    First,
    Last,
    Branch(Box<Expression>, Box<Expression>, Box<Expression>),
}

/// One prefix-free token in a [`Body`]'s canonical preorder encoding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BodyToken {
    /// Lowered Boolean literal leaf.
    Literal(bool),
    /// Lowered Boolean parameter index.
    Parameter(usize),
    /// Lowered Boolean conditional node (followed by condition, yes, no).
    Choose,
    /// First-position predicate.
    First,
    /// Last-position predicate.
    Last,
    /// Conditional body branch (followed by condition, yes, no).
    Branch,
}

/// A bounded body with one scope shared by all of its children.
///
/// Boolean leaves retain their admitted source and actual lowering. Construction
/// checks every child, including branches not selected during evaluation.
pub struct Body {
    arity: usize,
    expression: Expression,
    nodes: usize,
    depth: usize,
}

impl Body {
    /// Lower and retain an admitted Boolean leaf in the label/capture context.
    ///
    /// # Errors
    /// Refuses scope, arithmetic, or complete syntax-budget violations.
    pub fn value(source: boolean::Program) -> Result<Self, Error> {
        let lowered = source.lower();
        let (nodes, depth) = match lowered.size() {
            Ok(size) => size,
            Err(()) => return Err(Error::Overflow),
        };
        Self::bounded(
            source.arity(),
            Expression::Value { source, lowered },
            nodes,
            depth,
        )
    }

    /// Test the first position of the produced vector.
    ///
    /// # Errors
    /// Refuses an arity greater than eight.
    pub fn first(arity: usize) -> Result<Self, Error> {
        Self::bounded(arity, Expression::First, 1, 1)
    }

    /// Test the last position of the produced vector.
    ///
    /// # Errors
    /// Refuses an arity greater than eight.
    pub fn last(arity: usize) -> Result<Self, Error> {
        Self::bounded(arity, Expression::Last, 1, 1)
    }

    /// Combine three bodies in exactly the same context.
    ///
    /// # Errors
    /// Refuses differing scopes or a combined syntax-budget violation.
    pub fn branch(condition: Self, yes: Self, no: Self) -> Result<Self, Error> {
        if condition.arity != yes.arity || condition.arity != no.arity {
            return Err(Error::Scope);
        }
        let nodes = add(add(add(condition.nodes, yes.nodes)?, no.nodes)?, 1)?;
        let deepest = if condition.depth > yes.depth {
            condition.depth
        } else {
            yes.depth
        };
        let deepest = if deepest > no.depth {
            deepest
        } else {
            no.depth
        };
        let depth = add(deepest, 1)?;
        Self::check(condition.arity, nodes, depth)?;
        Ok(Self {
            arity: condition.arity,
            expression: Expression::Branch(
                Box::new(condition.expression),
                Box::new(yes.expression),
                Box::new(no.expression),
            ),
            nodes,
            depth,
        })
    }

    /// Number of Boolean slots, including the observed label when bound.
    pub fn arity(&self) -> usize {
        self.arity
    }

    /// Total lowered syntax nodes across this body and its Boolean leaves.
    pub fn node_count(&self) -> usize {
        self.nodes
    }

    /// The retained Boolean source when this body is a single Boolean leaf.
    pub fn leaf_source(&self) -> Option<&boolean::Program> {
        match &self.expression {
            Expression::Value { source, .. } => Some(source),
            _ => None,
        }
    }

    /// Visit every lowered expression node in canonical prefix-free preorder (`# Errors`: propagates `emit`).
    pub fn visit_preorder<E>(
        &self,
        emit: &mut impl FnMut(BodyToken) -> Result<(), E>,
    ) -> Result<(), E> {
        fn walk<E>(
            e: &Expression,
            emit: &mut impl FnMut(BodyToken) -> Result<(), E>,
        ) -> Result<(), E> {
            match e {
                Expression::Value { lowered, .. } => lowered.visit_preorder(&mut |t| {
                    emit(match t {
                        Some(Ok(b)) => BodyToken::Literal(b),
                        Some(Err(i)) => BodyToken::Parameter(i),
                        None => BodyToken::Choose,
                    })
                }),
                Expression::First => emit(BodyToken::First),
                Expression::Last => emit(BodyToken::Last),
                Expression::Branch(c, y, n) => {
                    emit(BodyToken::Branch)?;
                    walk(c, emit)?;
                    walk(y, emit)?;
                    walk(n, emit)
                }
            }
        }
        walk(&self.expression, emit)
    }

    fn check(arity: usize, nodes: usize, depth: usize) -> Result<(), Error> {
        if arity > 8 {
            return Err(Error::Arity);
        }
        if nodes > MAX_BODY_NODES {
            return Err(Error::Nodes);
        }
        if depth > MAX_BODY_DEPTH {
            return Err(Error::Depth);
        }
        Ok(())
    }

    fn bounded(
        arity: usize,
        expression: Expression,
        nodes: usize,
        depth: usize,
    ) -> Result<Self, Error> {
        Self::check(arity, nodes, depth)?;
        Ok(Self {
            arity,
            expression,
            nodes,
            depth,
        })
    }
}

fn add(left: usize, right: usize) -> Result<usize, Error> {
    match left.checked_add(right) {
        Some(sum) => Ok(sum),
        None => Err(Error::Overflow),
    }
}

fn deeper(left: usize, right: usize) -> usize {
    if left > right { left } else { right }
}

fn add_substitution(left: usize, right: usize) -> Result<usize, SubstitutionError> {
    match add(left, right) {
        Ok(sum) => Ok(sum),
        Err(error) => Err(SubstitutionError::Body(error)),
    }
}

/// One owned source binds the length condition and its entry body.
pub struct Program {
    assignment: assignment::Quotation,
    body: Body,
}

impl Program {
    /// Attach a body with one label slot and the condition's immutable captures.
    ///
    /// # Errors
    /// Refuses a body whose retained scope differs from the condition's scope.
    pub fn new(quotation: assignment::Quotation, body: Body) -> Result<Self, Error> {
        if body.arity != quotation.declaration().condition().term().arity() {
            return Err(Error::Scope);
        }
        Ok(Self {
            assignment: quotation,
            body,
        })
    }

    /// The exact condition owner, including its checked bytes and static lengths.
    pub fn assignment(&self) -> &assignment::Quotation {
        &self.assignment
    }

    /// The body retained with that condition.
    pub fn body(&self) -> &Body {
        &self.body
    }

    /// Substitute the condition and every entry leaf through one capture map.
    ///
    /// The witness and observed-label binders remain at slot zero in their
    /// respective contexts. Replacements use only the new immutable captures.
    /// Both lengths survive unchanged. Complete body measurement precedes body
    /// expansion; successful output owns fresh source with checked lowerings.
    /// Refusal leaves this program usable. Physical allocation failure follows
    /// the allocator's behavior.
    ///
    /// # Errors
    /// Refuses invalid replacement scopes or counts, arithmetic overflow,
    /// encoding mismatches, and complete output-budget violations.
    pub fn substitute(
        &self,
        parameters: usize,
        replacements: &[boolean::Term],
    ) -> Result<Self, SubstitutionError> {
        let assignment = match self
            .assignment
            .declaration()
            .substitute(parameters, replacements)
        {
            Ok(assignment) => assignment,
            Err(error) => return Err(SubstitutionError::Condition(error)),
        };
        measure_substitution(&self.body.expression, parameters, replacements)?;
        let body = substitute_expression(&self.body.expression, parameters, replacements)?;
        match Self::new(assignment, body) {
            Ok(program) => Ok(program),
            Err(error) => Err(SubstitutionError::Body(error)),
        }
    }

    /// Bind a supplied readout and captures while retaining the actual witness.
    ///
    /// The caller supplies the relation between `witness` and `readout`. Semantic
    /// world stability remains an explicit interpretation premise. This operation
    /// neither invokes the witness nor consumes any resource authority.
    ///
    /// # Errors
    /// Refuses a capture count different from the declaration's parameter count.
    pub fn bind<'a, W>(
        &'a self,
        witness: &'a W,
        readout: bool,
        captures: &'a [bool],
    ) -> Result<Record<'a, W>, Error> {
        let declaration = self.assignment.declaration();
        if captures.len() != declaration.parameters() {
            return Err(Error::Captures);
        }
        Ok(self.bind_captures(witness, readout, captures))
    }

    /// Observe the retained Boolean witness without a separate readout premise.
    ///
    /// # Errors
    /// Refuses a capture count different from the declaration's parameter count.
    pub fn bind_boolean<'a>(
        &'a self,
        witness: &'a bool,
        captures: &'a [bool],
    ) -> Result<Record<'a, bool>, Error> {
        self.bind(witness, *witness, captures)
    }

    pub(crate) fn bind_captures<'a, W>(
        &'a self,
        witness: &'a W,
        readout: bool,
        captures: &'a [bool],
    ) -> Record<'a, W> {
        let declaration = self.assignment.declaration();
        let label = declaration.condition().term().evaluate(readout, captures);
        let lengths = declaration.lengths();
        let length = if label {
            lengths.when_true
        } else {
            lengths.when_false
        };
        Record {
            witness,
            body: &self.body,
            captures,
            label,
            length,
        }
    }
}

fn measure_substitution(
    expression: &Expression,
    parameters: usize,
    replacements: &[boolean::Term],
) -> Result<(usize, usize), SubstitutionError> {
    let (nodes, depth) = match expression {
        Expression::Value { lowered, .. } => {
            match boolean::substitution::output_size(lowered, parameters, replacements) {
                Ok(size) => size,
                Err(error) => return Err(SubstitutionError::Entry(error)),
            }
        }
        Expression::First | Expression::Last => (1, 1),
        Expression::Branch(condition, yes, no) => {
            let (cn, cd) = measure_substitution(condition, parameters, replacements)?;
            let (yn, yd) = measure_substitution(yes, parameters, replacements)?;
            let (nn, nd) = measure_substitution(no, parameters, replacements)?;
            let nodes = add_substitution(add_substitution(add_substitution(cn, yn)?, nn)?, 1)?;
            let deepest = deeper(deeper(cd, yd), nd);
            let depth = add_substitution(deepest, 1)?;
            (nodes, depth)
        }
    };
    let arity = add_substitution(parameters, 1)?;
    match Body::check(arity, nodes, depth) {
        Ok(()) => Ok((nodes, depth)),
        Err(error) => Err(SubstitutionError::Body(error)),
    }
}

fn substitute_expression(
    expression: &Expression,
    parameters: usize,
    replacements: &[boolean::Term],
) -> Result<Body, SubstitutionError> {
    let body = match expression {
        Expression::Value { lowered, .. } => {
            let quotation =
                match boolean::substitution::substitute(lowered, parameters, replacements) {
                    Ok(quotation) => quotation,
                    Err(error) => return Err(SubstitutionError::Entry(error)),
                };
            Body::value(quotation.into_source())
        }
        Expression::First => Body::first(parameters + 1),
        Expression::Last => Body::last(parameters + 1),
        Expression::Branch(condition, yes, no) => Body::branch(
            substitute_expression(condition, parameters, replacements)?,
            substitute_expression(yes, parameters, replacements)?,
            substitute_expression(no, parameters, replacements)?,
        ),
    };
    match body {
        Ok(body) => Ok(body),
        Err(error) => Err(SubstitutionError::Body(error)),
    }
}

#[derive(Clone, Copy)]
struct Position {
    index: usize,
    length: usize,
}

fn evaluate(expression: &Expression, label: bool, captures: &[bool], position: Position) -> bool {
    match expression {
        Expression::Value { lowered, .. } => lowered.evaluate(label, captures),
        Expression::First => position.index == 0,
        Expression::Last => position.index + 1 == position.length,
        Expression::Branch(condition, yes, no) => {
            if evaluate(condition, label, captures, position) {
                evaluate(yes, label, captures, position)
            } else {
                evaluate(no, label, captures, position)
            }
        }
    }
}

/// An immutable application borrowing its witness, captures, and owned source.
///
/// ```compile_fail
/// fn escape(program: vav::record::Program) -> vav::record::Record<'static, bool> {
///     program.bind(&true, true, &[]).unwrap()
/// }
/// ```
pub struct Record<'a, W> {
    witness: &'a W,
    body: &'a Body,
    captures: &'a [bool],
    label: bool,
    length: usize,
}

impl<W> Record<'_, W> {
    /// The actual witness, including for an empty vector or a noninjective readout.
    pub fn witness(&self) -> &W {
        self.witness
    }

    /// The length selected by the actual observed label.
    pub fn len(&self) -> usize {
        self.length
    }

    /// Whether this application has no entries.
    pub fn is_empty(&self) -> bool {
        self.length == 0
    }

    /// Evaluate one bounded entry without allocating the vector.
    pub fn get(&self, index: usize) -> Option<bool> {
        if index >= self.length {
            return None;
        }
        Some(evaluate(
            &self.body.expression,
            self.label,
            self.captures,
            Position {
                index,
                length: self.length,
            },
        ))
    }
}

impl fmt::Display for Error {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        output.write_str(match self {
            Self::Arity => "record body exceeds eight Boolean inputs",
            Self::Scope => "record source scopes differ",
            Self::Overflow => "record syntax size arithmetic overflowed",
            Self::Nodes => "record body exceeds 193 nodes",
            Self::Depth => "record body exceeds depth 32",
            Self::Captures => "record capture count differs from its declaration",
        })
    }
}

impl core::error::Error for Error {}

impl fmt::Display for SubstitutionError {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Condition(error) => write!(output, "record condition substitution: {error}"),
            Self::Entry(error) => write!(output, "record entry substitution: {error}"),
            Self::Body(error) => write!(output, "record body substitution: {error}"),
        }
    }
}

impl core::error::Error for SubstitutionError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Condition(error) | Self::Entry(error) => Some(error),
            Self::Body(error) => Some(error),
        }
    }
}
