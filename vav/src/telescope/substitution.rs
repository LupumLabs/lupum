//! Complete field substitution with source-indexed vector lengths.

use core::fmt;

use super::{Context, Environment, Field, Value};

/// A field expression over the substitution's source context.
pub enum Term {
    /// Project a declared source field.
    Parameter(usize),
    /// Retain an owned closed value.
    Literal(Value),
}

/// The normal form of a vector expression's source length.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Length {
    /// An exact source length slot, independent of its eventual value.
    Parameter(usize),
    /// A closed machine-representable length.
    Literal(usize),
}

/// A field map does not inhabit its target telescope.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Every target field requires one expression, including unused fields.
    Count {
        /// Number of target fields.
        expected: usize,
        /// Number of supplied expressions.
        actual: usize,
    },
    /// A projection names no source field.
    Parameter {
        /// The target field.
        field: usize,
        /// The out-of-scope source coordinate.
        parameter: usize,
    },
    /// An expression has the wrong field kind.
    Kind(usize),
    /// A vector's length differs from its substituted target dependency.
    Length {
        /// The target vector field.
        field: usize,
        /// The image of its declared target length.
        expected: Length,
        /// The vector expression's own length.
        actual: Length,
    },
}

impl fmt::Display for Error {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Count { expected, actual } => {
                write!(
                    output,
                    "substitution requires {expected} fields, received {actual}"
                )
            }
            Self::Parameter { field, parameter } => {
                write!(
                    output,
                    "field {field} projects missing source field {parameter}"
                )
            }
            Self::Kind(field) => write!(output, "substitution field {field} has the wrong kind"),
            Self::Length {
                field,
                expected,
                actual,
            } => {
                write!(
                    output,
                    "substitution vector {field} has length {actual:?}, expected {expected:?}"
                )
            }
        }
    }
}

impl core::error::Error for Error {}

/// Expansion was refused before any output values were copied.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExpansionError {
    /// The intermediate contexts have different declaration sequences.
    Context,
    /// The next vector would exceed the remaining copied-entry allowance.
    Entries {
        /// The output field whose copy was refused.
        field: usize,
        /// Number of entries required by that occurrence.
        required: usize,
        /// Allowance left after all preceding occurrences.
        remaining: usize,
    },
}

impl fmt::Display for ExpansionError {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Context => output.write_str("substitution contexts differ"),
            Self::Entries {
                field,
                required,
                remaining,
            } => {
                write!(
                    output,
                    "field {field} requires {required} copied entries, {remaining} remain"
                )
            }
        }
    }
}

impl core::error::Error for ExpansionError {}

/// An admitted map from complete source values to complete target values.
pub struct Substitution<'s, 't> {
    source: &'s Context,
    target: &'t Context,
    terms: Vec<Term>,
}

impl<'s, 't> Substitution<'s, 't> {
    /// Check all fields in declaration order without copying literal entries.
    ///
    /// # Errors
    /// Count validation precedes scope, kind, and dependent-length validation.
    /// A vector projection requires the exact substituted source length slot.
    /// A literal vector requires a literal substituted length of the same size.
    pub fn new(source: &'s Context, target: &'t Context, terms: Vec<Term>) -> Result<Self, Error> {
        if terms.len() != target.fields.len() {
            return Err(Error::Count {
                expected: target.fields.len(),
                actual: terms.len(),
            });
        }
        check_terms(&source.fields, &target.fields, &terms)?;
        Ok(Self {
            source,
            target,
            terms,
        })
    }

    /// The context in which every projection is scoped.
    pub fn source(&self) -> &'s Context {
        self.source
    }

    /// The exact context retained by every application result.
    pub fn target(&self) -> &'t Context {
        self.target
    }

    /// The complete admitted field map, including closed vector entries.
    pub fn terms(&self) -> &[Term] {
        &self.terms
    }

    /// Materialize every target field while retaining the input and map.
    ///
    /// Source contexts agree by exact declaration sequence. Every projected or
    /// literal vector occurrence consumes its length from `copied_entries`;
    /// diagonals therefore pay for each copy. The complete check precedes output
    /// allocation. This allowance bounds entries, not total storage or work.
    /// Physical allocation follows the allocator's behavior.
    ///
    /// # Errors
    /// Refuses a context mismatch or insufficient copied-entry allowance.
    pub fn apply(
        &self,
        environment: &Environment<'_>,
        copied_entries: usize,
    ) -> Result<Environment<'t>, ExpansionError> {
        if !same_context(self.source, environment.context) {
            return Err(ExpansionError::Context);
        }
        let values = apply_values(&self.terms, &environment.values, copied_entries)?;
        Ok(Environment {
            context: self.target,
            values,
        })
    }

    /// Compose `self` after `before`, preserving the finite expression grammar.
    ///
    /// Intermediate contexts agree by exact declaration sequence. Projections
    /// are replaced by their complete earlier expressions. Only resulting
    /// literal vector occurrences consume the copied-entry allowance, checked
    /// before construction. Physical allocation follows the allocator's behavior.
    ///
    /// # Errors
    /// Refuses an intermediate-context mismatch or insufficient literal-copy allowance.
    pub fn compose<'r>(
        &self,
        before: &Substitution<'r, '_>,
        copied_entries: usize,
    ) -> Result<Substitution<'r, 't>, ExpansionError> {
        if !same_context(self.source, before.target) {
            return Err(ExpansionError::Context);
        }
        let terms = compose_terms(&self.terms, &before.terms, copied_entries)?;
        Ok(Substitution {
            source: before.source,
            target: self.target,
            terms,
        })
    }
}

impl<'c> Substitution<'c, 'c> {
    /// Project every field, including all dependent prefixes.
    ///
    /// Construction allocates field syntax; application still copies values.
    pub fn identity(context: &'c Context) -> Self {
        let terms = identity_terms(context.fields.len());
        Self {
            source: context,
            target: context,
            terms,
        }
    }
}

enum Type {
    Boolean,
    Length,
    Vector(Length),
}

fn infer(source: &[Field], term: &Term) -> Option<Type> {
    match term {
        Term::Parameter(index) => {
            if *index >= source.len() {
                return None;
            }
            Some(match &source[*index] {
                Field::Boolean => Type::Boolean,
                Field::Length => Type::Length,
                Field::Vector(length) => Type::Vector(Length::Parameter(*length)),
            })
        }
        Term::Literal(Value::Boolean(_)) => Some(Type::Boolean),
        Term::Literal(Value::Length(_)) => Some(Type::Length),
        Term::Literal(Value::Vector(entries)) => Some(Type::Vector(Length::Literal(entries.len()))),
    }
}

fn check_term(
    source: &[Field],
    target: &[Field],
    terms: &[Term],
    position: usize,
) -> Result<(), Error> {
    let actual = match infer(source, &terms[position]) {
        Some(actual) => actual,
        None => {
            if let Term::Parameter(parameter) = &terms[position] {
                return Err(Error::Parameter {
                    field: position,
                    parameter: *parameter,
                });
            }
            return Err(Error::Kind(position));
        }
    };
    match (&target[position], actual) {
        (Field::Boolean, Type::Boolean) | (Field::Length, Type::Length) => Ok(()),
        (Field::Vector(length), Type::Vector(actual)) => {
            let expected = match length_term(&terms[*length]) {
                Some(expected) => expected,
                None => return Err(Error::Kind(*length)),
            };
            if same_length(&expected, &actual) {
                Ok(())
            } else {
                Err(Error::Length {
                    field: position,
                    expected,
                    actual,
                })
            }
        }
        _ => Err(Error::Kind(position)),
    }
}

fn same_context(left: &Context, right: &Context) -> bool {
    if left.fields.len() != right.fields.len() {
        return false;
    }
    let mut position = 0;
    let mut same = true;
    while position < left.fields.len() && same {
        same = match (&left.fields[position], &right.fields[position]) {
            (Field::Boolean, Field::Boolean) | (Field::Length, Field::Length) => true,
            (Field::Vector(left), Field::Vector(right)) => left == right,
            _ => false,
        };
        position += 1;
    }
    same
}

fn length_term(term: &Term) -> Option<Length> {
    match term {
        Term::Parameter(index) => Some(Length::Parameter(*index)),
        Term::Literal(Value::Length(value)) => Some(Length::Literal(*value)),
        _ => None,
    }
}

fn same_length(left: &Length, right: &Length) -> bool {
    match (left, right) {
        (Length::Parameter(left), Length::Parameter(right))
        | (Length::Literal(left), Length::Literal(right)) => left == right,
        _ => false,
    }
}

fn value_cost(value: &Value) -> usize {
    match value {
        Value::Vector(entries) => entries.len(),
        _ => 0,
    }
}

fn literal_cost(term: &Term) -> usize {
    match term {
        Term::Parameter(_) => 0,
        Term::Literal(value) => value_cost(value),
    }
}

fn resolved_cost(term: &Term, values: &[Value]) -> usize {
    match term {
        Term::Parameter(index) => value_cost(&values[*index]),
        Term::Literal(value) => value_cost(value),
    }
}

fn replaced_cost(term: &Term, before: &[Term]) -> usize {
    match term {
        Term::Parameter(index) => literal_cost(&before[*index]),
        Term::Literal(value) => value_cost(value),
    }
}

fn copy_resolved(term: &Term, values: &[Value]) -> Value {
    match term {
        Term::Parameter(index) => copy_value(&values[*index]),
        Term::Literal(value) => copy_value(value),
    }
}

fn copy_replaced(term: &Term, before: &[Term]) -> Term {
    match term {
        Term::Parameter(index) => copy_term(&before[*index]),
        Term::Literal(value) => Term::Literal(copy_value(value)),
    }
}

fn copy_term(term: &Term) -> Term {
    match term {
        Term::Parameter(index) => Term::Parameter(*index),
        Term::Literal(value) => Term::Literal(copy_value(value)),
    }
}

fn debit(
    required: usize,
    field: usize,
    checked: Result<usize, ExpansionError>,
) -> Result<usize, ExpansionError> {
    match checked {
        Ok(remaining) => {
            if required > remaining {
                Err(ExpansionError::Entries {
                    field,
                    required,
                    remaining,
                })
            } else {
                Ok(remaining - required)
            }
        }
        Err(error) => Err(error),
    }
}

fn copy_value(value: &Value) -> Value {
    match value {
        Value::Boolean(bit) => Value::Boolean(*bit),
        Value::Length(length) => Value::Length(*length),
        Value::Vector(entries) => {
            let mut copied = Vec::new();
            let mut position = 0;
            while position < entries.len() {
                copied.push(entries[position]);
                position += 1;
            }
            Value::Vector(copied)
        }
    }
}

fn apply_values(
    terms: &[Term],
    input: &[Value],
    copied_entries: usize,
) -> Result<Vec<Value>, ExpansionError> {
    let mut position = 0;
    let mut checked = Ok(copied_entries);
    while position < terms.len() && checked.is_ok() {
        let cost = resolved_cost(&terms[position], input);
        checked = debit(cost, position, checked);
        position += 1;
    }
    checked?;
    let mut values = Vec::new();
    let mut position = 0;
    while position < terms.len() {
        values.push(copy_resolved(&terms[position], input));
        position += 1;
    }
    Ok(values)
}

fn compose_terms(
    after: &[Term],
    before: &[Term],
    copied_entries: usize,
) -> Result<Vec<Term>, ExpansionError> {
    let mut position = 0;
    let mut checked = Ok(copied_entries);
    while position < after.len() && checked.is_ok() {
        let cost = replaced_cost(&after[position], before);
        checked = debit(cost, position, checked);
        position += 1;
    }
    checked?;
    let mut terms = Vec::new();
    let mut position = 0;
    while position < after.len() {
        terms.push(copy_replaced(&after[position], before));
        position += 1;
    }
    Ok(terms)
}

fn check_terms(source: &[Field], target: &[Field], terms: &[Term]) -> Result<(), Error> {
    let mut position = 0;
    let mut checked = Ok(());
    while position < terms.len() && checked.is_ok() {
        checked = check_term(source, target, terms, position);
        position += 1;
    }
    checked
}

fn identity_terms(count: usize) -> Vec<Term> {
    let mut terms = Vec::new();
    let mut position = 0;
    while position < count {
        terms.push(Term::Parameter(position));
        position += 1;
    }
    terms
}

/// Complete target values borrowed from an admitted map and its input.
///
/// Repeated projections share the original immutable value. Literals borrow the
/// map's storage. The view and its returned fields cannot outlive either owner.
/// Discarded source parameters remain owned by the borrowed input.
///
/// ```compile_fail
/// use vav::telescope::{Environment, substitution::{Substitution, View}};
/// fn escape<'a, 's, 't>(map: &'a Substitution<'s, 't>, input: Environment<'_>) -> View<'a, 't> {
///     map.view(&input).unwrap()
/// }
/// ```
///
/// ```compile_fail
/// use vav::telescope::{Environment, substitution::{Substitution, View}};
/// fn escape<'a, 's, 't>(map: Substitution<'s, 't>, input: &'a Environment<'_>) -> View<'a, 't> {
///     map.view(input).unwrap()
/// }
/// ```
pub struct View<'a, 't> {
    context: &'t Context,
    terms: &'a [Term],
    input: &'a [Value],
}

impl<'s, 't> Substitution<'s, 't> {
    /// Borrow every target field after checking the input's complete context.
    ///
    /// Returns `None` for a different declaration sequence. Construction scans
    /// the contexts without allocating or inspecting vector entries. No copied-entry
    /// allowance is needed because the input and literal owners remain borrowed.
    pub fn view<'a>(&'a self, environment: &'a Environment<'_>) -> Option<View<'a, 't>> {
        if !same_context(self.source, environment.context) {
            return None;
        }
        Some(View {
            context: self.target,
            terms: &self.terms,
            input: &environment.values,
        })
    }
}

impl<'a, 't> View<'a, 't> {
    /// The exact context inhabited by the borrowed values.
    pub fn context(&self) -> &'t Context {
        self.context
    }

    /// Return the complete field at this target position in constant time.
    ///
    /// An out-of-range position returns `None`. Admission guarantees that each
    /// projection names an input value in its actual dependent prefix.
    pub fn get(&self, position: usize) -> Option<&'a Value> {
        if position >= self.terms.len() {
            return None;
        }
        match &self.terms[position] {
            Term::Parameter(index) => Some(&self.input[*index]),
            Term::Literal(value) => Some(value),
        }
    }
}
