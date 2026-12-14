//! Ordered immutable fields checked against their actual dependent prefixes.

use core::fmt;

/// A field type in an ordered source context.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Field {
    /// An immutable Boolean.
    Boolean,
    /// A machine-representable natural number.
    Length,
    /// A Boolean vector indexed by an earlier `Length` field.
    Vector(usize),
}

/// A vector type does not name an earlier length field.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ContextError {
    /// The ill-formed vector field.
    pub field: usize,
    /// Its selected length field.
    pub length: usize,
}

impl fmt::Display for ContextError {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            output,
            "field {} requires an earlier length at {}",
            self.field, self.length
        )
    }
}

impl core::error::Error for ContextError {}

/// An admitted telescope with declaration-ordered length dependencies.
pub struct Context {
    fields: Vec<Field>,
}

impl Context {
    /// Check every dependency before retaining the source context.
    ///
    /// # Errors
    /// A vector must refer to an earlier field whose type is `Length`.
    pub fn new(fields: Vec<Field>) -> Result<Self, ContextError> {
        let mut position = 0;
        let mut checked = Ok(());
        while position < fields.len() && checked.is_ok() {
            checked = check_type(&fields, position);
            position += 1;
        }
        checked?;
        Ok(Self { fields })
    }

    /// The exact admitted types and their prefix references.
    pub fn fields(&self) -> &[Field] {
        &self.fields
    }
}

/// An owned candidate field value.
pub enum Value {
    /// An immutable Boolean.
    Boolean(bool),
    /// A machine-representable dependent index.
    Length(usize),
    /// Every vector entry, in order.
    Vector(Vec<bool>),
}

/// A value sequence does not inhabit its declared telescope.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The number of values differs from the number of declared fields.
    Count {
        /// Number of declared fields.
        expected: usize,
        /// Number of supplied values.
        actual: usize,
    },
    /// A value has the wrong field kind.
    Kind(usize),
    /// A vector disagrees with its actual preceding length value.
    Length {
        /// The vector field.
        field: usize,
        /// The preceding length value.
        expected: usize,
        /// The vector's actual length.
        actual: usize,
    },
}

impl fmt::Display for Error {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Count { expected, actual } => {
                write!(
                    output,
                    "context requires {expected} values, received {actual}"
                )
            }
            Self::Kind(field) => write!(output, "value at field {field} has the wrong kind"),
            Self::Length {
                field,
                expected,
                actual,
            } => {
                write!(
                    output,
                    "vector at field {field} has length {actual}, expected {expected}"
                )
            }
        }
    }
}

impl core::error::Error for Error {}

/// Complete immutable values tied to the context that admitted them.
///
/// The borrow prevents context mutation or destruction while values use its types.
///
/// ```compile_fail
/// use vav::telescope::{Context, Environment};
/// fn escape(context: Context) -> Environment<'static> {
///     Environment::new(&context, vec![]).unwrap()
/// }
/// ```
pub struct Environment<'c> {
    context: &'c Context,
    values: Vec<Value>,
}

impl<'c> Environment<'c> {
    /// Check every value against the actual preceding prefix without allocating.
    ///
    /// # Errors
    /// Refuses a field count, kind, or dependent-length mismatch. Refusal consumes
    /// the supplied values. Fields are checked in declaration order.
    pub fn new(context: &'c Context, values: Vec<Value>) -> Result<Self, Error> {
        if values.len() != context.fields.len() {
            return Err(Error::Count {
                expected: context.fields.len(),
                actual: values.len(),
            });
        }
        let mut position = 0;
        let mut checked = Ok(());
        while position < values.len() && checked.is_ok() {
            checked = check_value(&context.fields[position], &values, position);
            position += 1;
        }
        checked?;
        Ok(Self { context, values })
    }

    /// The exact source context that admitted these values.
    pub fn context(&self) -> &'c Context {
        self.context
    }

    /// Complete values in declaration order, including type-only dependencies.
    pub fn values(&self) -> &[Value] {
        &self.values
    }
}

fn check_type(fields: &[Field], position: usize) -> Result<(), ContextError> {
    if let Field::Vector(length) = &fields[position]
        && (*length >= position || !matches!(&fields[*length], Field::Length))
    {
        return Err(ContextError {
            field: position,
            length: *length,
        });
    }
    Ok(())
}

fn check_value(field: &Field, values: &[Value], position: usize) -> Result<(), Error> {
    match (field, &values[position]) {
        (Field::Boolean, Value::Boolean(_)) | (Field::Length, Value::Length(_)) => Ok(()),
        (Field::Vector(length), Value::Vector(entries)) => match &values[*length] {
            Value::Length(expected) => {
                if entries.len() == *expected {
                    Ok(())
                } else {
                    Err(Error::Length {
                        field: position,
                        expected: *expected,
                        actual: entries.len(),
                    })
                }
            }
            _ => Err(Error::Kind(*length)),
        },
        _ => Err(Error::Kind(position)),
    }
}

#[path = "telescope/substitution.rs"]
pub mod substitution;
