//! A finite source fragment with one owned input and two invocations.
//!
//! Each successful invocation binds a fresh owner and its returned support.
//! The second argument may observe the first support's cursor. The result
//! packages the second owner with a cursor bounded by that owner's actual
//! returned prefix. Refusal and fault do not enter the continuation.
//!
//! This module admits syntax, not authority. An interpreter must supply the
//! input owner and obtain each support from the corresponding execution.

use core::fmt;
pub mod continuation;
pub mod sequence;

/// An owner binder in the two-invocation source grammar.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Owner {
    /// The invocation's exclusive input.
    Input,
    /// The owner returned by the first invocation.
    AfterFirst,
    /// The owner returned by the second invocation.
    AfterSecond,
}

/// The primitive invoked by this resource fragment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operation {
    /// Append a bit and return its owner.
    Append,
    /// Append a bit and stop with the returned owner.
    RefuseAfterAppend,
    /// Append a bit and stop without returning authority.
    FaultAfterAppend,
}

/// An unchecked Boolean argument.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Argument {
    /// An immutable literal.
    Constant(bool),
    /// An immutable input coordinate.
    Parameter(u8),
    /// Parity of the cursor at the named owner's returned support.
    CursorParity(Owner),
}

/// An unchecked invocation. Its output binder is determined by its position.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Invocation {
    /// The owner consumed on entry.
    pub owner: Owner,
    /// The primitive to execute.
    pub operation: Operation,
    /// The primitive's Boolean input.
    pub argument: Argument,
}

/// Explicit source syntax. It carries no callback, handle, or effect capability.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Source {
    /// Number of Boolean inputs, at most eight.
    pub arity: u8,
    /// Consumes `Input` and binds `AfterFirst` on success.
    pub first: Invocation,
    /// Consumes `AfterFirst` and binds `AfterSecond` on success.
    pub then: Invocation,
    /// Owner returned by the source program.
    pub result: Owner,
    /// Support determining the returned cursor's dependent bound.
    pub cursor: Owner,
}

/// A Cartesian argument, independent of returned support.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pure {
    /// An immutable literal.
    Constant(bool),
    /// A coordinate checked against the program's arity.
    Parameter(u8),
}

/// An admitted continuation argument. The bound support is always the first return.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Body {
    /// A Cartesian input.
    Pure(Pure),
    /// Parity of the actual first return's prefix length.
    CursorParity,
}

/// A reusable checked program. Owner and support names cannot escape admission.
///
/// The first argument is Cartesian; only the continuation can observe the
/// first returned support. Every successful path returns the second owner
/// together with its own cursor. Cloning a program copies syntax only.
///
/// ```compile_fail
/// use vav::owned::{Body, Operation, Program, Pure};
/// let forged = Program {
///     arity: 0, first: Operation::Append, argument: Pure::Parameter(255),
///     then: Operation::Append, body: Body::CursorParity,
/// };
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Program {
    arity: u8,
    first: Operation,
    argument: Pure,
    then: Operation,
    body: Body,
}

/// The source position that failed admission.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Site {
    /// The producer invocation.
    First,
    /// The dependent continuation.
    Then,
    /// The returned owned package.
    Return,
}

/// A source formation error, before any runtime authority is supplied.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The finite fragment admits at most eight Boolean inputs.
    Arity,
    /// An invocation or return refers to an owner that is unavailable there.
    Owner(Site),
    /// A coordinate lies outside the Cartesian context.
    Parameter(Site),
    /// A cursor refers to unavailable or mismatched returned support.
    Support(Site),
}

/// A Cartesian substitution error, before any returned support is available.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReindexError {
    /// The new context exceeds eight Boolean inputs.
    SourceArity,
    /// The substitution does not supply one term per original coordinate.
    TargetArity,
    /// The term at this substitution position refers outside the new context.
    Parameter(usize),
}

fn pure(argument: Argument, arity: u8, site: Site) -> Result<Pure, Error> {
    match argument {
        Argument::Constant(bit) => Ok(Pure::Constant(bit)),
        Argument::Parameter(index) => {
            if index < arity {
                Ok(Pure::Parameter(index))
            } else {
                Err(Error::Parameter(site))
            }
        }
        Argument::CursorParity(_) => Err(Error::Support(site)),
    }
}

fn reindex_pure(argument: Pure, substitution: &[Pure]) -> Result<Pure, ReindexError> {
    match argument {
        Pure::Constant(bit) => Ok(Pure::Constant(bit)),
        Pure::Parameter(index) => match substitution.get(index as usize) {
            Some(term) => Ok(*term),
            None => Err(ReindexError::TargetArity),
        },
    }
}

fn check_substitution(
    source_arity: u8,
    target_arity: u8,
    substitution: &[Pure],
) -> Result<(), ReindexError> {
    if source_arity > 8 {
        return Err(ReindexError::SourceArity);
    }
    if substitution.len() != target_arity as usize {
        return Err(ReindexError::TargetArity);
    }
    let mut coordinate = 0;
    while coordinate < substitution.len() {
        let term = substitution[coordinate];
        if let Pure::Parameter(index) = term
            && index >= source_arity
        {
            return Err(ReindexError::Parameter(coordinate));
        }
        coordinate += 1;
    }
    Ok(())
}

impl Program {
    /// Check owner use, coordinate scope, and the dependent support binding.
    ///
    /// # Errors
    ///
    /// Returns the first formation error in source order. The fixed syntax
    /// bounds checking work independently of numeric input values.
    pub fn admit(source: Source) -> Result<Self, Error> {
        if source.arity > 8 {
            return Err(Error::Arity);
        }
        if !matches!(source.first.owner, Owner::Input) {
            return Err(Error::Owner(Site::First));
        }
        let argument = pure(source.first.argument, source.arity, Site::First)?;
        if !matches!(source.then.owner, Owner::AfterFirst) {
            return Err(Error::Owner(Site::Then));
        }
        let body = match source.then.argument {
            Argument::CursorParity(Owner::AfterFirst) => Body::CursorParity,
            _ => Body::Pure(pure(source.then.argument, source.arity, Site::Then)?),
        };
        if !matches!(source.result, Owner::AfterSecond) {
            return Err(Error::Owner(Site::Return));
        }
        if !matches!(source.cursor, Owner::AfterSecond) {
            return Err(Error::Support(Site::Return));
        }
        Ok(Self {
            arity: source.arity,
            first: source.first.operation,
            argument,
            then: source.then.operation,
            body,
        })
    }

    /// Pull back Cartesian inputs while retaining both owned binders.
    ///
    /// `substitution[i]` supplies original coordinate `i` in the new context.
    /// Repeated coordinates and constants are allowed. The continuation's
    /// cursor still comes from its own producer's actual return.
    ///
    /// # Errors
    ///
    /// Checks source arity, target length, then every replacement in order,
    /// including replacements for unused coordinates. At most eight terms
    /// are inspected; checking does not allocate or execute either invocation.
    pub fn reindex(self, source_arity: u8, substitution: &[Pure]) -> Result<Self, ReindexError> {
        check_substitution(source_arity, self.arity, substitution)?;
        let argument = reindex_pure(self.argument, substitution)?;
        let body = match self.body {
            Body::Pure(term) => Body::Pure(reindex_pure(term, substitution)?),
            Body::CursorParity => Body::CursorParity,
        };
        Ok(Self {
            arity: source_arity,
            first: self.first,
            argument,
            then: self.then,
            body,
        })
    }

    /// Number of immutable Boolean inputs.
    #[must_use]
    pub const fn arity(self) -> u8 {
        self.arity
    }

    /// The producer's primitive and Cartesian argument.
    #[must_use]
    pub const fn first(self) -> (Operation, Pure) {
        (self.first, self.argument)
    }

    /// The continuation's primitive and argument bound to the first return.
    #[must_use]
    pub const fn then(self) -> (Operation, Body) {
        (self.then, self.body)
    }
}

impl fmt::Display for Site {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::First => "first invocation",
            Self::Then => "continuation",
            Self::Return => "return",
        })
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Arity => f.write_str("owned source exceeds eight Boolean inputs"),
            Self::Owner(site) => write!(f, "unavailable owner at {site}"),
            Self::Parameter(site) => write!(f, "coordinate exceeds the context at {site}"),
            Self::Support(site) => write!(f, "unavailable or mismatched support at {site}"),
        }
    }
}

impl core::error::Error for Error {}

impl fmt::Display for ReindexError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::SourceArity => f.write_str("substitution source exceeds eight Boolean inputs"),
            Self::TargetArity => {
                f.write_str("substitution length does not match the program context")
            }
            Self::Parameter(coordinate) => write!(
                f,
                "substitution coordinate {coordinate} exceeds the source context"
            ),
        }
    }
}

impl core::error::Error for ReindexError {}
