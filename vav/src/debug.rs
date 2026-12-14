//! `Debug` for public types, and value traits for [`telescope::Value`].
//!
//! The defining files are pinned by the Lean extraction, whose generated proofs
//! cite their line numbers, so these implementations live here. They read only
//! public accessors; opaque state is elided with `..`.

use core::fmt;

use crate::{
    admission, assignment, boolean, owned, record, sequence_family, syntax, telescope, vector,
};

/// Show checked Agda or Rzk bytes as text when they are UTF-8.
struct Text<'a>(&'a [u8]);

impl fmt::Debug for Text<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match core::str::from_utf8(self.0) {
            Ok(text) => text.fmt(f),
            Err(_) => self.0.fmt(f),
        }
    }
}

impl fmt::Debug for admission::Parameter<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Parameter")
            .field("binder", self.binder())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for admission::Signature<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Signature")
            .field("parameters", &self.parameters())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for assignment::Declaration<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Declaration")
            .field("condition", &self.condition())
            .field("parameters", &self.parameters())
            .field("lengths", &self.lengths())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for assignment::Quotation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Quotation")
            .field("declaration", &self.declaration())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for boolean::AgdaModule {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AgdaModule")
            .field("name", &self.name())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for boolean::CheckedBytes<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CheckedBytes")
            .field("arity", &self.term().arity())
            .field("bytes", &Text(self.as_bytes()))
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for boolean::Encoding<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Encoding")
            .field("arity", &self.term().arity())
            .field("text", &self.as_str())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for boolean::Quotation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Quotation")
            .field("source", self.source())
            .field("bytes", &Text(self.checked_bytes().as_bytes()))
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for boolean::Program {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Program")
            .field("arity", &self.arity())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for boolean::Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Term")
            .field("arity", &self.arity())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for boolean::rzk::Module<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Module")
            .field("program", self.program())
            .field("bytes", &self.as_str().len())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for owned::continuation::TailView<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TailView")
            .field("operation", &self.operation())
            .field("template", self.template())
            .field("consumer", self.consumer())
            .field("captures", &self.captures())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for owned::continuation::Program {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Program")
            .field("first", &self.first())
            .field("template", self.template())
            .field("consumer", self.consumer())
            .field("then", &self.then())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for owned::continuation::Captured {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Captured")
            .field("program", self.program())
            .field("captures", &self.captures())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for owned::sequence::Tail {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Tail")
            .field("operation", &self.operation())
            .field("template", self.template())
            .field("consumer", self.consumer())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for owned::sequence::Source {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Source")
            .field("parameters", &self.parameters)
            .field("first", &self.first)
            .field("tails", &self.tails)
            .finish()
    }
}

impl fmt::Debug for owned::sequence::Program {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Program")
            .field("source", self.source())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for owned::sequence::Captured {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Captured")
            .field("program", self.program())
            .field("captures", &self.captures())
            .finish_non_exhaustive()
    }
}

#[cfg(feature = "quiver")]
impl<const V: usize, const A: usize> fmt::Debug for crate::quiver::Telescope<'_, '_, V, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Telescope")
            .field("vertices", &V)
            .field("arrows", &A)
            .finish_non_exhaustive()
    }
}

#[cfg(feature = "quiver")]
impl<const V: usize, const A: usize, const CAP: usize> fmt::Debug
    for crate::quiver::Interpreted<'_, '_, '_, V, A, CAP>
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Interpreted")
            .field("interpretation", self.interpretation())
            .field("capacity", &CAP)
            .field("substitution", self.substitution())
            .field("copied_entries", &self.copied_entries())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for record::Body {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Body")
            .field("arity", &self.arity())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for record::Program {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Program")
            .field("assignment", self.assignment())
            .field("body", self.body())
            .finish_non_exhaustive()
    }
}

impl<W: fmt::Debug> fmt::Debug for record::Record<'_, W> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Record")
            .field("witness", self.witness())
            .field("len", &self.len())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for record::continuation::Continuation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Continuation")
            .field("empty", &self.empty())
            .field("nonempty", self.nonempty())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for sequence_family::Family<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Family")
            .field("source", self.source())
            .field("rows", &self.rows())
            .field("collapsed", &self.collapsed())
            .finish_non_exhaustive()
    }
}

impl<W: fmt::Debug> fmt::Debug for sequence_family::BoundNormal<'_, '_, W> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BoundNormal")
            .field("family", self.family())
            .field("witness", self.witness())
            .field("count", &self.count())
            .field("normal", &self.normal())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for syntax::BoundedFunction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BoundedFunction").finish_non_exhaustive()
    }
}

impl fmt::Debug for syntax::BoundedTokens {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BoundedTokens").finish_non_exhaustive()
    }
}

impl fmt::Debug for telescope::Context {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Context")
            .field("fields", &self.fields())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for telescope::Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Boolean(value) => f.debug_tuple("Boolean").field(value).finish(),
            Self::Length(value) => f.debug_tuple("Length").field(value).finish(),
            Self::Vector(entries) => f.debug_tuple("Vector").field(entries).finish(),
        }
    }
}

impl Clone for telescope::Value {
    fn clone(&self) -> Self {
        match self {
            Self::Boolean(value) => Self::Boolean(*value),
            Self::Length(value) => Self::Length(*value),
            Self::Vector(entries) => Self::Vector(entries.clone()),
        }
    }
}

impl PartialEq for telescope::Value {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Boolean(left), Self::Boolean(right)) => left == right,
            (Self::Length(left), Self::Length(right)) => left == right,
            (Self::Vector(left), Self::Vector(right)) => left == right,
            _ => false,
        }
    }
}

impl Eq for telescope::Value {}

impl fmt::Debug for telescope::Environment<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Environment")
            .field("context", self.context())
            .field("values", &self.values())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for telescope::substitution::Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Parameter(field) => f.debug_tuple("Parameter").field(field).finish(),
            Self::Literal(value) => f.debug_tuple("Literal").field(value).finish(),
        }
    }
}

impl fmt::Debug for telescope::substitution::Substitution<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Substitution")
            .field("source", self.source())
            .field("target", self.target())
            .field("terms", &self.terms())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for telescope::substitution::View<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("View")
            .field("context", self.context())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for vector::Environment {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Environment")
            .field("values", &self.values())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for vector::Program {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Program")
            .field("body", self.body())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for vector::Captured {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Captured")
            .field("source", self.source())
            .field("environment", self.environment())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for vector::Application<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Application")
            .field("index", &self.index())
            .field("value", &self.value())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for vector::CapturedView<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CapturedView")
            .field("source", self.source())
            .field("environment", self.environment())
            .field("field", &self.field())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for vector::ViewApplication<'_, '_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ViewApplication")
            .field("index", &self.index())
            .field("value", &self.value())
            .finish_non_exhaustive()
    }
}
