//! Signature and binder admission shared by Vav fragments and their frontends.
//!
//! One implementation decides which function shapes, binder identities, type
//! spellings, and nesting levels are admitted. Each consumer adds only its own
//! type, return, and body policy.

use proc_macro2::Ident;
use syn::{FnArg, Pat, PatIdent, PatType, Result, Type, ext::IdentExt};
use unicode_normalization::UnicodeNormalization;

/// Maximum number of function inputs in every Boolean fragment.
pub const MAX_INPUTS: usize = 8;

/// Maximum number of expression nesting levels, including the outermost level.
pub const MAX_DEPTH: usize = 32;

/// Zero-based nesting level of an admitted expression.
///
/// Every value is an admitted level: [`Depth::ROOT`] is the first of
/// [`MAX_DEPTH`] levels, and [`Depth::nested`] refuses the next one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Depth(usize);

impl Depth {
    /// The outermost expression.
    pub const ROOT: Self = Self(0);

    /// The level of a direct subexpression.
    ///
    /// Returns `None` when that level would exceed [`MAX_DEPTH`] levels.
    #[must_use]
    pub const fn nested(self) -> Option<Self> {
        if self.0 + 1 < MAX_DEPTH {
            Some(Self(self.0 + 1))
        } else {
            None
        }
    }
}

/// Identity of a named binder: the raw prefix is removed, then Unicode NFC applies.
///
/// Compiler macro input is NFC-normalized; tokens parsed from text are not.
/// Comparing binders, never spellings, gives both sources one identity.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Binder(String);

impl Binder {
    /// Normalized name, without a raw prefix.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl From<&Ident> for Binder {
    fn from(identifier: &Ident) -> Self {
        Self(identifier.unraw().to_string().nfc().collect())
    }
}

/// Path spelling of a recognized primitive type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Spelling {
    /// The bare name, which a type in the caller's scope can shadow.
    Bare,
    /// `::core::primitive::` followed by the name.
    Core,
    /// `::std::primitive::` followed by the name.
    Std,
}

/// Recognize a path to the primitive type `name`, without generic arguments.
///
/// Only the three [`Spelling`] forms are recognized; a qualified self type,
/// a relative module path, or a grouped type is refused.
pub fn primitive(ty: &Type, name: &str) -> Option<Spelling> {
    let Type::Path(path) = ty else { return None };
    let segments = &path.path.segments;
    if path.qself.is_some() || segments.iter().any(|segment| !segment.arguments.is_none()) {
        return None;
    }
    let spelling = match (path.path.leading_colon.is_some(), segments.len()) {
        (false, 1) => Spelling::Bare,
        (true, 3) if segments[1].ident == "primitive" => {
            if segments[0].ident == "core" {
                Spelling::Core
            } else if segments[0].ident == "std" {
                Spelling::Std
            } else {
                return None;
            }
        }
        _ => return None,
    };
    (segments.last()?.ident == name).then_some(spelling)
}

/// Recognize a path to the primitive Boolean type; see [`primitive`].
pub fn boolean(ty: &Type) -> Option<Spelling> {
    primitive(ty, "bool")
}

/// Admit a plain named binding: no attributes, `ref`, or subpattern.
///
/// A `mut` binding is admitted; a fragment that refuses it reads
/// [`PatIdent::mutability`].
///
/// # Errors
/// Refuses any other pattern at its source span.
pub fn binding(pattern: &Pat) -> Result<&PatIdent> {
    let Pat::Ident(binding) = pattern else {
        return Err(syn::Error::new_spanned(
            pattern,
            "expected a named parameter",
        ));
    };
    if !binding.attrs.is_empty() || binding.by_ref.is_some() || binding.subpat.is_some() {
        return Err(syn::Error::new_spanned(
            pattern,
            "expected a plain parameter binding",
        ));
    }
    Ok(binding)
}

/// One input of an admitted [`Signature`].
pub struct Parameter<'a> {
    binder: Binder,
    binding: &'a PatIdent,
    argument: &'a PatType,
}

impl<'a> Parameter<'a> {
    /// Identity used for every comparison with this parameter.
    pub fn binder(&self) -> &Binder {
        &self.binder
    }

    /// The source binding, retaining its spelling, span, and `mut` marker.
    pub fn binding(&self) -> &'a PatIdent {
        self.binding
    }

    /// The complete typed argument, for diagnostics.
    pub fn argument(&self) -> &'a PatType {
        self.argument
    }

    /// The declared type, which the consuming fragment classifies.
    pub fn ty(&self) -> &'a Type {
        &self.argument.ty
    }
}

/// A function signature in the shape that every fragment admits.
///
/// The function is safe, synchronous, and monomorphic, with at most
/// [`MAX_INPUTS`] typed inputs in declaration order. Each input is a plain
/// named [`binding`] without attributes; binders are distinct as [`Binder`]s.
/// Parameter types, the return type, and function attributes remain the
/// consuming fragment's decision.
pub struct Signature<'a> {
    parameters: Vec<Parameter<'a>>,
}

impl<'a> Signature<'a> {
    /// Admit the shared signature shape.
    ///
    /// # Errors
    /// Refuses qualifiers, generics, excess inputs, receivers, parameter
    /// attributes, non-binding patterns, and duplicate binders at their spans.
    pub fn admit(signature: &'a syn::Signature) -> Result<Self> {
        if signature.asyncness.is_some()
            || signature.unsafety.is_some()
            || signature.abi.is_some()
            || signature.variadic.is_some()
            || !signature.generics.params.is_empty()
            || signature.generics.where_clause.is_some()
        {
            return Err(syn::Error::new_spanned(
                signature,
                "expected a safe, synchronous, monomorphic Rust function",
            ));
        }
        if let Some(excess) = signature.inputs.iter().nth(MAX_INPUTS) {
            return Err(syn::Error::new_spanned(
                excess,
                "at most eight parameters are admitted",
            ));
        }
        let mut parameters: Vec<Parameter<'a>> = Vec::with_capacity(signature.inputs.len());
        for input in &signature.inputs {
            let FnArg::Typed(argument) = input else {
                return Err(syn::Error::new_spanned(input, "receivers are not admitted"));
            };
            if !argument.attrs.is_empty() {
                return Err(syn::Error::new_spanned(
                    argument,
                    "parameter attributes are not admitted",
                ));
            }
            let binding = binding(&argument.pat)?;
            let binder = Binder::from(&binding.ident);
            if parameters
                .iter()
                .any(|parameter| parameter.binder == binder)
            {
                return Err(syn::Error::new_spanned(binding, "duplicate parameter"));
            }
            parameters.push(Parameter {
                binder,
                binding,
                argument,
            });
        }
        Ok(Self { parameters })
    }

    /// Admitted inputs, in declaration order.
    pub fn parameters(&self) -> &[Parameter<'a>] {
        &self.parameters
    }

    /// Declaration index of the parameter with this identity.
    pub fn position(&self, binder: &Binder) -> Option<usize> {
        self.parameters
            .iter()
            .position(|parameter| &parameter.binder == binder)
    }
}
