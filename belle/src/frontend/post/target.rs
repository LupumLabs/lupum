//! The admitted `issy::post` target: named parameters and one signature profile.
//!
//! [`Target::classify`] is the only reader of the annotated signature's types.
//! Both predicate forms consume the resulting [`Profile`] and [`Observation`]s.
//! Parameter positions and the cell have private fields, so an observation the
//! profile does not offer has no constructor outside this module.
//! Observation types are copied from the signature; this module writes no path.

use alloc::{
    format,
    string::{String, ToString},
    vec::Vec,
};
use proc_macro2::{Ident, Span, TokenStream};
use quote::{ToTokens, format_ident};
use syn::{FnArg, Path, PathArguments, ReturnType, Signature, Type, ext::IdentExt};

use vav::admission::{self, Binder, Signature as AdmittedSignature};

use super::super::bounded_identifier;

/// Distinct parameter names in source order and their signature class.
pub(super) struct Target {
    names: Vec<Ident>,
    binders: Vec<Binder>,
    profile: Profile,
    // Each input's value type as written: a cell's referent, else the input's type.
    values: Vec<Type>,
    output: Type,
    returned: Returned,
}

/// Signature classes admitted by `issy::post`. No other target shape exists.
#[derive(Clone, Copy)]
pub(super) enum Profile {
    /// Boolean inputs, at most one `&mut bool`, and a Boolean carrier.
    Boolean(Boolean),
    /// Boolean or `u32` inputs, one or two `&mut u32`, and `Result<u32, u32>`.
    Word(Word),
    /// `bool`, `u32`, `Option<u32>` or named inputs, no `&mut`, and a named return.
    /// Only an Isar statement observes it: entry values and the return.
    Outcome,
}

/// The profile of every closure predicate.
#[derive(Clone, Copy)]
pub(super) struct Boolean {
    cell: Option<Cell>,
    carrier: Carrier,
}

/// Return carrier of a Boolean profile.
#[derive(Clone, Copy)]
pub(super) enum Carrier {
    /// `bool`.
    Bool,
    /// `Result<bool, bool>`.
    Result,
}

/// A profile that only an Isar statement observes.
#[derive(Clone, Copy)]
pub(super) struct Word {
    cell: Cell,
    // A second `&mut u32` after `cell`; its final is the last observation.
    second: Option<Cell>,
    // Bit `i` marks a `u32` input at position `i`; classification requires each cell's.
    words: u8,
}

/// A parameter position of the target.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Parameter(usize);

/// A mutable parameter and its order among the mutable parameters.
#[derive(Clone, Copy)]
pub(super) struct Cell(Parameter, Rank);

/// Order of a cell among the mutable parameters, in source order.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Rank {
    First,
    Second,
}

/// A linked-predicate argument. Declaration order is the checker's argument order.
#[derive(Clone, Copy)]
pub(super) enum Observation {
    /// Value of a parameter on entry.
    Entry(Parameter),
    /// Complete return value.
    Returned,
    /// Value of the cell on exit.
    Final(Cell),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Scalar {
    Bool,
    U32,
}

enum Returned {
    Bool,
    // The `Result` path as written, without its generic arguments.
    Result(Scalar, Path),
    Named,
}

impl Target {
    /// Admit a signature into exactly one profile.
    ///
    /// # Errors
    /// Refuses signatures outside every profile, spanned on the offending part.
    pub(super) fn classify(signature: &Signature) -> syn::Result<Self> {
        // Refuse the spelling before NFC normalization allocates a binder.
        for input in &signature.inputs {
            if let FnArg::Typed(argument) = input
                && let syn::Pat::Ident(binding) = argument.pat.as_ref()
            {
                bounded_identifier(&binding.ident)?;
            }
        }
        let admitted = AdmittedSignature::admit(signature)?;
        if admitted.parameters().is_empty() {
            return Err(syn::Error::new_spanned(
                signature,
                "expected a safe synchronous nongeneric function with one to eight inputs",
            ));
        }
        let (returned, output) = Returned::parse(&signature.output)?;
        let mut names: Vec<Ident> = Vec::new();
        let mut binders = Vec::new();
        let mut values = Vec::new();
        let mut cell = None;
        let mut second = None;
        let mut words = 0_u8;
        // No `Option<u32>` or named input.
        let mut scalar_only = true;
        for input in admitted.parameters() {
            let name = input.binding().ident.clone();
            let ty = input.ty();
            let parameter = Parameter(names.len());
            let mut value = ty;
            let scalar = if let Type::Reference(reference) = ty
                && reference.mutability.is_some()
                && reference.lifetime.is_none()
                && second.is_none()
                && let Some(scalar) = Scalar::parse(&reference.elem)
            {
                // `widen` admits a second cell only in the word profile.
                if cell.is_none() {
                    cell = Some(Cell(parameter, Rank::First));
                } else {
                    second = Some(Cell(parameter, Rank::Second));
                }
                value = &reference.elem;
                Some(scalar)
            } else if let Some(scalar) = Scalar::parse(ty) {
                Some(scalar)
            } else if optional_word(ty) || named_type(ty) {
                scalar_only = false;
                None
            } else {
                return Err(syn::Error::new_spanned(
                    ty,
                    "expected bool, u32, Option<u32>, a named type, or one of at most two mutable scalar inputs",
                ));
            };
            if scalar == Some(Scalar::U32) {
                words |= parameter.bit();
            }
            binders.push(input.binder().clone());
            names.push(name);
            values.push(value.clone());
        }
        let profile = match (&returned, cell) {
            (Returned::Bool, cell) if words == 0 && scalar_only => Profile::Boolean(Boolean {
                cell,
                carrier: Carrier::Bool,
            }),
            (Returned::Result(Scalar::Bool, _), cell) if words == 0 && scalar_only => {
                Profile::Boolean(Boolean {
                    cell,
                    carrier: Carrier::Result,
                })
            }
            (Returned::Result(Scalar::U32, _), Some(cell))
                if words & cell.0.bit() != 0 && scalar_only =>
            {
                Profile::Word(Word {
                    cell,
                    second: None,
                    words,
                })
            }
            (Returned::Named, None) => Profile::Outcome,
            (Returned::Named, Some(_)) => return Err(outcome_refusal(signature)),
            _ if !scalar_only => return Err(outcome_refusal(signature)),
            _ => {
                return Err(syn::Error::new_spanned(
                    signature,
                    "u32 observations require an Isar statement, one or two &mut u32, and Result<u32, u32>",
                ));
            }
        };
        let profile = widen(profile, second, signature)?;
        Ok(Self {
            names,
            binders,
            profile,
            values,
            output: output.clone(),
            returned,
        })
    }

    pub(super) const fn profile(&self) -> Profile {
        self.profile
    }

    pub(super) fn names(&self) -> &[Ident] {
        &self.names
    }

    /// Position of a parameter, compared by its normalized binder identity.
    pub(super) fn parameter(&self, name: &Ident) -> Option<Parameter> {
        let binder = Binder::from(name);
        self.binders
            .iter()
            .position(|parameter| parameter == &binder)
            .map(Parameter)
    }

    /// Every observation the profile offers, in predicate argument order.
    pub(super) fn observations(&self) -> impl Iterator<Item = Observation> {
        let cell = match self.profile {
            Profile::Boolean(profile) => profile.cell,
            Profile::Word(profile) => Some(profile.cell),
            Profile::Outcome => None,
        };
        let second = match self.profile {
            Profile::Word(profile) => profile.second,
            Profile::Boolean(_) | Profile::Outcome => None,
        };
        (0..self.names.len())
            .map(|index| Observation::Entry(Parameter(index)))
            .chain([Observation::Returned])
            .chain(cell.map(Observation::Final))
            .chain(second.map(Observation::Final))
    }

    /// The checker's name for an observation. It is always [`reserved`].
    ///
    /// Injective over [`Self::observations`]: prefixes separate the variants,
    /// and parameter names are distinct after raw prefixes are removed.
    pub(super) fn spelling(&self, observation: Observation) -> String {
        match observation {
            Observation::Entry(Parameter(index)) => {
                format!("entry_{}", self.names[index].unraw())
            }
            Observation::Returned => String::from("returned"),
            Observation::Final(Cell(Parameter(index), _)) => {
                format!("final_{}", self.names[index].unraw())
            }
        }
    }

    /// Rust type of an observation in the linked predicate: the signature's
    /// tokens with their spans, so it resolves where the signature's type does.
    pub(super) fn ty(&self, observation: Observation) -> TokenStream {
        match observation {
            Observation::Entry(Parameter(index))
            | Observation::Final(Cell(Parameter(index), _)) => self.values[index].to_token_stream(),
            Observation::Returned => self.output.to_token_stream(),
        }
    }

    /// The returned `Result` path as written, without generic arguments, for
    /// naming its variants. `None` unless the return is a `Result`.
    pub(super) fn result_path(&self) -> Option<&Path> {
        match &self.returned {
            Returned::Result(_, path) => Some(path),
            Returned::Bool | Returned::Named => None,
        }
    }
}

fn outcome_refusal(signature: &Signature) -> syn::Error {
    syn::Error::new_spanned(
        signature,
        "Option<u32> and named observations require an Isar statement, no &mut input, and a named return",
    )
}

/// Whether a word has the shape of a checker observation name.
///
/// Such a word in Isar text must be one of the target's spellings.
pub(super) fn reserved(word: &str) -> bool {
    word == "returned" || word.starts_with("entry_") || word.starts_with("final_")
}

impl Boolean {
    pub(super) const fn cell(self) -> Option<Cell> {
        self.cell
    }

    pub(super) const fn carrier(self) -> Carrier {
        self.carrier
    }
}

impl Cell {
    pub(super) const fn parameter(self) -> Parameter {
        self.0
    }
}

impl Parameter {
    // At most eight inputs are admitted, so every position fits in a byte mask.
    const fn bit(self) -> u8 {
        1 << self.0
    }
}

impl Observation {
    /// Hygienic predicate parameter that carries this observation.
    pub(super) fn binding(self) -> Ident {
        match self {
            Self::Entry(Parameter(index)) => {
                format_ident!("__issy_entry_{index}", span = Span::mixed_site())
            }
            Self::Returned => Ident::new("__issy_returned", Span::mixed_site()),
            Self::Final(Cell(_, Rank::First)) => Ident::new("__issy_final", Span::mixed_site()),
            Self::Final(Cell(Parameter(index), Rank::Second)) => {
                format_ident!("__issy_final_{index}", span = Span::mixed_site())
            }
        }
    }
}

/// Admit a second cell only as a `u32` cell of the word profile.
fn widen(profile: Profile, second: Option<Cell>, signature: &Signature) -> syn::Result<Profile> {
    match profile {
        Profile::Word(word) if second.is_some_and(|cell| word.words & cell.0.bit() != 0) => {
            Ok(Profile::Word(Word { second, ..word }))
        }
        other if second.is_none() => Ok(other),
        _ => Err(syn::Error::new_spanned(
            signature,
            "a second mutable input requires an Isar statement, two &mut u32, and Result<u32, u32>",
        )),
    }
}

impl Returned {
    fn parse(output: &ReturnType) -> syn::Result<(Self, &Type)> {
        if let ReturnType::Type(_, ty) = output {
            if Scalar::parse(ty) == Some(Scalar::Bool) {
                return Ok((Self::Bool, ty));
            }
            if let Type::Path(path) = ty.as_ref()
                && path.qself.is_none()
            {
                let segments = &path.path.segments;
                let named = (path.path.leading_colon.is_none() && segments.len() == 1)
                    || (path.path.leading_colon.is_some()
                        && segments.len() == 3
                        && matches!(segments[0].ident.to_string().as_str(), "core" | "std")
                        && segments[0].arguments.is_empty()
                        && segments[1].ident == "result"
                        && segments[1].arguments.is_empty());
                if named
                    && let Some(last) = segments.last()
                    && last.ident == "Result"
                    && let syn::PathArguments::AngleBracketed(arguments) = &last.arguments
                    && arguments.colon2_token.is_none()
                    && arguments.args.len() == 2
                    && let syn::GenericArgument::Type(ok) = &arguments.args[0]
                    && let Some(scalar) = Scalar::parse(ok)
                    && let syn::GenericArgument::Type(err) = &arguments.args[1]
                    && Scalar::parse(err) == Some(scalar)
                {
                    let mut variants = path.path.clone();
                    if let Some(last) = variants.segments.last_mut() {
                        last.arguments = PathArguments::None;
                    }
                    return Ok((Self::Result(scalar, variants), ty));
                }
            }
            if named_type(ty) {
                return Ok((Self::Named, ty));
            }
        }
        Err(syn::Error::new_spanned(
            output,
            "expected bool, Result<bool, bool>, Result<u32, u32>, or a named return",
        ))
    }
}

/// Rust primitive type names; none of them is a named type.
const PRIMITIVES: &[&str] = &[
    "bool", "char", "str", "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64",
    "i128", "isize", "f16", "f32", "f64", "f128",
];

/// A one-identifier, argument-free type path that names no primitive and not `Self`.
///
/// The checker, not this frontend, resolves the name to a declaration.
fn named_type(ty: &Type) -> bool {
    let Type::Path(path) = ty else { return false };
    path.path
        .get_ident()
        .filter(|_| path.qself.is_none())
        .is_some_and(|name| {
            let spelling = name.unraw().to_string();
            spelling != "Self" && !PRIMITIVES.contains(&spelling.as_str())
        })
}

/// `Option<u32>`, spelled bare or through `core`/`std`.
fn optional_word(ty: &Type) -> bool {
    let Type::Path(path) = ty else { return false };
    let segments = &path.path.segments;
    let named = (path.path.leading_colon.is_none() && segments.len() == 1)
        || (path.path.leading_colon.is_some()
            && segments.len() == 3
            && matches!(segments[0].ident.to_string().as_str(), "core" | "std")
            && segments[0].arguments.is_empty()
            && segments[1].ident == "option"
            && segments[1].arguments.is_empty());
    if path.qself.is_none()
        && named
        && let Some(last) = segments.last()
        && last.ident == "Option"
        && let syn::PathArguments::AngleBracketed(arguments) = &last.arguments
        && arguments.colon2_token.is_none()
        && arguments.args.len() == 1
        && let syn::GenericArgument::Type(payload) = &arguments.args[0]
    {
        return Scalar::parse(payload) == Some(Scalar::U32);
    }
    false
}

impl Scalar {
    fn parse(ty: &Type) -> Option<Self> {
        // Spelling admission is shared; compiler-resolved types remain Horatio's boundary.
        if admission::boolean(ty).is_some() {
            Some(Self::Bool)
        } else if admission::primitive(ty, "u32").is_some() {
            Some(Self::U32)
        } else {
            None
        }
    }
}
