//! Agda contracts on admitted Boolean functions, behind `#[issy::settle]`.
//!
//! A [`Declaration`] binds a [`Contract`], the Agda module, predicate, and
//! proof named by the attribute, to Vav's lowering of the annotated function.
//! [`Declaration::agda`] renders the obligation module and
//! [`Declaration::check_agda`] matches a saved module against the same
//! lowering. Neither checks the named proof; only an explicit Agda run does.
//! [`expand`] is the attribute's expansion. File access, source digests, and
//! checker inputs belong to the `issy` command line.
//!
//! ```
//! use belle::frontend::contract::Declaration;
//!
//! let declaration = Declaration::parse(
//!     r#"module = "VavBoolSpec", predicate = "Meet", proof = "meet-contract""#.parse()?,
//!     "fn meet(x: ::core::primitive::bool, y: ::core::primitive::bool) \
//!      -> ::core::primitive::bool { x && y }"
//!         .parse()?,
//! )?;
//! assert_eq!(declaration.contract().module().as_str(), "VavBoolSpec");
//! let module = declaration.agda()?;
//! assert!(module.as_str().ends_with("obligation = Spec.meet-contract\n"));
//! assert!(declaration.check_agda(module.as_str()).is_ok());
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

use alloc::{format, vec::Vec};
use core::fmt;
use proc_macro2::{Delimiter, Group, Span, TokenStream, TokenTree};
use quote::{quote, quote_spanned};
use vav::fragment::Function;

use super::{Error, post::peel_transparent};

mod arguments;
mod emission;

pub use arguments::{Contract, MAX_NAME_BYTES, ModuleName};
pub use emission::{CheckedModule, EmissionError, MAX_AGDA_BYTES};

/// A contract bound to the lowering of the function it annotates.
///
/// The contract and the lowered term cannot be replaced independently.
/// Admission is syntactic: it assumes `::core` names Rust's standard `core`
/// crate, so that `::core::primitive::bool` is `bool`.
pub struct Declaration {
    contract: Contract,
    term: vav::boolean::Term,
}

impl Declaration {
    /// Admit contract arguments and the annotated function.
    ///
    /// `attribute` holds the tokens inside `#[issy::settle(...)]` and `item`
    /// the function. One bound of [`vav::fragment::bound`] covers both,
    /// counted as though spelled `#[issy::settle(attribute)] item`. Vav parses
    /// the function with [`Function::parse`], whose recursion is bounded by
    /// its depth limit, and admits it.
    ///
    /// # Errors
    /// [`Error::TokenBudget`] when the annotated function exceeds the bound,
    /// [`Error::Syntax`] for malformed, unknown, duplicate, or missing contract
    /// arguments, and [`Error::Vav`] when Vav refuses the function.
    pub fn parse(attribute: TokenStream, item: TokenStream) -> Result<Self, Error> {
        Self::admit(attribute, item).map(|(declaration, _)| declaration)
    }

    fn admit(attribute: TokenStream, item: TokenStream) -> Result<(Self, Function), Error> {
        vav::fragment::bound(&quote!(#[issy::settle(#attribute)] #item))
            .map_err(|refusal| Error::TokenBudget(refusal.into()))?;
        let contract = arguments::parse(attribute).map_err(Error::Syntax)?;
        let function = Function::parse(item).map_err(|refusal| Error::Vav(refusal.into()))?;
        let program = vav::boolean::Program::admit(&function).map_err(Error::Vav)?;
        let declaration = Self {
            contract,
            term: program.lower(),
        };
        Ok((declaration, function))
    }

    /// The Agda references this declaration attaches.
    pub fn contract(&self) -> &Contract {
        &self.contract
    }

    /// Number of function inputs, in declaration order.
    pub fn arity(&self) -> usize {
        self.term.arity()
    }
}

impl fmt::Debug for Declaration {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        output
            .debug_struct("Declaration")
            .field("contract", &self.contract)
            .field("arity", &self.arity())
            .finish_non_exhaustive()
    }
}

/// Expand `#[issy::settle(...)]` on a function.
///
/// The expansion is the item preceded by one `doc` attribute holding the
/// generated obligation module. A constant first in its body assigns `true` to
/// each spelled type, so it fails to compile unless every one is the primitive
/// `bool`. It adds no other paths, reads no files or environment, and runs no
/// checker. It establishes admission only.
///
/// Parsing recurses as in [`Declaration::parse`]; the item is emitted from its
/// own tokens, without invisible groups that enclose it or its body.
///
/// # Errors
/// Those of [`Declaration::parse`]. An emission failure, which the layout
/// check exists to catch, is reported as [`Error::Vav`] at the call site.
pub fn expand(attribute: TokenStream, item: TokenStream) -> Result<TokenStream, Error> {
    let (declaration, function) = Declaration::admit(attribute, item.clone())?;
    let module = declaration
        .agda()
        .map_err(|error| Error::Vav(syn::Error::new(Span::call_site(), error)))?;
    let documentation = format!(
        "\nAgda declaration (requires an explicit checker run):\n\n```text\n{}```\n",
        module.as_str()
    );
    let function = checked(item, &primitive_check(&function))?;
    Ok(quote!(#[doc = #documentation] #function))
}

// Only the primitive `bool` accepts `true`, so a stand-in for `core` fails here.
// The check repeats each spelled type with its own spans and resolution.
fn primitive_check(function: &Function) -> TokenStream {
    let checks = function.types().map(|ty| {
        let tokens = ty.tokens();
        quote_spanned!(ty.span()=> let _: #tokens = true;)
    });
    quote!(const _: () = { #(#checks)* };)
}

// An admitted item ends in its body, which receives `check` first.
fn checked(item: TokenStream, check: &TokenStream) -> Result<TokenStream, Error> {
    let mut tokens: Vec<TokenTree> = peel_transparent(item)?.0.into_iter().collect();
    let body = match tokens.pop() {
        Some(last) => peel_transparent(last.into())?.0,
        None => TokenStream::new(),
    };
    let mut body = body.into_iter();
    let body = match (body.next(), body.next()) {
        (Some(TokenTree::Group(body)), None) if body.delimiter() == Delimiter::Brace => body,
        _ => {
            return Err(Error::Vav(syn::Error::new(
                Span::call_site(),
                "an admitted function ends in its body",
            )));
        }
    };
    let stream = body.stream();
    let mut block = Group::new(Delimiter::Brace, quote!(#check #stream));
    block.set_span(body.span());
    tokens.push(TokenTree::Group(block));
    Ok(tokens.into_iter().collect())
}
