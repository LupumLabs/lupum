//! Bounded Isabelle-like Boolean definitions and expressions admitted through Vav.
//!
//! ```text
//! definition choose (condition :: bool) (value :: bool) where
//!   if condition then value else False
//! ```
//!
//! Parameters retain declaration order. Expressions contain `True`, `False`,
//! parameter references, parentheses, and total `if ... then ... else ...`.
//! Vav owns parameter resolution and lowering. [`expand`] also supports `term`
//! expressions whose Boolean identifiers resolve in the caller's Rust scope.
//! `assert definition` asks Rust to check all Boolean inputs at compile time.
//! Expansion does not inspect runtime values or invoke an external prover.
//!
//! ```
//! use belle::frontend::Definition;
//!
//! let definition = Definition::parse(
//!     "definition invert (value :: bool) where if value then False else True".parse()?,
//! )?;
//! let term = definition.program().lower();
//! assert_eq!(term.apply(&[false]), Ok(true));
//! assert_eq!(term.apply(&[true]), Ok(false));
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

use core::fmt;
use proc_macro2::{Ident, TokenStream};

pub mod contract;
mod error;
mod post;
mod syntax;

pub use error::Error;
pub use post::expand_post;

/// Maximum byte length of a definition or parameter identifier, including raw prefixes.
pub const MAX_IDENTIFIER_BYTES: usize = 64;
/// Maximum expression nesting levels, including parentheses; Vav's shared limit.
pub const MAX_EXPRESSION_DEPTH: usize = vav::admission::MAX_DEPTH;

/// Refuse an identifier longer than [`MAX_IDENTIFIER_BYTES`], counting any raw prefix.
fn bounded_identifier(identifier: &Ident) -> syn::Result<()> {
    // Streaming the spelling bounds the work before any allocation.
    if fmt::write(
        &mut IdentifierLength(0, MAX_IDENTIFIER_BYTES),
        format_args!("{identifier}"),
    )
    .is_err()
    {
        return Err(syn::Error::new(
            identifier.span(),
            "identifier exceeds 64 bytes",
        ));
    }
    Ok(())
}

// A reference may add `r#` to a longest admitted non-raw declaration.
fn bounded_reference(identifier: &Ident) -> syn::Result<()> {
    if fmt::write(
        &mut IdentifierLength(0, MAX_IDENTIFIER_BYTES + 2),
        format_args!("{identifier}"),
    )
    .is_err()
    {
        return Err(syn::Error::new(
            identifier.span(),
            "postcondition reference exceeds 66 bytes",
        ));
    }
    Ok(())
}

struct IdentifierLength(usize, usize);

impl fmt::Write for IdentifierLength {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.0 = self.0.checked_add(text.len()).ok_or(fmt::Error)?;
        if self.0 > self.1 {
            return Err(fmt::Error);
        }
        Ok(())
    }
}

/// Expand a definition, finite assertion, or `term` through Vav admission.
///
/// Terms resolve Boolean identifiers in the caller's Rust scope. Each reference
/// occurrence occupies its own Vav parameter, including repeated spellings;
/// Vav admits at most eight parameters. Rust checks the captured values' types.
/// The expansion emits ordinary Rust, with no runtime parser or Vav evaluator.
/// `assert definition` emits a const-callable function and compile-time checks
/// of every Boolean assignment, at most 256. False results fail compilation.
/// With `core`'s own `panic!` they report the name and assignment; if a stand-in
/// `panic!` returns, the path-free index check still fails them, without the
/// assignment. Ordinary admission alone establishes no proposition; assertions
/// rely on Rust constant evaluation, not the implication kernel or a prover.
///
/// Parsing recurses only through Belle's expression depth and Vav's fragment
/// depth, each [`MAX_EXPRESSION_DEPTH`] levels.
///
/// # Errors
/// Refuses excessive tokens, unsupported syntax, and Vav admission failures.
pub fn expand(tokens: TokenStream) -> Result<TokenStream, Error> {
    vav::syntax::BoundedTokens::new(tokens.clone()).map_err(Error::TokenBudget)?;
    let input: syntax::Input = syn::parse2(tokens).map_err(Error::Syntax)?;
    match input {
        syntax::Input::Definition(syntax) => {
            let definition = admit(syntax)?;
            Ok(definition.rust())
        }
        syntax::Input::Assertion(syntax) => {
            let definition = admit(syntax)?;
            Ok(definition.syntax.assertion())
        }
        syntax::Input::Term(term) => {
            // Each occurrence is one Vav parameter; say so in the term's own words.
            if let Some(excess) = term.excess_capture() {
                return Err(Error::Vav(syn::Error::new(
                    excess.span(),
                    "a term captures at most eight identifier occurrences, counting repeats",
                )));
            }
            vav::boolean::Program::parse(term.definition()).map_err(Error::Vav)?;
            Ok(term.rust())
        }
    }
}

fn admit(syntax: syntax::Definition) -> Result<Definition, Error> {
    let program = vav::boolean::Program::parse(syntax.rust()).map_err(Error::Vav)?;
    Ok(Definition { syntax, program })
}

/// One admitted definition and the Vav program produced from its Rust projection.
pub struct Definition {
    syntax: syntax::Definition,
    program: vav::boolean::Program,
}

impl Definition {
    /// Admit a complete definition through the shared token budget and Vav checker.
    ///
    /// Parsing recurses as in [`expand`].
    ///
    /// # Errors
    /// Refuses excessive tokens, unsupported syntax, and Vav admission failures.
    /// Tokenization and its allocation precede this boundary.
    pub fn parse(tokens: TokenStream) -> Result<Self, Error> {
        vav::syntax::BoundedTokens::new(tokens.clone()).map_err(Error::TokenBudget)?;
        let syntax: syntax::Definition = syn::parse2(tokens).map_err(Error::Syntax)?;
        admit(syntax)
    }

    /// The declared Rust identifier, retaining its source span and hygiene.
    pub fn name(&self) -> &Ident {
        &self.syntax.name
    }

    /// Regenerate the exact function syntax admitted by Vav at construction.
    ///
    /// Locals share a hygiene context and retain their source locations.
    pub fn rust(&self) -> TokenStream {
        self.syntax.rust()
    }

    /// Borrow the admitted program, with parameters in declaration order.
    pub fn program(&self) -> &vav::boolean::Program {
        &self.program
    }

    /// Transfer the admitted program to Vav's quotation or capture APIs.
    pub fn into_program(self) -> vav::boolean::Program {
        self.program
    }
}
