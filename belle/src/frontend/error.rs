use core::fmt;
use proc_macro2::{Span, TokenStream};

/// The admission boundary that refused a definition.
#[derive(Debug)]
pub enum Error {
    /// The shared Vav token budget was exceeded before recursive parsing.
    TokenBudget(syn::Error),
    /// The stream is outside Belle's bounded grammar.
    Syntax(syn::Error),
    /// Vav refused the generated Rust program.
    Vav(syn::Error),
}

impl Error {
    fn diagnostic(&self) -> &syn::Error {
        match self {
            Self::TokenBudget(error) | Self::Syntax(error) | Self::Vav(error) => error,
        }
    }

    /// Source span of the refusal.
    pub fn span(&self) -> Span {
        self.diagnostic().span()
    }

    /// Render the retained diagnostic for a calling procedural macro.
    pub fn to_compile_error(&self) -> TokenStream {
        self.diagnostic().to_compile_error()
    }
}

impl fmt::Display for Error {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        let boundary = match self {
            Self::TokenBudget(_) => "Belle token budget",
            Self::Syntax(_) => "Belle syntax",
            Self::Vav(_) => "Belle Vav admission",
        };
        write!(output, "{boundary}: {}", self.diagnostic())
    }
}

impl core::error::Error for Error {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        Some(self.diagnostic())
    }
}
