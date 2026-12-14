use alloc::{borrow::ToOwned, format, string::String};
use core::fmt;
use proc_macro2::{Ident, Span, TokenStream, TokenTree};
use syn::{
    Lit, LitStr, Token,
    ext::IdentExt,
    parse::{Parse, ParseStream},
};

/// Maximum byte length of an Agda module, predicate, or proof reference.
pub const MAX_NAME_BYTES: usize = 128;

/// A dotted ASCII Agda module reference of at most [`MAX_NAME_BYTES`].
///
/// Each segment starts with an ASCII letter and continues with ASCII letters
/// and digits. Agda owns resolution; this grammar only excludes injection.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ModuleName(String);

impl ModuleName {
    /// Admit `text` when it satisfies the module grammar.
    pub fn parse(text: &str) -> Option<Self> {
        (text.len() <= MAX_NAME_BYTES && text.split('.').all(module_segment))
            .then(|| Self(text.to_owned()))
    }

    /// The admitted spelling.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for ModuleName {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        output.write_str(self.as_str())
    }
}

fn module_segment(part: &str) -> bool {
    part.as_bytes().first().is_some_and(u8::is_ascii_alphabetic)
        && part.bytes().all(|byte| byte.is_ascii_alphanumeric())
}

/// An undotted Agda definition reference; hyphens are allowed after the first letter.
#[derive(Clone, Debug, Eq, PartialEq)]
struct DefinitionName(String);

impl DefinitionName {
    fn parse(text: &str) -> Option<Self> {
        (text.len() <= MAX_NAME_BYTES
            && text.as_bytes().first().is_some_and(u8::is_ascii_alphabetic)
            && text
                .bytes()
                .all(|byte| byte.is_ascii_alphanumeric() || byte == b'-'))
        .then(|| Self(text.to_owned()))
    }
}

/// The Agda module, predicate, and proof named by one contract.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Contract {
    module: ModuleName,
    predicate: DefinitionName,
    proof: DefinitionName,
}

impl Contract {
    /// The module imported as `Spec` by the generated obligation.
    pub fn module(&self) -> &ModuleName {
        &self.module
    }

    /// The predicate applied to the generated implementation.
    pub fn predicate(&self) -> &str {
        &self.predicate.0
    }

    /// The definition expected to inhabit the predicate's application.
    pub fn proof(&self) -> &str {
        &self.proof.0
    }
}

/// Parse `module = "..", predicate = "..", proof = ".."`, in any order.
///
/// Each key is required exactly once with a plain string literal. Unknown
/// keys are refused, so a later key cannot already occur with another meaning.
pub(super) fn parse(attribute: TokenStream) -> syn::Result<Contract> {
    syn::parse2::<Arguments>(attribute).map(|Arguments(contract)| contract)
}

#[derive(Clone, Copy)]
enum Key {
    Module,
    Predicate,
    Proof,
}

impl Key {
    const ALL: [Self; 3] = [Self::Module, Self::Predicate, Self::Proof];

    fn name(self) -> &'static str {
        match self {
            Self::Module => "module",
            Self::Predicate => "predicate",
            Self::Proof => "proof",
        }
    }

    fn classify(identifier: &Ident) -> Option<Self> {
        Self::ALL.into_iter().find(|key| identifier == key.name())
    }
}

struct Arguments(Contract);

impl Parse for Arguments {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        let mut module = None;
        let mut predicate = None;
        let mut proof = None;
        while !input.is_empty() {
            let identifier = input.call(Ident::parse_any).map_err(|_| {
                refusal(
                    input,
                    "expected a contract argument: `module`, `predicate`, or `proof`",
                )
            })?;
            // The span locates the key; an identifier has no length bound.
            let key = Key::classify(&identifier).ok_or_else(|| {
                syn::Error::new(
                    identifier.span(),
                    "unknown contract argument; expected `module`, `predicate`, or `proof`",
                )
            })?;
            let present = match key {
                Key::Module => module.is_some(),
                Key::Predicate => predicate.is_some(),
                Key::Proof => proof.is_some(),
            };
            if present {
                return Err(syn::Error::new(
                    identifier.span(),
                    format!("duplicate contract argument `{}`", key.name()),
                ));
            }
            if !input.peek(Token![=]) {
                return Err(refusal(
                    input,
                    format!("expected `=` after contract argument `{}`", key.name()),
                ));
            }
            input.parse::<Token![=]>()?;
            let value = string(input, key)?;
            let text = value.value();
            match key {
                Key::Module => {
                    module = Some(ModuleName::parse(&text).ok_or_else(|| invalid(key, &value))?);
                }
                Key::Predicate => {
                    predicate =
                        Some(DefinitionName::parse(&text).ok_or_else(|| invalid(key, &value))?);
                }
                Key::Proof => {
                    proof = Some(DefinitionName::parse(&text).ok_or_else(|| invalid(key, &value))?);
                }
            }
            if !input.is_empty() {
                if !input.peek(Token![,]) {
                    return Err(refusal(
                        input,
                        format!("expected `,` after contract argument `{}`", key.name()),
                    ));
                }
                input.parse::<Token![,]>()?;
            }
        }
        let missing = |key: Key| {
            syn::Error::new(
                Span::call_site(),
                format!("missing contract argument `{}`", key.name()),
            )
        };
        Ok(Self(Contract {
            module: module.ok_or_else(|| missing(Key::Module))?,
            predicate: predicate.ok_or_else(|| missing(Key::Predicate))?,
            proof: proof.ok_or_else(|| missing(Key::Proof))?,
        }))
    }
}

// A suffixed string is a different literal kind, not a spelling of the name.
fn string(input: ParseStream<'_>, key: Key) -> syn::Result<LitStr> {
    let expected = || {
        format!(
            "contract argument `{}` expects a string literal",
            key.name()
        )
    };
    match input.parse::<Lit>() {
        Ok(Lit::Str(value)) if value.suffix().is_empty() => Ok(value),
        Ok(other) => Err(syn::Error::new(other.span(), expected())),
        Err(_) => Err(refusal(input, expected())),
    }
}

// Span the whole next token tree, so a group is reported entire.
fn refusal(input: ParseStream<'_>, message: impl fmt::Display) -> syn::Error {
    match input.fork().parse::<TokenTree>() {
        Ok(tree) => syn::Error::new(tree.span(), message),
        Err(_) => input.error(message),
    }
}

fn invalid(key: Key, value: &LitStr) -> syn::Error {
    let grammar = match key {
        Key::Module => {
            "a dotted ASCII Agda module name, each segment a letter followed by letters and digits"
        }
        Key::Predicate | Key::Proof => {
            "an ASCII Agda name, a letter followed by letters, digits, and hyphens"
        }
    };
    syn::Error::new(
        value.span(),
        format!(
            "contract argument `{}` expects {grammar}, at most {MAX_NAME_BYTES} bytes",
            key.name()
        ),
    )
}
