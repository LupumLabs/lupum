use std::{borrow::Cow, error::Error, fmt};

use belle::frontend::{
    self,
    contract::{Declaration, EmissionError, MAX_AGDA_BYTES, ModuleName},
};
use proc_macro2::{Delimiter, LexError, Spacing, TokenStream, TokenTree};
use sha2::{Digest, Sha256};

pub(crate) const MAX_SOURCE_BYTES: usize = 64 * 1024;

/// Exact file-source bytes and the declaration admitted from them.
pub(crate) struct Source {
    text: String,
    declaration: Declaration,
}

/// Source identity and module structure, without an Agda proof claim.
pub(crate) struct CheckedArtifact<'source, 'text> {
    source: &'source Source,
    text: Cow<'text, str>,
}

impl CheckedArtifact<'_, '_> {
    pub(crate) fn source(&self) -> &Source {
        self.source
    }
    pub(crate) fn as_str(&self) -> &str {
        &self.text
    }
}

impl Source {
    pub(crate) fn as_str(&self) -> &str {
        &self.text
    }

    pub(crate) fn contract_module(&self) -> &ModuleName {
        self.declaration.contract().module()
    }
    pub(crate) fn parse(text: String) -> Result<Self, SourceError> {
        if text.len() > MAX_SOURCE_BYTES {
            return Err(SourceError::ByteLimit);
        }
        let declaration = admit(&text)?;
        Ok(Self { text, declaration })
    }

    pub(crate) fn emit(&self) -> Result<CheckedArtifact<'_, 'static>, ArtifactError> {
        let module = self.declaration.agda().map_err(ArtifactError::Encoding)?;
        let text = format!("{}{}", self.header(), module.as_str());
        if text.len() > MAX_AGDA_BYTES {
            return Err(ArtifactError::ByteLimit);
        }
        Ok(CheckedArtifact {
            source: self,
            text: Cow::Owned(text),
        })
    }

    pub(crate) fn check<'source, 'text>(
        &'source self,
        text: &'text str,
    ) -> Result<CheckedArtifact<'source, 'text>, ArtifactError> {
        if text.len() > MAX_AGDA_BYTES {
            return Err(ArtifactError::ByteLimit);
        }
        let body = text
            .strip_prefix(&self.header())
            .ok_or(ArtifactError::SourceIdentity)?;
        self.declaration
            .check_agda(body)
            .map_err(ArtifactError::Encoding)?;
        Ok(CheckedArtifact {
            source: self,
            text: Cow::Borrowed(text),
        })
    }

    fn header(&self) -> String {
        let digest = Sha256::digest(self.text.as_bytes());
        format!("-- vav boolean-v2; source-sha256: {digest:x}\n")
    }
}

// The one canonical attribute path among the attributes that lead the item;
// aliases, re-export paths and inner attributes are not selected. Belle and
// Vav admit the rest of the source.
fn admit(source: &str) -> Result<Declaration, SourceError> {
    let tokens: TokenStream = source
        .parse()
        .map_err(|error: LexError| SourceError::Admission(error.into()))?;
    vav::fragment::bound(&tokens).map_err(|refusal| SourceError::Admission(refusal.into()))?;
    let mut tokens: Vec<TokenTree> = tokens.into_iter().collect();
    let mut selected = Vec::new();
    let mut start = 0;
    while let [TokenTree::Punct(pound), TokenTree::Group(attribute), ..] = &tokens[start..]
        && pound.as_char() == '#'
        && attribute.delimiter() == Delimiter::Bracket
    {
        let mut meta = attribute.stream().into_iter();
        let path: Vec<TokenTree> = meta.by_ref().take(4).collect();
        if let [
            TokenTree::Ident(krate),
            TokenTree::Punct(first),
            TokenTree::Punct(second),
            TokenTree::Ident(name),
        ] = path.as_slice()
            && krate == "issy"
            && name == "settle"
            && first.as_char() == ':'
            && first.spacing() == Spacing::Joint
            && second.as_char() == ':'
        {
            let arguments = match (meta.next(), meta.next()) {
                (Some(TokenTree::Group(group)), None) if group.delimiter() != Delimiter::None => {
                    Some(group.stream())
                }
                _ => None,
            };
            selected.push((start, arguments));
        }
        start += 2;
    }
    let [(position, arguments)] = selected.as_slice() else {
        return Err(SourceError::Admission(refusal(
            "expected exactly one #[issy::settle(...)]",
        )));
    };
    let Some(arguments) = arguments.clone() else {
        return Err(SourceError::Admission(refusal(
            "expected contract arguments",
        )));
    };
    tokens.drain(*position..position + 2);
    Declaration::parse(arguments, tokens.into_iter().collect()).map_err(SourceError::Contract)
}

fn refusal(message: &str) -> syn::Error {
    syn::Error::new(proc_macro2::Span::call_site(), message)
}

#[derive(Debug)]
pub(crate) enum SourceError {
    ByteLimit,
    /// Tokenization, the token bound, attribute selection, or the Rzk lane's
    /// Vav admission refused the source.
    Admission(syn::Error),
    /// Belle refused the contract arguments or the annotated function.
    Contract(frontend::Error),
}

impl fmt::Display for SourceError {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ByteLimit => output.write_str("source exceeds 64 KiB"),
            Self::Admission(error) => error.fmt(output),
            Self::Contract(error) => error.fmt(output),
        }
    }
}

impl Error for SourceError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::ByteLimit => None,
            Self::Admission(error) => Some(error),
            Self::Contract(error) => Some(error),
        }
    }
}

#[derive(Debug)]
pub(crate) enum ArtifactError {
    ByteLimit,
    SourceIdentity,
    Encoding(EmissionError),
}

impl fmt::Display for ArtifactError {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ByteLimit => output.write_str("generated Agda exceeds 256 KiB"),
            Self::SourceIdentity => output
                .write_str("generated Agda source identity differs from the exact input bytes"),
            Self::Encoding(error) => error.fmt(output),
        }
    }
}

impl Error for ArtifactError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::ByteLimit | Self::SourceIdentity => None,
            Self::Encoding(error) => Some(error),
        }
    }
}

#[cfg(test)]
mod tests;
