//! Exact Rust source binding for Vav's independently checked Rzk modules.

use std::{borrow::Cow, error::Error, fmt};

use sha2::{Digest, Sha256};
use vav::boolean::{Program, rzk};

use crate::artifact::{MAX_SOURCE_BYTES, SourceError};

pub(crate) const MAX_RZK_BYTES: usize = rzk::MAX_MODULE_BYTES;

pub(crate) struct Source {
    text: String,
    program: Program,
}

pub(crate) struct CheckedArtifact<'source, 'text> {
    _source: &'source Source,
    text: Cow<'text, str>,
}

impl CheckedArtifact<'_, '_> {
    pub(crate) fn as_str(&self) -> &str {
        &self.text
    }
}

impl Source {
    pub(crate) fn parse(text: String) -> Result<Self, SourceError> {
        if text.len() > MAX_SOURCE_BYTES {
            return Err(SourceError::ByteLimit);
        }
        let program = admit(&text).map_err(SourceError::Admission)?;
        Ok(Self { text, program })
    }

    pub(crate) fn emit(&self) -> Result<CheckedArtifact<'_, 'static>, ArtifactError> {
        let module = self.program.rzk().map_err(ArtifactError::Module)?;
        let text = format!("{}{}", self.header(), module.as_str());
        if text.len() > MAX_RZK_BYTES {
            return Err(ArtifactError::ByteLimit);
        }
        Ok(CheckedArtifact {
            _source: self,
            text: Cow::Owned(text),
        })
    }

    pub(crate) fn check<'source, 'text>(
        &'source self,
        text: &'text str,
    ) -> Result<CheckedArtifact<'source, 'text>, ArtifactError> {
        if text.len() > MAX_RZK_BYTES {
            return Err(ArtifactError::ByteLimit);
        }
        let body = text
            .strip_prefix(&self.header())
            .ok_or(ArtifactError::SourceIdentity)?;
        self.program
            .check_rzk(body)
            .map_err(ArtifactError::Module)?;
        Ok(CheckedArtifact {
            _source: self,
            text: Cow::Borrowed(text),
        })
    }

    fn header(&self) -> String {
        let digest = Sha256::digest(self.text.as_bytes());
        format!("-- vav-rzk-boolean-v1; source-sha256: {digest:x}\n")
    }
}

fn admit(text: &str) -> syn::Result<Program> {
    Program::parse(text.parse()?)
}

#[derive(Debug)]
pub(crate) enum ArtifactError {
    ByteLimit,
    SourceIdentity,
    Module(rzk::Error),
}

impl fmt::Display for ArtifactError {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ByteLimit => output.write_str("generated Rzk exceeds 256 KiB"),
            Self::SourceIdentity => {
                output.write_str("generated Rzk source identity differs from the exact input bytes")
            }
            Self::Module(error) => error.fmt(output),
        }
    }
}

impl Error for ArtifactError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Module(error) => Some(error),
            Self::ByteLimit | Self::SourceIdentity => None,
        }
    }
}

#[cfg(test)]
mod tests;
