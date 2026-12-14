use alloc::{
    borrow::{Cow, ToOwned},
    format,
    string::String,
};
use core::{error::Error, fmt, str::Split};

use vav::boolean::{EncodingError, MAX_ENCODING_BYTES};

use super::Declaration;

/// Maximum byte length of a generated or saved obligation module.
pub const MAX_AGDA_BYTES: usize = MAX_ENCODING_BYTES;

/// A complete obligation module checked against the declaration that retains it.
///
/// Generated text is owned; a saved candidate is borrowed and kept verbatim.
/// Neither form asserts that the named proof holds.
#[derive(Debug)]
pub struct CheckedModule<'declaration, 'text> {
    declaration: &'declaration Declaration,
    text: Cow<'text, str>,
}

impl<'declaration> CheckedModule<'declaration, '_> {
    /// The checked module text.
    pub fn as_str(&self) -> &str {
        &self.text
    }

    /// The declaration this module was checked against.
    pub fn declaration(&self) -> &'declaration Declaration {
        self.declaration
    }
}

/// Why an obligation module was not produced or not accepted.
#[derive(Debug)]
pub enum EmissionError {
    /// The module exceeds [`MAX_AGDA_BYTES`].
    ByteLimit,
    /// The module departs from the emitted layout at this one-based line.
    Layout {
        /// One-based line of the first difference.
        line: usize,
    },
    /// Vav refused the term encoding.
    Encoding(EncodingError),
}

impl fmt::Display for EmissionError {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ByteLimit => output.write_str("generated Agda exceeds 256 KiB"),
            Self::Layout { line } => {
                write!(output, "generated Agda declaration differs at line {line}")
            }
            Self::Encoding(error) => write!(output, "generated Agda term: {error}"),
        }
    }
}

impl Error for EmissionError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Encoding(error) => Some(error),
            Self::ByteLimit | Self::Layout { .. } => None,
        }
    }
}

impl Declaration {
    /// Render the `VavGenerated` obligation module and check it before returning.
    ///
    /// The module imports the contract module as `Spec`, defines the lowered
    /// term and its curried interpretation, and applies the named proof.
    ///
    /// # Errors
    /// Refuses an encoding Vav rejects and any output the layout check refuses.
    pub fn agda(&self) -> Result<CheckedModule<'_, 'static>, EmissionError> {
        let encoded = self.term.agda().map_err(EmissionError::Encoding)?;
        let arity = encoded.term().arity();
        let parameters = (0..arity)
            .map(|index| format!(" a{index}"))
            .collect::<String>();
        let signature = "Bool → ".repeat(arity);
        let inputs = (0..arity)
            .map(|index| format!("a{index} ∷ "))
            .collect::<String>();
        let source = format!(
            "{{-# OPTIONS --safe --cubical #-}}\n\n\
             module VavGenerated where\n\n\
             open import Vav.Boolean using (Bool; true; false)\n\
             open import Vav.Target using (Term; lit; param; branch; fzero; fsuc; []; _∷_; eval)\n\
             import {} as Spec\n\n\
             term : Term {arity}\n\
             term = {}\n\n\
             implementation : {signature}Bool\n\
             implementation{parameters} = eval term ({inputs}[])\n\n\
             obligation : Spec.{} implementation\n\
             obligation = Spec.{}\n",
            self.contract.module(),
            encoded.as_str(),
            self.contract.predicate(),
            self.contract.proof(),
        );
        self.check_agda(&source)?;
        Ok(CheckedModule {
            declaration: self,
            text: Cow::Owned(source),
        })
    }

    /// Check a complete saved module against this declaration's exact lowering.
    ///
    /// The wrapper must use the emitted layout line for line; the term admits
    /// Vav's restricted whitespace grammar. An extensionally equal term is
    /// refused. The named proof is not checked.
    ///
    /// # Errors
    /// Refuses oversized input before scanning, then the first differing line.
    pub fn check_agda<'declaration, 'text>(
        &'declaration self,
        source: &'text str,
    ) -> Result<CheckedModule<'declaration, 'text>, EmissionError> {
        if source.len() > MAX_AGDA_BYTES {
            return Err(EmissionError::ByteLimit);
        }
        let arity = self.term.arity();
        let mut lines = Lines {
            lines: source.split('\n'),
            number: 0,
        };
        lines.expect("{-# OPTIONS --safe --cubical #-}")?;
        lines.expect("")?;
        lines.expect("module VavGenerated where")?;
        lines.expect("")?;
        lines.expect("open import Vav.Boolean using (Bool; true; false)")?;
        lines.expect(
            "open import Vav.Target using (Term; lit; param; branch; fzero; fsuc; []; _∷_; eval)",
        )?;
        lines.expect(&format!("import {} as Spec", self.contract.module()))?;
        lines.expect("")?;
        lines.expect(&format!("term : Term {arity}"))?;
        let body = lines.prefix("term = ")?;
        self.term
            .check_agda(arity, body.to_owned())
            .map_err(EmissionError::Encoding)?;
        lines.expect("")?;

        // Inspect each binder and input independently of the renderer's joins.
        let mut signature = lines.prefix("implementation : ")?;
        for _ in 0..arity {
            signature = signature
                .strip_prefix("Bool → ")
                .ok_or_else(|| lines.error())?;
        }
        if signature != "Bool" {
            return Err(lines.error());
        }
        let mut implementation = lines.prefix("implementation")?;
        for index in 0..arity {
            implementation = implementation
                .strip_prefix(&format!(" a{index}"))
                .ok_or_else(|| lines.error())?;
        }
        implementation = implementation
            .strip_prefix(" = eval term (")
            .ok_or_else(|| lines.error())?;
        for index in 0..arity {
            implementation = implementation
                .strip_prefix(&format!("a{index} ∷ "))
                .ok_or_else(|| lines.error())?;
        }
        if implementation != "[])" {
            return Err(lines.error());
        }
        lines.expect("")?;
        lines.expect(&format!(
            "obligation : Spec.{} implementation",
            self.contract.predicate()
        ))?;
        lines.expect(&format!("obligation = Spec.{}", self.contract.proof()))?;
        lines.expect("")?;
        if lines.lines.next().is_some() {
            return Err(lines.error());
        }
        Ok(CheckedModule {
            declaration: self,
            text: Cow::Borrowed(source),
        })
    }
}

struct Lines<'a> {
    lines: Split<'a, char>,
    number: usize,
}

impl<'a> Lines<'a> {
    fn error(&self) -> EmissionError {
        EmissionError::Layout { line: self.number }
    }

    fn next(&mut self) -> Result<&'a str, EmissionError> {
        self.number += 1;
        self.lines.next().ok_or_else(|| self.error())
    }

    fn expect(&mut self, expected: &str) -> Result<(), EmissionError> {
        if self.next()? == expected {
            Ok(())
        } else {
            Err(self.error())
        }
    }

    fn prefix(&mut self, prefix: &str) -> Result<&'a str, EmissionError> {
        self.next()?
            .strip_prefix(prefix)
            .ok_or_else(|| self.error())
    }
}
