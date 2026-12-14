use core::fmt;

use potentia::Endpoint;

use crate::telescope::substitution::ExpansionError;

/// A generator is not bound to its incidence's exact context owners.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BindingError {
    /// The generating arrow slot.
    pub arrow: usize,
    /// The mismatched source or target owner.
    pub endpoint: Endpoint,
}
impl fmt::Display for BindingError {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        let endpoint = match self.endpoint {
            Endpoint::Source => "source",
            Endpoint::Target => "target",
        };
        write!(
            output,
            "generator {} has a different {endpoint} context owner",
            self.arrow
        )
    }
}
impl core::error::Error for BindingError {}

/// A refused path interpretation. Borrowed generators remain intact.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InterpretError {
    /// The path or generator belongs to another quiver instance.
    WrongQuiv,
    /// Composition failed at this generator before returning an interpretation.
    Composition {
        /// Forward position in the generator word.
        position: usize,
        /// The generating arrow slot.
        arrow: usize,
        /// Vav's complete context or copied-entry refusal.
        source: ExpansionError,
    },
}
impl fmt::Display for InterpretError {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::WrongQuiv => output.write_str("interpretation requires its exact quiver"),
            Self::Composition {
                position,
                arrow,
                source,
            } => {
                write!(
                    output,
                    "path position {position}, generator {arrow}: {source}"
                )
            }
        }
    }
}
impl core::error::Error for InterpretError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::WrongQuiv => None,
            Self::Composition { source, .. } => Some(source),
        }
    }
}

/// An environment does not belong to the registered source context owner.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ViewError;
impl fmt::Display for ViewError {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        output.write_str("path input requires the exact registered context owner")
    }
}
impl core::error::Error for ViewError {}
