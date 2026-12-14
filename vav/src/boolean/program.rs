use super::{Term, core};

/// A Boolean source whose resolved parameter indices are bounded by its arity.
///
/// Sources come from admitted Rust syntax or fresh quotation of an admitted
/// lowering. Neither path permits replacing the expression or scope separately.
pub struct Program {
    pub(super) arity: usize,
    pub(super) body: core::Expression,
}

impl Program {
    pub(super) fn quote(term: &Term) -> Self {
        Self {
            arity: term.arity,
            body: core::quote(&term.body),
        }
    }

    /// Number of inputs, in declaration order.
    pub fn arity(&self) -> usize {
        self.arity
    }

    /// Lower to conditional syntax, retaining the admitted parameter scope.
    pub fn lower(&self) -> Term {
        Term::lower(&self.body, self.arity)
    }
}
