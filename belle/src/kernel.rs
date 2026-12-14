use alloc::{vec, vec::Vec};
use core::fmt;

use crate::formula::ApplicationError;
use crate::{Formula, FormulaLimit};

/// Maximum distinct undischarged hypotheses in one theorem.
pub const MAX_HYPOTHESES: usize = 32;

/// Refusal of a natural-deduction step; input theorems remain usable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RuleError {
    /// Elimination requires an implication conclusion.
    NotImplication,
    /// The argument's conclusion differs structurally from the premise.
    PremiseMismatch,
    /// The merged context would exceed [`MAX_HYPOTHESES`].
    HypothesisLimit,
    /// Introduction would exceed a formula budget.
    FormulaLimit(FormulaLimit),
}

impl fmt::Display for RuleError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotImplication => f.write_str("conclusion is not an implication"),
            Self::PremiseMismatch => f.write_str("argument does not prove the implication premise"),
            Self::HypothesisLimit => f.write_str("hypothesis limit exceeded"),
            Self::FormulaLimit(limit) => limit.fmt(f),
        }
    }
}

impl core::error::Error for RuleError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::FormulaLimit(limit) => Some(limit),
            _ => None,
        }
    }
}

/// A sequent constructible only through the fragment's inference rules.
///
/// The context contains distinct formulas in first-occurrence order. Hypotheses
/// are reusable logical assumptions, not Vav affine resources. No proof trace or
/// external certificate is retained; this is the Rust kernel's trusted boundary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Theorem {
    hypotheses: Vec<Formula>,
    conclusion: Formula,
}

fn contains(hypotheses: &[Formula], proposition: &Formula) -> bool {
    let mut index = 0;
    while index < hypotheses.len() {
        if &hypotheses[index] == proposition {
            return true;
        }
        index += 1;
    }
    false
}

fn merge(mut hypotheses: Vec<Formula>, additions: &[Formula]) -> Result<Vec<Formula>, RuleError> {
    let mut index = 0;
    while index < additions.len() {
        let hypothesis = &additions[index];
        if !contains(&hypotheses, hypothesis) {
            if hypotheses.len() == MAX_HYPOTHESES {
                return Err(RuleError::HypothesisLimit);
            }
            hypotheses.push(hypothesis.clone());
        }
        index += 1;
    }
    Ok(hypotheses)
}

impl Theorem {
    /// Derives `P ⊢ P`, retaining `P` as an undischarged hypothesis.
    pub fn assume(proposition: Formula) -> Self {
        Self {
            hypotheses: vec![proposition.clone()],
            conclusion: proposition,
        }
    }

    /// Every assumption on which the conclusion still depends.
    pub fn hypotheses(&self) -> &[Formula] {
        &self.hypotheses
    }

    /// The proposition derived under [`Self::hypotheses`].
    pub const fn conclusion(&self) -> &Formula {
        &self.conclusion
    }

    /// Discharges `premise` and concludes `premise ==> conclusion`.
    ///
    /// An absent premise is permitted by weakening. All structurally equal
    /// occurrences are discharged, independently of any source spelling.
    pub fn introduce(&self, premise: &Formula) -> Result<Self, RuleError> {
        let conclusion = match premise.implies(&self.conclusion) {
            Ok(conclusion) => conclusion,
            Err(limit) => return Err(RuleError::FormulaLimit(limit)),
        };
        let mut hypotheses = Vec::new();
        let mut index = 0;
        while index < self.hypotheses.len() {
            let hypothesis = &self.hypotheses[index];
            if hypothesis != premise {
                hypotheses.push(hypothesis.clone());
            }
            index += 1;
        }
        Ok(Self {
            hypotheses,
            conclusion,
        })
    }

    /// Applies modus ponens and unions both contexts in first-occurrence order.
    pub fn eliminate(&self, argument: &Self) -> Result<Self, RuleError> {
        let conclusion = match self.conclusion.apply(&argument.conclusion) {
            Ok(conclusion) => conclusion,
            Err(ApplicationError::NotImplication) => return Err(RuleError::NotImplication),
            Err(ApplicationError::PremiseMismatch) => return Err(RuleError::PremiseMismatch),
        };
        let hypotheses = merge(self.hypotheses.clone(), &argument.hypotheses)?;
        Ok(Self {
            hypotheses,
            conclusion,
        })
    }
}
