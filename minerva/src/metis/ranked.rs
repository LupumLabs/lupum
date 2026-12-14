//! Bounded literal ranked-demand programs and single-coordinate execution.
//!
//! Validation binds immutable expression forests, coordinate bounds, and one
//! global blocker ranking. Every operand precedes its parent and is used once;
//! no expression sharing or recursion is implicit. Coordinate reads may cycle.
//! Checked syntax is not a publication credential. Correspondence between this
//! Rust interpreter and the Lean denotation remains a separate proof obligation.

extern crate alloc;

use alloc::vec::Vec;

mod execution;
mod validation;

pub use execution::{
    RankedCompletion, RankedExecution, RankedRun, RankedSelectionError, RankedStateError,
    RankedStep,
};
pub use validation::{RankedLimits, RankedResource, RankedValidationError};

/// One node of a monotone numeric expression, in child-before-parent order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RankedNumeric {
    /// A machine-representable natural constant.
    Constant(u64),
    /// A read from the pre-step state.
    Coordinate(usize),
    /// Minimum of two earlier numeric nodes.
    Min(usize, usize),
    /// Maximum of two earlier numeric nodes.
    Max(usize, usize),
    /// Mathematical addition capped at the third operand, without wrapping.
    SaturatedAdd(usize, usize, u64),
}

/// Total Boolean syntax; guards need not be monotone.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RankedGuard {
    /// An unconditional release or refusal to release early.
    Constant(bool),
    /// Order comparison of numeric roots.
    Le(usize, usize),
    /// Equality comparison of numeric roots.
    Eq(usize, usize),
    /// Negation of an earlier guard.
    Not(usize),
    /// Conjunction of earlier guards.
    And(usize, usize),
    /// Disjunction of earlier guards.
    Or(usize, usize),
}

/// One coordinate's bounds, expression roots, and owned blocker range.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RankedRow {
    /// Inclusive state bound; zero heights are admitted.
    pub height: u64,
    /// Every blocker must have a strictly smaller rank.
    pub rank: u64,
    /// Numeric root, clamped to this coordinate's height during evaluation.
    pub demand: usize,
    /// Guard root allowing early release despite unmet blocker demand.
    pub guard: usize,
    /// Ranges partition the blocker slice in coordinate order.
    pub blockers_start: usize,
    /// Supplied occurrences, including duplicates, count against the limit.
    pub blockers_len: usize,
}

/// Untrusted syntax. Each expression node has exactly one parent or root use.
#[derive(Clone, Copy, Debug)]
pub struct RankedSyntax<'a> {
    /// Monotone numeric forest, including numeric operands of guards.
    pub numeric: &'a [RankedNumeric],
    /// Boolean forest, with one root per row.
    pub guards: &'a [RankedGuard],
    /// Exactly one owner for each coordinate, in coordinate order.
    pub rows: &'a [RankedRow],
    /// Globally resolved coordinate indices for every blocking edge.
    pub blockers: &'a [usize],
}

/// Validated immutable syntax. Executions cannot replace its domain or program.
///
/// ```
/// use minerva::metis::{
///     RankedCompletion, RankedGuard, RankedLimits, RankedNumeric,
///     RankedProgram, RankedRow, RankedSyntax,
/// };
/// # fn main() -> Result<(), Box<dyn std::error::Error>> {
/// let numeric = [RankedNumeric::Constant(2)];
/// let guards = [RankedGuard::Constant(false)];
/// let rows = [RankedRow {
///     height: 2, rank: 0, demand: 0, guard: 0,
///     blockers_start: 0, blockers_len: 0,
/// }];
/// let program = RankedProgram::check(
///     RankedSyntax { numeric: &numeric, guards: &guards, rows: &rows, blockers: &[] },
///     RankedLimits { coordinates: 1, numeric: 1, guards: 1, blockers: 0 },
/// )?;
/// let mut execution = program.start(&[0])?;
/// assert_eq!(execution.run(&[0, 0], 1)?.completion, RankedCompletion::Unconfirmed);
/// assert_eq!(execution.values(), &[1]);
/// assert_eq!(execution.run(&[0], 1)?.completion, RankedCompletion::Complete);
/// assert_eq!(execution.values(), &[2]);
/// # Ok(())
/// # }
/// ```
#[derive(Clone, Copy, Debug)]
pub struct RankedProgram<'a> {
    syntax: RankedSyntax<'a>,
}

impl RankedProgram<'_> {
    /// The full coordinate domain, including frozen and zero-height coordinates.
    #[must_use]
    pub const fn coordinates(&self) -> usize {
        self.syntax.rows.len()
    }
}

fn scratch<T: Clone>(len: usize, value: T) -> Result<Vec<T>, ()> {
    let mut values = Vec::new();
    values.try_reserve_exact(len).map_err(|_| ())?;
    values.resize(len, value);
    Ok(values)
}
