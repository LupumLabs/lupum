use super::{RankedGuard, RankedNumeric, RankedProgram, RankedSyntax, scratch};

/// Counts are checked before traversal or scratch allocation. No implicit default.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RankedLimits {
    /// Maximum coordinate rows.
    pub coordinates: usize,
    /// Maximum numeric nodes, including guard operands.
    pub numeric: usize,
    /// Maximum Boolean nodes.
    pub guards: usize,
    /// Maximum supplied blocker occurrences.
    pub blockers: usize,
}

/// The bounded input or scratch component responsible for a refusal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RankedResource {
    /// Coordinate rows and state/demand scratch.
    Coordinates,
    /// Numeric nodes and their scratch.
    Numeric,
    /// Guard nodes and their scratch.
    Guards,
    /// Supplied blocking edges.
    Blockers,
}

/// Structural refusal or resource failure; neither disproves convergence.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum RankedValidationError {
    /// A count exceeds its caller-supplied limit.
    #[error("{resource:?} count {supplied} exceeds limit {limit}")]
    Limit {
        /// Input component.
        resource: RankedResource,
        /// Supplied count, before structural validation.
        supplied: usize,
        /// Caller limit.
        limit: usize,
    },
    /// Scratch could not be reserved within the address space or allocator.
    #[error("cannot allocate {0:?} validation scratch")]
    Allocation(RankedResource),
    /// A numeric operand is not earlier than its parent.
    #[error("numeric node {0} has an invalid operand")]
    NumericOperand(usize),
    /// A numeric read names no coordinate.
    #[error("numeric node {0} reads an invalid coordinate")]
    Coordinate(usize),
    /// A Boolean operand is not earlier than its parent.
    #[error("guard node {0} has an invalid operand")]
    GuardOperand(usize),
    /// A comparison references no numeric node.
    #[error("guard node {0} has an invalid numeric operand")]
    GuardNumeric(usize),
    /// A row names no numeric root.
    #[error("row {0} has an invalid demand root")]
    Demand(usize),
    /// A row names no guard root.
    #[error("row {0} has an invalid guard root")]
    Guard(usize),
    /// The encoding is a tree forest, so shared numeric nodes are refused.
    #[error("numeric node {0} is shared")]
    SharedNumeric(usize),
    /// Shared Boolean nodes are outside this encoding.
    #[error("guard node {0} is shared")]
    SharedGuard(usize),
    /// Every supplied numeric node must contribute to a root.
    #[error("numeric node {0} is unused")]
    UnusedNumeric(usize),
    /// Every supplied guard node must contribute to a row.
    #[error("guard node {0} is unused")]
    UnusedGuard(usize),
    /// Ranges must partition the supplied blocker slice without gaps or overlap.
    #[error("blocker range at row {0} does not partition storage")]
    BlockerRange(usize),
    /// A blocker names no coordinate.
    #[error("row {0} has an invalid blocker")]
    Blocker(usize),
    /// A blocking edge fails strict global descent.
    #[error("row {0} has a blocker with nondecreasing rank")]
    Rank(usize),
}

const fn use_numeric(used: &mut [bool], index: usize) -> Result<(), RankedValidationError> {
    if used[index] {
        return Err(RankedValidationError::SharedNumeric(index));
    }
    used[index] = true;
    Ok(())
}

const fn use_guard(used: &mut [bool], index: usize) -> Result<(), RankedValidationError> {
    if used[index] {
        return Err(RankedValidationError::SharedGuard(index));
    }
    used[index] = true;
    Ok(())
}

fn validate_forests(
    syntax: RankedSyntax<'_>,
    numeric: &mut [bool],
    guards: &mut [bool],
) -> Result<(), RankedValidationError> {
    for (index, node) in syntax.numeric.iter().enumerate() {
        match *node {
            RankedNumeric::Constant(_) => {}
            RankedNumeric::Coordinate(coordinate) => {
                if coordinate >= syntax.rows.len() {
                    return Err(RankedValidationError::Coordinate(index));
                }
            }
            RankedNumeric::Min(left, right)
            | RankedNumeric::Max(left, right)
            | RankedNumeric::SaturatedAdd(left, right, _) => {
                if left >= index || right >= index {
                    return Err(RankedValidationError::NumericOperand(index));
                }
                use_numeric(numeric, left)?;
                use_numeric(numeric, right)?;
            }
        }
    }
    for (index, node) in syntax.guards.iter().enumerate() {
        match *node {
            RankedGuard::Constant(_) => {}
            RankedGuard::Le(left, right) | RankedGuard::Eq(left, right) => {
                if left >= numeric.len() || right >= numeric.len() {
                    return Err(RankedValidationError::GuardNumeric(index));
                }
                use_numeric(numeric, left)?;
                use_numeric(numeric, right)?;
            }
            RankedGuard::Not(child) => {
                if child >= index {
                    return Err(RankedValidationError::GuardOperand(index));
                }
                use_guard(guards, child)?;
            }
            RankedGuard::And(left, right) | RankedGuard::Or(left, right) => {
                if left >= index || right >= index {
                    return Err(RankedValidationError::GuardOperand(index));
                }
                use_guard(guards, left)?;
                use_guard(guards, right)?;
            }
        }
    }
    Ok(())
}

impl<'a> RankedProgram<'a> {
    /// Checks the literal forest and global rank in linear work over supplied storage.
    /// Numeric and guard usage flags are the only validation scratch.
    ///
    /// # Errors
    /// Refuses exceeded limits, allocation failure, malformed references, sharing,
    /// unused nodes, malformed blocker ranges, or nondecreasing blocking edges.
    pub fn check(
        syntax: RankedSyntax<'a>,
        limits: RankedLimits,
    ) -> Result<Self, RankedValidationError> {
        for (resource, supplied, limit) in [
            (
                RankedResource::Coordinates,
                syntax.rows.len(),
                limits.coordinates,
            ),
            (
                RankedResource::Numeric,
                syntax.numeric.len(),
                limits.numeric,
            ),
            (RankedResource::Guards, syntax.guards.len(), limits.guards),
            (
                RankedResource::Blockers,
                syntax.blockers.len(),
                limits.blockers,
            ),
        ] {
            if supplied > limit {
                return Err(RankedValidationError::Limit {
                    resource,
                    supplied,
                    limit,
                });
            }
        }
        let mut numeric = scratch(syntax.numeric.len(), false)
            .map_err(|()| RankedValidationError::Allocation(RankedResource::Numeric))?;
        let mut guards = scratch(syntax.guards.len(), false)
            .map_err(|()| RankedValidationError::Allocation(RankedResource::Guards))?;
        validate_forests(syntax, &mut numeric, &mut guards)?;
        let mut end = 0;
        for (index, row) in syntax.rows.iter().enumerate() {
            if row.demand >= numeric.len() {
                return Err(RankedValidationError::Demand(index));
            }
            if row.guard >= guards.len() {
                return Err(RankedValidationError::Guard(index));
            }
            use_numeric(&mut numeric, row.demand)?;
            use_guard(&mut guards, row.guard)?;
            if row.blockers_start != end {
                return Err(RankedValidationError::BlockerRange(index));
            }
            end = end
                .checked_add(row.blockers_len)
                .filter(|&end| end <= syntax.blockers.len())
                .ok_or(RankedValidationError::BlockerRange(index))?;
            for &blocker in &syntax.blockers[row.blockers_start..end] {
                let owner = syntax
                    .rows
                    .get(blocker)
                    .ok_or(RankedValidationError::Blocker(index))?;
                if owner.rank >= row.rank {
                    return Err(RankedValidationError::Rank(index));
                }
            }
        }
        if end != syntax.blockers.len() {
            return Err(RankedValidationError::BlockerRange(syntax.rows.len()));
        }
        if let Some(index) = numeric.iter().position(|used| !used) {
            return Err(RankedValidationError::UnusedNumeric(index));
        }
        if let Some(index) = guards.iter().position(|used| !used) {
            return Err(RankedValidationError::UnusedGuard(index));
        }
        Ok(Self { syntax })
    }
}
