use super::alloc::vec::Vec;
use super::{RankedGuard, RankedNumeric, RankedProgram, RankedResource, RankedRow, scratch};

/// An execution owns its state and scratch under one immutable checked program.
#[derive(Debug)]
pub struct RankedExecution<'a> {
    program: RankedProgram<'a>,
    values: Vec<u64>,
    numeric: Vec<u64>,
    guards: Vec<bool>,
    demand: Vec<u64>,
}

/// Seed rejection leaves no partially constructed execution.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum RankedStateError {
    /// The seed must cover exactly the checked domain.
    #[error("seed length does not match the checked domain")]
    Length,
    /// The named seed coordinate exceeds its inclusive height.
    #[error("seed coordinate {0} exceeds its height")]
    Bound(usize),
    /// State or scratch reservation failed.
    #[error("cannot allocate {0:?} execution storage")]
    Allocation(RankedResource),
}

/// A refused selection. Earlier selections in the same run remain applied.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
#[error("coordinate {coordinate} is outside the domain after {selected} selections")]
pub struct RankedSelectionError {
    /// The rejected raw coordinate index.
    pub coordinate: usize,
    /// Successfully applied selections in this call, including stutters.
    pub selected: usize,
}

/// The selected coordinate either rises by one or stays unchanged.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RankedStep {
    /// A strict unit raise.
    Raised,
    /// Demand was met or release was blocked.
    Unchanged,
}

/// An observation under the execution's checked program, not a publication credential.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RankedCompletion {
    /// At least one demand remains unmet.
    Unconfirmed,
    /// Every coordinate meets its globally resolved demand.
    Complete,
}

/// Progress and terminal observation after a budgeted finite word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RankedRun {
    /// Selected prefix length, including stutters.
    pub selected: usize,
    /// Recomputed after the selected prefix, including an empty prefix.
    pub completion: RankedCompletion,
}

impl<'a> RankedProgram<'a> {
    /// Binds a seed to this program and reserves all execution scratch.
    ///
    /// # Errors
    /// Refuses a mismatched or out-of-bounds seed, or allocation failure.
    pub fn start(self, seed: &[u64]) -> Result<RankedExecution<'a>, RankedStateError> {
        if seed.len() != self.coordinates() {
            return Err(RankedStateError::Length);
        }
        for (index, (&value, row)) in seed.iter().zip(self.syntax.rows).enumerate() {
            if value > row.height {
                return Err(RankedStateError::Bound(index));
            }
        }
        let mut values = scratch(seed.len(), 0)
            .map_err(|()| RankedStateError::Allocation(RankedResource::Coordinates))?;
        values.copy_from_slice(seed);
        Ok(RankedExecution {
            program: self,
            values,
            numeric: scratch(self.syntax.numeric.len(), 0)
                .map_err(|()| RankedStateError::Allocation(RankedResource::Numeric))?,
            guards: scratch(self.syntax.guards.len(), false)
                .map_err(|()| RankedStateError::Allocation(RankedResource::Guards))?,
            demand: scratch(seed.len(), 0)
                .map_err(|()| RankedStateError::Allocation(RankedResource::Coordinates))?,
        })
    }
}

impl RankedExecution<'_> {
    /// State is observable but can only change through this program's unit actions.
    #[must_use]
    pub fn values(&self) -> &[u64] {
        &self.values
    }

    fn refresh_demand(&mut self) {
        evaluate_numeric_forest(self.program.syntax.numeric, &self.values, &mut self.numeric);
        evaluate_demands(self.program.syntax.rows, &self.numeric, &mut self.demand);
    }

    /// Executes one atomic unit selection against the current state, without allocation.
    /// Work is bounded by numeric nodes, guard nodes, rows, and this row's blockers.
    ///
    /// # Errors
    /// An invalid coordinate leaves the state unchanged and reports zero selections.
    pub fn select(&mut self, coordinate: usize) -> Result<RankedStep, RankedSelectionError> {
        let Some(&row) = self.program.syntax.rows.get(coordinate) else {
            return Err(RankedSelectionError {
                coordinate,
                selected: 0,
            });
        };
        self.refresh_demand();
        evaluate_guard_forest(self.program.syntax.guards, &self.numeric, &mut self.guards);
        let released = row_released(
            self.guards[row.guard],
            &self.program.syntax.blockers
                [row.blockers_start..row.blockers_start + row.blockers_len],
            &self.demand,
            &self.values,
        );
        if released && self.values[coordinate] < self.demand[coordinate] {
            // Demand is bounded by a u64 height, so an enabled increment cannot overflow.
            self.values[coordinate] += 1;
            Ok(RankedStep::Raised)
        } else {
            Ok(RankedStep::Unchanged)
        }
    }

    /// Checks all demands against the current state; it does not infer completion
    /// from queue emptiness, a timeout, or a selection count. No allocation.
    #[must_use]
    pub fn completion(&mut self) -> RankedCompletion {
        self.refresh_demand();
        let mut index = 0;
        while index < self.values.len() {
            if self.demand[index] > self.values[index] {
                return RankedCompletion::Unconfirmed;
            }
            index += 1;
        }
        RankedCompletion::Complete
    }

    /// Applies at most `budget` selections and checks the resulting state.
    /// The unselected suffix is not inspected. Dropping or retaining the execution
    /// after return is the caller's cancellation/checkpoint policy.
    ///
    /// # Errors
    /// Reports the first invalid selection and the applied prefix length. Its prefix
    /// state remains available through [`Self::values`] and can be resumed.
    pub fn run(
        &mut self,
        selections: &[usize],
        budget: usize,
    ) -> Result<RankedRun, RankedSelectionError> {
        let selected = selections.len().min(budget);
        for (offset, &coordinate) in selections[..selected].iter().enumerate() {
            let _ = self.select(coordinate).map_err(|mut error| {
                error.selected = offset;
                error
            })?;
        }
        Ok(RankedRun {
            selected,
            completion: self.completion(),
        })
    }
}

fn evaluate_numeric(node: RankedNumeric, state: &[u64], numeric: &[u64]) -> u64 {
    match node {
        RankedNumeric::Constant(value) => value,
        RankedNumeric::Coordinate(coordinate) => state[coordinate],
        RankedNumeric::Min(left, right) => numeric[left].min(numeric[right]),
        RankedNumeric::Max(left, right) => numeric[left].max(numeric[right]),
        RankedNumeric::SaturatedAdd(left, right, cap) => {
            numeric[left].saturating_add(numeric[right]).min(cap)
        }
    }
}

const fn evaluate_guard(guard: RankedGuard, numeric: &[u64], guards: &[bool]) -> bool {
    match guard {
        RankedGuard::Constant(value) => value,
        RankedGuard::Le(left, right) => numeric[left] <= numeric[right],
        RankedGuard::Eq(left, right) => numeric[left] == numeric[right],
        RankedGuard::Not(child) => !guards[child],
        RankedGuard::And(left, right) => {
            let left = guards[left];
            let right = guards[right];
            left && right
        }
        RankedGuard::Or(left, right) => {
            let left = guards[left];
            let right = guards[right];
            left || right
        }
    }
}

fn evaluate_numeric_forest(nodes: &[RankedNumeric], state: &[u64], numeric: &mut [u64]) {
    let mut index = 0;
    while index < nodes.len() {
        let value = evaluate_numeric(nodes[index], state, numeric);
        numeric[index] = value;
        index += 1;
    }
}

const fn evaluate_guard_forest(nodes: &[RankedGuard], numeric: &[u64], guards: &mut [bool]) {
    let mut index = 0;
    while index < nodes.len() {
        let value = evaluate_guard(nodes[index], numeric, guards);
        guards[index] = value;
        index += 1;
    }
}

const fn blockers_met(blockers: &[usize], demand: &[u64], state: &[u64]) -> bool {
    let mut index = 0;
    while index < blockers.len() {
        let blocker = blockers[index];
        if demand[blocker] > state[blocker] {
            return false;
        }
        index += 1;
    }
    true
}

const fn row_released(guard: bool, blockers: &[usize], demand: &[u64], state: &[u64]) -> bool {
    guard || blockers_met(blockers, demand, state)
}

fn evaluate_demands(rows: &[RankedRow], numeric: &[u64], demand: &mut [u64]) {
    let mut index = 0;
    while index < rows.len() {
        let row = rows[index];
        demand[index] = numeric[row.demand].min(row.height);
        index += 1;
    }
}
