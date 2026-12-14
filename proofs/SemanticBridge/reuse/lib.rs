//! Native experiment for exact-outcome reuse; no proof capability is issued.

#[path = "../../MinervaExtract/DependentPayload/dependent_payload.rs"]
pub mod reference;

use std::collections::TryReserveError;
use std::mem::size_of;

pub use reference::{Clause, Index, PackError, Payload, Region, Seal, pack};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Strategy {
    Reference,
    Structural,
    Counters,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Change {
    pub index: usize,
    pub value: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeltaError {
    OutOfRange,
    Unordered,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UpdatePath {
    Direct,
    Maintained,
    Invalidated,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CacheStatus {
    Disabled,
    Cold,
    Ready,
    Declined,
}

#[derive(Clone, Copy, Debug)]
struct Syntax<'a> {
    index: &'a Index,
    payload: &'a Payload,
}

impl Syntax<'_> {
    fn regions(&self) -> [&Region; 3] {
        [
            &self.index.lower,
            &self.index.extension,
            &self.payload.input,
        ]
    }
}

/// A complete observation, separate from the reference's sealed `Record`.
#[derive(Clone, Copy, Debug)]
pub struct Selection<'a> {
    world: &'a [bool],
    syntax: Syntax<'a>,
    tag: Seal,
}

impl<'a> Selection<'a> {
    pub fn world(&self) -> &'a [bool] {
        self.world
    }

    pub fn index(&self) -> &'a Index {
        self.syntax.index
    }

    pub fn payload(&self) -> &'a Payload {
        self.syntax.payload
    }

    pub fn tag(&self) -> Seal {
        self.tag
    }
}

fn same_region(left: &Region, right: &Region) -> bool {
    left.clauses.len() == right.clauses.len()
        && left
            .clauses
            .iter()
            .zip(&right.clauses)
            .all(|(left, right)| left.atoms == right.atoms)
}

impl PartialEq for Selection<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.tag == other.tag
            && self.world == other.world
            && self.syntax.payload.bits == other.syntax.payload.bits
            && self
                .syntax
                .regions()
                .iter()
                .zip(other.syntax.regions())
                .all(|(left, right)| same_region(left, right))
    }
}

impl Eq for Selection<'_> {}

pub type Outcome<'a> = (Result<Selection<'a>, PackError>, usize);

pub fn reference_outcome<'a>(
    world: &'a [bool],
    index: &'a Index,
    payload: &'a Payload,
    budget: usize,
) -> Outcome<'a> {
    let mut remaining = budget;
    let result = reference::pack(world, index, payload, &mut remaining).map(|record| Selection {
        world: record.world(),
        syntax: Syntax {
            index: record.index(),
            payload: record.payload(),
        },
        tag: record.tag(),
    });
    (result, remaining)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Count {
    Small(usize),
    Above,
}

impl Count {
    fn increment(self) -> Self {
        match self {
            Self::Small(amount) if amount < usize::MAX => Self::Small(amount + 1),
            _ => Self::Above,
        }
    }

    fn pay(self, budget: usize) -> Option<usize> {
        match self {
            Self::Small(cost) if cost <= budget => Some(budget - cost),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Shape {
    Clear(Count),
    Blocked { preceding: Count, name: usize },
}

#[derive(Debug)]
struct Refusal {
    error: PackError,
    remaining: usize,
}

impl Shape {
    fn build(size: usize, syntax: Syntax<'_>) -> Self {
        let mut cost = Count::Small(1);
        for region in syntax.regions() {
            for clause in &region.clauses {
                cost = cost.increment();
                for &name in &clause.atoms {
                    if name >= size {
                        return Self::Blocked {
                            preceding: cost,
                            name,
                        };
                    }
                    cost = cost.increment();
                }
            }
        }
        Self::Clear(cost.increment())
    }

    fn dispatch(self, budget: usize) -> Result<usize, Refusal> {
        match self {
            Self::Clear(cost) => cost.pay(budget).ok_or(Refusal {
                error: PackError::WorkBudget,
                remaining: 0,
            }),
            Self::Blocked { preceding, name } => match preceding.increment().pay(budget) {
                Some(remaining) => Err(Refusal {
                    error: PackError::Name { index: name },
                    remaining,
                }),
                None => Err(Refusal {
                    error: PackError::WorkBudget,
                    remaining: 0,
                }),
            },
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum RegionId {
    Lower,
    Extension,
    Input,
}

impl RegionId {
    fn slot(self) -> usize {
        match self {
            Self::Lower => 0,
            Self::Extension => 1,
            Self::Input => 2,
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct ClauseId(usize);

#[derive(Debug)]
struct Truth {
    offsets: Vec<usize>,
    occurrences: Vec<ClauseId>,
    regions: Vec<RegionId>,
    false_counts: Vec<usize>,
    true_counts: [usize; 3],
    payload_bytes: usize,
}

#[derive(Debug)]
enum Declined {
    Capacity,
    Allocation,
}

impl From<TryReserveError> for Declined {
    fn from(_: TryReserveError) -> Self {
        Self::Allocation
    }
}

fn filled<T: Clone>(length: usize, value: T) -> Result<Vec<T>, Declined> {
    let mut values = Vec::new();
    values.try_reserve_exact(length)?;
    values.resize(length, value);
    Ok(values)
}

fn buffer_bytes<T>(values: &Vec<T>) -> Result<usize, Declined> {
    values
        .capacity()
        .checked_mul(size_of::<T>())
        .ok_or(Declined::Capacity)
}

impl Truth {
    /// The caller has checked names against this world's fixed length.
    fn build(world: &[bool], syntax: Syntax<'_>, limit: usize) -> Result<Self, Declined> {
        let mut clauses = 0usize;
        let mut atoms = 0usize;
        for region in syntax.regions() {
            clauses = clauses
                .checked_add(region.clauses.len())
                .ok_or(Declined::Capacity)?;
            for clause in &region.clauses {
                atoms = atoms
                    .checked_add(clause.atoms.len())
                    .ok_or(Declined::Capacity)?;
            }
        }
        let offset_count = world.len().checked_add(1).ok_or(Declined::Capacity)?;
        let words = offset_count
            .checked_add(world.len())
            .and_then(|count| count.checked_add(atoms))
            .and_then(|count| count.checked_add(clauses))
            .and_then(|count| count.checked_mul(size_of::<usize>()))
            .ok_or(Declined::Capacity)?;
        let peak = clauses
            .checked_mul(size_of::<RegionId>())
            .and_then(|bytes| bytes.checked_add(words))
            .ok_or(Declined::Capacity)?;
        if peak > limit {
            return Err(Declined::Capacity);
        }

        let mut offsets = filled(offset_count, 0usize)?;
        let mut occurrences = filled(atoms, ClauseId(0))?;
        let mut regions = filled(clauses, RegionId::Lower)?;
        let mut false_counts = filled(clauses, 0usize)?;
        let mut true_counts = [0usize; 3];
        let mut clause_id = 0;
        for (region, region_id) in syntax.regions().into_iter().zip([
            RegionId::Lower,
            RegionId::Extension,
            RegionId::Input,
        ]) {
            for clause in &region.clauses {
                regions[clause_id] = region_id;
                for &atom in &clause.atoms {
                    offsets[atom + 1] += 1;
                    false_counts[clause_id] += usize::from(!world[atom]);
                }
                true_counts[region_id.slot()] += usize::from(false_counts[clause_id] == 0);
                clause_id += 1;
            }
        }
        for position in 0..world.len() {
            offsets[position + 1] += offsets[position];
        }
        let mut next = filled(world.len(), 0usize)?;
        next.copy_from_slice(&offsets[..world.len()]);
        clause_id = 0;
        for region in syntax.regions() {
            for clause in &region.clauses {
                for &atom in &clause.atoms {
                    occurrences[next[atom]] = ClauseId(clause_id);
                    next[atom] += 1;
                }
                clause_id += 1;
            }
        }
        let payload_bytes = [
            buffer_bytes(&offsets)?,
            buffer_bytes(&occurrences)?,
            buffer_bytes(&regions)?,
            buffer_bytes(&false_counts)?,
        ]
        .into_iter()
        .try_fold(0usize, |sum, bytes| sum.checked_add(bytes))
        .ok_or(Declined::Capacity)?;
        let actual_peak = payload_bytes
            .checked_add(buffer_bytes(&next)?)
            .ok_or(Declined::Capacity)?;
        if actual_peak > limit {
            return Err(Declined::Capacity);
        }
        Ok(Self {
            offsets,
            occurrences,
            regions,
            false_counts,
            true_counts,
            payload_bytes,
        })
    }

    fn change(&mut self, atom: usize, was: bool, now: bool) {
        if was == now {
            return;
        }
        for &ClauseId(clause) in &self.occurrences[self.offsets[atom]..self.offsets[atom + 1]] {
            let old = self.false_counts[clause];
            let new = if now { old - 1 } else { old + 1 };
            self.false_counts[clause] = new;
            let total = &mut self.true_counts[self.regions[clause].slot()];
            if old == 0 {
                *total -= 1;
            }
            if new == 0 {
                *total += 1;
            }
        }
    }
}

#[derive(Debug)]
enum Counters {
    Blocked { preceding: Count, name: usize },
    Clear { cost: Count, truth: Truth },
}

impl Counters {
    fn shape(&self) -> Shape {
        match self {
            Self::Blocked { preceding, name } => Shape::Blocked {
                preceding: *preceding,
                name: *name,
            },
            Self::Clear { cost, .. } => Shape::Clear(*cost),
        }
    }
}

#[derive(Debug)]
enum CounterState {
    Cold,
    Ready(Counters),
    Declined,
}

#[derive(Debug)]
enum Cache {
    Reference,
    Structural(Option<Shape>),
    Counters(CounterState),
}

impl Cache {
    fn invalidate(&mut self) {
        *self = match self {
            Self::Reference => Self::Reference,
            Self::Structural(_) => Self::Structural(None),
            Self::Counters(_) => Self::Counters(CounterState::Cold),
        };
    }
}

/// Static syntax stays borrowed; updates cannot replace it or mutate an observed world.
#[derive(Debug)]
pub struct Engine<'a> {
    world: Vec<bool>,
    syntax: Syntax<'a>,
    cache: Cache,
    cache_limit: usize,
}

impl<'a> Engine<'a> {
    pub fn new(
        world: Vec<bool>,
        index: &'a Index,
        payload: &'a Payload,
        strategy: Strategy,
        cache_limit: usize,
    ) -> Self {
        let cache = match strategy {
            Strategy::Reference => Cache::Reference,
            Strategy::Structural => Cache::Structural(None),
            Strategy::Counters => Cache::Counters(CounterState::Cold),
        };
        Self {
            world,
            syntax: Syntax { index, payload },
            cache,
            cache_limit,
        }
    }

    pub fn world(&self) -> &[bool] {
        &self.world
    }

    pub fn cache_status(&self) -> CacheStatus {
        match self.cache {
            Cache::Reference => CacheStatus::Disabled,
            Cache::Structural(None) | Cache::Counters(CounterState::Cold) => CacheStatus::Cold,
            Cache::Structural(Some(_)) | Cache::Counters(CounterState::Ready(_)) => {
                CacheStatus::Ready
            }
            Cache::Counters(CounterState::Declined) => CacheStatus::Declined,
        }
    }

    /// Reserved cache vector payload, excluding the world, allocator overhead, and stack.
    pub fn cache_payload_bytes(&self) -> usize {
        match &self.cache {
            Cache::Counters(CounterState::Ready(Counters::Clear { truth, .. })) => {
                truth.payload_bytes
            }
            _ => 0,
        }
    }

    fn prepare(&mut self) -> bool {
        match self.cache {
            Cache::Structural(None) => {
                self.cache = Cache::Structural(Some(Shape::build(self.world.len(), self.syntax)));
            }
            Cache::Counters(CounterState::Cold) => {
                let ready = match Shape::build(self.world.len(), self.syntax) {
                    Shape::Blocked { preceding, name } => Ok(Counters::Blocked { preceding, name }),
                    Shape::Clear(cost) => Truth::build(&self.world, self.syntax, self.cache_limit)
                        .map(|truth| Counters::Clear { cost, truth }),
                };
                self.cache = Cache::Counters(match ready {
                    Ok(ready) => CounterState::Ready(ready),
                    Err(_) => CounterState::Declined,
                });
            }
            _ => return false,
        }
        true
    }

    pub fn pack(&mut self, budget: usize) -> Outcome<'_> {
        if self.prepare() {
            return reference_outcome(&self.world, self.syntax.index, self.syntax.payload, budget);
        }
        let (shape, truth) = match &self.cache {
            Cache::Structural(Some(shape)) => (*shape, None),
            Cache::Counters(CounterState::Ready(counters)) => (
                counters.shape(),
                match counters {
                    Counters::Clear { truth, .. } => Some(truth),
                    Counters::Blocked { .. } => None,
                },
            ),
            _ => {
                return reference_outcome(
                    &self.world,
                    self.syntax.index,
                    self.syntax.payload,
                    budget,
                );
            }
        };
        let remaining = match shape.dispatch(budget) {
            Ok(remaining) => remaining,
            Err(refusal) => return (Err(refusal.error), refusal.remaining),
        };
        let enabled = |region: RegionId| match truth {
            Some(truth) => truth.true_counts[region.slot()] != 0,
            None => self.syntax.regions()[region.slot()]
                .clauses
                .iter()
                .any(|clause| clause.atoms.iter().all(|&atom| self.world[atom])),
        };
        let tag = if self.syntax.payload.bits.is_empty() {
            Seal::Empty
        } else if enabled(RegionId::Lower) {
            Seal::Lower
        } else if enabled(RegionId::Extension) && enabled(RegionId::Input) {
            Seal::UpperInput
        } else {
            return (Err(PackError::NotAdmitted), remaining);
        };
        (
            Ok(Selection {
                world: &self.world,
                syntax: self.syntax,
                tag,
            }),
            remaining,
        )
    }

    fn validate_delta(&self, changes: &[Change]) -> Result<(), DeltaError> {
        let mut previous = None;
        for change in changes {
            if change.index >= self.world.len() {
                return Err(DeltaError::OutOfRange);
            }
            if previous.is_some_and(|previous| previous >= change.index) {
                return Err(DeltaError::Unordered);
            }
            previous = Some(change.index);
        }
        Ok(())
    }

    fn maintain(&mut self, changes: &[Change]) {
        if let Cache::Counters(CounterState::Ready(Counters::Clear { truth, .. })) = &mut self.cache
        {
            for change in changes {
                truth.change(change.index, self.world[change.index], change.value);
            }
        }
    }

    /// Reject the whole delta before changing either the world or its counters.
    pub fn apply(&mut self, changes: &[Change]) -> Result<UpdatePath, DeltaError> {
        self.validate_delta(changes)?;
        self.maintain(changes);
        for change in changes {
            self.world[change.index] = change.value;
        }
        Ok(match self.cache {
            Cache::Counters(CounterState::Ready(_)) => UpdatePath::Maintained,
            _ => UpdatePath::Direct,
        })
    }

    fn frame_matches(&self, new_world: &[bool], changes: &[Change]) -> bool {
        if new_world.len() != self.world.len() || self.validate_delta(changes).is_err() {
            return false;
        }
        let mut changes = changes.iter().peekable();
        for (index, (&old, &new)) in self.world.iter().zip(new_world).enumerate() {
            let expected = changes
                .next_if(|change| change.index == index)
                .map_or(old, |change| change.value);
            if new != expected {
                return false;
            }
        }
        true
    }

    /// Ready truth counters check the frame; direct paths make no delta claim.
    pub fn replace(&mut self, new_world: Vec<bool>, claimed: &[Change]) -> UpdatePath {
        let path = match self.cache {
            Cache::Reference => UpdatePath::Direct,
            Cache::Structural(_) if new_world.len() == self.world.len() => UpdatePath::Direct,
            Cache::Counters(
                CounterState::Ready(Counters::Blocked { .. }) | CounterState::Declined,
            ) if new_world.len() == self.world.len() => UpdatePath::Direct,
            Cache::Counters(CounterState::Ready(_)) if self.frame_matches(&new_world, claimed) => {
                self.maintain(claimed);
                UpdatePath::Maintained
            }
            _ => {
                self.cache.invalidate();
                UpdatePath::Invalidated
            }
        };
        self.world = new_world;
        path
    }
}

#[cfg(test)]
#[path = "tests.rs"]
mod tests;
