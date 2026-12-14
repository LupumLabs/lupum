//! Exact recorded reachability, retaining the rows that generated it.

use super::{Budget, Error, Frame, LimitKind, Limits, Refusal, Rejection, Rows, bound, product};

/// The reflexive-transitive closure of one immutable row presentation.
///
/// Accessibility and exhaustion declarations share the same carrier. This
/// binding does not establish callback provenance or external state identity.
///
/// ```compile_fail
/// use intuit::{Limits, RowPrefix, Rows};
/// let limits = Limits { worlds: 1, atoms: 0, nodes: 0, cells: 1, work: 5 };
/// let rows = Rows::new(&[RowPrefix { end: 0, exhausted: true }], &[], limits).unwrap();
/// let mut storage = [false];
/// let closure = rows.reachability(&mut storage, limits).unwrap();
/// storage[0] = false;
/// assert_eq!(closure.frame().accessible(0, 0), Some(true));
/// ```
#[derive(Clone, Copy, Debug)]
pub struct Reachability<'r, 's> {
    rows: Rows<'r>,
    frame: Frame<'s>,
}

/// A selected cone whose reachable rows all declare exhaustion.
///
/// This is relative to recorded rows. Applying it to an external model still
/// requires evidence that each exhaustion declaration corresponds to `End`.
#[derive(Clone, Copy, Debug)]
pub struct ClosedCone<'r, 's> {
    reachability: Reachability<'r, 's>,
    world: usize,
}

impl<'r> Rows<'r> {
    /// Storage needed for exact accessibility, checked for arithmetic overflow.
    ///
    /// This checks only overflow. [`Rows::reachability`] applies its own cell
    /// limit to the reported size.
    ///
    /// # Errors
    /// Refuses a square that does not fit in `usize`.
    pub fn required_cells(self) -> Result<usize, Refusal> {
        product(self.worlds(), self.worlds(), usize::MAX)
    }

    /// Construct exact accessibility in the required prefix of caller storage.
    ///
    /// The result borrows that prefix immutably. Excess storage is untouched,
    /// including on refusal. A work refusal can leave a partial prefix but
    /// never returns a frame. Each matrix, prefix, slot, and closure-loop
    /// iteration consumes one work unit.
    /// Split off excess storage before this call if it must remain separately
    /// usable while the result retains the supplied mutable borrow.
    ///
    /// # Errors
    /// Refuses exceeded dimensions, overflow, short storage, or exhausted work.
    pub fn reachability<'s>(
        self,
        storage: &'s mut [bool],
        limits: Limits,
    ) -> Result<Reachability<'r, 's>, Refusal> {
        bound(self.worlds(), limits.worlds, LimitKind::Worlds)?;
        bound(self.entries().len(), limits.cells, LimitKind::Cells)?;
        let cells = product(self.worlds(), self.worlds(), limits.cells)?;
        if storage.len() < cells {
            return Err(Refusal::Storage {
                required: cells,
                available: storage.len(),
            });
        }
        let budget = Budget {
            remaining: limits.work,
        };
        let budget = initialize(self, storage, cells, budget)?;
        let _remaining = close(self.worlds(), storage, budget)?;
        Ok(Reachability {
            rows: self,
            frame: Frame {
                worlds: self.worlds(),
                access: &storage[..cells],
            },
        })
    }
}

fn initialize(
    input: Rows<'_>,
    storage: &mut [bool],
    cells: usize,
    mut budget: Budget,
) -> Result<Budget, Refusal> {
    let mut cell = 0;
    while cell < cells {
        budget = budget.spend()?;
        storage[cell] = false;
        cell += 1;
    }
    seed(input, storage, budget)
}

fn seed(input: Rows<'_>, storage: &mut [bool], mut budget: Budget) -> Result<Budget, Refusal> {
    let mut world = 0;
    while world < input.worlds() {
        budget = budget.spend()?;
        storage[world * input.worlds() + world] = true;
        budget = seed_row(input, world, storage, budget)?;
        world += 1;
    }
    Ok(budget)
}

fn seed_row(
    input: Rows<'_>,
    world: usize,
    storage: &mut [bool],
    mut budget: Budget,
) -> Result<Budget, Refusal> {
    let mut slot = input.start(world);
    while slot < input.prefixes()[world].end {
        budget = budget.spend()?;
        let entry = input.entries()[slot];
        if let Some(target) = entry {
            storage[world * input.worlds() + target] = true;
        }
        slot += 1;
    }
    Ok(budget)
}

fn close(worlds: usize, storage: &mut [bool], mut budget: Budget) -> Result<Budget, Refusal> {
    let mut via = 0;
    while via < worlds {
        budget = budget.spend()?;
        budget = close_via(worlds, via, storage, budget)?;
        via += 1;
    }
    Ok(budget)
}

fn close_via(
    worlds: usize,
    via: usize,
    storage: &mut [bool],
    mut budget: Budget,
) -> Result<Budget, Refusal> {
    let mut source = 0;
    while source < worlds {
        budget = budget.spend()?;
        budget = close_row(worlds, via, source, storage, budget)?;
        source += 1;
    }
    Ok(budget)
}

fn close_row(
    worlds: usize,
    via: usize,
    source: usize,
    storage: &mut [bool],
    mut budget: Budget,
) -> Result<Budget, Refusal> {
    let mut target = 0;
    while target < worlds {
        budget = budget.spend()?;
        let through = storage[source * worlds + via] && storage[via * worlds + target];
        let cell = source * worlds + target;
        storage[cell] = storage[cell] || through;
        target += 1;
    }
    Ok(budget)
}

impl<'r, 's> Reachability<'r, 's> {
    /// The exact rows from which accessibility was constructed.
    #[must_use]
    pub const fn rows(self) -> Rows<'r> {
        self.rows
    }

    /// The complete preorder of recorded reachability.
    #[must_use]
    pub const fn frame(self) -> Frame<'s> {
        self.frame
    }

    /// Check all reachable exhaustion declarations at a selected world.
    ///
    /// `None` means at least one reachable row is pending. Successful checking
    /// charges one unit per world, including inaccessible worlds. A refused
    /// check establishes no closure result.
    ///
    /// # Errors
    /// Rejects an invalid world. Refuses exceeded dimensions or exhausted work.
    pub fn closed_cone(
        self,
        world: usize,
        limits: Limits,
    ) -> Result<Option<ClosedCone<'r, 's>>, Error> {
        if world >= self.rows.worlds() {
            return Err(Rejection::World { world }.into());
        }
        bound(self.rows.worlds(), limits.worlds, LimitKind::Worlds)?;
        bound(self.rows.entries().len(), limits.cells, LimitKind::Cells)?;
        bound(
            self.frame.accessibility().len(),
            limits.cells,
            LimitKind::Cells,
        )?;
        let budget = Budget {
            remaining: limits.work,
        };
        if cone_closed(self, world, budget)? {
            Ok(Some(ClosedCone {
                reachability: self,
                world,
            }))
        } else {
            Ok(None)
        }
    }
}

fn cone_closed(
    closure: Reachability<'_, '_>,
    world: usize,
    mut budget: Budget,
) -> Result<bool, Refusal> {
    let mut closed = true;
    let mut future = 0;
    while future < closure.rows.worlds() {
        budget = budget.spend()?;
        if closure.frame.relates(world, future) && !closure.rows.prefixes()[future].exhausted {
            closed = false;
        }
        future += 1;
    }
    Ok(closed)
}

impl<'r, 's> ClosedCone<'r, 's> {
    /// The row-bound accessibility checked for this cone.
    #[must_use]
    pub const fn reachability(self) -> Reachability<'r, 's> {
        self.reachability
    }

    /// The selected world in this presentation.
    #[must_use]
    pub const fn world(self) -> usize {
        self.world
    }
}

#[cfg(test)]
mod tests;
