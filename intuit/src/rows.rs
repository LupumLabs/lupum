//! Structurally checked row prefixes, without external coverage authority.

use super::{Budget, Error, LimitKind, Limits, Rejection, bound};

/// One world's declared prefix in a flat slot table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RowPrefix {
    /// Exclusive end offset. The previous prefix's end is this prefix's start.
    pub end: usize,
    /// Declared exhaustion at the next row-local slot.
    ///
    /// Structural validation preserves this claim; it does not certify that
    /// an external enumerator returned its end marker.
    pub exhausted: bool,
}

/// Immutable row partitions with in-range targets and no unused slots.
///
/// `None` records a disabled slot; `Some(world)` records an immediate edge.
/// Slot order, duplicate targets, empty rows, and distinct cyclic worlds survive
/// validation. The carrier is indexed by prefix position. Mapping these indices
/// to external state identities and certifying exhaustion are separate duties.
#[derive(Clone, Copy, Debug)]
pub struct Rows<'a> {
    pub(super) prefixes: &'a [RowPrefix],
    pub(super) entries: &'a [Option<usize>],
}

impl<'a> Rows<'a> {
    /// Validate a contiguous partition of the entire slot table.
    ///
    /// `limits.worlds` bounds prefixes and `limits.cells` bounds slots, including
    /// disabled slots. Successful validation charges one unit per prefix and
    /// slot. Inputs remain borrowed; the operation allocates nothing.
    ///
    /// # Errors
    /// Rejects decreasing or out-of-range ends, trailing slots, and invalid
    /// target indices. Refuses exceeded dimensions or exhausted work.
    pub fn new(
        prefixes: &'a [RowPrefix],
        entries: &'a [Option<usize>],
        limits: Limits,
    ) -> Result<Self, Error> {
        bound(prefixes.len(), limits.worlds, LimitKind::Worlds)?;
        bound(entries.len(), limits.cells, LimitKind::Cells)?;
        let rows = Self { prefixes, entries };
        rows.check(Budget {
            remaining: limits.work,
        })?;
        Ok(rows)
    }

    pub(super) const fn start(self, world: usize) -> usize {
        if world == 0 {
            0
        } else {
            self.prefixes[world - 1].end
        }
    }

    fn check_prefixes(self, mut budget: Budget) -> Result<Budget, Error> {
        let mut world = 0;
        while world < self.prefixes.len() {
            budget = budget.spend()?;
            let start = self.start(world);
            let end = self.prefixes[world].end;
            if end < start || end > self.entries.len() {
                return Err(Error::Rejected(Rejection::RowEnd {
                    world,
                    start,
                    end,
                    slots: self.entries.len(),
                }));
            }
            world += 1;
        }
        Ok(budget)
    }

    fn check_targets(self, mut budget: Budget) -> Result<Budget, Error> {
        let mut slot = 0;
        while slot < self.entries.len() {
            budget = budget.spend()?;
            self.check_slot(slot, self.entries[slot])?;
            slot += 1;
        }
        Ok(budget)
    }

    const fn check_slot(self, slot: usize, entry: Option<usize>) -> Result<(), Error> {
        match entry {
            Some(target) => {
                if target >= self.prefixes.len() {
                    Err(Error::Rejected(Rejection::SlotTarget { slot, target }))
                } else {
                    Ok(())
                }
            }
            None => Ok(()),
        }
    }

    fn check(self, budget: Budget) -> Result<(), Error> {
        let budget = self.check_prefixes(budget)?;
        let end = self.start(self.prefixes.len());
        if end != self.entries.len() {
            return Err(Error::Rejected(Rejection::RowTail {
                end,
                slots: self.entries.len(),
            }));
        }
        let _remaining = self.check_targets(budget)?;
        Ok(())
    }

    /// Number of indexed worlds, including empty rows.
    #[must_use]
    pub const fn worlds(self) -> usize {
        self.prefixes.len()
    }

    /// Validated row ends and preserved exhaustion declarations.
    #[must_use]
    pub const fn prefixes(self) -> &'a [RowPrefix] {
        self.prefixes
    }

    /// Flat slots in their original order.
    #[must_use]
    pub const fn entries(self) -> &'a [Option<usize>] {
        self.entries
    }

    /// One world's exact prefix; `None` rejects an invalid world index.
    #[must_use]
    pub fn row(self, world: usize) -> Option<&'a [Option<usize>]> {
        if world >= self.prefixes.len() {
            return None;
        }
        Some(&self.entries[self.start(world)..self.prefixes[world].end])
    }
}

#[cfg(test)]
mod tests;
