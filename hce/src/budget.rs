//! Checked monotonic resource metering for verification and owned episodes.

use core::fmt;

/// Which logical work dimension exceeded its ceiling.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WorkResource {
    /// Logical input/record words read by a checker or step.
    ReadWords,
    /// Discrete evaluation rounds (for example polynomial sign checks or solver iterations).
    Rounds,
    /// Committed or attempted discrete state transitions.
    Actions,
}

/// Exact error returned when a charge would exceed the configured budget.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BudgetExceeded {
    /// Resource whose ceiling would be breached.
    pub resource: WorkResource,
    /// Amount requested by the failing charge.
    pub requested: u64,
    /// Remaining allowance prior to the failing charge.
    pub remaining: u64,
}

impl fmt::Display for BudgetExceeded {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{:?} budget exceeded: requested {}, remaining {}",
            self.resource, self.requested, self.remaining
        )
    }
}

impl core::error::Error for BudgetExceeded {}

/// Exact logical work consumed across one operation or episode.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct WorkUsage {
    /// Logical 64-bit input/record words billed.
    pub read_words: u64,
    /// Evaluation rounds billed as reservations (early refusals retain spent reservations).
    pub rounds: u64,
    /// Discrete actions attempted or committed.
    pub actions: u64,
}

impl WorkUsage {
    /// Zero consumed work.
    pub const ZERO: Self = Self {
        read_words: 0,
        rounds: 0,
        actions: 0,
    };

    /// Checked componentwise addition. Returns `None` on `u64` overflow.
    pub const fn checked_add(self, rhs: Self) -> Option<Self> {
        let Some(read_words) = self.read_words.checked_add(rhs.read_words) else {
            return None;
        };
        let Some(rounds) = self.rounds.checked_add(rhs.rounds) else {
            return None;
        };
        let Some(actions) = self.actions.checked_add(rhs.actions) else {
            return None;
        };
        Some(Self {
            read_words,
            rounds,
            actions,
        })
    }

    /// Componentwise difference `self - earlier`, returning `None` if any counter decreased.
    pub const fn checked_sub(self, earlier: Self) -> Option<Self> {
        let Some(read_words) = self.read_words.checked_sub(earlier.read_words) else {
            return None;
        };
        let Some(rounds) = self.rounds.checked_sub(earlier.rounds) else {
            return None;
        };
        let Some(actions) = self.actions.checked_sub(earlier.actions) else {
            return None;
        };
        Some(Self {
            read_words,
            rounds,
            actions,
        })
    }
}

/// Resource ceilings enforced by a [`WorkMeter`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct WorkBudget {
    /// Maximum logical 64-bit words that may be read.
    pub max_read_words: u64,
    /// Maximum evaluation rounds allowed.
    pub max_rounds: u64,
    /// Maximum discrete actions allowed.
    pub max_actions: u64,
}

impl WorkBudget {
    /// Constructs a budget with explicit ceilings for every resource dimension.
    pub const fn new(max_read_words: u64, max_rounds: u64, max_actions: u64) -> Self {
        Self {
            max_read_words,
            max_rounds,
            max_actions,
        }
    }

    /// Budget permitting no work in any dimension.
    pub const ZERO: Self = Self::new(0, 0, 0);

    /// Unbounded budget (`u64::MAX` in every dimension), suitable for trusted offline tools.
    pub const UNBOUNDED: Self = Self::new(u64::MAX, u64::MAX, u64::MAX);
}

/// Stateful exact work meter enforcing `used <= budget` at every charge.
///
/// Failed charges are atomic: if any dimension of a combined [`WorkUsage`]
/// charge would exceed its ceiling, no dimension is mutated.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WorkMeter {
    budget: WorkBudget,
    used: WorkUsage,
}

impl WorkMeter {
    /// Creates a fresh meter with zero usage under `budget`.
    pub const fn new(budget: WorkBudget) -> Self {
        Self {
            budget,
            used: WorkUsage::ZERO,
        }
    }

    /// Declared ceilings.
    pub const fn budget(&self) -> WorkBudget {
        self.budget
    }

    /// Cumulative work billed so far.
    pub const fn used(&self) -> WorkUsage {
        self.used
    }

    /// Remaining allowance in each dimension.
    pub const fn remaining(&self) -> WorkUsage {
        WorkUsage {
            read_words: self.budget.max_read_words - self.used.read_words,
            rounds: self.budget.max_rounds - self.used.rounds,
            actions: self.budget.max_actions - self.used.actions,
        }
    }

    /// Charges `words` read words atomically.
    pub fn charge_read_words(&mut self, words: u64) -> Result<(), BudgetExceeded> {
        let remaining = self.budget.max_read_words - self.used.read_words;
        if words > remaining {
            return Err(BudgetExceeded {
                resource: WorkResource::ReadWords,
                requested: words,
                remaining,
            });
        }
        self.used.read_words += words;
        Ok(())
    }

    /// Charges `rounds` evaluation rounds atomically.
    pub fn charge_rounds(&mut self, rounds: u64) -> Result<(), BudgetExceeded> {
        let remaining = self.budget.max_rounds - self.used.rounds;
        if rounds > remaining {
            return Err(BudgetExceeded {
                resource: WorkResource::Rounds,
                requested: rounds,
                remaining,
            });
        }
        self.used.rounds += rounds;
        Ok(())
    }

    /// Charges `actions` discrete transitions atomically.
    pub fn charge_actions(&mut self, actions: u64) -> Result<(), BudgetExceeded> {
        let remaining = self.budget.max_actions - self.used.actions;
        if actions > remaining {
            return Err(BudgetExceeded {
                resource: WorkResource::Actions,
                requested: actions,
                remaining,
            });
        }
        self.used.actions += actions;
        Ok(())
    }

    /// Atomically charges all three dimensions of `delta`, or mutates nothing on failure.
    pub fn charge(&mut self, delta: WorkUsage) -> Result<(), BudgetExceeded> {
        let rem = self.remaining();
        if delta.read_words > rem.read_words {
            return Err(BudgetExceeded {
                resource: WorkResource::ReadWords,
                requested: delta.read_words,
                remaining: rem.read_words,
            });
        }
        if delta.rounds > rem.rounds {
            return Err(BudgetExceeded {
                resource: WorkResource::Rounds,
                requested: delta.rounds,
                remaining: rem.rounds,
            });
        }
        if delta.actions > rem.actions {
            return Err(BudgetExceeded {
                resource: WorkResource::Actions,
                requested: delta.actions,
                remaining: rem.actions,
            });
        }
        self.used.read_words += delta.read_words;
        self.used.rounds += delta.rounds;
        self.used.actions += delta.actions;
        Ok(())
    }

    /// Borrows this meter through a charge-only [`WorkCharge`] handle that
    /// cannot replace the underlying budget or erase accumulated usage.
    ///
    /// Kept crate-private so external [`crate::Owner::prepare`] callbacks
    /// cannot construct a replacement handle from another meter.
    pub(crate) fn charge_handle(&mut self) -> WorkCharge<'_> {
        WorkCharge { meter: self }
    }
}

/// Charge-only handle to a [`WorkMeter`].
///
/// Callbacks receiving `&mut WorkCharge<'_>` can inspect remaining capacity and
/// bill new work, but cannot replace the underlying meter, raise ceilings, or
/// reset prior usage.
#[derive(Debug)]
pub struct WorkCharge<'a> {
    meter: &'a mut WorkMeter,
}

impl WorkCharge<'_> {
    /// Declared ceilings.
    pub const fn budget(&self) -> WorkBudget {
        self.meter.budget()
    }

    /// Cumulative work billed so far.
    pub const fn used(&self) -> WorkUsage {
        self.meter.used()
    }

    /// Remaining allowance in each dimension.
    pub const fn remaining(&self) -> WorkUsage {
        self.meter.remaining()
    }

    /// Remaining allowance packaged as a [`WorkBudget`] for a sub-operation.
    pub const fn remaining_budget(&self) -> WorkBudget {
        let r = self.meter.remaining();
        WorkBudget::new(r.read_words, r.rounds, r.actions)
    }

    /// Charges `words` read words atomically.
    pub fn charge_read_words(&mut self, words: u64) -> Result<(), BudgetExceeded> {
        self.meter.charge_read_words(words)
    }

    /// Charges `rounds` evaluation rounds atomically.
    pub fn charge_rounds(&mut self, rounds: u64) -> Result<(), BudgetExceeded> {
        self.meter.charge_rounds(rounds)
    }

    /// Charges `actions` discrete transitions atomically.
    pub fn charge_actions(&mut self, actions: u64) -> Result<(), BudgetExceeded> {
        self.meter.charge_actions(actions)
    }

    /// Atomically charges all three dimensions of `delta`, or mutates nothing on failure.
    pub fn charge(&mut self, delta: WorkUsage) -> Result<(), BudgetExceeded> {
        self.meter.charge(delta)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    #[test]
    fn atomic_charge_leaves_meter_unchanged_on_failure() {
        let mut meter = WorkMeter::new(WorkBudget::new(10, 5, 2));
        meter
            .charge(WorkUsage {
                read_words: 4,
                rounds: 3,
                actions: 1,
            })
            .unwrap();
        let before = meter.used();
        let err = meter
            .charge(WorkUsage {
                read_words: 2,
                rounds: 3,
                actions: 0,
            })
            .unwrap_err();
        assert_eq!(
            err,
            BudgetExceeded {
                resource: WorkResource::Rounds,
                requested: 3,
                remaining: 2,
            }
        );
        assert_eq!(meter.used(), before);
    }

    proptest! {
        #[test]
        fn meter_never_exceeds_budget_and_conserves_sum(
            max_r in 0u64..1000,
            max_o in 0u64..1000,
            max_a in 0u64..1000,
            ops in prop::collection::vec((0u64..400, 0u64..400, 0u64..400), 0..32),
        ) {
            let budget = WorkBudget::new(max_r, max_o, max_a);
            let mut meter = WorkMeter::new(budget);
            let mut expected = WorkUsage::ZERO;
            for (r, o, a) in ops {
                let delta = WorkUsage { read_words: r, rounds: o, actions: a };
                let prev = meter.used();
                match meter.charge(delta) {
                    Ok(()) => {
                        expected = expected.checked_add(delta).unwrap();
                        prop_assert_eq!(meter.used(), expected);
                    }
                    Err(_) => {
                        prop_assert_eq!(meter.used(), prev);
                    }
                }
                let rem = meter.remaining();
                prop_assert_eq!(meter.used().read_words + rem.read_words, budget.max_read_words);
                prop_assert_eq!(meter.used().rounds + rem.rounds, budget.max_rounds);
                prop_assert_eq!(meter.used().actions + rem.actions, budget.max_actions);
            }
        }
    }
}
