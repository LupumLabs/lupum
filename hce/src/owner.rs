//! Linear-style prepare / commit / cancel ownership protocol.
//!
//! Preparation inspects only `&S` while holding `&mut Owner<S>`, so concurrent
//! state access is statically ruled out. Provided `S` does not expose interior
//! mutability or shared mutable handles through `&S` (see [`Owner::prepare`]),
//! the live state remains unchanged before [`Prepared::commit`]. Dropping a
//! [`Prepared`] value cancels the transition cleanly, leaves the state
//! untouched, and preserves spent attempt work on the owner's meter.

use core::fmt;
use core::mem;

use crate::budget::{BudgetExceeded, WorkBudget, WorkCharge, WorkMeter, WorkUsage};

/// Monotonic lifecycle counters maintained by an [`Owner`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct OwnerCounters {
    /// Total preparation attempts started.
    pub attempted: u64,
    /// Preparations that installed their candidate via [`Prepared::commit`].
    pub committed: u64,
    /// Preparations cancelled explicitly or by drop.
    pub cancelled: u64,
    /// Preparations refused by budget or domain validation before returning [`Prepared`].
    pub refused: u64,
}

/// Why a preparation callback did not yield a candidate transition.
///
/// Unlike [`PrepareError`], this type cannot represent
/// [`PrepareError::CounterExhausted`], which is reserved for [`Owner::prepare`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BuildError<E> {
    /// The owner's work budget did not cover the attempted charge.
    Budget(BudgetExceeded),
    /// Cooperative cancellation aborted preparation before producing a candidate.
    Cancelled,
    /// Domain preparation rejected the proposed transition.
    Rejected(E),
}

impl<E> From<BudgetExceeded> for BuildError<E> {
    fn from(err: BudgetExceeded) -> Self {
        Self::Budget(err)
    }
}

impl<E: fmt::Display> fmt::Display for BuildError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Budget(b) => write!(f, "preparation budget refused: {b}"),
            Self::Cancelled => f.write_str("preparation cancelled"),
            Self::Rejected(e) => write!(f, "preparation rejected: {e}"),
        }
    }
}

impl<E: core::error::Error + 'static> core::error::Error for BuildError<E> {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Budget(b) => Some(b),
            Self::Cancelled => None,
            Self::Rejected(e) => Some(e),
        }
    }
}

/// Why [`Owner::prepare`], [`crate::SimulationModel::prepare_owned`], or
/// [`crate::SimulationModel::advance_owned`] did not yield or commit a transition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PrepareError<E> {
    /// The owner's monotonic `attempted` counter reached `u64::MAX`.
    CounterExhausted,
    /// The owner's work budget did not cover the attempted charge.
    Budget(BudgetExceeded),
    /// Cooperative cancellation aborted the transition before commit.
    ///
    /// Any work billed during the attempt is retained on the owner's meter and
    /// reported in `charged` ([`WorkUsage::ZERO`] when cancelled before
    /// preparation began).
    Cancelled {
        /// Work billed by this attempt before cancellation.
        charged: WorkUsage,
    },
    /// Domain preparation rejected the proposed transition.
    Rejected(E),
}

impl<E: fmt::Display> fmt::Display for PrepareError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CounterExhausted => f.write_str("owner attempt counter exhausted at u64::MAX"),
            Self::Budget(b) => write!(f, "preparation budget refused: {b}"),
            Self::Cancelled { charged } => write!(
                f,
                "transition cancelled before commit (read_words={}, rounds={}, actions={})",
                charged.read_words, charged.rounds, charged.actions
            ),
            Self::Rejected(e) => write!(f, "preparation rejected: {e}"),
        }
    }
}

impl<E: core::error::Error + 'static> core::error::Error for PrepareError<E> {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::CounterExhausted | Self::Cancelled { .. } => None,
            Self::Budget(b) => Some(b),
            Self::Rejected(e) => Some(e),
        }
    }
}

/// Receipt returned when [`Prepared::commit`] installs the prepared candidate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CommitReceipt<S, R> {
    /// State retired by installing the new candidate.
    pub retired: S,
    /// Domain metadata emitted by preparation.
    pub metadata: R,
    /// Committed step number (1-based).
    pub revision: u64,
    /// Work billed during this transition (preparation + commit).
    pub charged: WorkUsage,
}

/// Receipt returned when [`Prepared::cancel`] aborts a prepared transition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CancelReceipt {
    /// Work billed during preparation and retained on the owner's meter.
    pub charged: WorkUsage,
}

/// Exclusive owner of an evolving physical or protocol state `S`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Owner<S> {
    state: S,
    meter: WorkMeter,
    counters: OwnerCounters,
}

impl<S> Owner<S> {
    /// Creates a new owner holding `initial` under `budget`.
    pub const fn new(initial: S, budget: WorkBudget) -> Self {
        Self {
            state: initial,
            meter: WorkMeter::new(budget),
            counters: OwnerCounters {
                attempted: 0,
                committed: 0,
                cancelled: 0,
                refused: 0,
            },
        }
    }

    /// Borrows the currently committed state.
    pub const fn state(&self) -> &S {
        &self.state
    }

    /// Borrows the owner's work meter.
    pub const fn meter(&self) -> &WorkMeter {
        &self.meter
    }

    /// Lifecycle counters (attempted, committed, cancelled, refused).
    pub const fn counters(&self) -> OwnerCounters {
        self.counters
    }

    /// Consumes the owner and returns its committed state, final usage, and counters.
    pub fn into_parts(self) -> (S, WorkUsage, OwnerCounters) {
        (self.state, self.meter.used(), self.counters)
    }

    /// Prepares a candidate state transition without mutating `self.state`.
    ///
    /// Reserves one action on the owner's meter before invoking `build`, so a
    /// zero-action budget refuses immediately (incrementing `attempted` and
    /// `refused` while leaving billed `actions` at the ceiling) and every
    /// admitted transition is accounted for in `meter.used().actions`.
    ///
    /// `build` receives only `&S` and a charge-only `&mut WorkCharge<'_>`, so
    /// preparation cannot replace the owner's meter or reset prior usage. For
    /// rollback-on-refusal and cancellation guarantees, `S` must be a plain
    /// value type free of interior mutability (`Cell`, `RefCell`, atomics) and
    /// shared mutable handles; if `S` uses interior mutability, callers are
    /// responsible for avoiding side effects through `&S`. If `build` returns
    /// [`BuildError::Cancelled`], any work charged remains billed on the owner's
    /// meter and `counters.cancelled` is incremented. If `build` returns a budget
    /// error or domain rejection, or unwinds during preparation, any work charged
    /// remains billed and `counters.refused` is incremented.
    pub fn prepare<R, E>(
        &mut self,
        build: impl FnOnce(&S, &mut WorkCharge<'_>) -> Result<(S, R), BuildError<E>>,
    ) -> Result<Prepared<'_, S, R>, PrepareError<E>> {
        struct UnwindRefusalGuard<'a> {
            refused: &'a mut u64,
            disarmed: bool,
        }
        impl Drop for UnwindRefusalGuard<'_> {
            fn drop(&mut self) {
                if !self.disarmed {
                    *self.refused += 1;
                }
            }
        }

        let next_attempted = self
            .counters
            .attempted
            .checked_add(1)
            .ok_or(PrepareError::CounterExhausted)?;
        self.counters.attempted = next_attempted;
        let usage_before = self.meter.used();
        if let Err(budget_err) = self.meter.charge_actions(1) {
            self.counters.refused += 1;
            return Err(PrepareError::Budget(budget_err));
        }
        let outcome = {
            let mut guard = UnwindRefusalGuard {
                refused: &mut self.counters.refused,
                disarmed: false,
            };
            let mut charge = self.meter.charge_handle();
            let result = build(&self.state, &mut charge);
            if matches!(result, Ok(_) | Err(BuildError::Cancelled)) {
                guard.disarmed = true;
            }
            result
        };
        let charged = self
            .meter
            .used()
            .checked_sub(usage_before)
            .expect("WorkCharge is strictly monotonic");
        match outcome {
            Ok((candidate, metadata)) => {
                // Record the prepared attempt provisionally as cancelled so
                // `attempted == committed + cancelled + refused` holds even if
                // safe code leaks `Prepared` via `core::mem::forget`.
                self.counters.cancelled += 1;
                Ok(Prepared {
                    owner: self,
                    candidate: Some(candidate),
                    metadata: Some(metadata),
                    charged,
                })
            }
            Err(BuildError::Cancelled) => {
                self.counters.cancelled += 1;
                Err(PrepareError::Cancelled { charged })
            }
            Err(BuildError::Budget(b)) => Err(PrepareError::Budget(b)),
            Err(BuildError::Rejected(e)) => Err(PrepareError::Rejected(e)),
        }
    }
}

/// A prepared candidate transition borrowing its [`Owner`] exclusively.
///
/// Validation of the candidate and its associated metadata `R` is the
/// responsibility of the preparation builder passed to [`Owner::prepare`].
/// [`Prepared::commit`] installs the candidate without revalidating it, so
/// callers must keep the candidate and metadata consistent from successful
/// preparation through commit (avoiding interior mutation through `&S`, `&R`,
/// or any shared aliases).
///
/// Calling [`Prepared::commit`] installs the candidate atomically. Calling
/// [`Prepared::cancel`], dropping, or even forgetting (`core::mem::forget`) this
/// value leaves the owner's state untouched while preserving spent preparation
/// work and keeping `attempted == committed + cancelled + refused`.
pub struct Prepared<'a, S, R> {
    owner: &'a mut Owner<S>,
    candidate: Option<S>,
    metadata: Option<R>,
    charged: WorkUsage,
}

impl<S, R> Prepared<'_, S, R> {
    /// Inspects the prepared candidate state prior to commit.
    ///
    /// Callers must not use interior mutability through the returned `&S` (or
    /// shared aliases) to alter the candidate in a way that breaks consistency
    /// with [`Prepared::metadata`] or the builder's invariants before commit.
    pub fn candidate(&self) -> &S {
        // Invariant: `Some` until `commit` or `cancel` consumes `self`.
        self.candidate.as_ref().expect("prepared candidate present")
    }

    /// Inspects the preparation metadata prior to commit.
    pub fn metadata(&self) -> &R {
        self.metadata.as_ref().expect("prepared metadata present")
    }

    /// Work billed during preparation.
    pub const fn charged(&self) -> WorkUsage {
        self.charged
    }

    /// Atomically installs the prepared candidate into the owner without
    /// revalidation and returns the retired state and receipt.
    pub fn commit(mut self) -> CommitReceipt<S, R> {
        let next = self.candidate.take().expect("prepared candidate present");
        let metadata = self.metadata.take().expect("prepared metadata present");
        let retired = mem::replace(&mut self.owner.state, next);
        self.owner.counters.cancelled -= 1;
        self.owner.counters.committed += 1;
        let revision = self.owner.counters.committed;
        CommitReceipt {
            retired,
            metadata,
            revision,
            charged: self.charged,
        }
    }

    /// Cancels installation explicitly, leaving committed state unchanged and
    /// retaining spent preparation work on the owner.
    pub fn cancel(mut self) -> CancelReceipt {
        let _ = self.candidate.take();
        let _ = self.metadata.take();
        CancelReceipt {
            charged: self.charged,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn commit_cancel_drop_and_refusal_preserve_accounting_invariants() {
        let mut owner = Owner::new(10u64, WorkBudget::new(100, 10, 5));

        // 1. Successful prepare + commit (prepare automatically bills 1 action).
        let prep = owner
            .prepare::<&'static str, &'static str>(|&s, meter| {
                meter.charge_read_words(4).map_err(BuildError::Budget)?;
                Ok((s + 5, "step-1"))
            })
            .unwrap();
        assert_eq!(*prep.candidate(), 15);
        assert_eq!(prep.charged().actions, 1);
        let receipt = prep.commit();
        assert_eq!(receipt.retired, 10);
        assert_eq!(receipt.metadata, "step-1");
        assert_eq!(receipt.revision, 1);
        assert_eq!(receipt.charged.actions, 1);
        assert_eq!(*owner.state(), 15);

        // 2. Drop cancels without mutating state, preserving billed work.
        {
            let prep = owner
                .prepare::<(), &'static str>(|&s, meter| {
                    meter.charge_read_words(3).map_err(BuildError::Budget)?;
                    Ok((s + 100, ()))
                })
                .unwrap();
            assert_eq!(*prep.candidate(), 115);
        }
        assert_eq!(*owner.state(), 15);
        assert_eq!(owner.meter().used().read_words, 7);

        // 3. Explicit cancel.
        let cancel = owner
            .prepare::<(), &'static str>(|&s, meter| {
                meter.charge_rounds(2).map_err(BuildError::Budget)?;
                Ok((s + 1, ()))
            })
            .unwrap()
            .cancel();
        assert_eq!(cancel.charged.rounds, 2);
        assert_eq!(*owner.state(), 15);

        // 4. Domain refusal preserves partial work read before rejection.
        let err = owner
            .prepare::<(), &'static str>(|_, meter| {
                meter.charge_read_words(2).map_err(BuildError::Budget)?;
                Err(BuildError::Rejected("invalid candidate"))
            })
            .err()
            .unwrap();
        assert_eq!(err, PrepareError::Rejected("invalid candidate"));
        assert_eq!(*owner.state(), 15);
        assert_eq!(owner.meter().used().read_words, 9);

        let c = owner.counters();
        assert_eq!(c.attempted, 4);
        assert_eq!(c.committed, 1);
        assert_eq!(c.cancelled, 2);
        assert_eq!(c.refused, 1);
        assert_eq!(c.committed + c.cancelled + c.refused, c.attempted);

        // 5. Prior usage and ceilings strictly survive subsequent attempts.
        let budget_err = owner
            .prepare::<(), &'static str>(|_, charge| {
                assert_eq!(charge.budget(), WorkBudget::new(100, 10, 5));
                assert_eq!(charge.used().read_words, 9);
                charge.charge_read_words(92).map_err(BuildError::Budget)?;
                Ok((0, ()))
            })
            .err()
            .unwrap();
        assert!(matches!(budget_err, PrepareError::Budget(_)));
        assert_eq!(owner.meter().used().read_words, 9);
        assert_eq!(owner.counters().refused, 2);

        // 6. Zero action budget refuses immediately before running the callback.
        let mut zero_owner = Owner::new(1u64, WorkBudget::ZERO);
        let mut called = false;
        let err = zero_owner
            .prepare::<(), ()>(|&s, _| {
                called = true;
                Ok((s + 1, ()))
            })
            .err()
            .unwrap();
        assert!(!called);
        assert!(matches!(
            err,
            PrepareError::Budget(BudgetExceeded {
                resource: crate::budget::WorkResource::Actions,
                requested: 1,
                remaining: 0,
            })
        ));
        assert_eq!(*zero_owner.state(), 1);
        assert_eq!(zero_owner.counters().refused, 1);
    }

    #[test]
    fn unwind_in_prepare_records_refusal_and_retains_charges() {
        let mut owner = Owner::new(42u64, WorkBudget::new(50, 10, 5));
        let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _ = owner.prepare::<(), ()>(|_, charge| {
                charge.charge_read_words(7).unwrap();
                panic!("simulated callback unwind");
            });
        }));
        assert!(panicked.is_err());
        assert_eq!(*owner.state(), 42);
        assert_eq!(owner.meter().used().read_words, 7);
        let c = owner.counters();
        assert_eq!(c.attempted, 1);
        assert_eq!(c.committed, 0);
        assert_eq!(c.cancelled, 0);
        assert_eq!(c.refused, 1);
        assert_eq!(c.committed + c.cancelled + c.refused, c.attempted);
    }

    #[test]
    fn forgetting_prepared_handle_preserves_cancelled_counter_and_usage() {
        #[derive(Debug, PartialEq, Eq)]
        struct DropState(u64);
        impl Drop for DropState {
            fn drop(&mut self) {}
        }

        let mut owner = Owner::new(DropState(10), WorkBudget::new(50, 10, 5));
        let prep = owner
            .prepare::<(), ()>(|s, charge| {
                charge.charge_read_words(9).map_err(BuildError::Budget)?;
                Ok((DropState(s.0 + 1), ()))
            })
            .unwrap();
        mem::forget(prep);

        assert_eq!(*owner.state(), DropState(10));
        assert_eq!(owner.meter().used().read_words, 9);
        assert_eq!(owner.meter().used().actions, 1);
        let c = owner.counters();
        assert_eq!(c.attempted, 1);
        assert_eq!(c.committed, 0);
        assert_eq!(c.cancelled, 1);
        assert_eq!(c.refused, 0);
        assert_eq!(c.committed + c.cancelled + c.refused, c.attempted);

        // Subsequent commit on the same owner remains consistent.
        let receipt = owner
            .prepare::<(), ()>(|s, charge| {
                charge.charge_read_words(4).map_err(BuildError::Budget)?;
                Ok((DropState(s.0 + 2), ()))
            })
            .unwrap()
            .commit();
        assert_eq!(receipt.revision, 1);
        assert_eq!(*owner.state(), DropState(12));
        let c2 = owner.counters();
        assert_eq!(c2.attempted, 2);
        assert_eq!(c2.committed, 1);
        assert_eq!(c2.cancelled, 1);
        assert_eq!(c2.refused, 0);
        assert_eq!(c2.committed + c2.cancelled + c2.refused, c2.attempted);
    }

    #[test]
    fn prepare_error_exposes_wrapped_budget_and_domain_sources() {
        use core::error::Error;

        #[derive(Debug, PartialEq, Eq)]
        struct DomainErr;
        impl fmt::Display for DomainErr {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("domain failure")
            }
        }
        impl Error for DomainErr {}

        let exceeded = BudgetExceeded {
            resource: crate::budget::WorkResource::ReadWords,
            requested: 4,
            remaining: 2,
        };
        let budget_err: PrepareError<DomainErr> = PrepareError::Budget(exceeded);
        let budget_src = budget_err
            .source()
            .and_then(|s| s.downcast_ref::<BudgetExceeded>());
        assert_eq!(budget_src, Some(&exceeded));

        let rejected_err = PrepareError::Rejected(DomainErr);
        let domain_src = rejected_err
            .source()
            .and_then(|s| s.downcast_ref::<DomainErr>());
        assert_eq!(domain_src, Some(&DomainErr));

        let exhausted_err: PrepareError<DomainErr> = PrepareError::CounterExhausted;
        assert!(exhausted_err.source().is_none());

        let build_budget: BuildError<DomainErr> = BuildError::Budget(exceeded);
        assert_eq!(
            build_budget
                .source()
                .and_then(|s| s.downcast_ref::<BudgetExceeded>()),
            Some(&exceeded)
        );
        let build_domain = BuildError::Rejected(DomainErr);
        assert_eq!(
            build_domain
                .source()
                .and_then(|s| s.downcast_ref::<DomainErr>()),
            Some(&DomainErr)
        );
    }

    #[test]
    fn prepare_refuses_cleanly_at_u64_max_without_mutating_counters_or_budget() {
        let mut owner = Owner::new(42u32, WorkBudget::new(10, 10, 10));
        owner.counters = OwnerCounters {
            attempted: u64::MAX - 1,
            committed: 0,
            cancelled: 0,
            refused: u64::MAX - 1,
        };
        // One more attempt reaches u64::MAX and succeeds normally.
        let receipt = owner
            .prepare::<(), ()>(|s, _| Ok((*s + 1, ())))
            .unwrap()
            .commit();
        assert_eq!(receipt.revision, 1);
        assert_eq!(owner.counters().attempted, u64::MAX);
        assert_eq!(owner.counters().committed, 1);
        assert_eq!(owner.counters().refused, u64::MAX - 1);
        let used_before = owner.meter().used();
        let counters_before = owner.counters();

        // Next attempt must fail with CounterExhausted without calling build or
        // mutating counters or budget.
        let mut called = false;
        let err = owner
            .prepare::<(), ()>(|s, _| {
                called = true;
                Ok((*s + 1, ()))
            })
            .err()
            .expect("u64::MAX attempt counter must refuse cleanly");
        assert_eq!(err, PrepareError::CounterExhausted);
        assert!(!called);
        assert_eq!(owner.counters(), counters_before);
        assert_eq!(owner.meter().used(), used_before);
        assert_eq!(*owner.state(), 43);
    }
}
