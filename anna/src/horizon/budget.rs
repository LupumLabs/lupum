/// Last length at which both formats can still be candidates.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Horizon {
    /// Maximum number of shared bytes. Zero means separation at the first byte.
    Finite(usize),
    /// Common prefixes can be arbitrarily long. No current shape is unbounded.
    Unbounded,
}

/// The symbolic search exhausted its budget. No partial estimate is returned.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WorkLimit;

// A fully spent budget can still pay zero. Once a charge fails, no
// subsequent step or partial answer may revive the search.
pub(crate) struct Budget(Option<usize>);

impl Budget {
    pub(super) fn new(units: usize) -> Self {
        Self(Some(units))
    }

    pub(crate) fn spend(&mut self, n: usize) -> Result<(), WorkLimit> {
        let Some(left) = self.0 else {
            return Err(WorkLimit);
        };
        self.0 = left.checked_sub(n);
        match self.0 {
            Some(_) => Ok(()),
            None => Err(WorkLimit),
        }
    }

    pub(super) fn finish(self, answer: Result<usize, WorkLimit>) -> Result<Horizon, WorkLimit> {
        match (self.0, answer) {
            (Some(_), Ok(n)) => Ok(Horizon::Finite(n)),
            _ => Err(WorkLimit),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    #[test]
    fn exact_payment_can_still_report_the_answer() {
        let mut budget = Budget::new(3);
        assert_eq!(budget.spend(3), Ok(()));
        assert_eq!(budget.finish(Ok(7)), Ok(Horizon::Finite(7)));
    }

    #[test]
    fn spending_the_last_unit_still_allows_free_steps_until_a_charge_fails() {
        let mut budget = Budget::new(usize::MAX);
        assert_eq!(budget.spend(usize::MAX), Ok(()));
        assert_eq!(budget.spend(0), Ok(()));
        assert_eq!(budget.spend(1), Err(WorkLimit));
        assert_eq!(budget.spend(0), Err(WorkLimit));
        assert_eq!(budget.finish(Ok(7)), Err(WorkLimit));
        assert_eq!(Budget::new(1).finish(Err(WorkLimit)), Err(WorkLimit));
    }

    proptest! {
        #[test]
        fn a_charge_trace_succeeds_exactly_within_its_initial_budget(
            units in any::<usize>(),
            costs in proptest::collection::vec(prop_oneof![Just(0), 0usize..128, any::<usize>()], 0..64),
            answer in any::<usize>(),
        ) {
            let mut work = Budget::new(units);
            let mut sum = 0u128;
            for n in costs {
                sum += n as u128;
                prop_assert_eq!(work.spend(n), (sum <= units as u128).then_some(()).ok_or(WorkLimit));
            }
            let expected = (sum <= units as u128).then_some(Horizon::Finite(answer)).ok_or(WorkLimit);
            prop_assert_eq!(work.finish(Ok(answer)), expected);
        }
    }
}
