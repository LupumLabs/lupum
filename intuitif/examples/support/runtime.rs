//! A concrete in-memory owner used by the runnable example and proof capture.

/// Two observations with different output-storage requirements.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Observation {
    /// Read primary availability and freshness together.
    Primary,
    /// Read replica availability.
    Replica,
}

/// Values actually observed from the owned records.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct State {
    pub primary: Option<bool>,
    pub replica: Option<bool>,
}

impl State {
    /// Atomic truth known from actual observations, in catalog vocabulary order.
    pub const fn valuation(self) -> [bool; 2] {
        let primary = match self.primary {
            Some(value) => value,
            None => false,
        };
        let replica = match self.replica {
            Some(value) => value,
            None => false,
        };
        [primary, replica]
    }
}

/// The owner of the concrete records and their observation state.
#[derive(Debug, PartialEq, Eq)]
pub struct Owner {
    primary: [bool; 2],
    replica: bool,
    state: State,
}

/// An actual observation value returned by the owner.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Receipt {
    observation: Observation,
    value: bool,
}

impl Receipt {
    /// Check the receipt's value against a caller-supplied state coordinate.
    ///
    /// This does not authenticate an owner or establish external state identity.
    pub const fn validate(self, state: State) -> bool {
        let recorded = match self.observation {
            Observation::Primary => state.primary,
            Observation::Replica => state.replica,
        };
        match recorded {
            Some(value) => value == self.value,
            None => false,
        }
    }
}

/// A runtime resource refusal, independent of pure probe selection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RuntimeRefusal {
    /// The actual output slice is too short for this observation.
    Storage { required: usize, available: usize },
}

/// Both outcomes return the concrete owner that the next call must consume.
#[derive(Debug, PartialEq, Eq)]
pub enum Transition {
    Observed {
        owner: Owner,
        receipt: Receipt,
    },
    Refused {
        owner: Owner,
        reason: RuntimeRefusal,
    },
}

impl Owner {
    pub const fn new(primary: [bool; 2], replica: bool) -> Self {
        Self {
            primary,
            replica,
            state: State {
                primary: None,
                replica: None,
            },
        }
    }

    pub const fn state(&self) -> State {
        self.state
    }

    /// Read an owned record with actual caller-provided output capacity.
    ///
    /// Short storage returns the owner before writing. Successful execution
    /// records the read value in the returned owner's state.
    pub fn observe(mut self, observation: Observation, output: &mut [bool]) -> Transition {
        let required = match observation {
            Observation::Primary => 2,
            Observation::Replica => 1,
        };
        if output.len() < required {
            return Transition::Refused {
                owner: self,
                reason: RuntimeRefusal::Storage {
                    required,
                    available: output.len(),
                },
            };
        }
        let value = match observation {
            Observation::Primary => {
                output[0] = self.primary[0];
                output[1] = self.primary[1];
                let value = output[0] && output[1];
                self.state.primary = Some(value);
                value
            }
            Observation::Replica => {
                output[0] = self.replica;
                self.state.replica = Some(output[0]);
                output[0]
            }
        };
        Transition::Observed {
            owner: self,
            receipt: Receipt { observation, value },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Observation, Owner, RuntimeRefusal, State, Transition};

    #[test]
    fn refusal_returns_owner_and_retry_reads_actual_records_in_same_buffer() {
        let owner = Owner::new([true, false], true);
        let mut output = [false, true, true];
        let pointer = output.as_ptr();
        let Transition::Refused { owner, reason } =
            owner.observe(Observation::Primary, &mut output[..1])
        else {
            panic!("one output cell cannot hold a primary record");
        };
        assert_eq!(
            reason,
            RuntimeRefusal::Storage {
                required: 2,
                available: 1
            }
        );
        assert_eq!(owner, Owner::new([true, false], true));
        assert_eq!(output, [false, true, true]);

        let Transition::Observed { owner, receipt } =
            owner.observe(Observation::Primary, &mut output[..2])
        else {
            panic!("two cells hold the actual primary record");
        };
        assert_eq!(output.as_ptr(), pointer);
        assert_eq!(output, [true, false, true]);
        assert_eq!(
            owner.state(),
            State {
                primary: Some(false),
                replica: None
            }
        );
        assert!(receipt.validate(owner.state()));
        assert!(!receipt.validate(State {
            primary: Some(true),
            replica: None
        }));
        assert_eq!(owner.state().valuation(), [false, false]);
    }

    #[test]
    fn alternate_continuation_consumes_the_refused_owner() {
        let owner = Owner::new([true, true], true);
        let mut output = [false, false];
        let Transition::Refused { owner, .. } =
            owner.observe(Observation::Primary, &mut output[..1])
        else {
            panic!("primary needs two cells");
        };
        let Transition::Observed { owner, receipt } =
            owner.observe(Observation::Replica, &mut output[..1])
        else {
            panic!("replica needs one cell");
        };
        assert_eq!(
            owner.state(),
            State {
                primary: None,
                replica: Some(true)
            }
        );
        assert_eq!(output, [true, false]);
        assert!(receipt.validate(owner.state()));
    }
}
