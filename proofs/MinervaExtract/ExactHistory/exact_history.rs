//! Proof-local exact records over one immutable identity registry.

use core::marker::PhantomData;

mod completion;
mod observation;
mod physical;
mod replay;

pub use completion::IncompleteExecution;
pub use observation::ObservationError;
pub use physical::{Birth, Configuration, Endpoint, Prerequisite, Selection, TableError, Tables};
pub use replay::ReplayError;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Opportunity {
    Pair { output: usize, input: usize },
    OutputSite { output: usize },
    InputSite { input: usize },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OfferOrigin {
    Seed,
    Event(usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fact {
    Offer {
        opportunity: Opportunity,
        boundary: OfferOrigin,
    },
    Lost {
        opportunity: Opportunity,
        boundary: usize,
    },
}

impl Fact {
    pub fn initial(opportunity: Opportunity, available: bool) -> Option<Self> {
        if available {
            Some(Self::Offer {
                opportunity,
                boundary: OfferOrigin::Seed,
            })
        } else {
            None
        }
    }

    /// Consumption excludes loss; the observer keeps the actual boundary.
    pub fn between(
        opportunity: Opportunity,
        boundary: usize,
        was_available: bool,
        is_available: bool,
        consumed: bool,
    ) -> Option<Self> {
        match (was_available, is_available, consumed) {
            (false, true, _) => Some(Self::Offer {
                opportunity,
                boundary: OfferOrigin::Event(boundary),
            }),
            (true, false, false) => Some(Self::Lost {
                opportunity,
                boundary,
            }),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct IdentitySpace {
    pub outputs: usize,
    pub inputs: usize,
    pub events: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FactError {
    Output { index: usize },
    Input { index: usize },
    Event { index: usize },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CheckError {
    WorkBudget,
    Fact { position: usize, error: FactError },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CompareError {
    WorkBudget,
}

#[derive(Debug)]
struct Checked<'a> {
    facts: &'a [Fact],
}

impl IdentitySpace {
    fn opportunity(&self, opportunity: Opportunity) -> Result<(), FactError> {
        match opportunity {
            Opportunity::Pair { output, input } => {
                if output >= self.outputs {
                    return Err(FactError::Output { index: output });
                }
                if input >= self.inputs {
                    return Err(FactError::Input { index: input });
                }
            }
            Opportunity::OutputSite { output } => {
                if output >= self.outputs {
                    return Err(FactError::Output { index: output });
                }
            }
            Opportunity::InputSite { input } => {
                if input >= self.inputs {
                    return Err(FactError::Input { index: input });
                }
            }
        }
        Ok(())
    }

    fn fact(&self, fact: Fact) -> Result<(), FactError> {
        let (opportunity, boundary) = match fact {
            Fact::Offer {
                opportunity,
                boundary,
            } => (
                opportunity,
                match boundary {
                    OfferOrigin::Seed => None,
                    OfferOrigin::Event(index) => Some(index),
                },
            ),
            Fact::Lost {
                opportunity,
                boundary,
            } => (opportunity, Some(boundary)),
        };
        self.opportunity(opportunity)?;
        if let Some(index) = boundary {
            if index >= self.events {
                return Err(FactError::Event { index });
            }
        }
        Ok(())
    }

    fn validate(&self, facts: &[Fact], mut remaining: usize) -> Result<usize, CheckError> {
        let mut position = 0;
        while position < facts.len() {
            if remaining == 0 {
                return Err(CheckError::WorkBudget);
            }
            remaining -= 1;
            match self.fact(facts[position]) {
                Ok(()) => {}
                Err(error) => return Err(CheckError::Fact { position, error }),
            }
            position += 1;
        }
        Ok(remaining)
    }

    fn check_facts<'a>(
        &self,
        facts: &'a [Fact],
        remaining: usize,
    ) -> Result<(Checked<'a>, usize), CheckError> {
        let remaining = self.validate(facts, remaining)?;
        Ok((Checked { facts }, remaining))
    }
}

impl Checked<'_> {
    fn contains(
        facts: &[Fact],
        needle: Fact,
        mut remaining: usize,
    ) -> Result<(bool, usize), CompareError> {
        let mut found = false;
        let mut position = 0;
        while position < facts.len() {
            if remaining == 0 {
                return Err(CompareError::WorkBudget);
            }
            remaining -= 1;
            found |= facts[position] == needle;
            position += 1;
        }
        Ok((found, remaining))
    }

    fn subset(
        left: &[Fact],
        right: &[Fact],
        mut remaining: usize,
    ) -> Result<(bool, usize), CompareError> {
        let mut included = true;
        let mut position = 0;
        while position < left.len() {
            if remaining == 0 {
                return Err(CompareError::WorkBudget);
            }
            remaining -= 1;
            let (found, rest) = Self::contains(right, left[position], remaining)?;
            remaining = rest;
            included &= found;
            position += 1;
        }
        Ok((included, remaining))
    }

    fn equal_facts(&self, other: &Self, remaining: usize) -> Result<(bool, usize), CompareError> {
        let (forward, remaining) = Self::subset(self.facts, other.facts, remaining)?;
        let (backward, remaining) = Self::subset(other.facts, self.facts, remaining)?;
        Ok((forward && backward, remaining))
    }
}

/// One validated physical interpretation of endpoint and event indices.
pub struct Registry<'brand, 'tables> {
    configuration: Configuration<'tables>,
    brand: PhantomData<fn(&'brand ()) -> &'brand ()>,
}

/// Structurally checked exact facts; reachability requires separate evidence.
pub struct Ledger<'brand, 'data> {
    checked: Checked<'data>,
    brand: PhantomData<fn(&'brand ()) -> &'brand ()>,
}

/// A legal physical prefix in this registry; no diagnostic record is implied.
pub struct Execution<'brand, 'word> {
    checked: replay::CheckedReplay<'word>,
    brand: PhantomData<fn(&'brand ()) -> &'brand ()>,
}

/// Every original event occurs exactly once in a legal execution.
pub struct CompleteExecution<'brand, 'word> {
    checked: completion::CompletedReplay<'word>,
    brand: PhantomData<fn(&'brand ()) -> &'brand ()>,
}

/// Exact observations paired with their complete execution witness.
pub struct ProducedLedger<'brand, 'word, 'data> {
    execution: &'word CompleteExecution<'brand, 'word>,
    ledger: Ledger<'brand, 'data>,
}

impl<'brand> ProducedLedger<'brand, '_, '_> {
    pub fn execution(&self) -> &CompleteExecution<'brand, '_> {
        self.execution
    }

    pub fn record(&self) -> &Ledger<'brand, '_> {
        &self.ledger
    }

    /// Raw facts; this slice carries no registry identity.
    pub fn facts(&self) -> &[Fact] {
        self.ledger.checked.facts
    }
}

impl<'brand, 'word> CompleteExecution<'brand, 'word> {
    /// Raw addresses; this slice carries no registry identity.
    pub fn events(&self) -> &[usize] {
        self.checked.events()
    }

    pub fn into_prefix(self) -> Execution<'brand, 'word> {
        Execution {
            checked: self.checked.into_prefix(),
            brand: PhantomData,
        }
    }
}

impl Execution<'_, '_> {
    /// Raw addresses; this slice carries no registry identity.
    pub fn events(&self) -> &[usize] {
        self.checked.events()
    }
}

/// Distinct registry invocations cannot exchange checked ledgers.
///
/// ```compile_fail
/// use exact_history::{with_registry, Tables};
/// let tables = Tables { outputs: &[], inputs: &[], events: &[], prerequisites: &[] };
/// let (configuration, _) = tables.check(0).unwrap();
/// with_registry(configuration, |first| {
///     let (left, _) = first.check(&[], 0).unwrap();
///     with_registry(configuration, |second| {
///         let (right, _) = second.check(&[], 0).unwrap();
///         let _ = left.same_record(&right, 0);
///     });
/// });
/// ```
///
/// ```compile_fail
/// use exact_history::{with_registry, Tables};
/// let tables = Tables { outputs: &[], inputs: &[], events: &[], prerequisites: &[] };
/// let (configuration, _) = tables.check(0).unwrap();
/// let _escaped = with_registry(configuration, |registry| registry.check(&[], 0).unwrap().0);
/// ```
///
/// ```compile_fail
/// use exact_history::{with_registry, Birth, Endpoint, Tables};
/// let mut outputs = [Endpoint { subject: 0, birth: Birth::Seed }];
/// let tables = Tables { outputs: &outputs, inputs: &[], events: &[], prerequisites: &[] };
/// let (configuration, _) = tables.check(1).unwrap();
/// outputs[0].subject = 1;
/// with_registry(configuration, |_| ());
/// ```
pub fn with_registry<'tables, R>(
    configuration: Configuration<'tables>,
    body: impl for<'brand> FnOnce(Registry<'brand, 'tables>) -> R,
) -> R {
    body(Registry {
        configuration,
        brand: PhantomData,
    })
}

impl<'brand> Registry<'brand, '_> {
    /// Derives atomic observations into caller-owned scratch space.
    ///
    /// Refusal can leave scratch partially written, but returns no ledger.
    /// The execution remains reusable. Success freezes the returned fact prefix.
    ///
    /// ```compile_fail
    /// use exact_history::{with_registry, Fact, Tables};
    /// let tables = Tables { outputs: &[], inputs: &[], events: &[], prerequisites: &[] };
    /// let (configuration, _) = tables.check(0).unwrap();
    /// with_registry(configuration, |first| {
    ///     let (prefix, _) = first.replay(&[], 0).unwrap();
    ///     let complete = first.complete(prefix).unwrap();
    ///     let mut storage: [Fact; 0] = [];
    ///     with_registry(configuration, |second| {
    ///         let _ = second.observe(&complete, &mut storage, 1);
    ///     });
    /// });
    /// ```
    ///
    /// ```compile_fail
    /// use exact_history::{with_registry, Fact, Tables};
    /// let tables = Tables { outputs: &[], inputs: &[], events: &[], prerequisites: &[] };
    /// let (configuration, _) = tables.check(0).unwrap();
    /// with_registry(configuration, |registry| {
    ///     let (prefix, _) = registry.replay(&[], 0).unwrap();
    ///     let complete = registry.complete(prefix).unwrap();
    ///     let mut storage: [Fact; 0] = [];
    ///     let (produced, _) = registry.observe(&complete, &mut storage, 1).unwrap();
    ///     storage.reverse();
    ///     let _ = produced.facts();
    /// });
    /// ```
    pub fn observe<'word, 'data>(
        &self,
        execution: &'word CompleteExecution<'brand, '_>,
        storage: &'data mut [Fact],
        remaining: usize,
    ) -> Result<(ProducedLedger<'brand, 'word, 'data>, usize), ObservationError> {
        let (used, remaining) =
            observation::produce(self.configuration, execution.events(), storage, remaining)?;
        let ledger = Ledger {
            checked: Checked {
                facts: &storage[..used],
            },
            brand: PhantomData,
        };
        Ok((ProducedLedger { execution, ledger }, remaining))
    }

    /// Checks cardinality after replay has established freshness and legality.
    ///
    /// ```compile_fail
    /// use exact_history::{with_registry, Tables};
    /// let tables = Tables { outputs: &[], inputs: &[], events: &[], prerequisites: &[] };
    /// let (configuration, _) = tables.check(0).unwrap();
    /// with_registry(configuration, |first| {
    ///     let (prefix, _) = first.replay(&[], 0).unwrap();
    ///     with_registry(configuration, |second| {
    ///         let _ = second.complete(prefix);
    ///     });
    /// });
    /// ```
    pub fn complete<'word>(
        &self,
        execution: Execution<'brand, 'word>,
    ) -> Result<CompleteExecution<'brand, 'word>, IncompleteExecution> {
        let checked = completion::CompletedReplay::check(self.configuration, execution.checked)?;
        Ok(CompleteExecution {
            checked,
            brand: PhantomData,
        })
    }

    /// Charges word/prefix, prerequisite, and selected endpoint inspections.
    /// Refusal leaves the registry and word unchanged.
    ///
    /// ```compile_fail
    /// use exact_history::{with_registry, Selection, Tables};
    /// let tables = Tables { outputs: &[], inputs: &[], events: &[Selection::Silent], prerequisites: &[] };
    /// let (configuration, _) = tables.check(1).unwrap();
    /// let _escaped = with_registry(configuration, |registry| registry.replay(&[0], 1).unwrap().0);
    /// ```
    ///
    /// ```compile_fail
    /// use exact_history::{with_registry, Selection, Tables};
    /// let tables = Tables { outputs: &[], inputs: &[], events: &[Selection::Silent], prerequisites: &[] };
    /// let (configuration, _) = tables.check(1).unwrap();
    /// let mut word = [0];
    /// with_registry(configuration, |registry| {
    ///     let (execution, _) = registry.replay(&word, 1).unwrap();
    ///     word[0] = 1;
    ///     let _ = execution.events();
    /// });
    /// ```
    pub fn replay<'word>(
        &self,
        word: &'word [usize],
        remaining: usize,
    ) -> Result<(Execution<'brand, 'word>, usize), ReplayError> {
        let (checked, remaining) =
            replay::CheckedReplay::check(self.configuration, word, remaining)?;
        Ok((
            Execution {
                checked,
                brand: PhantomData,
            },
            remaining,
        ))
    }

    /// Charges each supplied fact, including duplicates, before validation.
    pub fn check<'data>(
        &self,
        facts: &'data [Fact],
        remaining: usize,
    ) -> Result<(Ledger<'brand, 'data>, usize), CheckError> {
        let (checked, remaining) = self
            .configuration
            .identity_space()
            .check_facts(facts, remaining)?;
        Ok((
            Ledger {
                checked,
                brand: PhantomData,
            },
            remaining,
        ))
    }
}

impl<'brand> Ledger<'brand, '_> {
    /// Exact set equality ignores order and duplicates, retaining every identity.
    /// Work is `m + n + 2*m*n`; all scans finish even after a mismatch is known.
    pub fn same_record(
        &self,
        other: &Ledger<'brand, '_>,
        remaining: usize,
    ) -> Result<(bool, usize), CompareError> {
        self.checked.equal_facts(&other.checked, remaining)
    }
}

#[cfg(test)]
#[path = "exact_history_tests.rs"]
mod tests;

#[cfg(test)]
mod physical_tests;

#[cfg(test)]
mod replay_tests;

#[cfg(test)]
mod completion_tests;

#[cfg(test)]
mod observation_tests;
