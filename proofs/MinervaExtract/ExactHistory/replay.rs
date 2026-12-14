//! Bounded physical replay of a checked selected matching.

use super::physical::{Birth, Configuration, Endpoint, Prerequisite, Selection};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReplayError {
    WorkBudget,
    Event {
        position: usize,
        event: usize,
    },
    Repeated {
        position: usize,
        event: usize,
    },
    Prerequisite {
        position: usize,
        edge: usize,
    },
    OutputBirth {
        position: usize,
        output: usize,
        event: usize,
    },
    InputBirth {
        position: usize,
        input: usize,
        event: usize,
    },
}

#[derive(Debug)]
pub(super) struct CheckedReplay<'word> {
    word: &'word [usize],
}

enum BirthState {
    Ready,
    Waiting(usize),
}

impl CheckedReplay<'_> {
    fn prior(
        word: &[usize],
        end: usize,
        event: usize,
        mut remaining: usize,
    ) -> Result<(bool, usize), ReplayError> {
        let mut found = false;
        let mut position = 0;
        while position < end {
            if remaining == 0 {
                return Err(ReplayError::WorkBudget);
            }
            remaining -= 1;
            found |= word[position] == event;
            position += 1;
        }
        Ok((found, remaining))
    }

    fn birth(
        word: &[usize],
        end: usize,
        birth: Birth,
        remaining: usize,
    ) -> Result<(BirthState, usize), ReplayError> {
        match birth {
            Birth::Seed => Ok((BirthState::Ready, remaining)),
            Birth::Event(event) => {
                let (found, remaining) = Self::prior(word, end, event, remaining)?;
                let state = if found {
                    BirthState::Ready
                } else {
                    BirthState::Waiting(event)
                };
                Ok((state, remaining))
            }
        }
    }

    fn prerequisites(
        prerequisites: &[Prerequisite],
        word: &[usize],
        position: usize,
        event: usize,
        mut remaining: usize,
    ) -> Result<usize, ReplayError> {
        let mut edge = 0;
        while edge < prerequisites.len() {
            if remaining == 0 {
                return Err(ReplayError::WorkBudget);
            }
            remaining -= 1;
            let prerequisite = prerequisites[edge];
            if prerequisite.after == event {
                let (found, rest) = Self::prior(word, position, prerequisite.before, remaining)?;
                remaining = rest;
                if !found {
                    return Err(ReplayError::Prerequisite { position, edge });
                }
            }
            edge += 1;
        }
        Ok(remaining)
    }

    fn endpoints(
        outputs: &[Endpoint],
        inputs: &[Endpoint],
        word: &[usize],
        position: usize,
        selection: Selection,
        mut remaining: usize,
    ) -> Result<usize, ReplayError> {
        if let Selection::Pair { output, input } = selection {
            if remaining == 0 {
                return Err(ReplayError::WorkBudget);
            }
            remaining -= 1;
            let birth = outputs[output].birth;
            let (state, rest) = Self::birth(word, position, birth, remaining)?;
            remaining = rest;
            if let BirthState::Waiting(event) = state {
                return Err(ReplayError::OutputBirth {
                    position,
                    output,
                    event,
                });
            }
            if remaining == 0 {
                return Err(ReplayError::WorkBudget);
            }
            remaining -= 1;
            let birth = inputs[input].birth;
            let (state, rest) = Self::birth(word, position, birth, remaining)?;
            remaining = rest;
            if let BirthState::Waiting(event) = state {
                return Err(ReplayError::InputBirth {
                    position,
                    input,
                    event,
                });
            }
        }
        Ok(remaining)
    }

    fn step(
        outputs: &[Endpoint],
        inputs: &[Endpoint],
        events: &[Selection],
        prerequisites: &[Prerequisite],
        word: &[usize],
        position: usize,
        remaining: usize,
    ) -> Result<usize, ReplayError> {
        let event = word[position];
        if event >= events.len() {
            return Err(ReplayError::Event { position, event });
        }
        let (repeated, remaining) = Self::prior(word, position, event, remaining)?;
        if repeated {
            return Err(ReplayError::Repeated { position, event });
        }
        let remaining = Self::prerequisites(prerequisites, word, position, event, remaining)?;
        Self::endpoints(outputs, inputs, word, position, events[event], remaining)
    }

    fn validate(
        outputs: &[Endpoint],
        inputs: &[Endpoint],
        events: &[Selection],
        prerequisites: &[Prerequisite],
        word: &[usize],
        mut remaining: usize,
    ) -> Result<usize, ReplayError> {
        let mut position = 0;
        while position < word.len() {
            if remaining == 0 {
                return Err(ReplayError::WorkBudget);
            }
            remaining -= 1;
            remaining = Self::step(
                outputs,
                inputs,
                events,
                prerequisites,
                word,
                position,
                remaining,
            )?;
            position += 1;
        }
        Ok(remaining)
    }
}

impl<'word> CheckedReplay<'word> {
    /// All prefix scans finish, even after finding the requested event.
    pub(super) fn check(
        configuration: Configuration<'_>,
        word: &'word [usize],
        remaining: usize,
    ) -> Result<(Self, usize), ReplayError> {
        let tables = configuration.tables();
        let remaining = Self::validate(
            tables.outputs,
            tables.inputs,
            tables.events,
            tables.prerequisites,
            word,
            remaining,
        )?;
        Ok((Self { word }, remaining))
    }

    pub(super) fn events(&self) -> &'word [usize] {
        self.word
    }
}
