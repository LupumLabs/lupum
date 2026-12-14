//! Finite occurrence tables with a complementary, one-use selected matching.

use super::IdentitySpace;

#[derive(Clone, Copy, Debug)]
pub enum Birth {
    Seed,
    Event(usize),
}

#[derive(Clone, Copy, Debug)]
pub struct Endpoint {
    pub subject: usize,
    pub birth: Birth,
}

#[derive(Clone, Copy, Debug)]
pub enum Selection {
    Silent,
    Pair { output: usize, input: usize },
}

#[derive(Clone, Copy, Debug)]
pub struct Prerequisite {
    pub before: usize,
    pub after: usize,
}

#[derive(Clone, Copy, Debug)]
pub struct Tables<'a> {
    pub outputs: &'a [Endpoint],
    pub inputs: &'a [Endpoint],
    pub events: &'a [Selection],
    pub prerequisites: &'a [Prerequisite],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TableError {
    WorkBudget,
    OutputBirth { output: usize, event: usize },
    InputBirth { input: usize, event: usize },
    SelectedOutput { event: usize, output: usize },
    SelectedInput { event: usize, input: usize },
    SubjectsDiffer { event: usize },
    OutputReused { first: usize, second: usize },
    InputReused { first: usize, second: usize },
    PrerequisiteBefore { position: usize, event: usize },
    PrerequisiteAfter { position: usize, event: usize },
}

/// Checked identities and matching; legal execution requires separate evidence.
#[derive(Clone, Copy, Debug)]
pub struct Configuration<'a> {
    tables: Tables<'a>,
}

impl Tables<'_> {
    fn output_birth(endpoint: Endpoint, output: usize, events: usize) -> Result<(), TableError> {
        if let Birth::Event(event) = endpoint.birth {
            if event >= events {
                return Err(TableError::OutputBirth { output, event });
            }
        }
        Ok(())
    }

    fn input_birth(endpoint: Endpoint, input: usize, events: usize) -> Result<(), TableError> {
        if let Birth::Event(event) = endpoint.birth {
            if event >= events {
                return Err(TableError::InputBirth { input, event });
            }
        }
        Ok(())
    }

    fn output_births(
        outputs: &[Endpoint],
        events: usize,
        mut remaining: usize,
    ) -> Result<usize, TableError> {
        let mut position = 0;
        while position < outputs.len() {
            if remaining == 0 {
                return Err(TableError::WorkBudget);
            }
            remaining -= 1;
            Self::output_birth(outputs[position], position, events)?;
            position += 1;
        }
        Ok(remaining)
    }

    fn input_births(
        inputs: &[Endpoint],
        events: usize,
        mut remaining: usize,
    ) -> Result<usize, TableError> {
        let mut position = 0;
        while position < inputs.len() {
            if remaining == 0 {
                return Err(TableError::WorkBudget);
            }
            remaining -= 1;
            Self::input_birth(inputs[position], position, events)?;
            position += 1;
        }
        Ok(remaining)
    }

    fn selection(
        outputs: &[Endpoint],
        inputs: &[Endpoint],
        selection: Selection,
        event: usize,
    ) -> Result<(), TableError> {
        if let Selection::Pair { output, input } = selection {
            if output >= outputs.len() {
                return Err(TableError::SelectedOutput { event, output });
            }
            if input >= inputs.len() {
                return Err(TableError::SelectedInput { event, input });
            }
            if outputs[output].subject != inputs[input].subject {
                return Err(TableError::SubjectsDiffer { event });
            }
        }
        Ok(())
    }

    fn distinct(
        left: Selection,
        right: Selection,
        first: usize,
        second: usize,
    ) -> Result<(), TableError> {
        if let Selection::Pair {
            output: first_output,
            input: first_input,
        } = left
        {
            if let Selection::Pair { output, input } = right {
                if first_output == output {
                    return Err(TableError::OutputReused { first, second });
                }
                if first_input == input {
                    return Err(TableError::InputReused { first, second });
                }
            }
        }
        Ok(())
    }

    fn prior(
        events: &[Selection],
        second: usize,
        mut remaining: usize,
    ) -> Result<usize, TableError> {
        let mut first = 0;
        while first < second {
            if remaining == 0 {
                return Err(TableError::WorkBudget);
            }
            remaining -= 1;
            Self::distinct(events[first], events[second], first, second)?;
            first += 1;
        }
        Ok(remaining)
    }

    fn matching(
        outputs: &[Endpoint],
        inputs: &[Endpoint],
        events: &[Selection],
        mut remaining: usize,
    ) -> Result<usize, TableError> {
        let mut second = 0;
        while second < events.len() {
            if remaining == 0 {
                return Err(TableError::WorkBudget);
            }
            remaining -= 1;
            Self::selection(outputs, inputs, events[second], second)?;
            remaining = Self::prior(events, second, remaining)?;
            second += 1;
        }
        Ok(remaining)
    }

    fn prerequisite(edge: Prerequisite, position: usize, events: usize) -> Result<(), TableError> {
        if edge.before >= events {
            return Err(TableError::PrerequisiteBefore {
                position,
                event: edge.before,
            });
        }
        if edge.after >= events {
            return Err(TableError::PrerequisiteAfter {
                position,
                event: edge.after,
            });
        }
        Ok(())
    }

    fn dependencies(
        edges: &[Prerequisite],
        events: usize,
        mut remaining: usize,
    ) -> Result<usize, TableError> {
        let mut position = 0;
        while position < edges.len() {
            if remaining == 0 {
                return Err(TableError::WorkBudget);
            }
            remaining -= 1;
            Self::prerequisite(edges[position], position, events)?;
            position += 1;
        }
        Ok(remaining)
    }
}

impl<'a> Tables<'a> {
    /// Charges each row and each pair of event rows, including silent events.
    /// Cycles and duplicate prerequisite edges retain their semantic meaning.
    pub fn check(self, remaining: usize) -> Result<(Configuration<'a>, usize), TableError> {
        let remaining = Self::output_births(self.outputs, self.events.len(), remaining)?;
        let remaining = Self::input_births(self.inputs, self.events.len(), remaining)?;
        let remaining = Self::matching(self.outputs, self.inputs, self.events, remaining)?;
        let remaining = Self::dependencies(self.prerequisites, self.events.len(), remaining)?;
        Ok((Configuration { tables: self }, remaining))
    }
}

impl<'a> Configuration<'a> {
    pub(super) fn tables(self) -> Tables<'a> {
        self.tables
    }

    pub(super) fn identity_space(self) -> IdentitySpace {
        IdentitySpace {
            outputs: self.tables.outputs.len(),
            inputs: self.tables.inputs.len(),
            events: self.tables.events.len(),
        }
    }
}
