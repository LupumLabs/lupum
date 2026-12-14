//! Atomic before/after observations over a checked complete word.

use super::{Birth, Configuration, Fact, Opportunity, Selection, Tables};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ObservationError {
    /// No ledger is certified from a partial scan.
    WorkBudget,
    /// The next fact does not fit in the caller's storage.
    OutputCapacity,
}

#[derive(Clone, Copy)]
enum EndpointId {
    Output(usize),
    Input(usize),
}

#[derive(Clone, Copy)]
enum Boundary {
    Seed,
    Event { position: usize },
}

struct EndpointState {
    subject: usize,
    active: bool,
}

#[derive(Clone, Copy)]
struct Observer<'tables, 'word> {
    tables: Tables<'tables>,
    word: &'word [usize],
}

impl EndpointId {
    fn consumed(self, selection: Selection) -> bool {
        match (self, selection) {
            (Self::Output(endpoint), Selection::Pair { output, .. }) => endpoint == output,
            (Self::Input(endpoint), Selection::Pair { input, .. }) => endpoint == input,
            (_, Selection::Silent) => false,
        }
    }
}

impl Observer<'_, '_> {
    fn endpoint(
        self,
        end: usize,
        id: EndpointId,
        mut remaining: usize,
    ) -> Result<(EndpointState, usize), ObservationError> {
        if remaining == 0 {
            return Err(ObservationError::WorkBudget);
        }
        remaining -= 1;
        let endpoint = match id {
            EndpointId::Output(index) => self.tables.outputs[index],
            EndpointId::Input(index) => self.tables.inputs[index],
        };
        let mut born = matches!(endpoint.birth, Birth::Seed);
        let mut consumed = false;
        let mut position = 0;
        while position < end {
            if remaining == 0 {
                return Err(ObservationError::WorkBudget);
            }
            remaining -= 1;
            let event = self.word[position];
            if let Birth::Event(birth) = endpoint.birth {
                born |= birth == event;
            }
            consumed |= id.consumed(self.tables.events[event]);
            position += 1;
        }
        Ok((
            EndpointState {
                subject: endpoint.subject,
                active: born && !consumed,
            },
            remaining,
        ))
    }

    fn available(
        self,
        end: usize,
        opportunity: Opportunity,
        remaining: usize,
    ) -> Result<(bool, usize), ObservationError> {
        match opportunity {
            Opportunity::Pair { output, input } => {
                let (output, remaining) =
                    self.endpoint(end, EndpointId::Output(output), remaining)?;
                let (input, remaining) = self.endpoint(end, EndpointId::Input(input), remaining)?;
                Ok((
                    output.active && input.active && output.subject == input.subject,
                    remaining,
                ))
            }
            Opportunity::OutputSite { output } => {
                let (output, mut remaining) =
                    self.endpoint(end, EndpointId::Output(output), remaining)?;
                let mut available = false;
                let mut input = 0;
                while input < self.tables.inputs.len() {
                    let (partner, rest) =
                        self.endpoint(end, EndpointId::Input(input), remaining)?;
                    remaining = rest;
                    available |=
                        output.active && partner.active && output.subject == partner.subject;
                    input += 1;
                }
                Ok((available, remaining))
            }
            Opportunity::InputSite { input } => {
                let (input, mut remaining) =
                    self.endpoint(end, EndpointId::Input(input), remaining)?;
                let mut available = false;
                let mut output = 0;
                while output < self.tables.outputs.len() {
                    let (partner, rest) =
                        self.endpoint(end, EndpointId::Output(output), remaining)?;
                    remaining = rest;
                    available |= input.active && partner.active && input.subject == partner.subject;
                    output += 1;
                }
                Ok((available, remaining))
            }
        }
    }

    fn consumed(opportunity: Opportunity, selection: Selection) -> bool {
        match selection {
            Selection::Silent => false,
            Selection::Pair { output, input } => match opportunity {
                Opportunity::Pair {
                    output: o,
                    input: i,
                } => o == output && i == input,
                Opportunity::OutputSite { output: o } => o == output,
                Opportunity::InputSite { input: i } => i == input,
            },
        }
    }

    fn record(
        self,
        boundary: Boundary,
        opportunity: Opportunity,
        remaining: usize,
    ) -> Result<(Option<Fact>, usize), ObservationError> {
        if remaining == 0 {
            return Err(ObservationError::WorkBudget);
        }
        let remaining = remaining - 1;
        match boundary {
            Boundary::Seed => {
                let (available, remaining) = self.available(0, opportunity, remaining)?;
                Ok((Fact::initial(opportunity, available), remaining))
            }
            Boundary::Event { position } => {
                let (before, remaining) = self.available(position, opportunity, remaining)?;
                let (after, remaining) = self.available(position + 1, opportunity, remaining)?;
                let event = self.word[position];
                let consumed = Self::consumed(opportunity, self.tables.events[event]);
                Ok((
                    Fact::between(opportunity, event, before, after, consumed),
                    remaining,
                ))
            }
        }
    }

    fn append(
        self,
        boundary: Boundary,
        opportunity: Opportunity,
        storage: &mut [Fact],
        used: usize,
        remaining: usize,
    ) -> Result<(usize, usize), ObservationError> {
        let (fact, remaining) = self.record(boundary, opportunity, remaining)?;
        match fact {
            None => Ok((used, remaining)),
            Some(fact) => {
                if used == storage.len() {
                    return Err(ObservationError::OutputCapacity);
                }
                storage[used] = fact;
                Ok((used + 1, remaining))
            }
        }
    }

    fn pairs(
        self,
        boundary: Boundary,
        output: usize,
        storage: &mut [Fact],
        mut used: usize,
        mut remaining: usize,
    ) -> Result<(usize, usize), ObservationError> {
        let mut input = 0;
        while input < self.tables.inputs.len() {
            (used, remaining) = self.append(
                boundary,
                Opportunity::Pair { output, input },
                storage,
                used,
                remaining,
            )?;
            input += 1;
        }
        Ok((used, remaining))
    }

    fn all_pairs(
        self,
        boundary: Boundary,
        storage: &mut [Fact],
        mut used: usize,
        mut remaining: usize,
    ) -> Result<(usize, usize), ObservationError> {
        let mut output = 0;
        while output < self.tables.outputs.len() {
            if remaining == 0 {
                return Err(ObservationError::WorkBudget);
            }
            remaining -= 1;
            (used, remaining) = self.pairs(boundary, output, storage, used, remaining)?;
            output += 1;
        }
        Ok((used, remaining))
    }

    fn output_sites(
        self,
        boundary: Boundary,
        storage: &mut [Fact],
        mut used: usize,
        mut remaining: usize,
    ) -> Result<(usize, usize), ObservationError> {
        let mut output = 0;
        while output < self.tables.outputs.len() {
            (used, remaining) = self.append(
                boundary,
                Opportunity::OutputSite { output },
                storage,
                used,
                remaining,
            )?;
            output += 1;
        }
        Ok((used, remaining))
    }

    fn input_sites(
        self,
        boundary: Boundary,
        storage: &mut [Fact],
        mut used: usize,
        mut remaining: usize,
    ) -> Result<(usize, usize), ObservationError> {
        let mut input = 0;
        while input < self.tables.inputs.len() {
            (used, remaining) = self.append(
                boundary,
                Opportunity::InputSite { input },
                storage,
                used,
                remaining,
            )?;
            input += 1;
        }
        Ok((used, remaining))
    }

    fn boundary(
        self,
        boundary: Boundary,
        storage: &mut [Fact],
        used: usize,
        remaining: usize,
    ) -> Result<(usize, usize), ObservationError> {
        if remaining == 0 {
            return Err(ObservationError::WorkBudget);
        }
        let (used, remaining) = self.all_pairs(boundary, storage, used, remaining - 1)?;
        let (used, remaining) = self.output_sites(boundary, storage, used, remaining)?;
        self.input_sites(boundary, storage, used, remaining)
    }
}

// The facade supplies a complete replay from this configuration.
pub(super) fn produce(
    configuration: Configuration<'_>,
    word: &[usize],
    storage: &mut [Fact],
    remaining: usize,
) -> Result<(usize, usize), ObservationError> {
    let observer = Observer {
        tables: configuration.tables(),
        word,
    };
    let (mut used, mut remaining) = observer.boundary(Boundary::Seed, storage, 0, remaining)?;
    let mut position = 0;
    while position < word.len() {
        (used, remaining) =
            observer.boundary(Boundary::Event { position }, storage, used, remaining)?;
        position += 1;
    }
    Ok((used, remaining))
}
