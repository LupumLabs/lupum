//! Exhaustive finite dependent rows with atomic typed preflight refusals.
#[cfg_attr(minerva_occurrence_shared, charon::rename("OccSharedInput"))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Input {
    Zero,
    One,
    Two,
}
#[cfg_attr(minerva_occurrence_shared, charon::rename("OccSharedTrit"))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Trit {
    Zero,
    One,
    Two,
}
#[cfg_attr(minerva_occurrence_shared, charon::rename("OccSharedPayload"))]
/// The variant retains the witness and determines its payload type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Payload {
    Zero,
    One(bool),
    Two(Trit),
}

impl Payload {
    fn next(self) -> Option<Self> {
        match self {
            Self::Zero | Self::Two(Trit::Two) => None,
            Self::One(false) => Some(Self::One(true)),
            Self::One(true) => Some(Self::Two(Trit::Zero)),
            Self::Two(Trit::Zero) => Some(Self::Two(Trit::One)),
            Self::Two(Trit::One) => Some(Self::Two(Trit::Two)),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    Capacity,
    Work,
}

#[derive(Debug)]
pub struct Collection {
    input: Input,
    values: Vec<Payload>,
}

impl Collection {
    pub fn input(&self) -> Input {
        self.input
    }

    pub fn values(&self) -> &[Payload] {
        &self.values
    }
}

/// Capacity precedes work refusal; either refusal preserves the allowance.
/// Work counts returned payloads, not allocator or machine instructions.
pub fn collect(
    input: Input,
    capacity: usize,
    remaining: &mut usize,
) -> Result<Collection, Refusal> {
    let (required, first) = match input {
        Input::Zero => (1, Payload::Zero),
        Input::One | Input::Two => (5, Payload::One(false)),
    };
    if capacity < required {
        return Err(Refusal::Capacity);
    }
    if *remaining < required {
        return Err(Refusal::Work);
    }
    *remaining -= required;
    let mut values = Vec::new();
    let mut cursor = Some(first);
    while let Some(value) = cursor {
        values.push(value);
        cursor = value.next();
    }
    Ok(Collection { input, values })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_rows_and_retained_input() {
        for input in [Input::Zero, Input::One, Input::Two] {
            let expected = match input {
                Input::Zero => vec![Payload::Zero],
                Input::One | Input::Two => vec![
                    Payload::One(false),
                    Payload::One(true),
                    Payload::Two(Trit::Zero),
                    Payload::Two(Trit::One),
                    Payload::Two(Trit::Two),
                ],
            };
            let mut work = expected.len() + 2;
            let result = collect(input, expected.len(), &mut work).unwrap();
            assert_eq!(result.input(), input);
            assert_eq!(result.values(), expected);
            assert_eq!(work, 2);
        }
    }

    #[test]
    fn preflight_boundaries_and_precedence() {
        for input in [Input::Zero, Input::One, Input::Two] {
            let required = if input == Input::Zero { 1 } else { 5 };
            for capacity in 0..=6 {
                for allowance in 0..=6 {
                    let mut work = allowance;
                    match collect(input, capacity, &mut work) {
                        Err(reason) => {
                            assert_eq!(work, allowance);
                            assert_eq!(
                                reason,
                                if capacity < required {
                                    Refusal::Capacity
                                } else {
                                    assert!(allowance < required);
                                    Refusal::Work
                                }
                            );
                        }
                        Ok(result) => {
                            assert!(capacity >= required && allowance >= required);
                            assert_eq!(result.values().len(), required);
                            assert_eq!(work, allowance - required);
                        }
                    }
                }
            }
        }
    }
}
