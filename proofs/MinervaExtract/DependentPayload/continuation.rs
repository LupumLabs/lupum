//! A selected collected witness determines the next payload family.

use super::collection::{self, Collection, Input, Payload, Refusal, Trit};
#[cfg_attr(minerva_occurrence_shared, charon::rename("OccSharedQuart"))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Quart {
    Zero,
    One,
    Two,
    Three,
}
#[cfg_attr(minerva_occurrence_shared, charon::rename("OccSharedAdvanced"))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Advanced {
    Zero(bool),
    One(Trit),
    Two(Quart),
}

/// An owned collection and a row selected from that exact collection.
#[derive(Debug)]
pub struct Selection {
    collected: Collection,
    selected: Payload,
}

#[derive(Debug)]
pub struct Completion {
    collected: Collection,
    selected: Payload,
    advanced: Advanced,
}

#[derive(Debug)]
pub enum Error {
    Collection(Refusal),
    Selection {
        collected: Collection,
        index: usize,
    },
    Tail {
        collected: Collection,
        selected: Payload,
    },
}

/// One logical work unit; refusal preserves the allowance.
pub fn advance(selected: Payload, remaining: &mut usize) -> Result<Advanced, ()> {
    if *remaining == 0 {
        return Err(());
    }
    *remaining -= 1;
    Ok(match selected {
        Payload::Zero => Advanced::Zero(true),
        Payload::One(false) => Advanced::One(Trit::One),
        Payload::One(true) => Advanced::One(Trit::Two),
        Payload::Two(Trit::Zero) => Advanced::Two(Quart::One),
        Payload::Two(Trit::One) => Advanced::Two(Quart::Two),
        Payload::Two(Trit::Two) => Advanced::Two(Quart::Three),
    })
}

impl Completion {
    pub fn collection(&self) -> &Collection {
        &self.collected
    }

    pub fn selected(&self) -> Payload {
        self.selected
    }

    pub fn advanced(&self) -> Advanced {
        self.advanced
    }
}

/// Selection is ordered lookup, not an effectful choice or traversal of every row.
pub fn select(collected: Collection, index: usize) -> Result<Selection, Error> {
    let selected = match collected.values().get(index) {
        Some(value) => *value,
        None => return Err(Error::Selection { collected, index }),
    };
    Ok(Selection {
        collected,
        selected,
    })
}

impl Selection {
    pub fn collection(&self) -> &Collection {
        &self.collected
    }

    pub fn selected(&self) -> Payload {
        self.selected
    }

    /// Refusal returns the complete selected prefix; collection work stays committed.
    pub fn finish(self, remaining: &mut usize) -> Result<Completion, Error> {
        match advance(self.selected, remaining) {
            Ok(advanced) => Ok(Completion {
                collected: self.collected,
                selected: self.selected,
                advanced,
            }),
            Err(()) => Err(Error::Tail {
                collected: self.collected,
                selected: self.selected,
            }),
        }
    }
}

pub fn collect(input: Input, capacity: usize, remaining: &mut usize) -> Result<Collection, Error> {
    match collection::collect(input, capacity, remaining) {
        Ok(collected) => Ok(collected),
        Err(error) => Err(Error::Collection(error)),
    }
}

pub fn run(
    input: Input,
    capacity: usize,
    index: usize,
    remaining: &mut usize,
) -> Result<Completion, Error> {
    let collected = match collect(input, capacity, remaining) {
        Ok(collected) => collected,
        Err(error) => return Err(error),
    };
    let selected = match select(collected, index) {
        Ok(selected) => selected,
        Err(error) => return Err(error),
    };
    selected.finish(remaining)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_selected_fibre_and_tail_refusal() {
        let cases = [
            (Input::Zero, 0, Payload::Zero, Advanced::Zero(true)),
            (Input::One, 0, Payload::One(false), Advanced::One(Trit::One)),
            (Input::One, 1, Payload::One(true), Advanced::One(Trit::Two)),
            (
                Input::Two,
                2,
                Payload::Two(Trit::Zero),
                Advanced::Two(Quart::One),
            ),
            (
                Input::Two,
                3,
                Payload::Two(Trit::One),
                Advanced::Two(Quart::Two),
            ),
            (
                Input::Two,
                4,
                Payload::Two(Trit::Two),
                Advanced::Two(Quart::Three),
            ),
        ];
        for (input, index, selected, advanced) in cases {
            let required = if input == Input::Zero { 1 } else { 5 };
            let mut work = required + 3;
            let result = run(input, required, index, &mut work).unwrap();
            assert_eq!(result.collection().input(), input);
            assert_eq!(result.collection().values()[index], selected);
            assert_eq!(result.selected(), selected);
            assert_eq!(result.advanced(), advanced);
            assert_eq!(work, 2);

            let mut work = required;
            match run(input, required, index, &mut work) {
                Err(Error::Tail {
                    collected,
                    selected: actual,
                }) => {
                    assert_eq!(collected.input(), input);
                    assert_eq!(collected.values()[index], actual);
                    assert_eq!(actual, selected);
                }
                other => panic!("expected retained tail refusal, got {other:?}"),
            }
            assert_eq!(work, 0);
        }
    }

    #[test]
    fn chronological_refusals_preserve_committed_work() {
        let mut work = 0;
        assert!(matches!(
            run(Input::One, 0, usize::MAX, &mut work),
            Err(Error::Collection(Refusal::Capacity))
        ));
        assert_eq!(work, 0);
        assert!(matches!(
            run(Input::One, 5, usize::MAX, &mut work),
            Err(Error::Collection(Refusal::Work))
        ));
        assert_eq!(work, 0);
        work = 8;
        match run(Input::One, 5, usize::MAX, &mut work) {
            Err(Error::Selection { collected, index }) => {
                assert_eq!(index, usize::MAX);
                assert_eq!(collected.values().len(), 5);
                assert_eq!(collected.input(), Input::One);
            }
            other => panic!("expected retained selection refusal, got {other:?}"),
        }
        assert_eq!(work, 3);
    }
}
