//! Proof-local admission and complete execution of pure-guard collection trees.

#![allow(dead_code)]

#[path = "collection.rs"]
pub mod collection;
#[path = "../../../vav/src/boolean/core.rs"]
pub mod core;

pub enum Source {
    Collect(collection::Input),
    Branch(core::Term, Box<Source>, Box<Source>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AdmissionError {
    Work,
    Depth,
    Parameter,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Admission(AdmissionError),
    Collection(collection::Refusal),
}

/// The immutable source and captures stay borrowed together after admission.
pub struct Program<'a> {
    source: &'a Source,
    captures: &'a [bool],
}

pub(crate) fn enter(depth: usize, remaining: &mut usize) -> Result<usize, AdmissionError> {
    if depth == 0 {
        return Err(AdmissionError::Depth);
    }
    if *remaining == 0 {
        return Err(AdmissionError::Work);
    }
    *remaining -= 1;
    Ok(depth - 1)
}

pub(crate) fn guard(
    term: &core::Term,
    captures: usize,
    depth: usize,
    remaining: &mut usize,
) -> Result<(), AdmissionError> {
    let next = enter(depth, remaining)?;
    match term {
        core::Term::Literal(_) => Ok(()),
        core::Term::Parameter(index) => {
            if *index == 0 || *index - 1 < captures {
                Ok(())
            } else {
                Err(AdmissionError::Parameter)
            }
        }
        core::Term::Choose(c, y, n) => {
            guard(c, captures, next, remaining)?;
            guard(y, captures, next, remaining)?;
            guard(n, captures, next, remaining)
        }
    }
}

fn validate(
    source: &Source,
    captures: usize,
    depth: usize,
    remaining: &mut usize,
) -> Result<(), AdmissionError> {
    let next = enter(depth, remaining)?;
    match source {
        Source::Collect(_) => Ok(()),
        Source::Branch(c, y, n) => {
            guard(c, captures, next, remaining)?;
            validate(y, captures, next, remaining)?;
            validate(n, captures, next, remaining)
        }
    }
}

fn execute(
    source: &Source,
    head: bool,
    captures: &[bool],
    capacity: usize,
    remaining: &mut usize,
) -> Result<collection::Collection, collection::Refusal> {
    match source {
        Source::Collect(input) => collection::collect(*input, capacity, remaining),
        Source::Branch(c, y, n) => {
            if core::evaluate(c, head, captures) {
                execute(y, head, captures, capacity, remaining)
            } else {
                execute(n, head, captures, capacity, remaining)
            }
        }
    }
}

impl<'a> Program<'a> {
    /// Validation visits every guard and branch; work counts visited nodes.
    pub fn new(
        source: &'a Source,
        captures: &'a [bool],
        remaining: &mut usize,
    ) -> Result<Self, AdmissionError> {
        validate(source, captures.len(), 32, remaining)?;
        Ok(Self { source, captures })
    }

    pub fn run(
        &self,
        head: bool,
        capacity: usize,
        remaining: &mut usize,
    ) -> Result<collection::Collection, collection::Refusal> {
        execute(self.source, head, self.captures, capacity, remaining)
    }
}

/// Admission refusal cannot consume collection work or invoke a collection call.
pub fn run(
    source: &Source,
    head: bool,
    captures: &[bool],
    capacity: usize,
    validation_work: &mut usize,
    collection_work: &mut usize,
) -> Result<collection::Collection, Error> {
    let program = match Program::new(source, captures, validation_work) {
        Ok(program) => program,
        Err(error) => return Err(Error::Admission(error)),
    };
    match program.run(head, capacity, collection_work) {
        Ok(result) => Ok(result),
        Err(error) => Err(Error::Collection(error)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn choice(guard: core::Term) -> Source {
        Source::Branch(
            guard,
            Box::new(Source::Collect(collection::Input::One)),
            Box::new(Source::Collect(collection::Input::Two)),
        )
    }

    #[test]
    fn complete_caller_selects_and_retains_the_actual_input() {
        let source = choice(core::Term::Parameter(1));
        for captured in [false, true] {
            let mut validation = 4;
            let mut work = 6;
            let result = run(
                &source,
                !captured,
                &[captured],
                5,
                &mut validation,
                &mut work,
            )
            .unwrap();
            assert_eq!(
                result.input(),
                if captured {
                    collection::Input::One
                } else {
                    collection::Input::Two
                }
            );
            assert_eq!(result.values().len(), 5);
            assert_eq!((validation, work), (0, 1));
        }
    }

    #[test]
    fn admission_checks_unselected_branches_without_running_effects() {
        let source = Source::Branch(
            core::Term::Literal(true),
            Box::new(Source::Collect(collection::Input::Zero)),
            Box::new(choice(core::Term::Parameter(1))),
        );
        let mut validation = 20;
        let mut work = 6;
        assert_eq!(
            run(&source, true, &[], 5, &mut validation, &mut work).err(),
            Some(Error::Admission(AdmissionError::Parameter))
        );
        assert_eq!(work, 6);
        assert_eq!(validation, 15);
    }

    #[test]
    fn work_and_collection_refusals_have_separate_states() {
        let source = choice(core::Term::Parameter(0));
        for budget in 0..4 {
            let mut validation = budget;
            let mut work = 6;
            assert_eq!(
                run(&source, true, &[], 5, &mut validation, &mut work).err(),
                Some(Error::Admission(AdmissionError::Work))
            );
            assert_eq!((validation, work), (0, 6));
        }
        for (capacity, work, expected) in [
            (4, 0, collection::Refusal::Capacity),
            (5, 4, collection::Refusal::Work),
        ] {
            let mut validation = 4;
            let mut remaining = work;
            assert_eq!(
                run(
                    &source,
                    true,
                    &[],
                    capacity,
                    &mut validation,
                    &mut remaining
                )
                .err(),
                Some(Error::Collection(expected))
            );
            assert_eq!((validation, remaining), (0, work));
        }
    }

    #[test]
    fn depth_bound_precedes_work_and_extreme_indices_are_safe() {
        let mut source = Source::Collect(collection::Input::Zero);
        for _ in 0..32 {
            source = Source::Branch(
                core::Term::Literal(true),
                Box::new(source),
                Box::new(Source::Collect(collection::Input::Zero)),
            );
        }
        let mut validation = 1000;
        assert!(matches!(
            Program::new(&source, &[], &mut validation),
            Err(AdmissionError::Depth)
        ));
        assert_eq!(enter(0, &mut 0), Err(AdmissionError::Depth));
        let mut validation = 10;
        assert!(matches!(
            Program::new(
                &choice(core::Term::Parameter(usize::MAX)),
                &[],
                &mut validation
            ),
            Err(AdmissionError::Parameter)
        ));
    }
}
