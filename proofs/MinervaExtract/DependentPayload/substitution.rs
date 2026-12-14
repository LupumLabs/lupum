//! Bounded copying substitution on an admitted sequential source.

use super::{Program, Source, core, dispatcher};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    ReplacementCount,
    Replacement {
        index: usize,
        error: dispatcher::AdmissionError,
    },
    Build(dispatcher::AdmissionError),
}

fn enter(depth: usize, remaining: &mut usize) -> Result<usize, Error> {
    match dispatcher::enter(depth, remaining) {
        Ok(next) => Ok(next),
        Err(error) => Err(Error::Build(error)),
    }
}

fn copy_term(term: &core::Term, depth: usize, remaining: &mut usize) -> Result<core::Term, Error> {
    let next = enter(depth, remaining)?;
    match term {
        core::Term::Literal(value) => Ok(core::Term::Literal(*value)),
        core::Term::Parameter(index) => Ok(core::Term::Parameter(*index)),
        core::Term::Choose(c, y, n) => Ok(core::Term::Choose(
            Box::new(copy_term(c, next, remaining)?),
            Box::new(copy_term(y, next, remaining)?),
            Box::new(copy_term(n, next, remaining)?),
        )),
    }
}

fn term(
    source: &core::Term,
    replacements: &[core::Term],
    depth: usize,
    remaining: &mut usize,
) -> Result<core::Term, Error> {
    let next = enter(depth, remaining)?;
    match source {
        core::Term::Literal(value) => Ok(core::Term::Literal(*value)),
        core::Term::Parameter(index) => match replacements.get(*index) {
            Some(replacement) => copy_term(replacement, depth, remaining),
            None => Err(Error::Build(dispatcher::AdmissionError::Parameter)),
        },
        core::Term::Choose(c, y, n) => Ok(core::Term::Choose(
            Box::new(term(c, replacements, next, remaining)?),
            Box::new(term(y, replacements, next, remaining)?),
            Box::new(term(n, replacements, next, remaining)?),
        )),
    }
}

fn source(
    original: &Source,
    replacements: &[core::Term],
    depth: usize,
    remaining: &mut usize,
) -> Result<Source, Error> {
    let next = enter(depth, remaining)?;
    match original {
        Source::Identity => Ok(Source::Identity),
        Source::Collect(input, capacity) => Ok(Source::Collect(*input, *capacity)),
        Source::Select(index) => Ok(Source::Select(*index)),
        Source::Advance => Ok(Source::Advance),
        Source::Sequence(p, q) => Ok(Source::Sequence(
            Box::new(source(p, replacements, next, remaining)?),
            Box::new(source(q, replacements, next, remaining)?),
        )),
        Source::Branch(g, p, q) => Ok(Source::Branch(
            term(g, replacements, next, remaining)?,
            Box::new(source(p, replacements, next, remaining)?),
            Box::new(source(q, replacements, next, remaining)?),
        )),
    }
}

fn check_replacements(
    replacements: &[core::Term],
    target_captures: usize,
    remaining: &mut usize,
) -> Result<(), Error> {
    let mut index = 0;
    while index < replacements.len() {
        if let Err(error) = dispatcher::guard(&replacements[index], target_captures, 32, remaining)
        {
            return Err(Error::Replacement { index, error });
        }
        index += 1;
    }
    Ok(())
}

/// Substitutes every Boolean input, including the head at replacement zero.
///
/// Charges replacement validation, source visits, and copied replacement nodes.
/// Depth includes source and guard nodes; the target must be admitted separately.
/// Allocation failure retains the existing native allocator trust boundary.
pub fn build(
    program: &Program<'_>,
    replacements: &[core::Term],
    target_captures: usize,
    remaining: &mut usize,
) -> Result<Source, Error> {
    if replacements.is_empty() || replacements.len() - 1 != program.captures.len() {
        return Err(Error::ReplacementCount);
    }
    check_replacements(replacements, target_captures, remaining)?;
    source(program.source, replacements, 32, remaining)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{ExecutionError, collection, continuation};

    #[derive(Debug, PartialEq, Eq)]
    enum Observation {
        Success(
            collection::Input,
            Vec<collection::Payload>,
            collection::Payload,
            continuation::Advanced,
        ),
        Collection(collection::Refusal),
        Selection(collection::Input, Vec<collection::Payload>, usize),
        Tail(
            collection::Input,
            Vec<collection::Payload>,
            collection::Payload,
        ),
    }

    fn observe(result: Result<continuation::Completion, ExecutionError>) -> Observation {
        match result {
            Ok(done) => Observation::Success(
                done.collection().input(),
                done.collection().values().to_vec(),
                done.selected(),
                done.advanced(),
            ),
            Err(ExecutionError::Effect(continuation::Error::Collection(error))) => {
                Observation::Collection(error)
            }
            Err(ExecutionError::Effect(continuation::Error::Selection { collected, index })) => {
                Observation::Selection(collected.input(), collected.values().to_vec(), index)
            }
            Err(ExecutionError::Effect(continuation::Error::Tail {
                collected,
                selected,
            })) => Observation::Tail(collected.input(), collected.values().to_vec(), selected),
            Err(ExecutionError::Stage { .. }) => panic!("admitted source reached a stage fault"),
        }
    }

    fn caller(input: collection::Input, capacity: usize, index: usize) -> Source {
        Source::Sequence(
            Box::new(Source::Collect(input, capacity)),
            Box::new(Source::Sequence(
                Box::new(Source::Select(index)),
                Box::new(Source::Advance),
            )),
        )
    }

    fn branching(input: collection::Input, capacity: usize, index: usize) -> Source {
        Source::Branch(
            core::Term::Choose(
                Box::new(core::Term::Parameter(0)),
                Box::new(core::Term::Parameter(1)),
                Box::new(core::Term::Literal(false)),
            ),
            Box::new(caller(input, capacity, 0)),
            Box::new(caller(input, capacity, index)),
        )
    }

    fn replacements() -> [core::Term; 2] {
        [
            core::Term::Parameter(1),
            core::Term::Choose(
                Box::new(core::Term::Parameter(0)),
                Box::new(core::Term::Literal(false)),
                Box::new(core::Term::Literal(true)),
            ),
        ]
    }

    #[test]
    fn substitution_preserves_complete_outcomes_and_effect_work() {
        let replacements = replacements();
        for input in [
            collection::Input::Zero,
            collection::Input::One,
            collection::Input::Two,
        ] {
            for capacity in 0..=5 {
                for index in 0..=5 {
                    let source = branching(input, capacity, index);
                    for head in [false, true] {
                        for capture in [false, true] {
                            let old_head = core::evaluate(&replacements[0], head, &[capture]);
                            let old_captures = [core::evaluate(&replacements[1], head, &[capture])];
                            let mut source_validation = 15;
                            let original =
                                Program::new(&source, &old_captures, &mut source_validation)
                                    .unwrap();
                            let mut build_work = 25;
                            let target =
                                build(&original, &replacements, 1, &mut build_work).unwrap();
                            let target_captures = [capture];
                            let mut target_validation = 18;
                            let substituted =
                                Program::new(&target, &target_captures, &mut target_validation)
                                    .unwrap();
                            assert_eq!(
                                (source_validation, build_work, target_validation),
                                (0, 0, 0)
                            );
                            for budget in 0..=8 {
                                let (mut before, mut after) = (budget, budget);
                                assert_eq!(
                                    observe(original.run(old_head, &mut before)),
                                    observe(substituted.run(head, &mut after))
                                );
                                assert_eq!(before, after);
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn every_insufficient_build_allowance_stops_without_effects() {
        let source = branching(collection::Input::Two, 5, 4);
        let mut validation = 15;
        let program = Program::new(&source, &[false], &mut validation).unwrap();
        for initial in 0..25 {
            let mut remaining = initial;
            assert!(matches!(
                build(&program, &replacements(), 1, &mut remaining),
                Err(Error::Replacement {
                    error: dispatcher::AdmissionError::Work,
                    ..
                } | Error::Build(dispatcher::AdmissionError::Work))
            ));
            assert_eq!(remaining, 0);
            let mut effects = 8;
            assert!(program.run(false, &mut effects).is_ok());
            assert_eq!(effects, 2);
        }
    }

    #[test]
    fn replacement_count_and_scope_have_defined_precedence() {
        let source = caller(collection::Input::Zero, 1, 0);
        let mut validation = 5;
        let program = Program::new(&source, &[false], &mut validation).unwrap();
        let mut work = 10;
        assert!(matches!(
            build(&program, &[core::Term::Parameter(usize::MAX)], 0, &mut work),
            Err(Error::ReplacementCount)
        ));
        assert_eq!(work, 10);
        let replacements = [core::Term::Literal(true), core::Term::Parameter(1)];
        assert!(matches!(
            build(&program, &replacements, 0, &mut work),
            Err(Error::Replacement {
                index: 1,
                error: dispatcher::AdmissionError::Parameter
            })
        ));
        assert_eq!(work, 8);
    }

    #[test]
    fn target_depth_counts_the_insertion_context() {
        let mut replacement = core::Term::Literal(true);
        for _ in 0..31 {
            replacement = core::Term::Choose(
                Box::new(replacement),
                Box::new(core::Term::Literal(false)),
                Box::new(core::Term::Literal(true)),
            );
        }
        let source = Source::Branch(
            core::Term::Parameter(0),
            Box::new(caller(collection::Input::Zero, 1, 0)),
            Box::new(caller(collection::Input::Zero, 1, 0)),
        );
        let mut validation = 12;
        let program = Program::new(&source, &[], &mut validation).unwrap();
        let mut work = 1000;
        assert!(matches!(
            build(&program, &[replacement], 0, &mut work),
            Err(Error::Build(dispatcher::AdmissionError::Depth))
        ));
        assert!(work > 0);
    }
}
