//! Bounded admission and owned execution of retained sequential commands.

#![allow(dead_code)]
#![cfg_attr(minerva_verify, feature(register_tool))]
#![cfg_attr(minerva_verify, register_tool(charon))]

pub mod dispatcher;
pub use dispatcher::{collection, core};
pub mod continuation;
pub mod substitution;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage {
    Start,
    Collected,
    Selected,
    Advanced,
}

/// Unchecked syntax. Admission checks every branch before executing any effect.
pub enum Source {
    Identity,
    Collect(collection::Input, usize),
    Select(usize),
    Advance,
    Sequence(Box<Source>, Box<Source>),
    Branch(core::Term, Box<Source>, Box<Source>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AdmissionError {
    Validation(dispatcher::AdmissionError),
    Transition { expected: Stage, actual: Stage },
    Branches { left: Stage, right: Stage },
    Output(Stage),
}

#[derive(Debug)]
pub enum ExecutionError {
    Effect(continuation::Error),
    Stage { expected: Stage, actual: Stage },
}

#[derive(Debug)]
pub enum Error {
    Admission(AdmissionError),
    Execution(ExecutionError),
}

/// Admission binds the immutable operands and a Start-to-Advanced derivation.
pub struct Program<'a> {
    source: &'a Source,
    captures: &'a [bool],
}

enum History {
    Start,
    Collected(collection::Collection),
    Selected(continuation::Selection),
    Advanced(continuation::Completion),
}

impl History {
    fn stage(&self) -> Stage {
        match self {
            Self::Start => Stage::Start,
            Self::Collected(_) => Stage::Collected,
            Self::Selected(_) => Stage::Selected,
            Self::Advanced(_) => Stage::Advanced,
        }
    }
}

fn enter(depth: usize, remaining: &mut usize) -> Result<usize, AdmissionError> {
    match dispatcher::enter(depth, remaining) {
        Ok(next) => Ok(next),
        Err(error) => Err(AdmissionError::Validation(error)),
    }
}

fn guard(
    term: &core::Term,
    captures: usize,
    depth: usize,
    remaining: &mut usize,
) -> Result<(), AdmissionError> {
    match dispatcher::guard(term, captures, depth, remaining) {
        Ok(()) => Ok(()),
        Err(error) => Err(AdmissionError::Validation(error)),
    }
}

fn transition(actual: Stage, expected: Stage, output: Stage) -> Result<Stage, AdmissionError> {
    if actual == expected {
        Ok(output)
    } else {
        Err(AdmissionError::Transition { expected, actual })
    }
}

fn validate(
    source: &Source,
    input: Stage,
    captures: usize,
    depth: usize,
    remaining: &mut usize,
) -> Result<Stage, AdmissionError> {
    let next = enter(depth, remaining)?;
    match source {
        Source::Identity => Ok(input),
        Source::Collect(_, _) => transition(input, Stage::Start, Stage::Collected),
        Source::Select(_) => transition(input, Stage::Collected, Stage::Selected),
        Source::Advance => transition(input, Stage::Selected, Stage::Advanced),
        Source::Sequence(first, second) => {
            let middle = validate(first, input, captures, next, remaining)?;
            validate(second, middle, captures, next, remaining)
        }
        Source::Branch(c, y, n) => {
            guard(c, captures, next, remaining)?;
            let left = validate(y, input, captures, next, remaining)?;
            let right = validate(n, input, captures, next, remaining)?;
            if left == right {
                Ok(left)
            } else {
                Err(AdmissionError::Branches { left, right })
            }
        }
    }
}

fn execute(
    source: &Source,
    history: History,
    head: bool,
    captures: &[bool],
    remaining: &mut usize,
) -> Result<History, ExecutionError> {
    match source {
        Source::Identity => Ok(history),
        Source::Collect(input, capacity) => match history {
            History::Start => match continuation::collect(*input, *capacity, remaining) {
                Ok(collected) => Ok(History::Collected(collected)),
                Err(error) => Err(ExecutionError::Effect(error)),
            },
            other => Err(ExecutionError::Stage {
                expected: Stage::Start,
                actual: other.stage(),
            }),
        },
        Source::Select(index) => match history {
            History::Collected(collected) => match continuation::select(collected, *index) {
                Ok(selected) => Ok(History::Selected(selected)),
                Err(error) => Err(ExecutionError::Effect(error)),
            },
            other => Err(ExecutionError::Stage {
                expected: Stage::Collected,
                actual: other.stage(),
            }),
        },
        Source::Advance => match history {
            History::Selected(selected) => match selected.finish(remaining) {
                Ok(completed) => Ok(History::Advanced(completed)),
                Err(error) => Err(ExecutionError::Effect(error)),
            },
            other => Err(ExecutionError::Stage {
                expected: Stage::Selected,
                actual: other.stage(),
            }),
        },
        Source::Sequence(first, second) => {
            let middle = execute(first, history, head, captures, remaining)?;
            execute(second, middle, head, captures, remaining)
        }
        Source::Branch(c, y, n) => {
            if core::evaluate(c, head, captures) {
                execute(y, history, head, captures, remaining)
            } else {
                execute(n, history, head, captures, remaining)
            }
        }
    }
}

impl<'a> Program<'a> {
    pub fn new(
        source: &'a Source,
        captures: &'a [bool],
        remaining: &mut usize,
    ) -> Result<Self, AdmissionError> {
        let output = validate(source, Stage::Start, captures.len(), 32, remaining)?;
        if output == Stage::Advanced {
            Ok(Self { source, captures })
        } else {
            Err(AdmissionError::Output(output))
        }
    }

    pub fn run(
        &self,
        head: bool,
        remaining: &mut usize,
    ) -> Result<continuation::Completion, ExecutionError> {
        match execute(self.source, History::Start, head, self.captures, remaining)? {
            History::Advanced(completed) => Ok(completed),
            other => Err(ExecutionError::Stage {
                expected: Stage::Advanced,
                actual: other.stage(),
            }),
        }
    }
}

/// Refused admission preserves effect work; source allocation and drop are outside this call.
pub fn run(
    source: &Source,
    head: bool,
    captures: &[bool],
    validation_work: &mut usize,
    effect_work: &mut usize,
) -> Result<continuation::Completion, Error> {
    let program = match Program::new(source, captures, validation_work) {
        Ok(program) => program,
        Err(error) => return Err(Error::Admission(error)),
    };
    match program.run(head, effect_work) {
        Ok(result) => Ok(result),
        Err(error) => Err(Error::Execution(error)),
    }
}

fn next_index(advanced: continuation::Advanced) -> usize {
    match advanced {
        continuation::Advanced::Zero(false) => 0,
        continuation::Advanced::Zero(true) => 1,
        continuation::Advanced::One(trit) => match trit {
            collection::Trit::Zero => 0,
            collection::Trit::One => 1,
            collection::Trit::Two => 2,
        },
        continuation::Advanced::Two(quart) => match quart {
            continuation::Quart::Zero => 0,
            continuation::Quart::One => 1,
            continuation::Quart::Two => 2,
            continuation::Quart::Three => 3,
        },
    }
}

// Every selector gives a Start-to-Advanced source of height four. Parameter zero
// reads the head, so empty captures are valid; admission would consume eight units.
fn next_source(index: usize) -> Source {
    Source::Sequence(
        Box::new(Source::Collect(collection::Input::One, 5)),
        Box::new(Source::Sequence(
            Box::new(Source::Branch(
                core::Term::Parameter(0),
                Box::new(Source::Select(index)),
                Box::new(Source::Select(index)),
            )),
            Box::new(Source::Advance),
        )),
    )
}

impl Program<'_> {
    /// The returned advanced child determines a fresh, valid successor source.
    /// First refusal bypasses the successor; second refusal retains the first completion.
    /// Its six Box allocations and drop occur here, outside logical effect work;
    /// this allowance does not establish allocator or stack adequacy.
    #[cfg_attr(minerva_verify, charon::start_from)]
    pub fn run_pair(
        &self,
        head: bool,
        remaining: &mut usize,
    ) -> Result<
        (
            continuation::Completion,
            Result<continuation::Completion, ExecutionError>,
        ),
        ExecutionError,
    > {
        let first = self.run(head, remaining)?;
        let source = next_source(next_index(first.advanced()));
        // The fixed source above satisfies Program's staging and capture invariant.
        let successor = Program {
            source: &source,
            captures: &[],
        };
        let second = successor.run(false, remaining);
        Ok((first, second))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn seq(first: Source, second: Source) -> Source {
        Source::Sequence(Box::new(first), Box::new(second))
    }

    fn caller(input: collection::Input, capacity: usize, index: usize) -> Source {
        seq(
            seq(Source::Collect(input, capacity), Source::Select(index)),
            Source::Advance,
        )
    }

    #[test]
    fn selected_history_survives_sequencing_and_captured_branches() {
        let source = seq(
            Source::Collect(collection::Input::Two, 5),
            seq(
                Source::Branch(
                    core::Term::Parameter(1),
                    Box::new(Source::Select(0)),
                    Box::new(Source::Select(4)),
                ),
                Source::Advance,
            ),
        );
        for captured in [false, true] {
            let mut validation = 8;
            let mut work = 8;
            let result = run(&source, !captured, &[captured], &mut validation, &mut work).unwrap();
            assert_eq!(result.collection().input(), collection::Input::Two);
            assert_eq!(
                result.selected(),
                if captured {
                    collection::Payload::One(false)
                } else {
                    collection::Payload::Two(collection::Trit::Two)
                }
            );
            assert_eq!(
                result.advanced(),
                if captured {
                    continuation::Advanced::One(collection::Trit::One)
                } else {
                    continuation::Advanced::Two(continuation::Quart::Three)
                }
            );
            assert_eq!((validation, work), (0, 2));
        }
    }

    #[test]
    fn admission_checks_stage_and_unselected_branches_before_effects() {
        let cases = [
            (
                Source::Select(0),
                AdmissionError::Transition {
                    expected: Stage::Collected,
                    actual: Stage::Start,
                },
            ),
            (Source::Identity, AdmissionError::Output(Stage::Start)),
            (
                Source::Branch(
                    core::Term::Literal(true),
                    Box::new(Source::Identity),
                    Box::new(Source::Collect(collection::Input::Zero, 1)),
                ),
                AdmissionError::Branches {
                    left: Stage::Start,
                    right: Stage::Collected,
                },
            ),
            (
                Source::Branch(
                    core::Term::Literal(true),
                    Box::new(caller(collection::Input::Zero, 1, 0)),
                    Box::new(Source::Advance),
                ),
                AdmissionError::Transition {
                    expected: Stage::Selected,
                    actual: Stage::Start,
                },
            ),
        ];
        for (source, expected) in cases {
            let mut validation = 30;
            let mut work = 8;
            assert!(
                matches!(run(&source, true, &[], &mut validation, &mut work), Err(Error::Admission(actual)) if actual == expected)
            );
            assert_eq!(work, 8);
        }
    }

    #[test]
    fn refusal_preserves_the_exact_owned_prefix() {
        for (index, allowance) in [(usize::MAX, 8), (4, 5)] {
            let source = caller(collection::Input::Two, 5, index);
            let mut validation = 5;
            let mut work = allowance;
            match run(&source, false, &[], &mut validation, &mut work) {
                Err(Error::Execution(ExecutionError::Effect(continuation::Error::Selection {
                    collected,
                    index: actual,
                }))) => {
                    assert_eq!(index, usize::MAX);
                    assert_eq!(actual, index);
                    assert_eq!(collected.input(), collection::Input::Two);
                    assert_eq!(collected.values().len(), 5);
                }
                Err(Error::Execution(ExecutionError::Effect(continuation::Error::Tail {
                    collected,
                    selected,
                }))) => {
                    assert_eq!(index, 4);
                    assert_eq!(collected.values()[index], selected);
                }
                other => panic!("expected retained refusal: {other:?}"),
            }
            assert_eq!((validation, work), (0, allowance - 5));
        }
    }

    #[test]
    fn identities_change_admission_cost_but_not_execution() {
        let base = caller(collection::Input::Zero, 1, 0);
        let source = seq(Source::Identity, base);
        let mut validation = 7;
        let mut work = 2;
        let result = run(&source, true, &[], &mut validation, &mut work).unwrap();
        assert_eq!(result.advanced(), continuation::Advanced::Zero(true));
        assert_eq!((validation, work), (0, 0));
        let mut validation = 6;
        let mut work = 2;
        assert!(matches!(
            run(&source, true, &[], &mut validation, &mut work),
            Err(Error::Admission(AdmissionError::Validation(
                dispatcher::AdmissionError::Work
            )))
        ));
        assert_eq!(work, 2);
    }

    #[test]
    fn depth_and_parameter_refusals_preserve_effect_work() {
        let mut source = caller(collection::Input::Zero, 1, 0);
        for _ in 0..32 {
            source = seq(Source::Identity, source);
        }
        let mut validation = 500;
        let mut work = 8;
        assert!(matches!(
            run(&source, true, &[], &mut validation, &mut work),
            Err(Error::Admission(AdmissionError::Validation(
                dispatcher::AdmissionError::Depth
            )))
        ));
        assert_eq!(work, 8);
        let source = Source::Branch(
            core::Term::Parameter(usize::MAX),
            Box::new(caller(collection::Input::Zero, 1, 0)),
            Box::new(caller(collection::Input::Zero, 1, 0)),
        );
        let mut validation = 20;
        assert!(matches!(
            run(&source, true, &[], &mut validation, &mut work),
            Err(Error::Admission(AdmissionError::Validation(
                dispatcher::AdmissionError::Parameter
            )))
        ));
        assert_eq!((validation, work), (18, 8));
    }

    fn paired_source() -> Source {
        seq(
            Source::Collect(collection::Input::One, 5),
            seq(
                Source::Branch(
                    core::Term::Parameter(0),
                    Box::new(Source::Select(0)),
                    Box::new(Source::Select(1)),
                ),
                Source::Advance,
            ),
        )
    }

    fn assert_one_collection(collected: &collection::Collection) {
        assert_eq!(collected.input(), collection::Input::One);
        assert_eq!(
            collected.values(),
            [
                collection::Payload::One(false),
                collection::Payload::One(true),
                collection::Payload::Two(collection::Trit::Zero),
                collection::Payload::Two(collection::Trit::One),
                collection::Payload::Two(collection::Trit::Two),
            ]
        );
    }

    fn assert_one_completion(
        completed: &continuation::Completion,
        selected: collection::Payload,
        advanced: continuation::Advanced,
    ) {
        assert_one_collection(completed.collection());
        assert_eq!(completed.selected(), selected);
        assert_eq!(completed.advanced(), advanced);
    }

    #[test]
    fn pair_retains_full_completions_and_exact_allowance_handoff() {
        let source = paired_source();
        let mut validation = 8;
        let program = Program::new(&source, &[], &mut validation).unwrap();
        assert_eq!(validation, 0);

        let mut separate_work = 14;
        let first = program.run(true, &mut separate_work).unwrap();
        assert_eq!(separate_work, 8);
        assert_one_completion(
            &first,
            collection::Payload::One(false),
            continuation::Advanced::One(collection::Trit::One),
        );
        let source = next_source(next_index(first.advanced()));
        let mut validation = 8;
        let successor = Program::new(&source, &[], &mut validation).unwrap();
        assert_eq!(validation, 0);
        let second = successor.run(false, &mut separate_work).unwrap();
        assert_eq!(separate_work, 2);
        assert_one_completion(
            &second,
            collection::Payload::One(true),
            continuation::Advanced::One(collection::Trit::Two),
        );

        let mut work = 14;
        let (first, second) = program.run_pair(true, &mut work).unwrap();
        assert_one_completion(
            &first,
            collection::Payload::One(false),
            continuation::Advanced::One(collection::Trit::One),
        );
        assert_one_completion(
            &second.unwrap(),
            collection::Payload::One(true),
            continuation::Advanced::One(collection::Trit::Two),
        );
        assert_eq!(work, separate_work);
    }

    #[test]
    fn advanced_child_drives_second_selection_and_descriptor_crossing() {
        let source = paired_source();
        let mut validation = 8;
        let program = Program::new(&source, &[], &mut validation).unwrap();
        for head in [true, false] {
            let mut work = 14;
            let (first, second) = program.run_pair(head, &mut work).unwrap();
            let second = second.unwrap();
            assert_one_completion(
                &first,
                collection::Payload::One(!head),
                continuation::Advanced::One(if head {
                    collection::Trit::One
                } else {
                    collection::Trit::Two
                }),
            );
            assert_eq!(
                second.selected(),
                first.collection().values()[next_index(first.advanced())]
            );
            assert_one_completion(
                &second,
                if head {
                    collection::Payload::One(true)
                } else {
                    collection::Payload::Two(collection::Trit::Zero)
                },
                if head {
                    continuation::Advanced::One(collection::Trit::Two)
                } else {
                    continuation::Advanced::Two(continuation::Quart::One)
                },
            );
            assert_eq!(work, 2);
        }
    }

    #[test]
    fn first_normal_refusal_bypasses_second() {
        let source = caller(collection::Input::One, 0, 0);
        let mut validation = 5;
        let program = Program::new(&source, &[], &mut validation).unwrap();
        assert_eq!(validation, 0);
        let mut work = 14;
        assert!(matches!(
            program.run_pair(false, &mut work),
            Err(ExecutionError::Effect(continuation::Error::Collection(
                collection::Refusal::Capacity
            )))
        ));
        assert_eq!(work, 14);
    }

    #[test]
    fn second_collection_refusal_retains_first() {
        let source = paired_source();
        let mut validation = 8;
        let program = Program::new(&source, &[], &mut validation).unwrap();
        let mut work = 8;
        let (first, second) = program.run_pair(true, &mut work).unwrap();
        assert_one_completion(
            &first,
            collection::Payload::One(false),
            continuation::Advanced::One(collection::Trit::One),
        );
        assert!(matches!(
            second,
            Err(ExecutionError::Effect(continuation::Error::Collection(
                collection::Refusal::Work
            )))
        ));
        assert_eq!(work, 2);
    }

    #[test]
    fn second_tail_refusal_retains_first_and_selected_prefix() {
        let source = paired_source();
        let mut validation = 8;
        let program = Program::new(&source, &[], &mut validation).unwrap();
        let mut work = 11;
        let (first, second) = program.run_pair(true, &mut work).unwrap();
        assert_one_completion(
            &first,
            collection::Payload::One(false),
            continuation::Advanced::One(collection::Trit::One),
        );
        match second {
            Err(ExecutionError::Effect(continuation::Error::Tail {
                collected,
                selected,
            })) => {
                assert_one_collection(&collected);
                assert_eq!(selected, collection::Payload::One(true));
                assert_eq!(selected, collected.values()[next_index(first.advanced())]);
            }
            other => panic!("expected retained second tail refusal: {other:?}"),
        }
        assert_eq!(work, 0);
    }

    #[test]
    fn advanced_child_index_is_total_and_bounded() {
        for (advanced, expected) in [
            (continuation::Advanced::Zero(false), 0),
            (continuation::Advanced::Zero(true), 1),
            (continuation::Advanced::One(collection::Trit::Zero), 0),
            (continuation::Advanced::One(collection::Trit::One), 1),
            (continuation::Advanced::One(collection::Trit::Two), 2),
            (continuation::Advanced::Two(continuation::Quart::Zero), 0),
            (continuation::Advanced::Two(continuation::Quart::One), 1),
            (continuation::Advanced::Two(continuation::Quart::Two), 2),
            (continuation::Advanced::Two(continuation::Quart::Three), 3),
        ] {
            assert_eq!(next_index(advanced), expected);
            assert!(next_index(advanced) < 4);
        }
    }

    #[test]
    fn successor_source_is_admitted_at_exact_validation_cost() {
        for index in [0, 1, 2, 3, usize::MAX] {
            let source = next_source(index);
            let mut validation = 8;
            let _ = Program::new(&source, &[], &mut validation).unwrap();
            assert_eq!(validation, 0);
            let mut validation = 7;
            assert!(matches!(
                Program::new(&source, &[], &mut validation),
                Err(AdmissionError::Validation(dispatcher::AdmissionError::Work))
            ));
            assert_eq!(validation, 0);
        }
    }
}
