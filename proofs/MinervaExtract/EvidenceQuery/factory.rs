//! Proof-local resumable children over an admitted immutable support index.
//!
//! Each request selects a finite evidence family. Preparation is a charged delay;
//! all phases perform constant-size work and retain the originating request.
//! Admission and schedule dispatch are outside the transition charge.

use super::{Origin, Predecessor, Presentation, Seed, Status};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Witness {
    Merged,
    Left,
    Empty,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Request {
    pub witness: Witness,
    pub preparation: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Evidence {
    Merged(Origin),
    Left,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Occurrence {
    pub producer: usize,
    pub evidence: Evidence,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Token {
    position: usize,
    witness: Witness,
}

impl Token {
    fn select(self, seed: Seed) -> Option<Evidence> {
        match self.witness {
            Witness::Merged => Some(Evidence::Merged(seed.origin())),
            Witness::Left => match seed {
                Seed::Left => Some(Evidence::Left),
                Seed::Right => None,
            },
            Witness::Empty => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Phase {
    Producer {
        cursor: usize,
    },
    Factory {
        token: Token,
        remaining: usize,
    },
    Child {
        token: Token,
        cursor: usize,
    },
    Insert {
        token: Token,
        cursor: usize,
        evidence: Evidence,
    },
    Retire {
        token: Token,
    },
    Complete,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct State {
    phase: Phase,
    used: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Action {
    Start,
    Prepare,
    Built,
    Scan,
    Insert,
    Exhausted,
    Retire,
    Complete,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Stop {
    Complete,
    OutputCapacity,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Report {
    pub status: Status,
    pub charged: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    OutputCapacity { charged: usize },
}

fn classify(state: State, capacity: usize) -> Option<Stop> {
    match state.phase {
        Phase::Complete => Some(Stop::Complete),
        Phase::Insert { .. } if state.used == capacity => Some(Stop::OutputCapacity),
        _ => None,
    }
}

fn advance(
    rows: &[Predecessor],
    requests: &[Request],
    output: &mut [Occurrence],
    mut state: State,
) -> (Action, State) {
    let action = match state.phase {
        Phase::Producer { cursor } => {
            if cursor == requests.len() {
                state.phase = Phase::Complete;
                Action::Complete
            } else {
                let request = requests[cursor];
                state.phase = Phase::Factory {
                    token: Token {
                        position: cursor,
                        witness: request.witness,
                    },
                    remaining: request.preparation,
                };
                Action::Start
            }
        }
        Phase::Factory { token, remaining } => {
            if remaining == 0 {
                state.phase = Phase::Child { token, cursor: 0 };
                Action::Built
            } else {
                state.phase = Phase::Factory {
                    token,
                    remaining: remaining - 1,
                };
                Action::Prepare
            }
        }
        Phase::Child { token, cursor } => {
            if cursor == rows.len() {
                state.phase = Phase::Retire { token };
                Action::Exhausted
            } else {
                state.phase = match token.select(rows[cursor].seed) {
                    Some(evidence) => Phase::Insert {
                        token,
                        cursor,
                        evidence,
                    },
                    None => Phase::Child {
                        token,
                        cursor: cursor + 1,
                    },
                };
                Action::Scan
            }
        }
        Phase::Insert {
            token,
            cursor,
            evidence,
        } => {
            output[state.used] = Occurrence {
                producer: token.position,
                evidence,
            };
            state.used += 1;
            state.phase = Phase::Child {
                token,
                cursor: cursor + 1,
            };
            Action::Insert
        }
        Phase::Retire { token } => {
            state.phase = Phase::Producer {
                cursor: token.position + 1,
            };
            Action::Retire
        }
        Phase::Complete => Action::Complete,
    };
    (action, state)
}

fn run(
    rows: &[Predecessor],
    requests: &[Request],
    output: &mut [Occurrence],
    mut state: State,
    budget: usize,
) -> (Result<Report, Refusal>, State) {
    let mut remaining = budget;
    loop {
        match classify(state, output.len()) {
            Some(Stop::Complete) => {
                return (
                    Ok(Report {
                        status: Status::Complete,
                        charged: budget - remaining,
                    }),
                    state,
                );
            }
            Some(Stop::OutputCapacity) => {
                return (
                    Err(Refusal::OutputCapacity {
                        charged: budget - remaining,
                    }),
                    state,
                );
            }
            None => {}
        }
        if remaining == 0 {
            return (
                Ok(Report {
                    status: Status::Suspended,
                    charged: budget,
                }),
                state,
            );
        }
        remaining -= 1;
        let (_, next) = advance(rows, requests, output, state);
        state = next;
    }
}

pub struct Completed<'a> {
    entries: &'a [Occurrence],
}

impl Completed<'_> {
    pub fn entries(&self) -> &[Occurrence] {
        self.entries
    }
}

/// The same admitted support, requests, and output remain borrowed across checkpoints.
///
/// ```compile_fail,E0506
/// use evidence_query::{Origin, Predecessor, Presentation, Seed};
/// use evidence_query::factory::{Query, Request, Witness};
/// let rows = [
///     Predecessor { origin: Origin::Left, seed: Seed::Left },
///     Predecessor { origin: Origin::Right, seed: Seed::Right },
/// ];
/// let index = Presentation::admit(&rows, 2).unwrap();
/// let mut requests = [Request { witness: Witness::Merged, preparation: 3 }];
/// let mut output = [];
/// let mut query = Query::new(index, &requests, &mut output);
/// query.resume(1).unwrap();
/// requests[0].witness = Witness::Empty;
/// query.resume(1).unwrap();
/// ```
///
/// ```compile_fail,E0451
/// use evidence_query::factory::Completed;
/// let fabricated = Completed { entries: &[] };
/// ```
#[derive(Debug)]
pub struct Query<'input, 'output> {
    presentation: Presentation<'input>,
    requests: &'input [Request],
    output: &'output mut [Occurrence],
    state: State,
}

impl<'input, 'output> Query<'input, 'output> {
    pub fn new(
        presentation: Presentation<'input>,
        requests: &'input [Request],
        output: &'output mut [Occurrence],
    ) -> Self {
        Self {
            presentation,
            requests,
            output,
            state: State {
                phase: Phase::Producer { cursor: 0 },
                used: 0,
            },
        }
    }

    /// Charges accepted transitions, including preparation, rejected rows, and retirement.
    /// Completion and capacity refusal are stable even when `budget` is zero.
    pub fn resume(&mut self, budget: usize) -> Result<Report, Refusal> {
        let (report, state) = run(
            self.presentation.rows,
            self.requests,
            self.output,
            self.state,
            budget,
        );
        self.state = state;
        report
    }

    pub fn prefix(&mut self) -> &[Occurrence] {
        &self.output[..self.state.used]
    }

    pub fn completed(&mut self) -> Option<Completed<'_>> {
        if matches!(self.state.phase, Phase::Complete) {
            Some(Completed {
                entries: &self.output[..self.state.used],
            })
        } else {
            None
        }
    }
}

pub mod controls {
    use super::*;

    fn resume_owned<'input, 'output>(
        mut query: Query<'input, 'output>,
        budget: usize,
    ) -> (Result<Report, Refusal>, Query<'input, 'output>) {
        let result = query.resume(budget);
        (result, query)
    }

    pub fn resume_many(
        presentation: Presentation<'_>,
        requests: &[Request],
        output: &mut [Occurrence],
        budgets: &[usize],
    ) -> (Option<Result<Report, Refusal>>, Option<usize>) {
        let mut query = Query::new(presentation, requests, output);
        let mut last = None;
        let mut cursor = 0;
        while cursor < budgets.len() {
            let (result, next) = resume_owned(query, budgets[cursor]);
            query = next;
            last = Some(result);
            cursor += 1;
        }
        let completed = match query.completed() {
            Some(view) => Some(view.entries().len()),
            None => None,
        };
        (last, completed)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const LEFT: Predecessor = Predecessor {
        origin: Origin::Left,
        seed: Seed::Left,
    };
    const RIGHT: Predecessor = Predecessor {
        origin: Origin::Right,
        seed: Seed::Right,
    };
    const SPARE: Occurrence = Occurrence {
        producer: usize::MAX,
        evidence: Evidence::Left,
    };

    fn expected(rows: &[Predecessor], requests: &[Request]) -> Vec<Occurrence> {
        let mut output = Vec::new();
        for (producer, request) in requests.iter().enumerate() {
            for row in rows {
                let evidence = match (request.witness, row.seed) {
                    (Witness::Merged, Seed::Left) => Evidence::Merged(Origin::Left),
                    (Witness::Merged, Seed::Right) => Evidence::Merged(Origin::Right),
                    (Witness::Left, Seed::Left) => Evidence::Left,
                    (Witness::Left, Seed::Right) | (Witness::Empty, _) => continue,
                };
                output.push(Occurrence { producer, evidence });
            }
        }
        output
    }

    fn charge(report: Result<Report, Refusal>) -> usize {
        match report {
            Ok(report) => report.charged,
            Err(Refusal::OutputCapacity { charged }) => charged,
        }
    }

    fn status(report: Result<Report, Refusal>) -> Option<Stop> {
        match report {
            Ok(Report {
                status: Status::Complete,
                ..
            }) => Some(Stop::Complete),
            Ok(Report {
                status: Status::Suspended,
                ..
            }) => None,
            Err(Refusal::OutputCapacity { .. }) => Some(Stop::OutputCapacity),
        }
    }

    #[test]
    fn preparation_and_empty_children_preserve_the_actual_token() {
        let rows = [LEFT, RIGHT, LEFT];
        let requests = [
            Request {
                witness: Witness::Empty,
                preparation: 5,
            },
            Request {
                witness: Witness::Merged,
                preparation: 2,
            },
            Request {
                witness: Witness::Left,
                preparation: 1,
            },
        ];
        let mut output = [SPARE; 7];
        let mut query = Query::new(
            Presentation::admit(&rows, 3).unwrap(),
            &requests,
            &mut output,
        );
        assert_eq!(query.resume(3).unwrap().charged, 3);
        assert_eq!(
            query.state.phase,
            Phase::Factory {
                token: Token {
                    position: 0,
                    witness: Witness::Empty
                },
                remaining: 3,
            }
        );
        let checkpoint = query.state;
        assert_eq!(query.resume(0).unwrap().charged, 0);
        assert_eq!(query.state, checkpoint);
        assert!(query.prefix().is_empty());
        assert!(query.completed().is_none());
        assert_eq!(query.resume(9).unwrap().status, Status::Suspended);
        assert_eq!(query.state.phase, Phase::Producer { cursor: 1 });
        assert!(query.prefix().is_empty());
        assert!(query.completed().is_none());
        let final_report = query.resume(usize::MAX).unwrap();
        assert_eq!(final_report.status, Status::Complete);
        assert_eq!(final_report.charged, 23);
        assert_eq!(
            query.completed().unwrap().entries(),
            expected(&rows, &requests)
        );
        assert_eq!(&output[5..], &[SPARE; 2]);
    }

    #[test]
    fn refusal_after_a_child_write_is_stable_at_zero_fuel() {
        let rows = [LEFT, RIGHT];
        let requests = [
            Request {
                witness: Witness::Left,
                preparation: 0,
            },
            Request {
                witness: Witness::Merged,
                preparation: 0,
            },
        ];
        let mut output = [SPARE; 1];
        let mut query = Query::new(
            Presentation::admit(&rows, 2).unwrap(),
            &requests,
            &mut output,
        );
        assert!(matches!(
            query.resume(100),
            Err(Refusal::OutputCapacity { .. })
        ));
        assert_eq!(query.prefix(), &expected(&rows, &requests)[..1]);
        let checkpoint = query.state;
        assert!(matches!(
            checkpoint.phase,
            Phase::Insert {
                token: Token {
                    position: 1,
                    witness: Witness::Merged
                },
                cursor: 0,
                ..
            }
        ));
        for fuel in [0, 1, usize::MAX] {
            assert_eq!(
                query.resume(fuel),
                Err(Refusal::OutputCapacity { charged: 0 })
            );
            assert_eq!(query.state, checkpoint);
            assert!(query.completed().is_none());
        }
    }

    #[test]
    fn empty_producers_charge_exhaustion_recognition() {
        let rows = [LEFT, RIGHT];
        let mut output = [];
        let mut query = Query::new(Presentation::admit(&rows, 2).unwrap(), &[], &mut output);
        assert_eq!(query.resume(0).unwrap().status, Status::Suspended);
        assert_eq!(
            query.resume(1),
            Ok(Report {
                status: Status::Complete,
                charged: 1
            })
        );
        assert!(query.completed().unwrap().entries().is_empty());
        assert_eq!(
            query.resume(0),
            Ok(Report {
                status: Status::Complete,
                charged: 0
            })
        );
    }

    #[test]
    fn maximal_preparation_is_resumable_without_combined_budget_arithmetic() {
        let rows = [LEFT, RIGHT];
        let requests = [Request {
            witness: Witness::Merged,
            preparation: usize::MAX,
        }];
        let mut output = [];
        let mut query = Query::new(
            Presentation::admit(&rows, 2).unwrap(),
            &requests,
            &mut output,
        );
        query.resume(1).unwrap();
        query.resume(1).unwrap();
        assert!(
            matches!(query.state.phase, Phase::Factory { remaining, .. } if remaining == usize::MAX - 1)
        );

        let requests = [Request {
            witness: Witness::Merged,
            preparation: 1,
        }; 2];
        let mut output = [SPARE; 5];
        let (last, complete) = controls::resume_many(
            Presentation::admit(&rows, 2).unwrap(),
            &requests,
            &mut output,
            &[1, usize::MAX, 0],
        );
        assert_eq!(
            last,
            Some(Ok(Report {
                status: Status::Complete,
                charged: 0
            }))
        );
        assert_eq!(complete, Some(4));
        assert_eq!(output[..4], expected(&rows, &requests));
        assert_eq!(output[4], SPARE);
    }

    #[test]
    fn all_short_checkpoint_splits_preserve_state_status_and_charges() {
        for rows in [&[LEFT, RIGHT][..], &[LEFT, RIGHT, LEFT][..]] {
            for length in 0..=2 {
                for mut code in 0..6_usize.pow(length) {
                    let requests: Vec<_> = (0..length)
                        .map(|_| {
                            let digit = code % 6;
                            code /= 6;
                            Request {
                                witness: [Witness::Merged, Witness::Left, Witness::Empty]
                                    [digit % 3],
                                preparation: digit / 3,
                            }
                        })
                        .collect();
                    let expected = expected(rows, &requests);
                    let exact = 1
                        + requests
                            .iter()
                            .map(|r| r.preparation + rows.len() + 4)
                            .sum::<usize>()
                        + expected.len();
                    for capacity in 0..=expected.len() + 1 {
                        let mut output = vec![SPARE; capacity];
                        let mut state = State {
                            phase: Phase::Producer { cursor: 0 },
                            used: 0,
                        };
                        let mut spent = 0;
                        loop {
                            assert_eq!(&output[..state.used], &expected[..state.used]);
                            assert!(output[state.used..].iter().all(|entry| *entry == SPARE));
                            for first in 0..=3 {
                                for second in 0..=3 {
                                    let mut split = output.clone();
                                    let (a, middle) =
                                        run(rows, &requests, &mut split, state, first);
                                    let (b, after) =
                                        run(rows, &requests, &mut split, middle, second);
                                    let mut whole = output.clone();
                                    let (c, final_state) =
                                        run(rows, &requests, &mut whole, state, first + second);
                                    assert_eq!(
                                        (after, split, status(b)),
                                        (final_state, whole, status(c))
                                    );
                                    assert_eq!(charge(a) + charge(b), charge(c));
                                }
                            }
                            if let Some(stop) = classify(state, capacity) {
                                if stop == Stop::Complete {
                                    assert_eq!(&output[..state.used], expected);
                                    assert_eq!(spent, exact);
                                } else {
                                    assert!(capacity < expected.len());
                                }
                                break;
                            }
                            let (report, next) = run(rows, &requests, &mut output, state, 1);
                            assert_eq!(charge(report), 1);
                            spent += 1;
                            assert!(spent <= exact);
                            state = next;
                        }
                    }
                }
            }
        }
    }
}
