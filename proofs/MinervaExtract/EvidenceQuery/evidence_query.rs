//! Proof-local endpoint enumeration with complete, immutable support predecessors.
//!
//! ```
//! use evidence_query::{Evidence, Origin, Predecessor, Presentation, Query, Seed, Status, Witness};
//! let rows = [
//!     Predecessor { origin: Origin::Left, seed: Seed::Left },
//!     Predecessor { origin: Origin::Right, seed: Seed::Right },
//! ];
//! let presentation = Presentation::admit(&rows, 2).unwrap();
//! let mut output = [Evidence { witness: Witness::Merged, contribution: Origin::Left }; 2];
//! let mut query = Query::new(presentation, &mut output);
//! assert_eq!(query.resume(4).unwrap().status, Status::Complete);
//! assert_eq!(query.completed().unwrap().entries().len(), 2);
//! ```

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Origin {
    Left,
    Right,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Seed {
    Left,
    Right,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Witness {
    Merged,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Predecessor {
    pub origin: Origin,
    pub seed: Seed,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Evidence {
    pub witness: Witness,
    pub contribution: Origin,
}

impl Seed {
    fn origin(self) -> Origin {
        match self {
            Self::Left => Origin::Left,
            Self::Right => Origin::Right,
        }
    }

    fn transport(self) -> Witness {
        match self {
            Self::Left | Self::Right => Witness::Merged,
        }
    }

    fn continue_at(self, witness: Witness) -> Evidence {
        Evidence {
            witness,
            contribution: self.origin(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AdmissionError {
    RowBudget,
    WrongOrigin { row: usize },
    MissingSeed { seed: Seed },
}

/// Coverage is checked against both semantic predecessors, not just the supplied rows.
///
/// ```compile_fail,E0451
/// use evidence_query::Presentation;
/// let unchecked = Presentation { rows: &[] };
/// ```
#[derive(Clone, Copy, Debug)]
pub struct Presentation<'a> {
    rows: &'a [Predecessor],
}

impl<'a> Presentation<'a> {
    pub fn admit(rows: &'a [Predecessor], row_budget: usize) -> Result<Self, AdmissionError> {
        check_rows(rows, row_budget)?;
        Ok(Self { rows })
    }
}

fn check_rows(rows: &[Predecessor], row_budget: usize) -> Result<(), AdmissionError> {
    if rows.len() > row_budget {
        return Err(AdmissionError::RowBudget);
    }
    let mut left = false;
    let mut right = false;
    let mut row = 0;
    while row < rows.len() {
        let predecessor = rows[row];
        if predecessor.origin != predecessor.seed.origin() {
            return Err(AdmissionError::WrongOrigin { row });
        }
        match predecessor.seed {
            Seed::Left => left = true,
            Seed::Right => right = true,
        }
        row += 1;
    }
    if !left {
        return Err(AdmissionError::MissingSeed { seed: Seed::Left });
    }
    if !right {
        return Err(AdmissionError::MissingSeed { seed: Seed::Right });
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Phase {
    Producer {
        cursor: usize,
        support: Option<Witness>,
    },
    Continuation {
        cursor: usize,
        witness: Witness,
    },
    Complete,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    Suspended,
    Complete,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Report {
    pub status: Status,
    pub charged: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QueryError {
    OutputCapacity { charged: usize },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct State {
    phase: Phase,
    used: usize,
}

impl State {
    fn initial() -> Self {
        Self {
            phase: Phase::Producer {
                cursor: 0,
                support: None,
            },
            used: 0,
        }
    }

    fn completed(self) -> bool {
        matches!(self.phase, Phase::Complete)
    }
}

/// A completion view can only be obtained after both phases exhaust their indexes.
///
/// ```compile_fail,E0451
/// use evidence_query::Completed;
/// let fabricated = Completed { entries: &[] };
/// ```
pub struct Completed<'a> {
    entries: &'a [Evidence],
}

impl Completed<'_> {
    pub fn entries(&self) -> &[Evidence] {
        self.entries
    }
}

/// The cursor retains the admitted index and the same exclusively borrowed buffer.
///
/// ```compile_fail,E0506
/// use evidence_query::{Origin, Predecessor, Presentation, Query, Seed};
/// let mut rows = [
///     Predecessor { origin: Origin::Left, seed: Seed::Left },
///     Predecessor { origin: Origin::Right, seed: Seed::Right },
/// ];
/// let presentation = Presentation::admit(&rows, 2).unwrap();
/// let mut output = [];
/// let mut query = Query::new(presentation, &mut output);
/// rows[1] = rows[0];
/// query.resume(4).unwrap();
/// ```
///
/// ```compile_fail,E0506
/// use evidence_query::{Evidence, Origin, Predecessor, Presentation, Query, Seed, Witness};
/// let rows = [
///     Predecessor { origin: Origin::Left, seed: Seed::Left },
///     Predecessor { origin: Origin::Right, seed: Seed::Right },
/// ];
/// let presentation = Presentation::admit(&rows, 2).unwrap();
/// let value = Evidence { witness: Witness::Merged, contribution: Origin::Left };
/// let mut output = [value; 2];
/// let mut query = Query::new(presentation, &mut output);
/// output[0] = value;
/// query.resume(4).unwrap();
/// ```
///
/// ```compile_fail,E0499
/// use evidence_query::{Evidence, Origin, Predecessor, Presentation, Query, Seed, Witness};
/// let rows = [
///     Predecessor { origin: Origin::Left, seed: Seed::Left },
///     Predecessor { origin: Origin::Right, seed: Seed::Right },
/// ];
/// let presentation = Presentation::admit(&rows, 2).unwrap();
/// let mut output = [Evidence { witness: Witness::Merged, contribution: Origin::Left }; 2];
/// let mut query = Query::new(presentation, &mut output);
/// query.resume(4).unwrap();
/// let complete = query.completed().unwrap();
/// query.resume(0).unwrap();
/// assert_eq!(complete.entries().len(), 2);
/// ```
#[derive(Debug)]
pub struct Query<'a, 'b> {
    presentation: Presentation<'a>,
    output: &'b mut [Evidence],
    state: State,
}

impl<'a, 'b> Query<'a, 'b> {
    pub fn new(presentation: Presentation<'a>, output: &'b mut [Evidence]) -> Self {
        Self {
            presentation,
            output,
            state: State::initial(),
        }
    }

    pub fn prefix(&mut self) -> &[Evidence] {
        &self.output[..self.state.used]
    }

    pub fn completed(&mut self) -> Option<Completed<'_>> {
        if self.state.completed() {
            Some(Completed {
                entries: &self.output[..self.state.used],
            })
        } else {
            None
        }
    }

    /// Charges each visited producer or continuation occurrence. Admission is separate.
    pub fn resume(&mut self, budget: usize) -> Result<Report, QueryError> {
        let (result, state) = run(self.presentation.rows, self.output, self.state, budget);
        self.state = state;
        result
    }
}

fn run(
    rows: &[Predecessor],
    output: &mut [Evidence],
    mut state: State,
    budget: usize,
) -> (Result<Report, QueryError>, State) {
    let mut remaining = budget;
    loop {
        match state.phase {
            Phase::Producer { cursor, support } => {
                if cursor == rows.len() {
                    state.phase = match support {
                        Some(witness) => Phase::Continuation { cursor: 0, witness },
                        None => Phase::Complete,
                    };
                    continue;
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
                let witness = rows[cursor].seed.transport();
                state.phase = Phase::Producer {
                    cursor: cursor + 1,
                    support: Some(witness),
                };
            }
            Phase::Continuation { cursor, witness } => {
                if cursor == rows.len() {
                    state.phase = Phase::Complete;
                    continue;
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
                if state.used == output.len() {
                    return (
                        Err(QueryError::OutputCapacity {
                            charged: budget - remaining,
                        }),
                        state,
                    );
                }
                remaining -= 1;
                let evidence = rows[cursor].seed.continue_at(witness);
                output[state.used] = evidence;
                state.used += 1;
                state.phase = Phase::Continuation {
                    cursor: cursor + 1,
                    witness,
                };
            }
            Phase::Complete => {
                return (
                    Ok(Report {
                        status: Status::Complete,
                        charged: budget - remaining,
                    }),
                    state,
                );
            }
        }
    }
}

/// Extraction controls exercise callers across the query's borrow boundary.
pub mod controls {
    use super::*;

    pub fn resume_twice(
        presentation: Presentation<'_>,
        output: &mut [Evidence],
        first_budget: usize,
        second_budget: usize,
    ) -> (
        Result<Report, QueryError>,
        Result<Report, QueryError>,
        Option<usize>,
    ) {
        let mut query = Query::new(presentation, output);
        let first = query.resume(first_budget);
        let second = query.resume(second_budget);
        let completed = match query.completed() {
            Some(view) => Some(view.entries().len()),
            None => None,
        };
        (first, second, completed)
    }

    fn resume_owned<'a, 'b>(
        mut query: Query<'a, 'b>,
        budget: usize,
    ) -> (Result<Report, QueryError>, Query<'a, 'b>) {
        let result = query.resume(budget);
        (result, query)
    }

    /// Runs the whole schedule and observes the last invocation and final completion view.
    pub fn resume_many(
        presentation: Presentation<'_>,
        output: &mut [Evidence],
        budgets: &[usize],
    ) -> (Option<Result<Report, QueryError>>, Option<usize>) {
        let mut query = Query::new(presentation, output);
        let mut last = None;
        let mut index = 0;
        while index < budgets.len() {
            let (result, next) = resume_owned(query, budgets[index]);
            query = next;
            last = Some(result);
            index += 1;
        }
        let completed = match query.completed() {
            Some(view) => Some(view.entries().len()),
            None => None,
        };
        (last, completed)
    }
}

pub mod factory;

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
    const SENTINEL: Evidence = Evidence {
        witness: Witness::Merged,
        contribution: Origin::Right,
    };

    fn expected(rows: &[Predecessor]) -> Vec<Evidence> {
        rows.iter()
            .map(|row| Evidence {
                witness: Witness::Merged,
                contribution: row.origin,
            })
            .collect()
    }

    #[test]
    fn extracted_client_resumes_the_same_query() {
        let rows = [LEFT, RIGHT];
        let mut output = [SENTINEL; 2];
        let (first, second, completed) =
            controls::resume_twice(Presentation::admit(&rows, 2).unwrap(), &mut output, 2, 2);
        assert_eq!(
            first,
            Ok(Report {
                status: Status::Suspended,
                charged: 2
            })
        );
        assert_eq!(
            second,
            Ok(Report {
                status: Status::Complete,
                charged: 2
            })
        );
        assert_eq!(completed, Some(2));
        assert_eq!(output.as_slice(), expected(&rows));
    }

    #[test]
    fn scheduled_client_retains_the_last_report() {
        let rows = [LEFT, RIGHT];
        let presentation = Presentation::admit(&rows, 2).unwrap();
        let mut output = [SENTINEL; 3];
        assert_eq!(
            controls::resume_many(presentation, &mut output, &[]),
            (None, None)
        );
        assert_eq!(output, [SENTINEL; 3]);
        assert_eq!(
            controls::resume_many(presentation, &mut output, &[1, 0, 1, 0, 1, 1, usize::MAX]),
            (
                Some(Ok(Report {
                    status: Status::Complete,
                    charged: 0
                })),
                Some(2)
            )
        );
        assert_eq!(&output[..2], expected(&rows));
        assert_eq!(output[2], SENTINEL);

        let mut short = [SENTINEL; 1];
        assert_eq!(
            controls::resume_many(presentation, &mut short, &[4, 1]),
            (Some(Err(QueryError::OutputCapacity { charged: 0 })), None)
        );
        assert_eq!(short.as_slice(), &expected(&rows)[..1]);
        assert_eq!(
            controls::resume_many(presentation, &mut short, &[4, 0]),
            (
                Some(Ok(Report {
                    status: Status::Suspended,
                    charged: 0
                })),
                None
            )
        );
        assert_eq!(short.as_slice(), &expected(&rows)[..1]);
    }

    #[test]
    fn finite_schedules_preserve_occurrences_and_spare_storage() {
        for rows in [&[LEFT, RIGHT][..], &[LEFT, RIGHT, LEFT][..]] {
            let presentation = Presentation::admit(rows, rows.len()).unwrap();
            let expected = expected(rows);
            for len in 0..=4 {
                for mut code in 0..5_usize.pow(len) {
                    let budgets: Vec<_> = (0..len)
                        .map(|_| {
                            let budget = code % 5;
                            code /= 5;
                            budget
                        })
                        .collect();
                    let visits: usize = budgets.iter().sum();
                    for capacity in 0..=rows.len() + 1 {
                        let mut output = vec![SENTINEL; capacity];
                        let (last, completed) =
                            controls::resume_many(presentation, &mut output, &budgets);
                        let used = visits
                            .saturating_sub(rows.len())
                            .min(rows.len())
                            .min(capacity);
                        assert_eq!(output[..used], expected[..used]);
                        assert!(output[used..].iter().all(|entry| *entry == SENTINEL));
                        assert_eq!(last.is_some(), !budgets.is_empty());
                        assert_eq!(
                            completed,
                            (capacity >= rows.len() && visits >= 2 * rows.len())
                                .then_some(rows.len())
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn admission_rejects_wrong_origins_and_missing_coverage() {
        assert_eq!(
            Presentation::admit(&[LEFT], 1).unwrap_err(),
            AdmissionError::MissingSeed { seed: Seed::Right }
        );
        assert_eq!(
            Presentation::admit(&[RIGHT], 1).unwrap_err(),
            AdmissionError::MissingSeed { seed: Seed::Left }
        );
        assert_eq!(
            Presentation::admit(&[], 0).unwrap_err(),
            AdmissionError::MissingSeed { seed: Seed::Left }
        );
        assert_eq!(
            Presentation::admit(&[LEFT, RIGHT], 1).unwrap_err(),
            AdmissionError::RowBudget
        );
        let wrong = Predecessor {
            origin: Origin::Left,
            seed: Seed::Right,
        };
        assert_eq!(
            Presentation::admit(&[LEFT, wrong], 2).unwrap_err(),
            AdmissionError::WrongOrigin { row: 1 }
        );
    }

    #[test]
    fn merged_support_keeps_both_origins() {
        let rows = [LEFT, RIGHT];
        let mut output = [SENTINEL; 3];
        let mut query = Query::new(Presentation::admit(&rows, 2).unwrap(), &mut output);
        assert_eq!(
            query.resume(4),
            Ok(Report {
                status: Status::Complete,
                charged: 4
            })
        );
        assert_eq!(query.completed().unwrap().entries(), expected(&rows));
        assert_eq!(
            query.resume(0),
            Ok(Report {
                status: Status::Complete,
                charged: 0
            })
        );
        assert_eq!(output[2], SENTINEL);
    }

    #[test]
    fn producer_completion_does_not_publish_a_complete_answer() {
        let rows = [LEFT, RIGHT];
        let mut output = [SENTINEL; 2];
        let mut query = Query::new(Presentation::admit(&rows, 2).unwrap(), &mut output);
        assert_eq!(
            query.resume(2),
            Ok(Report {
                status: Status::Suspended,
                charged: 2
            })
        );
        assert!(query.prefix().is_empty());
        assert!(query.completed().is_none());
        assert_eq!(
            query.resume(2),
            Ok(Report {
                status: Status::Complete,
                charged: 2
            })
        );
        assert_eq!(query.completed().unwrap().entries(), expected(&rows));
    }

    #[test]
    fn capacity_refusal_retains_the_written_prefix_and_cursor() {
        let rows = [LEFT, RIGHT];
        let mut output = [SENTINEL; 1];
        let mut query = Query::new(Presentation::admit(&rows, 2).unwrap(), &mut output);
        assert_eq!(
            query.resume(4),
            Err(QueryError::OutputCapacity { charged: 3 })
        );
        assert_eq!(query.prefix(), &expected(&rows)[..1]);
        assert!(query.completed().is_none());
        assert_eq!(
            query.resume(4),
            Err(QueryError::OutputCapacity { charged: 0 })
        );
        assert_eq!(query.prefix(), &expected(&rows)[..1]);
    }

    #[test]
    fn duplicate_occurrences_change_the_completion_threshold() {
        let rows = [LEFT, RIGHT, LEFT];
        let mut output = [SENTINEL; 3];
        let mut query = Query::new(Presentation::admit(&rows, 3).unwrap(), &mut output);
        assert_eq!(
            query.resume(4),
            Ok(Report {
                status: Status::Suspended,
                charged: 4
            })
        );
        assert_eq!(query.prefix(), &expected(&rows)[..1]);
        assert!(query.completed().is_none());
        assert_eq!(
            query.resume(2),
            Ok(Report {
                status: Status::Complete,
                charged: 2
            })
        );
        assert_eq!(query.completed().unwrap().entries(), expected(&rows));
    }

    #[test]
    fn all_short_indexes_and_fuel_splits_preserve_exact_occurrences() {
        for len in 2..=6 {
            for bits in 1..(1 << len) - 1 {
                let rows: Vec<_> = (0..len)
                    .map(|i| if bits & (1 << i) == 0 { LEFT } else { RIGHT })
                    .collect();
                let presentation = Presentation::admit(&rows, len).unwrap();
                for first_budget in 0..=2 * len {
                    let mut output = vec![SENTINEL; len];
                    let mut query = Query::new(presentation, &mut output);
                    let first = query.resume(first_budget).unwrap();
                    assert_eq!(first.charged, first_budget);
                    let second = query.resume(2 * len - first_budget).unwrap();
                    assert_eq!(second.charged, 2 * len - first_budget);
                    assert_eq!(second.status, Status::Complete);
                    assert_eq!(query.completed().unwrap().entries(), expected(&rows));
                }
            }
        }
    }
}
