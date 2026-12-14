//! A finite checked selector over the fixed Petri fusion interface.
//!
//! The execution owner is consumed even when a selected request stops.
//!
//! ```compile_fail,E0382
//! use minerva::metis::petri_fusion::Execution;
//! use vave::petri::Prepared;
//!
//! fn reuse(prepared: &Prepared<'_, '_>, owner: Execution<'_>) {
//!     let _first = prepared.run(owner, true, true);
//!     let _second = prepared.run(owner, true, true);
//! }
//! ```
//!
//! A report cannot outlive the prepared source it retains.
//!
//! ```compile_fail,E0515
//! use minerva::metis::petri_fusion::Execution;
//! use vav::vector::CapturedView;
//! use vave::petri::{Choice, Prepared, Report};
//!
//! fn escape<'a, 't>(
//!     source: CapturedView<'a, 't>, owner: Execution<'_>, choice: Choice,
//! ) -> Report<'static, 'a, 't> {
//!     let prepared = Prepared::new(source, 0, choice, choice);
//!     prepared.run(owner, true, true).1
//! }
//! ```

use minerva::metis::{
    AffineContent,
    petri_fusion::{self as fusion, Request},
};
use vav::vector::{CapturedView, ViewApplication};

use crate::Stage;

/// Both requests are fixed before their Boolean selector is evaluated.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Choice {
    /// Request selected by a false result.
    pub when_false: Request,
    /// Request selected by a true result.
    pub when_true: Request,
}

impl Choice {
    /// Select a request without evaluating source or acquiring authority.
    pub const fn select(self, value: bool) -> Request {
        if value {
            self.when_true
        } else {
            self.when_false
        }
    }
}

/// Inert checked code, complete borrowed captures, and two request choices.
pub struct Prepared<'a, 't> {
    source: CapturedView<'a, 't>,
    first_index: usize,
    first: Choice,
    then: Choice,
}

impl<'a, 't> Prepared<'a, 't> {
    /// Retain the source without allocation or execution.
    ///
    /// Bounds are checked at each selected call site. An invalid first index
    /// stops before any request; an invalid continuation index retains the
    /// committed producer and its returned owner.
    pub const fn new(
        source: CapturedView<'a, 't>,
        first_index: usize,
        first: Choice,
        then: Choice,
    ) -> Self {
        Self {
            source,
            first_index,
            first,
            then,
        }
    }

    /// The exact checked body and complete dependent capture environment.
    pub const fn source(&self) -> &CapturedView<'a, 't> {
        &self.source
    }

    /// The producer's selected position in the captured vector.
    pub const fn first_index(&self) -> usize {
        self.first_index
    }

    /// Both possible producer requests.
    pub const fn first(&self) -> Choice {
        self.first
    }

    /// Both possible continuation requests.
    pub const fn then(&self) -> Choice {
        self.then
    }

    /// Execute at most two requests, returning the actual owner on every branch.
    ///
    /// Only a producer commitment selects the continuation. Its retired content
    /// selects vector index one at contact and zero otherwise. The same checked
    /// body then determines the continuation request. Execution allocates nothing.
    pub fn run<'p, 'net>(
        &'p self,
        owner: fusion::Execution<'net>,
        commit: bool,
        next_commit: bool,
    ) -> (fusion::Execution<'net>, Report<'p, 'a, 't>) {
        let (owner, state) = self.run_state(owner, commit, next_commit);
        (
            owner,
            Report {
                source: self,
                commit,
                next_commit,
                state,
            },
        )
    }

    fn run_state<'net>(
        &self,
        owner: fusion::Execution<'net>,
        commit: bool,
        next_commit: bool,
    ) -> (fusion::Execution<'net>, State) {
        let Some(selection) = select(&self.source, self.first_index) else {
            return (owner, State::NotSelected);
        };
        let request = self.first.select(selection.value);
        let (owner, first) = owner.execute(request, commit);
        let index = match first.retired() {
            Some(retired) => continuation_index(retired),
            None => return (owner, State::Stopped { selection, first }),
        };
        let Some(next) = select(&self.source, index) else {
            return (
                owner,
                State::SelectionRefused {
                    selection,
                    first,
                    index,
                },
            );
        };
        let request = self.then.select(next.value);
        let (owner, tail) = owner.execute(request, next_commit);
        (
            owner,
            State::Continued {
                selection,
                first,
                next,
                tail,
            },
        )
    }
}

fn continuation_index(retired: AffineContent) -> usize {
    if retired.numerator() == retired.denominator() {
        1
    } else {
        0
    }
}

#[expect(
    clippy::manual_map,
    reason = "Pinned Aeneas cannot lower this higher-ranked Option::map call."
)]
fn select(source: &CapturedView<'_, '_>, index: usize) -> Option<Selection> {
    match source.apply(index) {
        Some(application) => Some(Selection::new(application)),
        None => None,
    }
}

struct Selection {
    index: usize,
    value: bool,
}

impl Selection {
    fn new(application: ViewApplication<'_, '_, '_>) -> Self {
        Self {
            index: application.index(),
            value: application.value(),
        }
    }
}

enum State {
    NotSelected,
    Stopped {
        selection: Selection,
        first: fusion::Record,
    },
    SelectionRefused {
        selection: Selection,
        first: fusion::Record,
        index: usize,
    },
    Continued {
        selection: Selection,
        first: fusion::Record,
        next: Selection,
        tail: fusion::Record,
    },
}

/// Source selection and every completed request, without execution authority.
pub struct Report<'p, 'a, 't> {
    source: &'p Prepared<'a, 't>,
    commit: bool,
    next_commit: bool,
    state: State,
}

/// An actual selection bound to its report's immutable source and complete captures.
pub struct SelectionView<'r, 'a, 't> {
    source: &'r CapturedView<'a, 't>,
    selection: &'r Selection,
}

impl<'r, 'a, 't> SelectionView<'r, 'a, 't> {
    /// The complete code site used by this selection.
    pub const fn captured(&self) -> &'r CapturedView<'a, 't> {
        self.source
    }

    /// The actual position checked before evaluating the body.
    pub const fn index(&self) -> usize {
        self.selection.index
    }

    /// The value returned by that checked application.
    pub const fn value(&self) -> bool {
        self.selection.value
    }
}

/// The selected site or completed request at which this finite client ended.
pub enum Outcome<'r> {
    /// The selected vector position was outside its captured length.
    NotSelected {
        /// The source site whose selection failed.
        stage: Stage,
        /// The actual position checked before evaluation.
        index: usize,
    },
    /// The request completed with commitment, refusal, or cancellation.
    Returned {
        /// The last executed site.
        stage: Stage,
        /// The actual request, commit choice, and primitive outcome.
        record: &'r fusion::Record,
    },
}

impl<'p, 'a, 't> Report<'p, 'a, 't> {
    /// The complete prepared source retained through every outcome.
    pub const fn source(&self) -> &'p Prepared<'a, 't> {
        self.source
    }

    /// The producer's supplied commit choice, even if selection failed.
    pub const fn commit(&self) -> bool {
        self.commit
    }

    /// The continuation's supplied commit choice, even if it was not selected.
    pub const fn next_commit(&self) -> bool {
        self.next_commit
    }

    /// The producer record exists exactly when its selection succeeded.
    pub fn first(&self) -> Option<&fusion::Record> {
        match &self.state {
            State::NotSelected => None,
            State::Stopped { first, .. }
            | State::SelectionRefused { first, .. }
            | State::Continued { first, .. } => Some(first),
        }
    }

    /// The tail record exists exactly when the continuation was executed.
    pub fn then(&self) -> Option<&fusion::Record> {
        match &self.state {
            State::Continued { tail, .. } => Some(tail),
            _ => None,
        }
    }

    /// The exact checked application, including its complete source and captures.
    pub fn selection(&self, stage: Stage) -> Option<SelectionView<'_, 'a, 't>> {
        let selection = match (&self.state, stage) {
            (State::Stopped { selection, .. }, Stage::First)
            | (State::SelectionRefused { selection, .. }, Stage::First)
            | (State::Continued { selection, .. }, Stage::First) => selection,
            (State::Continued { next, .. }, Stage::Then) => next,
            _ => return None,
        };
        Some(SelectionView {
            source: self.source.source(),
            selection,
        })
    }

    /// Observe the last site while keeping earlier records in this report.
    pub fn outcome(&self) -> Outcome<'_> {
        match &self.state {
            State::NotSelected => Outcome::NotSelected {
                stage: Stage::First,
                index: self.source.first_index,
            },
            State::Stopped { first, .. } => Outcome::Returned {
                stage: Stage::First,
                record: first,
            },
            State::SelectionRefused { index, .. } => Outcome::NotSelected {
                stage: Stage::Then,
                index: *index,
            },
            State::Continued { tail, .. } => Outcome::Returned {
                stage: Stage::Then,
                record: tail,
            },
        }
    }
}
