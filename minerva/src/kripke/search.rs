//! The breadth-first search behind [`check`].
//!
//! The code is written for extraction: index loops, explicit matches, and
//! trait calls only, with one loop per function. `MinervaExtract.Kripke`
//! proves its contract at the generated code, so the shape here is part of
//! the proof boundary.

use super::{
    Final, Invariant, Limits, Model, Outcome, Resource, Statistics, Stop, Successor, Trace,
    TraceStep, Vec,
};

struct Node<S, A> {
    state: S,
    parent: Option<(usize, A)>,
}

struct Search<S, A> {
    nodes: Vec<Node<S, A>>,
    limits: Limits,
    statistics: Statistics,
}

/// A refusal diagnostic with the discovery trace of the refused state.
type Refused<D, S, A> = Option<(D, Trace<S, A>)>;

/// The counterexample that ends a run.
enum Found<V, R, S, A> {
    /// A discovered state violated the invariant.
    Violation(V, Trace<S, A>),
    /// An expanded state had no step, and the final designation refused it.
    Stuck(R, Trace<S, A>),
}

/// The end of a settling step: the counterexample that ends the run, if any.
type Ended<V, R, S, A, E> = Result<Option<Found<V, R, S, A>>, Stop<E>>;

/// How one retained state's row ended.
enum Row<V, S, A> {
    /// The row reached its end marker after at least one step.
    Stepped,
    /// The row reached its end marker without a step.
    Terminal,
    /// A newly retained target violated the invariant.
    Violation(V, Trace<S, A>),
}

impl<S: Eq, A> Search<S, A> {
    /// Charge one work unit, after the cancellation probe.
    fn work<I: Invariant<S>, E>(&mut self, invariant: &I) -> Result<(), Stop<E>> {
        if invariant.cancelled() {
            return Err(Stop::Cancelled);
        }
        if self.statistics.work == self.limits.work {
            return Err(Stop::Budget(Resource::Work));
        }
        self.statistics.work += 1;
        Ok(())
    }

    /// Retain `state` unless an equal state is stored. Returns the new index.
    fn retain<I: Invariant<S>, E>(
        &mut self,
        invariant: &I,
        state: S,
        parent: Option<(usize, A)>,
    ) -> Result<Option<usize>, Stop<E>> {
        let mut index = 0;
        while index < self.nodes.len() {
            match self.work(invariant) {
                Ok(()) => {}
                Err(stop) => return Err(stop),
            }
            if self.nodes[index].state == state {
                return Ok(None);
            }
            index += 1;
        }
        if self.statistics.states == self.limits.states {
            return Err(Stop::Budget(Resource::States));
        }
        let linked = parent.is_some();
        if linked && self.statistics.trace_links == self.limits.trace_links {
            return Err(Stop::Budget(Resource::TraceLinks));
        }
        match self.nodes.try_reserve(1) {
            Ok(()) => {}
            Err(_) => return Err(Stop::Allocation),
        }
        let index = self.nodes.len();
        self.statistics.states += 1;
        if linked {
            self.statistics.trace_links += 1;
        }
        self.nodes.push(Node { state, parent });
        Ok(Some(index))
    }

    /// Count the discovery path ending at `end`.
    fn measure<I: Invariant<S>, E>(&mut self, invariant: &I, end: usize) -> Result<usize, Stop<E>> {
        let mut cursor = end;
        let mut length = 0;
        loop {
            match self.work(invariant) {
                Ok(()) => {}
                Err(stop) => return Err(stop),
            }
            match self.nodes[cursor].parent {
                Some((parent, _)) => {
                    length += 1;
                    cursor = parent;
                }
                None => return Ok(length),
            }
        }
    }

    /// Move the counted discovery path ending at `end` out of the search storage.
    fn extract<I: Invariant<S>, E>(
        &mut self,
        invariant: &I,
        end: usize,
        length: usize,
    ) -> Result<Trace<S, A>, Stop<E>> {
        let mut steps: Vec<TraceStep<S, A>> = Vec::new();
        match steps.try_reserve_exact(length) {
            Ok(()) => {}
            Err(_) => return Err(Stop::Allocation),
        }
        let mut cursor = end;
        loop {
            match self.work(invariant) {
                Ok(()) => {}
                Err(stop) => return Err(stop),
            }
            // Parents always precede children. Removing in descending index
            // order leaves every remaining ancestor at its original index.
            let Node { state, parent } = self.nodes.swap_remove(cursor);
            match parent {
                None => {
                    steps.reverse();
                    return Ok(Trace {
                        initial: state,
                        steps,
                    });
                }
                Some((parent, action)) => {
                    steps.push(TraceStep { action, state });
                    cursor = parent;
                }
            }
        }
    }

    /// Count, then move out, the discovery path ending at `end`.
    fn trace<I: Invariant<S>, E>(
        &mut self,
        invariant: &I,
        end: usize,
    ) -> Result<Trace<S, A>, Stop<E>> {
        match self.measure(invariant, end) {
            Ok(length) => self.extract(invariant, end, length),
            Err(stop) => Err(stop),
        }
    }

    /// Check a retained state and, on a violation, extract its trace.
    fn examine<I: Invariant<S>, E>(
        &mut self,
        invariant: &I,
        index: usize,
    ) -> Result<Refused<I::Violation, S, A>, Stop<E>> {
        match self.work(invariant) {
            Ok(()) => {}
            Err(stop) => return Err(stop),
        }
        match invariant.holds(&self.nodes[index].state) {
            Ok(()) => Ok(None),
            Err(violation) => match self.trace(invariant, index) {
                Ok(trace) => Ok(Some((violation, trace))),
                Err(stop) => Err(stop),
            },
        }
    }

    /// Test a retained terminal state against the final designation and, on a
    /// refusal, extract its trace.
    fn conclude<I: Invariant<S>, F: Final<S>, E>(
        &mut self,
        invariant: &I,
        terminal: &F,
        index: usize,
    ) -> Result<Refused<F::Refusal, S, A>, Stop<E>> {
        match self.work(invariant) {
            Ok(()) => {}
            Err(stop) => return Err(stop),
        }
        match terminal.accepts(&self.nodes[index].state) {
            Ok(()) => Ok(None),
            Err(refusal) => match self.trace(invariant, index) {
                Ok(trace) => Ok(Some((refusal, trace))),
                Err(stop) => Err(stop),
            },
        }
    }

    /// Enumerate one retained state's complete outgoing row.
    fn expand<M, I>(
        &mut self,
        model: &M,
        invariant: &I,
        source: usize,
    ) -> Result<Row<I::Violation, S, A>, Stop<M::Error>>
    where
        M: Model<State = S, Action = A>,
        I: Invariant<S>,
    {
        let mut slot = 0;
        let mut stepped = false;
        loop {
            match self.work(invariant) {
                Ok(()) => {}
                Err(stop) => return Err(stop),
            }
            match model.successor(&self.nodes[source].state, slot) {
                Err(error) => return Err(Stop::Model(error)),
                Ok(Successor::End) => {
                    return Ok(if stepped { Row::Stepped } else { Row::Terminal });
                }
                Ok(Successor::Disabled) => {}
                Ok(Successor::Step { action, state }) => {
                    if self.statistics.edges == self.limits.edges {
                        return Err(Stop::Budget(Resource::Edges));
                    }
                    self.statistics.edges += 1;
                    stepped = true;
                    match self.retain(invariant, state, Some((source, action))) {
                        Ok(None) => {}
                        Ok(Some(target)) => match self.examine(invariant, target) {
                            Ok(None) => {}
                            Ok(Some((violation, trace))) => {
                                return Ok(Row::Violation(violation, trace));
                            }
                            Err(stop) => return Err(stop),
                        },
                        Err(stop) => return Err(stop),
                    }
                }
            }
            slot = match slot.checked_add(1) {
                Some(next) => next,
                None => return Err(Stop::Budget(Resource::Work)),
            };
        }
    }

    /// Retain every enumerated root and check it.
    fn roots<M, I>(
        &mut self,
        model: &M,
        invariant: &I,
    ) -> Result<Refused<I::Violation, S, A>, Stop<M::Error>>
    where
        M: Model<State = S, Action = A>,
        I: Invariant<S>,
    {
        let mut index = 0;
        loop {
            match self.work(invariant) {
                Ok(()) => {}
                Err(stop) => return Err(stop),
            }
            let state = match model.initial(index) {
                Ok(Some(state)) => state,
                Ok(None) => return Ok(None),
                Err(error) => return Err(Stop::Model(error)),
            };
            match self.retain(invariant, state, None) {
                Ok(None) => {}
                Ok(Some(root)) => match self.examine(invariant, root) {
                    Ok(None) => {}
                    found => return found,
                },
                Err(stop) => return Err(stop),
            }
            index = match index.checked_add(1) {
                Some(next) => next,
                None => return Err(Stop::Budget(Resource::Work)),
            };
        }
    }

    /// Expand one retained state's row, count it once its end marker is read,
    /// and test a row without a step against the final designation.
    fn settle<M, I, F>(
        &mut self,
        model: &M,
        invariant: &I,
        terminal: &F,
        source: usize,
    ) -> Ended<I::Violation, F::Refusal, S, A, M::Error>
    where
        M: Model<State = S, Action = A>,
        I: Invariant<S>,
        F: Final<S>,
    {
        match self.expand(model, invariant, source) {
            Ok(Row::Stepped) => {
                self.statistics.expanded += 1;
                Ok(None)
            }
            Ok(Row::Terminal) => {
                self.statistics.expanded += 1;
                self.statistics.terminals += 1;
                match self.conclude(invariant, terminal, source) {
                    Ok(None) => Ok(None),
                    Ok(Some((refusal, trace))) => Ok(Some(Found::Stuck(refusal, trace))),
                    Err(stop) => Err(stop),
                }
            }
            Ok(Row::Violation(violation, trace)) => Ok(Some(Found::Violation(violation, trace))),
            Err(stop) => Err(stop),
        }
    }

    /// Settle every retained state's row in discovery order.
    fn rows<M, I, F>(
        &mut self,
        model: &M,
        invariant: &I,
        terminal: &F,
    ) -> Ended<I::Violation, F::Refusal, S, A, M::Error>
    where
        M: Model<State = S, Action = A>,
        I: Invariant<S>,
        F: Final<S>,
    {
        let mut source = 0;
        while source < self.nodes.len() {
            match self.settle(model, invariant, terminal, source) {
                Ok(None) => {}
                found => return found,
            }
            source += 1;
        }
        Ok(None)
    }

    /// Enumerate every root, then every retained state's complete row.
    fn run<M, I, F>(
        &mut self,
        model: &M,
        invariant: &I,
        terminal: &F,
    ) -> Ended<I::Violation, F::Refusal, S, A, M::Error>
    where
        M: Model<State = S, Action = A>,
        I: Invariant<S>,
        F: Final<S>,
    {
        match self.roots(model, invariant) {
            Ok(None) => self.rows(model, invariant, terminal),
            Ok(Some((violation, trace))) => Ok(Some(Found::Violation(violation, trace))),
            Err(stop) => Err(stop),
        }
    }
}

/// Check an invariant and a final designation by exhaustive breadth-first
/// exploration within limits.
///
/// All roots are enumerated before any outgoing row. Rows follow discovery order;
/// slots follow index order. Equality deduplication preserves the first discovery
/// parent. With a deterministic [`Model`] and invariant, a violation has a shortest
/// path in number of edges from the supplied initial set, with ties broken by
/// enumeration order. No terminality, fairness, or acyclicity assumption is needed.
///
/// The invariant runs at discovery. The designation runs once for each settled
/// row without a step, after its end marker. A terminal state that violates the
/// invariant is therefore reported as a violation. Across states, the first
/// counterexample in this schedule ends the run; a self-loop is not terminal.
///
/// Equality uses a linear scan, charged per comparison. Storage is linear in
/// discoveries; comparison work can be quadratic in discoveries and grows with
/// repeated edges. Choose explicit limits appropriate to the model. No successor
/// collection or complete edge table is allocated by this function.
///
/// The cancellation probe runs before each charged operation. User code must
/// return cooperatively: callbacks, equality, and destructors cannot be
/// preempted. Panics are not caught. See [`Limits`] for exact resource
/// accounting and [`Statistics`] for the certified expansion counts.
#[expect(
    clippy::type_complexity,
    reason = "the verdict names each caller-chosen type"
)]
pub fn check<M: Model, I: Invariant<M::State>, F: Final<M::State>>(
    model: &M,
    invariant: &I,
    terminal: &F,
    limits: Limits,
) -> Outcome<M::State, M::Action, I::Violation, F::Refusal, M::Error> {
    let mut search = Search {
        nodes: Vec::new(),
        limits,
        statistics: Statistics {
            states: 0,
            edges: 0,
            work: 0,
            trace_links: 0,
            expanded: 0,
            terminals: 0,
        },
    };
    match search.run(model, invariant, terminal) {
        Ok(None) => Outcome::Complete(search.statistics),
        Ok(Some(Found::Violation(violation, trace))) => Outcome::Violation {
            violation,
            trace,
            statistics: search.statistics,
        },
        Ok(Some(Found::Stuck(refusal, trace))) => Outcome::Stuck {
            refusal,
            trace,
            statistics: search.statistics,
        },
        Err(reason) => Outcome::Incomplete {
            reason,
            statistics: search.statistics,
        },
    }
}
