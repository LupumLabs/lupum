//! Complete finite quiver presentations of the existing model's enumerated rows.
//!
//! Generator slots retain successor occurrence indices, including equal labels
//! and equal targets. Admission checks every represented row through its end
//! marker. This is completeness relative to `Model`, not native adequacy.
#![allow(dead_code, clippy::redundant_pub_crate)]
extern crate alloc;

use alloc::vec::Vec;
use core::ptr;

use potentia::{Incidence, Path, PathError, Quiv, QuivError, Vertex};

use crate::kripke::{Final, Model, Successor};

/// A path interpretation retaining its borrowed view and owned action word.
pub type InterpretedPath<'view, M, const V: usize, const A: usize, const CAP: usize> =
    Result<Execution<'view, M, V, A, CAP>, InterpretationError<<M as Model>::Error>>;

/// Word admission and interpretation, borrowing the view rather than the input word.
pub type InterpretedWord<'view, M, const V: usize, const A: usize, const CAP: usize> =
    Result<Execution<'view, M, V, A, CAP>, WordError<<M as Model>::Error>>;

/// A refused finite presentation, retaining the failing row or generator.
#[derive(Debug, PartialEq, Eq)]
pub enum AdmissionError<E> {
    /// A generator names a vertex outside the proposed carrier.
    Incidence(
        /// The invalid generator endpoint.
        QuivError,
    ),
    /// The model refused an outgoing enumeration slot.
    Model {
        /// Source vertex of the queried row.
        vertex: usize,
        /// Queried successor occurrence index.
        slot: usize,
        /// The model's enumeration error.
        error: E,
    },
    /// A row did not reach its end marker within the per-row allowance.
    RowBudget {
        /// Vertex whose row remained incomplete.
        vertex: usize,
        /// Allowed slot inspections, including the end marker.
        inspections: usize,
    },
    /// An enabled occurrence has no corresponding generator.
    MissingOccurrence {
        /// Source vertex of the enabled occurrence.
        vertex: usize,
        /// Unrepresented successor occurrence index.
        slot: usize,
    },
    /// Several generators name the same enabled occurrence.
    RepeatedOccurrence {
        /// Common source vertex.
        vertex: usize,
        /// Repeated successor occurrence index.
        slot: usize,
    },
    /// An occurrence's actual target differs from the proposed target label.
    WrongTarget {
        /// Index of the generator with the mismatched target.
        arrow: usize,
    },
    /// A generator names no enabled occurrence before its row's end marker.
    UnobservedOccurrence {
        /// Index of the unobserved generator.
        arrow: usize,
        /// Successor occurrence index assigned to that generator.
        slot: usize,
    },
}

/// Failure while interpreting a retained path against its exact presentation.
#[derive(Debug, PartialEq, Eq)]
pub enum InterpretationError<E> {
    /// The path or vertex borrows another quiver instance, even if its labels agree.
    WrongQuiver,
    /// The model refused a retained generator's successor slot.
    Model {
        /// Index of the generator being rechecked.
        arrow: usize,
        /// The model's enumeration error.
        error: E,
    },
    /// A retained occurrence became disabled, ended, or changed its action or target.
    ChangedOccurrence {
        /// Index of the generator whose occurrence changed.
        arrow: usize,
    },
}

/// Failure while rechecking an occurrence already bound to this presentation.
#[derive(Debug, PartialEq, Eq)]
pub enum RecheckError<E> {
    /// The model refused a retained generator's successor slot.
    Model {
        /// Index of the generator being rechecked.
        arrow: usize,
        /// The model's enumeration error.
        error: E,
    },
    /// A retained occurrence became disabled, ended, or changed its action or target.
    ChangedOccurrence {
        /// Index of the generator whose occurrence changed.
        arrow: usize,
    },
}

impl<E> From<RecheckError<E>> for InterpretationError<E> {
    fn from(error: RecheckError<E>) -> Self {
        match error {
            RecheckError::Model { arrow, error } => Self::Model { arrow, error },
            RecheckError::ChangedOccurrence { arrow } => Self::ChangedOccurrence { arrow },
        }
    }
}

/// Word admission or occurrence rechecking, with the carrier fixed by construction.
#[derive(Debug, PartialEq, Eq)]
pub enum WordError<E> {
    /// The entire proposed word failed path admission before any successor call.
    Path(
        /// The invalid source, generator, connection, or capacity.
        PathError,
    ),
    /// An admitted generator failed occurrence rechecking.
    Recheck(
        /// The model error or changed occurrence.
        RecheckError<E>,
    ),
}

/// Admission of a represented object as one actual enumerated initial state.
#[derive(Debug, PartialEq, Eq)]
pub enum RootError<E> {
    /// The proposed root vertex is outside this view.
    UnknownVertex {
        /// Proposed vertex index.
        vertex: usize,
    },
    /// The model refused a slot in the required initial prefix.
    Model {
        /// Queried initial occurrence index.
        slot: usize,
        /// The model's enumeration error.
        error: E,
    },
    /// The allowance ended before the selected initial occurrence was reached.
    InspectionBudget {
        /// Initial occurrence index requested by the caller.
        requested_slot: usize,
        /// Allowed initial slot inspections, including the selected occurrence.
        inspections: usize,
    },
    /// The initial enumeration ended before supplying the selected occurrence.
    MissingInitial {
        /// Initial slot that returned the end marker.
        slot: usize,
    },
    /// The selected initial state differs from the proposed vertex's label.
    WrongState {
        /// Proposed root vertex index.
        vertex: usize,
        /// Selected initial occurrence index.
        slot: usize,
    },
}

/// A complete presentation whose labels are exact modeled states.
///
/// The borrowed model must satisfy `Model`'s deterministic enumeration contract.
/// A row's end marker counts toward `row_inspections`. Each enabled occurrence
/// has exactly one generator; vertices may still have equal state labels.
/// The view owns its states and admitted actions and borrows the model for
/// `'model`. Paths and vertices borrow this exact view's carrier; equal labels
/// or incidence do not identify carriers. Initiality is admitted separately by
/// [`Self::root`]. Operations require action equality without a `Clone` bound.
pub struct ClosedView<'model, M: Model, const V: usize, const A: usize> {
    model: &'model M,
    quiver: Quiv<M::State, V, A>,
    slots: [usize; A],
    // Admission retains one actual action per generator, in generator order.
    actions: Vec<M::Action>,
}

impl<'model, M: Model, const V: usize, const A: usize> ClosedView<'model, M, V, A>
where
    M::Action: Eq,
{
    /// Admit every represented outgoing row and retain its actual actions.
    ///
    /// `states` supplies vertex labels; `arrows` supplies generator endpoints;
    /// `slots[arrow]` selects that generator's successor occurrence at its source.
    /// `row_inspections` is a separate allowance for each vertex, including
    /// disabled slots and the first [`Successor::End`]. Each enabled occurrence
    /// before that end must have exactly one generator with the actual target.
    /// The view owns the supplied states and observed actions and borrows `model`.
    /// It does not require those states to be initial or reachable.
    ///
    /// # Errors
    /// Returns [`AdmissionError`] for invalid incidence, model refusal, an
    /// incomplete row, a missing or repeated occurrence, a wrong target, or a
    /// generator that was not observed as enabled.
    pub fn new(
        model: &'model M,
        states: [M::State; V],
        arrows: [Incidence; A],
        slots: [usize; A],
        row_inspections: usize,
    ) -> Result<Self, AdmissionError<M::Error>> {
        let quiver = match Quiv::new(states, arrows) {
            Ok(quiver) => quiver,
            Err(error) => return Err(AdmissionError::Incidence(error)),
        };
        let observed = Self::admit_rows(model, &quiver, &slots, row_inspections)?;
        let actions = Self::collect_actions(observed, &slots)?;
        Ok(Self {
            model,
            quiver,
            slots,
            actions,
        })
    }

    fn matching_arrow(
        incidences: &[Incidence; A],
        slots: &[usize; A],
        vertex: usize,
        slot: usize,
    ) -> Result<usize, AdmissionError<M::Error>> {
        let mut selected = None;
        for (arrow, incidence) in incidences.iter().enumerate() {
            if incidence.source() == vertex && slots[arrow] == slot {
                if selected.is_some() {
                    return Err(AdmissionError::RepeatedOccurrence { vertex, slot });
                }
                selected = Some(arrow);
            }
        }
        let Some(arrow) = selected else {
            return Err(AdmissionError::MissingOccurrence { vertex, slot });
        };
        Ok(arrow)
    }

    // Separate loops let extraction retain early refusal and the first row end.
    // Moving the accumulator retains non-Clone actions without nested mutable loans.
    fn admit_rows(
        model: &M,
        quiver: &Quiv<M::State, V, A>,
        slots: &[usize; A],
        inspections: usize,
    ) -> Result<[Option<M::Action>; A], AdmissionError<M::Error>> {
        let mut observed = [const { None }; A];
        for vertex in 0..V {
            observed = Self::admit_row(model, quiver, slots, observed, vertex, inspections)?;
        }
        Ok(observed)
    }

    fn admit_row(
        model: &M,
        quiver: &Quiv<M::State, V, A>,
        slots: &[usize; A],
        mut observed: [Option<M::Action>; A],
        vertex: usize,
        inspections: usize,
    ) -> Result<[Option<M::Action>; A], AdmissionError<M::Error>> {
        for slot in 0..inspections {
            match model.successor(&quiver.labels()[vertex], slot) {
                Err(error) => {
                    return Err(AdmissionError::Model {
                        vertex,
                        slot,
                        error,
                    });
                }
                Ok(Successor::End) => return Ok(observed),
                Ok(Successor::Disabled) => {}
                Ok(Successor::Step { action, state }) => {
                    let arrow = Self::matching_arrow(quiver.incidences(), slots, vertex, slot)?;
                    if state != quiver.labels()[quiver.incidences()[arrow].target()] {
                        return Err(AdmissionError::WrongTarget { arrow });
                    }
                    observed[arrow] = Some(action);
                }
            }
        }
        Err(AdmissionError::RowBudget {
            vertex,
            inspections,
        })
    }

    fn collect_actions(
        observed: [Option<M::Action>; A],
        slots: &[usize; A],
    ) -> Result<Vec<M::Action>, AdmissionError<M::Error>> {
        let mut actions = Vec::with_capacity(A);
        for (arrow, observed) in observed.into_iter().enumerate() {
            match observed {
                Some(action) => actions.push(action),
                None => {
                    return Err(AdmissionError::UnobservedOccurrence {
                        arrow,
                        slot: slots[arrow],
                    });
                }
            }
        }
        Ok(actions)
    }

    pub(crate) const fn quiver(&self) -> &Quiv<M::State, V, A> {
        &self.quiver
    }

    /// Admit an entire generator word starting at `source` on this exact view.
    ///
    /// The returned path borrows the view and owns its copied generator indices;
    /// it does not borrow `word`. `CAP` bounds the number of stored generators.
    /// An empty word is the source's identity path. This performs no model calls;
    /// initiality is admitted separately by [`Self::root`].
    ///
    /// # Errors
    /// Returns [`PathError`] for an unknown source or generator, disconnected
    /// generators, or a word exceeding `CAP`. The word is never truncated.
    pub fn path<const CAP: usize>(
        &self,
        source: usize,
        word: &[usize],
    ) -> Result<Path<'_, M::State, V, A, CAP>, PathError> {
        self.quiver.path(source, word)
    }

    /// Admit an initial occurrence only after its complete successful prefix.
    ///
    /// The selected slot counts toward `initial_inspections`. An earlier end
    /// marker or error refuses admission; budget exhaustion supplies no root.
    /// The returned vertex borrows this view's exact carrier. This checks
    /// initiality separately from path or word interpretation; it need not
    /// exhaust the initial enumeration after the selected occurrence.
    ///
    /// # Errors
    /// Returns [`RootError`] for an unknown vertex, a model refusal or end marker
    /// in the required prefix, an exhausted allowance, or a mismatched state.
    pub fn root(
        &self,
        vertex: usize,
        initial_slot: usize,
        initial_inspections: usize,
    ) -> Result<Vertex<'_, M::State, V, A>, RootError<M::Error>> {
        let Some(admitted) = self.quiver.vertex(vertex) else {
            return Err(RootError::UnknownVertex { vertex });
        };
        match Self::admit_initial(
            self.model,
            admitted.label(),
            vertex,
            initial_slot,
            initial_inspections,
        ) {
            Ok(()) => Ok(admitted),
            Err(error) => Err(error),
        }
    }

    fn admit_initial(
        model: &M,
        expected: &M::State,
        vertex: usize,
        initial_slot: usize,
        inspections: usize,
    ) -> Result<(), RootError<M::Error>> {
        for slot in 0..inspections {
            match model.initial(slot) {
                Err(error) => return Err(RootError::Model { slot, error }),
                Ok(None) => return Err(RootError::MissingInitial { slot }),
                Ok(Some(state)) if slot == initial_slot => {
                    return if state == *expected {
                        Ok(())
                    } else {
                        Err(RootError::WrongState { vertex, slot })
                    };
                }
                Ok(Some(_)) => {}
            }
        }
        Err(RootError::InspectionBudget {
            requested_slot: initial_slot,
            inspections,
        })
    }

    /// Reinterpret every occurrence and retain the actual action word.
    ///
    /// Rechecking refuses changed actions or targets, and disabled occurrences,
    /// without replacing the path. Interpretation performs at most `CAP`
    /// successor calls and owns one newly observed action per path occurrence,
    /// in path order, without cloning actions. The execution borrows this view.
    /// Initiality is admitted separately by [`Self::root`].
    ///
    /// # Errors
    /// Returns [`InterpretationError::WrongQuiver`] before any model call if the
    /// path borrows another carrier, including a structurally equal one. Returns
    /// a model error or changed-occurrence error if any retained slot fails rechecking.
    pub fn interpret<'view, const CAP: usize>(
        &'view self,
        path: Path<'view, M::State, V, A, CAP>,
    ) -> InterpretedPath<'view, M, V, A, CAP> {
        if !ptr::eq(path.quiv(), &raw const self.quiver) {
            return Err(InterpretationError::WrongQuiver);
        }
        let actions = Self::recheck_actions(
            self.model,
            &self.quiver,
            &self.slots,
            &self.actions,
            path.arrow_indices(),
        )?;
        Ok(Execution { path, actions })
    }

    /// Admit and reinterpret a word on this view, retaining its exact path.
    ///
    /// Word admission precedes all successor calls. The returned execution
    /// borrows this view and owns its generator indices and newly observed
    /// actions, without borrowing the input word or cloning actions. It performs
    /// at most `CAP` successor calls. Initiality is admitted by [`Self::root`].
    ///
    /// # Errors
    /// Returns [`WordError::Path`] if the entire word fails admission, or
    /// [`WordError::Recheck`] if a retained slot reports a model error or changes.
    pub fn interpret_word<'view, const CAP: usize>(
        &'view self,
        source: usize,
        word: &[usize],
    ) -> InterpretedWord<'view, M, V, A, CAP> {
        let path = match self.path::<CAP>(source, word) {
            Ok(path) => path,
            Err(error) => return Err(WordError::Path(error)),
        };
        let actions = match Self::recheck_actions(
            self.model,
            &self.quiver,
            &self.slots,
            &self.actions,
            path.arrow_indices(),
        ) {
            Ok(actions) => actions,
            Err(error) => return Err(WordError::Recheck(error)),
        };
        Ok(Execution { path, actions })
    }

    // Both callers admit every index against this view before rechecking rows.
    fn recheck_actions(
        model: &M,
        quiver: &Quiv<M::State, V, A>,
        slots: &[usize; A],
        admitted_actions: &[M::Action],
        word: &[usize],
    ) -> Result<Vec<M::Action>, RecheckError<M::Error>> {
        let mut actions = Vec::with_capacity(word.len());
        for &arrow in word {
            let incidence = quiver.incidences()[arrow];
            let result = model.successor(&quiver.labels()[incidence.source()], slots[arrow]);
            match result {
                Err(error) => return Err(RecheckError::Model { arrow, error }),
                Ok(Successor::Step { action, state })
                    if state == quiver.labels()[incidence.target()]
                        && action == admitted_actions[arrow] =>
                {
                    actions.push(action);
                }
                Ok(_) => return Err(RecheckError::ChangedOccurrence { arrow }),
            }
        }
        Ok(actions)
    }

    /// Classify a represented state only through its complete admitted row.
    ///
    /// A generator makes the vertex [`Terminal::Live`]. Otherwise `finality`
    /// decides between final and nonfinal, with one policy call. This performs
    /// no successor calls and relies on the model's deterministic contract.
    /// Classification does not establish initiality or reachability.
    ///
    /// # Errors
    /// Returns [`InterpretationError::WrongQuiver`] without calling `finality`
    /// if the vertex borrows another carrier, even a structurally equal one.
    pub fn terminal<F: Final<M::State>>(
        &self,
        vertex: Vertex<'_, M::State, V, A>,
        finality: &F,
    ) -> Result<Terminal<F::Refusal>, InterpretationError<M::Error>> {
        if !ptr::eq(vertex.quiv(), &raw const self.quiver) {
            return Err(InterpretationError::WrongQuiver);
        }
        Ok(self.classify_vertex(vertex, finality))
    }

    /// Classify an index on this view; a missing vertex performs no policy call.
    ///
    /// Returns `None` for an unknown index. Otherwise uses the admitted row and
    /// the same finality policy as [`Self::terminal`], without successor calls.
    /// Classification does not establish initiality or reachability.
    pub fn terminal_at<F: Final<M::State>>(
        &self,
        index: usize,
        finality: &F,
    ) -> Option<Terminal<F::Refusal>> {
        let vertex = self.quiver.vertex(index)?;
        Some(self.classify_vertex(vertex, finality))
    }

    fn classify_vertex<F: Final<M::State>>(
        &self,
        vertex: Vertex<'_, M::State, V, A>,
        finality: &F,
    ) -> Terminal<F::Refusal> {
        if Self::has_outgoing(self.quiver.incidences(), vertex.index()) {
            return Terminal::Live;
        }
        match finality.accepts(vertex.label()) {
            Ok(()) => Terminal::Final,
            Err(refusal) => Terminal::NonFinal(refusal),
        }
    }

    #[allow(
        clippy::needless_range_loop,
        reason = "numeric incidence reads retain the pinned extracted scan"
    )]
    fn has_outgoing(incidences: &[Incidence; A], vertex: usize) -> bool {
        for arrow in 0..A {
            if incidences[arrow].source() == vertex {
                return true;
            }
        }
        false
    }
}

/// Terminal classification is distinct from reachability and native deadlock.
#[derive(Debug, PartialEq, Eq)]
pub enum Terminal<R> {
    /// The admitted row contains at least one enabled generator.
    Live,
    /// The admitted row has no generator and the finality policy accepts its state.
    Final,
    /// The admitted row has no generator and the finality policy refuses its state.
    NonFinal(
        /// The policy's refusal diagnostic.
        R,
    ),
}

/// The retained generating path beside its actual interpreted action word.
///
/// The path borrows the admitted view's exact carrier for `'view`. The execution
/// owns the actions returned by rechecking each path occurrence, in path order,
/// without requiring actions or states to implement `Clone`. Interpretation
/// leaves initiality to [`ClosedView::root`].
pub struct Execution<'view, M: Model, const V: usize, const A: usize, const CAP: usize> {
    path: Path<'view, M::State, V, A, CAP>,
    actions: Vec<M::Action>,
}

impl<'view, M: Model, const V: usize, const A: usize, const CAP: usize>
    Execution<'view, M, V, A, CAP>
{
    /// Copy the retained path, borrowing its exact carrier for `'view`.
    ///
    /// This retains the source and full generator word without cloning states.
    #[must_use]
    pub const fn path(&self) -> Path<'view, M::State, V, A, CAP> {
        self.path
    }

    /// Borrow the owned action word in retained path-occurrence order.
    ///
    /// Repeated generator occurrences retain separate observed action values.
    #[must_use]
    pub fn actions(&self) -> &[M::Action] {
        &self.actions
    }
}

#[cfg(test)]
mod tests;
