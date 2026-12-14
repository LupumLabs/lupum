extern crate alloc;

use alloc::vec;
use alloc::vec::Vec;
use core::cell::{Cell, RefCell};
use core::convert::Infallible;

use potentia::{Endpoint, Incidence, PathError, QuivError};
use proptest::prelude::*;

use crate::deadlock::{LockId, LockState, Op, Programs, ThreadId, Unfinished, join};
use crate::kripke::Successor::{Disabled, End, Step};
use crate::kripke::{AnyTerminal, Final, Model, NoTerminal, Successor, Terminated};

use super::{
    AdmissionError, ClosedView, InterpretationError, RecheckError, RootError, Terminal, WordError,
};

const A: LockId = LockId::new(0);
const B: LockId = LockId::new(1);
const DIAMOND: [Incidence; 4] = [
    Incidence::new(0, 1),
    Incidence::new(0, 2),
    Incidence::new(1, 3),
    Incidence::new(2, 3),
];
const DIAMOND_SLOTS: [usize; 4] = [0, 1, 1, 0];

fn lock_step(programs: &Programs, state: &LockState, slot: usize) -> (ThreadId, LockState) {
    match programs.successor(state, slot).unwrap() {
        Successor::Step { action, state } => {
            assert_eq!(action.index(), slot);
            (action, state)
        }
        other => panic!("expected lock step at slot {slot}, found {other:?}"),
    }
}

fn diamond_states(programs: &Programs) -> [LockState; 4] {
    let initial = programs.initial(0).unwrap().unwrap();
    let (_, left) = lock_step(programs, &initial, 0);
    let (_, right) = lock_step(programs, &initial, 1);
    let (_, finish_left) = lock_step(programs, &left, 1);
    let (_, finish_right) = lock_step(programs, &right, 0);
    assert_eq!(finish_left, finish_right);
    [initial, left, right, finish_left]
}

fn independent_acquires() -> Programs {
    Programs::new(2, vec![vec![Op::Acquire(A)], vec![Op::Acquire(B)]]).unwrap()
}

#[test]
fn independent_lock_acquisitions_keep_both_exact_orders() {
    let programs = independent_acquires();
    let view = ClosedView::new(
        &programs,
        diamond_states(&programs),
        DIAMOND,
        DIAMOND_SLOTS,
        3,
    )
    .unwrap();
    let root = view.root(0, 0, 1).unwrap();
    let (thread_a, _) = lock_step(&programs, root.label(), 0);
    let (thread_b, _) = lock_step(&programs, root.label(), 1);
    let left = view.path::<2>(root.index(), &[0, 2]).unwrap();
    let right = view.path::<2>(root.index(), &[1, 3]).unwrap();
    assert_eq!(left.target(), right.target());
    assert_ne!(left, right);

    let left_run = view.interpret(left).unwrap();
    let right_run = view.interpret(right).unwrap();
    assert_eq!(left_run.path(), left);
    assert_eq!(right_run.path(), right);
    assert_eq!(left_run.path().arrow_indices(), &[0, 2]);
    assert_eq!(right_run.path().arrow_indices(), &[1, 3]);
    assert_eq!(left_run.actions(), &[thread_a, thread_b]);
    assert_eq!(right_run.actions(), &[thread_b, thread_a]);
    assert_ne!(left_run.actions(), right_run.actions());
    assert_eq!(view.terminal(root, &programs), Ok(Terminal::Live));
    assert_eq!(view.terminal(left.target(), &programs), Ok(Terminal::Final));
    assert_eq!(left.target().label().holder(A), Some(thread_a));
    assert_eq!(left.target().label().holder(B), Some(thread_b));
}

#[test]
fn interpretation_preserves_units_and_action_concatenation() {
    let programs = independent_acquires();
    let view = ClosedView::new(
        &programs,
        diamond_states(&programs),
        DIAMOND,
        DIAMOND_SLOTS,
        3,
    )
    .unwrap();
    let first = view.path::<2>(0, &[0]).unwrap();
    let second = view.path::<2>(1, &[2]).unwrap();
    let joined = first.then(&second).unwrap();
    let source_unit = first.source().identity::<2>();
    let target_unit = joined.target().identity::<2>();
    assert_eq!(source_unit.then(&joined), Ok(joined));
    assert_eq!(joined.then(&target_unit), Ok(joined));
    assert_eq!(joined, view.path::<2>(0, &[0, 2]).unwrap());

    let first_run = view.interpret(first).unwrap();
    let second_run = view.interpret(second).unwrap();
    let joined_run = view.interpret(joined).unwrap();
    let actions: Vec<_> = first_run
        .actions()
        .iter()
        .chain(second_run.actions())
        .copied()
        .collect();
    assert_eq!(joined_run.path(), joined);
    assert_eq!(joined_run.actions(), actions);
    for unit in [source_unit, target_unit] {
        let run = view.interpret(unit).unwrap();
        assert_eq!(run.path(), unit);
        assert_eq!(run.actions(), &[] as &[ThreadId]);
    }
    let zero_capacity = view.root(0, 0, 1).unwrap().identity::<0>();
    assert_eq!(view.interpret(zero_capacity).unwrap().path(), source_unit);
}

#[test]
fn word_interpretation_agrees_with_retained_paths_for_units_and_branches() {
    let programs = independent_acquires();
    let view = ClosedView::new(
        &programs,
        diamond_states(&programs),
        DIAMOND,
        DIAMOND_SLOTS,
        3,
    )
    .unwrap();
    for (source, word) in [
        (0, &[] as &[usize]),
        (3, &[]),
        (0, &[0, 2]),
        (0, &[1, 3]),
        (1, &[2]),
    ] {
        let path = view.path::<2>(source, word).unwrap();
        let retained = view.interpret(path).unwrap();
        let admitted = view.interpret_word::<2>(source, word).unwrap();
        assert_eq!(admitted.path(), retained.path());
        assert_eq!(admitted.actions(), retained.actions());
    }
    let unit = view.interpret_word::<0>(3, &[]).unwrap();
    assert_eq!(unit.path(), view.path::<0>(3, &[]).unwrap());
    assert_eq!(unit.actions(), []);
}

#[test]
fn self_reacquire_stays_blocked_while_disjoint_peer_advances() {
    let programs = Programs::new(
        2,
        vec![vec![Op::Acquire(A), Op::Acquire(A)], vec![Op::Acquire(B)]],
    )
    .unwrap();
    let view = ClosedView::new(
        &programs,
        diamond_states(&programs),
        DIAMOND,
        DIAMOND_SLOTS,
        3,
    )
    .unwrap();
    let blocked = view.quiver().vertex(1).unwrap();
    let (thread_a, _) = lock_step(&programs, view.root(0, 0, 1).unwrap().label(), 0);
    assert_eq!(
        programs.successor(blocked.label(), 0),
        Ok(Successor::Disabled)
    );
    assert_eq!(view.terminal(blocked, &programs), Ok(Terminal::Live));

    let peer_path = view.path::<1>(blocked.index(), &[2]).unwrap();
    let peer_run = view.interpret(peer_path).unwrap();
    assert_eq!(peer_run.actions()[0].index(), 1);
    let exhausted = peer_run.path().target();
    assert_eq!(blocked.label().position(thread_a), Some(1));
    assert_eq!(exhausted.label().position(thread_a), Some(1));
    assert_eq!(exhausted.label().holder(A), Some(thread_a));
    assert_eq!(
        programs.successor(exhausted.label(), 0),
        Ok(Successor::Disabled)
    );
    assert_eq!(
        programs.successor(exhausted.label(), 1),
        Ok(Successor::Disabled)
    );
    assert_eq!(programs.successor(exhausted.label(), 2), Ok(Successor::End));
    assert_eq!(
        view.terminal(exhausted, &programs),
        Ok(Terminal::NonFinal(Unfinished { thread: thread_a }))
    );
}

#[test]
fn terminal_nonfinal_requires_the_actual_end_marker() {
    let programs = Programs::new(
        2,
        vec![vec![Op::Acquire(A), Op::Acquire(A)], vec![Op::Acquire(B)]],
    )
    .unwrap();
    let [initial, _, _, exhausted] = diamond_states(&programs);
    let (thread_a, _) = lock_step(&programs, &initial, 0);
    assert_eq!(
        ClosedView::new(&programs, [exhausted.clone()], [], [], 2).err(),
        Some(AdmissionError::RowBudget {
            vertex: 0,
            inspections: 2
        })
    );
    let complete = ClosedView::new(&programs, [exhausted], [], [], 3).unwrap();
    assert_eq!(
        complete.root(0, 0, 1),
        Err(RootError::WrongState { vertex: 0, slot: 0 })
    );
    assert_eq!(
        complete.terminal(complete.quiver().vertex(0).unwrap(), &programs),
        Ok(Terminal::NonFinal(Unfinished { thread: thread_a }))
    );
}

#[test]
fn join_interpretation_retains_consumption_and_terminal_designation() {
    let target = join::JoinTarget::new(1);
    for repeated in [false, true] {
        let mut caller = vec![join::Op::Join(target)];
        if repeated {
            caller.push(join::Op::Join(target));
        }
        let programs = join::Programs::new(0, vec![caller, vec![]]).unwrap();
        let initial = programs.initial(0).unwrap().unwrap();
        let Successor::Step { action, state } = programs.successor(&initial, 0).unwrap() else {
            panic!("a finished peer must have a consumable completion")
        };
        assert_eq!(initial.joined(target), Some(false));
        assert_eq!(state.joined(target), Some(true));
        assert_eq!(state.position(action), Some(1));
        assert_eq!(programs.successor(&state, 0), Ok(Successor::Disabled));
        let view =
            ClosedView::new(&programs, [initial, state], [Incidence::new(0, 1)], [0], 3).unwrap();
        let path = view
            .path::<1>(view.root(0, 0, 1).unwrap().index(), &[0])
            .unwrap();
        let run = view.interpret(path).unwrap();
        assert_eq!(run.path(), path);
        assert_eq!(run.actions(), &[action]);
        assert_eq!(view.terminal(path.source(), &programs), Ok(Terminal::Live));
        let expected = if repeated {
            Terminal::NonFinal(join::FinalRefusal::Unfinished { thread: action })
        } else {
            Terminal::Final
        };
        assert_eq!(view.terminal(path.target(), &programs), Ok(expected));
    }
}

/// Each table entry is one successor slot; nonmatching source rows disable it.
struct FiniteRows<'a> {
    roots: &'a [u8],
    edges: &'a [(u8, u8, u8)],
}

impl Model for FiniteRows<'_> {
    type State = u8;
    type Action = u8;
    type Error = Infallible;

    fn initial(&self, index: usize) -> Result<Option<u8>, Infallible> {
        Ok(self.roots.get(index).copied())
    }

    fn successor(&self, state: &u8, index: usize) -> Result<Successor<u8, u8>, Infallible> {
        Ok(self
            .edges
            .get(index)
            .map_or(Successor::End, |&(source, action, target)| {
                if source == *state {
                    Successor::Step {
                        action,
                        state: target,
                    }
                } else {
                    Successor::Disabled
                }
            }))
    }
}

struct RecordingFinal {
    calls: RefCell<Vec<u8>>,
    accepted: u8,
}

impl RecordingFinal {
    fn accepting(accepted: u8) -> Self {
        Self {
            calls: RefCell::new(Vec::new()),
            accepted,
        }
    }
}

impl Final<u8> for RecordingFinal {
    type Refusal = u8;

    fn accepts(&self, state: &u8) -> Result<(), u8> {
        self.calls.borrow_mut().push(*state);
        if *state == self.accepted {
            Ok(())
        } else {
            Err(*state)
        }
    }
}

type RowReply = Result<Successor<u8, u8>, &'static str>;

struct RecordedRows<'a> {
    rows: &'a [&'a [RowReply]],
    inspected: RefCell<Vec<(u8, usize)>>,
    initial_inspected: Cell<bool>,
    reply_override: Cell<Option<(u8, usize, RowReply)>>,
}

impl<'a> RecordedRows<'a> {
    const fn new(rows: &'a [&'a [RowReply]]) -> Self {
        Self {
            rows,
            inspected: RefCell::new(Vec::new()),
            initial_inspected: Cell::new(false),
            reply_override: Cell::new(None),
        }
    }
}

impl Model for RecordedRows<'_> {
    type State = u8;
    type Action = u8;
    type Error = &'static str;

    fn initial(&self, index: usize) -> Result<Option<u8>, &'static str> {
        self.initial_inspected.set(true);
        Ok((index == 0).then_some(0))
    }

    fn successor(&self, state: &u8, index: usize) -> RowReply {
        self.inspected.borrow_mut().push((*state, index));
        if let Some((at, slot, reply)) = self.reply_override.get()
            && at == *state
            && slot == index
        {
            return reply;
        }
        self.rows
            .get(usize::from(*state))
            .and_then(|row| row.get(index))
            .copied()
            .unwrap_or(Err("outside supplied rows"))
    }
}

#[test]
fn word_admission_failures_precede_all_successor_rechecks() {
    let model = RecordedRows::new(&[
        &[
            Ok(Step {
                action: 7,
                state: 1,
            }),
            Ok(End),
        ],
        &[
            Ok(Disabled),
            Ok(Step {
                action: 8,
                state: 0,
            }),
            Ok(End),
        ],
    ]);
    let view = ClosedView::new(
        &model,
        [0, 1],
        [Incidence::new(0, 1), Incidence::new(1, 0)],
        [0, 1],
        3,
    )
    .unwrap();
    model.inspected.borrow_mut().clear();
    for (source, word, refusal) in [
        (
            2,
            &[] as &[usize],
            PathError::VertexOutOfBounds {
                vertex: 2,
                vertices: 2,
            },
        ),
        (
            0,
            &[0, 1, 0],
            PathError::Capacity {
                needed: 3,
                capacity: 2,
            },
        ),
        (
            0,
            &[0, 2],
            PathError::ArrowOutOfBounds {
                position: 1,
                arrow: 2,
                arrows: 2,
            },
        ),
        (
            0,
            &[0, 0],
            PathError::Disconnected {
                position: 1,
                expected: 1,
                actual: 0,
            },
        ),
    ] {
        assert_eq!(
            view.interpret_word::<2>(source, word).err(),
            Some(WordError::Path(refusal))
        );
        assert!(model.inspected.borrow().is_empty());
        assert!(!model.initial_inspected.get());
    }
}

#[test]
fn word_rechecks_report_first_failing_generator_and_exact_query_prefix() {
    let model = RecordedRows::new(&[
        &[
            Ok(Step {
                action: 10,
                state: 1,
            }),
            Ok(End),
        ],
        &[
            Ok(Disabled),
            Ok(Step {
                action: 20,
                state: 2,
            }),
            Ok(End),
        ],
        &[
            Ok(Step {
                action: 30,
                state: 0,
            }),
            Ok(End),
        ],
    ]);
    let view = ClosedView::new(
        &model,
        [0, 1, 2],
        [
            Incidence::new(1, 2),
            Incidence::new(2, 0),
            Incidence::new(0, 1),
        ],
        [1, 0, 0],
        3,
    )
    .unwrap();
    let word = [2, 0, 1, 2];
    // Deliberate model changes exercise each rechecking refusal after one good step.
    for reply in [
        Ok(Step {
            action: 20,
            state: 0,
        }),
        Ok(Step {
            action: 21,
            state: 2,
        }),
        Ok(Disabled),
        Ok(End),
        Err("recheck refused"),
    ] {
        model.reply_override.set(Some((1, 1, reply)));
        model.inspected.borrow_mut().clear();
        let refusal = match reply {
            Err(error) => RecheckError::Model { arrow: 0, error },
            Ok(_) => RecheckError::ChangedOccurrence { arrow: 0 },
        };
        assert_eq!(
            view.interpret_word::<4>(0, &word).err(),
            Some(WordError::Recheck(refusal))
        );
        assert_eq!(model.inspected.borrow().as_slice(), &[(0, 0), (1, 1)]);
    }
    model.reply_override.set(None);
    model.inspected.borrow_mut().clear();
    let run = view.interpret_word::<4>(0, &word).unwrap();
    assert_eq!(run.path(), view.path::<4>(0, &word).unwrap());
    assert_eq!(run.actions(), &[10, 20, 30, 10]);
    assert_eq!(
        model.inspected.borrow().as_slice(),
        &[(0, 0), (1, 1), (2, 0), (0, 0)]
    );
    assert!(!model.initial_inspected.get());
}

#[test]
fn word_execution_outlives_mutated_and_dropped_input() {
    let model = FiniteRows {
        roots: &[0],
        edges: &[(0, 7, 1), (1, 8, 0)],
    };
    let view = ClosedView::new(
        &model,
        [0, 1],
        [Incidence::new(0, 1), Incidence::new(1, 0)],
        [0, 1],
        3,
    )
    .unwrap();
    let mut word = vec![0, 1, 0];
    let run = view.interpret_word::<3>(0, &word).unwrap();
    word[0] = usize::MAX;
    word.clear();
    drop(word);
    assert_eq!(run.path(), view.path::<3>(0, &[0, 1, 0]).unwrap());
    assert_eq!(run.actions(), &[7, 8, 7]);
}

#[test]
fn admission_inspects_vertex_major_slots_only_through_each_first_end() {
    let model = RecordedRows::new(&[
        &[
            Ok(Disabled),
            Ok(Step {
                action: 11,
                state: 1,
            }),
            Ok(End),
            Err("after first row end"),
        ],
        &[
            Ok(End),
            Ok(Step {
                action: 99,
                state: 2,
            }),
        ],
        &[
            Ok(Step {
                action: 22,
                state: 0,
            }),
            Ok(Disabled),
            Ok(Disabled),
            Ok(End),
            Err("after last row end"),
        ],
    ]);
    let _view = ClosedView::new(
        &model,
        [0, 1, 2],
        [Incidence::new(2, 0), Incidence::new(0, 1)],
        [0, 1],
        5,
    )
    .unwrap();
    assert_eq!(
        model.inspected.borrow().as_slice(),
        &[
            (0, 0),
            (0, 1),
            (0, 2),
            (1, 0),
            (2, 0),
            (2, 1),
            (2, 2),
            (2, 3)
        ]
    );
}

#[test]
fn first_admission_model_error_stops_later_slots_and_vertices() {
    let model = RecordedRows::new(&[
        &[Ok(Disabled), Ok(End)],
        &[
            Ok(Disabled),
            Err("first model refusal"),
            Err("later slot refusal"),
        ],
        &[Err("later vertex refusal")],
    ]);
    assert_eq!(
        ClosedView::new(&model, [0, 1, 2], [], [], 3).err(),
        Some(AdmissionError::Model {
            vertex: 1,
            slot: 1,
            error: "first model refusal"
        })
    );
    assert_eq!(
        model.inspected.borrow().as_slice(),
        &[(0, 0), (0, 1), (1, 0), (1, 1)]
    );
}

#[test]
fn first_admission_refusal_stops_enumeration_with_duplicate_before_wrong_target() {
    for (arrows, slots, refusal) in [
        (
            [Incidence::new(2, 2), Incidence::new(2, 2)],
            [0, 1],
            AdmissionError::MissingOccurrence { vertex: 1, slot: 1 },
        ),
        (
            // Both duplicated incidences also have the wrong target.
            [Incidence::new(1, 1), Incidence::new(1, 1)],
            [1, 1],
            AdmissionError::RepeatedOccurrence { vertex: 1, slot: 1 },
        ),
        (
            [Incidence::new(1, 1), Incidence::new(2, 2)],
            [1, 0],
            AdmissionError::WrongTarget { arrow: 0 },
        ),
    ] {
        let model = RecordedRows::new(&[
            &[Ok(End)],
            &[
                Ok(Disabled),
                Ok(Step {
                    action: 7,
                    state: 2,
                }),
                Err("later slot refusal"),
            ],
            &[Err("later vertex refusal")],
        ]);
        assert_eq!(
            ClosedView::new(&model, [0, 1, 2], arrows, slots, 3).err(),
            Some(refusal)
        );
        assert_eq!(
            model.inspected.borrow().as_slice(),
            &[(0, 0), (1, 0), (1, 1)]
        );
    }
}

#[test]
fn invalid_incidence_precedes_any_model_inspection() {
    for (incidence, endpoint) in [
        (Incidence::new(2, 1), Endpoint::Source),
        (Incidence::new(0, 2), Endpoint::Target),
    ] {
        let model = RecordedRows::new(&[&[Err("must not inspect")]]);
        assert_eq!(
            ClosedView::new(&model, [0, 1], [incidence], [0], 1).err(),
            Some(AdmissionError::Incidence(QuivError {
                arrow: 0,
                endpoint,
                vertex: 2,
                vertices: 2
            }))
        );
        assert!(model.inspected.borrow().is_empty());
        assert!(!model.initial_inspected.get());
    }
}

#[test]
fn admission_and_interpretation_retain_ordered_owned_non_clone_actions() {
    #[derive(Debug, PartialEq, Eq)]
    struct OwnedAction(Vec<u8>);

    struct OwnedActions;

    impl Model for OwnedActions {
        type State = u8;
        type Action = OwnedAction;
        type Error = Infallible;

        fn initial(&self, index: usize) -> Result<Option<u8>, Infallible> {
            Ok((index == 0).then_some(0))
        }

        fn successor(
            &self,
            state: &u8,
            index: usize,
        ) -> Result<Successor<u8, OwnedAction>, Infallible> {
            Ok(match (*state, index) {
                (0, 0) => Step {
                    action: OwnedAction(vec![0, 10]),
                    state: 1,
                },
                (1, 1) => Step {
                    action: OwnedAction(vec![1, 20]),
                    state: 2,
                },
                (2, 0) => Step {
                    action: OwnedAction(vec![2, 30]),
                    state: 0,
                },
                (_, 0 | 1) => Disabled,
                _ => End,
            })
        }
    }

    let view = ClosedView::new(
        &OwnedActions,
        [0, 1, 2],
        [
            Incidence::new(1, 2),
            Incidence::new(2, 0),
            Incidence::new(0, 1),
        ],
        [1, 0, 0],
        3,
    )
    .unwrap();
    let path = view.path::<4>(0, &[2, 0, 1, 2]).unwrap();
    let run = view.interpret(path).unwrap();
    assert_eq!(run.path(), path);
    let word_run = view.interpret_word::<4>(0, &[2, 0, 1, 2]).unwrap();
    assert_eq!(word_run.path(), run.path());
    assert_eq!(word_run.actions(), run.actions());
    assert_eq!(
        run.actions(),
        &[
            OwnedAction(vec![0, 10]),
            OwnedAction(vec![1, 20]),
            OwnedAction(vec![2, 30]),
            OwnedAction(vec![0, 10]),
        ]
    );
}

#[test]
fn parallel_equal_steps_retain_distinct_occurrence_words() {
    let model = FiniteRows {
        roots: &[0],
        edges: &[(0, 7, 1), (0, 7, 1)],
    };
    let view = ClosedView::new(
        &model,
        [0, 1],
        [Incidence::new(0, 1), Incidence::new(0, 1)],
        [1, 0],
        3,
    )
    .unwrap();
    let first = view.path::<1>(0, &[0]).unwrap();
    let second = view.path::<1>(0, &[1]).unwrap();
    assert_eq!(first.source(), second.source());
    assert_eq!(first.target(), second.target());
    assert_ne!(first, second);
    let first_run = view.interpret(first).unwrap();
    let second_run = view.interpret(second).unwrap();
    assert_eq!(first_run.actions(), &[7]);
    assert_eq!(first_run.actions(), second_run.actions());
    assert_eq!(first_run.path(), first);
    assert_eq!(second_run.path(), second);
    assert_ne!(first_run.path(), second_run.path());
}

#[test]
fn equal_state_labels_require_each_objects_complete_row() {
    let model = FiniteRows {
        roots: &[0],
        edges: &[(0, 7, 1)],
    };
    let view = ClosedView::new(
        &model,
        [0, 0, 1],
        [Incidence::new(0, 2), Incidence::new(1, 2)],
        [0, 0],
        2,
    )
    .unwrap();
    let first = view.root(0, 0, 1).unwrap();
    let second = view.root(1, 0, 1).unwrap();
    assert_eq!(first.label(), second.label());
    assert_ne!(first, second);
    let first_path = view.path::<1>(first.index(), &[0]).unwrap();
    let second_path = view.path::<1>(second.index(), &[1]).unwrap();
    assert_eq!(first_path.target(), second_path.target());
    assert_ne!(first_path, second_path);
    assert_eq!(view.interpret(first_path).unwrap().actions(), &[7]);
    assert_eq!(view.interpret(second_path).unwrap().actions(), &[7]);
    assert_eq!(
        ClosedView::new(&model, [0, 0, 1], [Incidence::new(0, 2)], [0], 2).err(),
        Some(AdmissionError::MissingOccurrence { vertex: 1, slot: 0 })
    );
}

#[test]
fn a_loop_keeps_its_generator_and_action_distinct_from_identity() {
    let model = FiniteRows {
        roots: &[0],
        edges: &[(0, 9, 0)],
    };
    let view = ClosedView::new(&model, [0], [Incidence::new(0, 0)], [0], 2).unwrap();
    let vertex = view.root(0, 0, 1).unwrap();
    let unit = vertex.identity::<1>();
    let step = view.path::<1>(0, &[0]).unwrap();
    assert_eq!(unit.source(), step.source());
    assert_eq!(unit.target(), step.target());
    assert_ne!(unit, step);
    let unit_run = view.interpret(unit).unwrap();
    let step_run = view.interpret(step).unwrap();
    assert_eq!(unit_run.actions(), &[] as &[u8]);
    assert_eq!(unit_run.path(), unit);
    assert_eq!(step_run.actions(), &[9]);
    assert_eq!(step_run.path(), step);
    assert_eq!(view.terminal(vertex, &AnyTerminal), Ok(Terminal::Live));
}

#[test]
fn interpretation_and_terminal_reject_an_equal_foreign_carrier() {
    let model = FiniteRows {
        roots: &[0, 1],
        edges: &[(0, 9, 0)],
    };
    let view = ClosedView::new(&model, [0, 1], [Incidence::new(0, 0)], [0], 2).unwrap();
    let other = ClosedView::new(&model, [0, 1], [Incidence::new(0, 0)], [0], 2).unwrap();
    let local_path = view.path::<1>(0, &[0]).unwrap();
    let foreign_path = other.path::<1>(0, &[0]).unwrap();
    assert_ne!(local_path, foreign_path);
    assert_eq!(
        view.interpret(foreign_path).err(),
        Some(InterpretationError::WrongQuiver)
    );
    let finality = RecordingFinal::accepting(0);
    assert_eq!(
        view.terminal(other.root(1, 1, 2).unwrap(), &finality),
        Err(InterpretationError::WrongQuiver)
    );
    assert!(finality.calls.borrow().is_empty());
    assert_eq!(local_path.then(&foreign_path), Err(PathError::WrongQuiv));
    assert_eq!(view.interpret(local_path).unwrap().path(), local_path);
}

#[test]
fn admission_refuses_missing_and_repeated_enabled_occurrences() {
    let model = FiniteRows {
        roots: &[0],
        edges: &[(0, 7, 1), (0, 7, 1)],
    };
    assert_eq!(
        ClosedView::new(&model, [0, 1], [Incidence::new(0, 1)], [0], 3).err(),
        Some(AdmissionError::MissingOccurrence { vertex: 0, slot: 1 })
    );
    assert_eq!(
        ClosedView::new(
            &model,
            [0, 1],
            [Incidence::new(0, 1), Incidence::new(0, 1)],
            [0, 0],
            3,
        )
        .err(),
        Some(AdmissionError::RepeatedOccurrence { vertex: 0, slot: 0 })
    );
}

#[test]
fn admission_refuses_wrong_targets_and_invalid_incidence() {
    let model = FiniteRows {
        roots: &[0],
        edges: &[(0, 7, 1)],
    };
    assert_eq!(
        ClosedView::new(&model, [0, 1], [Incidence::new(0, 0)], [0], 2).err(),
        Some(AdmissionError::WrongTarget { arrow: 0 })
    );
    for (incidence, endpoint) in [
        (Incidence::new(2, 1), Endpoint::Source),
        (Incidence::new(0, 2), Endpoint::Target),
    ] {
        assert_eq!(
            ClosedView::new(&model, [0, 1], [incidence], [0], 2).err(),
            Some(AdmissionError::Incidence(QuivError {
                arrow: 0,
                endpoint,
                vertex: 2,
                vertices: 2
            }))
        );
    }
}

#[test]
fn admission_refuses_disabled_end_and_past_end_proposals() {
    let model = FiniteRows {
        roots: &[0],
        edges: &[(1, 7, 1)],
    };
    for proposed_slot in [0, 1, 3] {
        assert_eq!(
            ClosedView::new(
                &model,
                [0, 1],
                [Incidence::new(1, 1), Incidence::new(0, 0)],
                [0, proposed_slot],
                2,
            )
            .err(),
            Some(AdmissionError::UnobservedOccurrence {
                arrow: 1,
                slot: proposed_slot
            })
        );
    }
}

#[test]
fn inspection_budget_counts_enabled_disabled_and_end_slots() {
    let model = FiniteRows {
        roots: &[0],
        edges: &[(0, 7, 1), (2, 8, 2)],
    };
    let arrows = [Incidence::new(0, 1), Incidence::new(2, 2)];
    for inspections in 0..3 {
        assert_eq!(
            ClosedView::new(&model, [0, 1, 2], arrows, [0, 1], inspections).err(),
            Some(AdmissionError::RowBudget {
                vertex: 0,
                inspections
            })
        );
    }
    let complete = ClosedView::new(&model, [0, 1, 2], arrows, [0, 1], 3).unwrap();
    assert_eq!(
        complete.terminal(complete.quiver().vertex(1).unwrap(), &AnyTerminal),
        Ok(Terminal::Final)
    );
}

#[test]
fn roots_keep_actual_initial_slots_and_equal_object_slots_distinct() {
    let model = FiniteRows {
        roots: &[0, 0, 2],
        edges: &[],
    };
    let view = ClosedView::new(&model, [0, 1, 2, 0], [], [], 1).unwrap();
    let first = view.root(0, 0, 1).unwrap();
    let duplicate = view.root(3, 1, 2).unwrap();
    assert_eq!(first.label(), duplicate.label());
    assert_ne!(first, duplicate);
    assert_ne!(first.identity::<0>(), duplicate.identity::<0>());
    assert_eq!(view.root(2, 2, 3).unwrap().index(), 2);
    assert_eq!(
        view.root(1, 0, 1),
        Err(RootError::WrongState { vertex: 1, slot: 0 })
    );
    assert_eq!(
        view.root(0, 3, 4),
        Err(RootError::MissingInitial { slot: 3 })
    );
    assert_eq!(
        view.root(4, 0, 1),
        Err(RootError::UnknownVertex { vertex: 4 })
    );
    let rootless = FiniteRows {
        roots: &[],
        edges: &[],
    };
    let view = ClosedView::new(&rootless, [0], [], [], 1).unwrap();
    assert_eq!(
        view.root(0, 0, 1),
        Err(RootError::MissingInitial { slot: 0 })
    );
}

struct InitialPrefix<'a> {
    entries: &'a [Result<Option<u8>, &'static str>],
    inspected: RefCell<Vec<usize>>,
}

impl<'a> InitialPrefix<'a> {
    const fn new(entries: &'a [Result<Option<u8>, &'static str>]) -> Self {
        Self {
            entries,
            inspected: RefCell::new(Vec::new()),
        }
    }
}

impl Model for InitialPrefix<'_> {
    type State = u8;
    type Action = ();
    type Error = &'static str;

    fn initial(&self, index: usize) -> Result<Option<u8>, &'static str> {
        self.inspected.borrow_mut().push(index);
        self.entries.get(index).copied().unwrap_or(Ok(None))
    }

    fn successor(&self, _: &u8, _: usize) -> Result<Successor<u8, ()>, &'static str> {
        Ok(Successor::End)
    }
}

#[test]
fn root_refuses_a_later_some_after_the_first_initial_end_marker() {
    let model = InitialPrefix::new(&[Ok(Some(0)), Ok(None), Ok(Some(1))]);
    let view = ClosedView::new(&model, [0, 1], [], [], 1).unwrap();
    assert_eq!(
        view.root(1, 2, 3),
        Err(RootError::MissingInitial { slot: 1 })
    );
    assert_eq!(model.inspected.borrow().as_slice(), &[0, 1]);
}

#[test]
fn root_refuses_a_later_some_after_the_first_initial_error() {
    let model = InitialPrefix::new(&[Ok(Some(0)), Err("prefix refused"), Ok(Some(1))]);
    let view = ClosedView::new(&model, [0, 1], [], [], 1).unwrap();
    assert_eq!(
        view.root(1, 2, 3),
        Err(RootError::Model {
            slot: 1,
            error: "prefix refused"
        })
    );
    assert_eq!(model.inspected.borrow().as_slice(), &[0, 1]);
}

#[test]
fn root_inspection_budget_includes_the_selected_initial_slot() {
    for inspections in [0, 1, 2, 3, usize::MAX] {
        let model = InitialPrefix::new(&[Ok(Some(0)), Ok(Some(1)), Ok(Some(2))]);
        let view = ClosedView::new(&model, [2], [], [], 1).unwrap();
        let result = view.root(0, 2, inspections);
        if inspections < 3 {
            assert_eq!(
                result,
                Err(RootError::InspectionBudget {
                    requested_slot: 2,
                    inspections
                })
            );
        } else {
            assert_eq!(result.unwrap(), view.quiver().vertex(0).unwrap());
        }
        let expected: Vec<_> = (0..inspections.min(3)).collect();
        assert_eq!(model.inspected.borrow().as_slice(), expected);
    }
}

#[test]
fn root_zero_budget_and_maximum_requested_slot_do_not_overflow_or_inspect() {
    let model = InitialPrefix::new(&[Err("must not inspect")]);
    let view = ClosedView::new(&model, [0], [], [], 1).unwrap();
    for requested_slot in [0, usize::MAX] {
        assert_eq!(
            view.root(0, requested_slot, 0),
            Err(RootError::InspectionBudget {
                requested_slot,
                inspections: 0
            })
        );
    }
    assert_eq!(model.inspected.borrow().as_slice(), &[] as &[usize]);

    let model = InitialPrefix::new(&[Ok(Some(0))]);
    let view = ClosedView::new(&model, [0], [], [], 1).unwrap();
    assert_eq!(
        view.root(0, usize::MAX, 1),
        Err(RootError::InspectionBudget {
            requested_slot: usize::MAX,
            inspections: 1
        })
    );
    assert_eq!(model.inspected.borrow().as_slice(), &[0]);
}

#[test]
fn root_stops_at_selected_success_or_mismatch_before_later_refusals() {
    for later in [Ok(None), Err("later refused")] {
        let entries = [Ok(Some(0)), Ok(Some(1)), later];
        let model = InitialPrefix::new(&entries);
        let view = ClosedView::new(&model, [0, 1, 2], [], [], 1).unwrap();
        assert_eq!(
            view.root(1, 1, usize::MAX).unwrap(),
            view.quiver().vertex(1).unwrap()
        );
        assert_eq!(model.inspected.borrow().as_slice(), &[0, 1]);
        model.inspected.borrow_mut().clear();
        assert_eq!(
            view.root(2, 1, usize::MAX),
            Err(RootError::WrongState { vertex: 2, slot: 1 })
        );
        assert_eq!(model.inspected.borrow().as_slice(), &[0, 1]);
    }
}

#[test]
fn root_unknown_vertex_is_refused_before_any_initial_inspection() {
    let model = InitialPrefix::new(&[Err("must not inspect")]);
    let view = ClosedView::new(&model, [0], [], [], 1).unwrap();
    assert_eq!(
        view.root(1, usize::MAX, usize::MAX),
        Err(RootError::UnknownVertex { vertex: 1 })
    );
    assert_eq!(model.inspected.borrow().as_slice(), &[] as &[usize]);
}

#[test]
fn terminal_classifies_disconnected_complete_carrier_vertices() {
    let model = FiniteRows {
        roots: &[0],
        edges: &[(0, 7, 1)],
    };
    let view = ClosedView::new(&model, [0, 1, 2], [Incidence::new(0, 1)], [0], 2).unwrap();
    assert_eq!(
        view.terminal(view.root(0, 0, 1).unwrap(), &NoTerminal),
        Ok(Terminal::Live)
    );
    assert_eq!(
        view.terminal(view.quiver().vertex(1).unwrap(), &AnyTerminal),
        Ok(Terminal::Final)
    );
    let disconnected = view.quiver().vertex(2).unwrap();
    assert_eq!(
        view.root(2, 0, 1),
        Err(RootError::WrongState { vertex: 2, slot: 0 })
    );
    assert_eq!(
        view.terminal(disconnected, &NoTerminal),
        Ok(Terminal::NonFinal(Terminated))
    );
}

#[test]
fn terminal_at_matches_guarded_classification_for_each_numeric_vertex() {
    let model = FiniteRows {
        roots: &[0],
        edges: &[(0, 7, 1)],
    };
    let view = ClosedView::new(&model, [0, 1, 2], [Incidence::new(0, 1)], [0], 2).unwrap();

    for index in 0..3 {
        let vertex = view.quiver().vertex(index).unwrap();
        assert_eq!(
            view.terminal_at(index, &AnyTerminal),
            view.terminal(vertex, &AnyTerminal).ok()
        );
        assert_eq!(
            view.terminal_at(index, &NoTerminal),
            view.terminal(vertex, &NoTerminal).ok()
        );
    }
    assert_eq!(view.terminal_at(0, &NoTerminal), Some(Terminal::Live));
    assert_eq!(view.terminal_at(1, &AnyTerminal), Some(Terminal::Final));
    assert_eq!(
        view.terminal_at(2, &NoTerminal),
        Some(Terminal::NonFinal(Terminated))
    );
}

#[test]
fn terminal_at_calls_finality_once_only_for_valid_terminal_vertices() {
    let model = FiniteRows {
        roots: &[0],
        edges: &[(0, 7, 1)],
    };
    let view = ClosedView::new(&model, [0, 1, 2], [Incidence::new(0, 1)], [0], 2).unwrap();
    let finality = RecordingFinal::accepting(1);

    assert_eq!(view.terminal_at(0, &finality), Some(Terminal::Live));
    assert!(finality.calls.borrow().is_empty());
    assert_eq!(view.terminal_at(1, &finality), Some(Terminal::Final));
    assert_eq!(finality.calls.borrow().as_slice(), &[1]);
    assert_eq!(view.terminal_at(2, &finality), Some(Terminal::NonFinal(2)));
    assert_eq!(finality.calls.borrow().as_slice(), &[1, 2]);

    assert_eq!(view.terminal_at(3, &finality), None);
    assert_eq!(view.terminal_at(usize::MAX, &finality), None);
    assert_eq!(finality.calls.borrow().as_slice(), &[1, 2]);

    let empty = ClosedView::new(
        &model,
        [] as [u8; 0],
        [] as [Incidence; 0],
        [] as [usize; 0],
        2,
    )
    .unwrap();
    assert_eq!(empty.terminal_at(0, &finality), None);
    assert_eq!(empty.terminal_at(usize::MAX, &finality), None);
    assert_eq!(finality.calls.borrow().as_slice(), &[1, 2]);
}

#[test]
fn terminal_at_preserves_equal_labels_as_distinct_numeric_rows() {
    let model = FiniteRows {
        roots: &[],
        edges: &[(0, 7, 0)],
    };
    let view = ClosedView::new(
        &model,
        [0, 0],
        [Incidence::new(0, 0), Incidence::new(1, 1)],
        [0, 0],
        2,
    )
    .unwrap();
    let first = view.quiver().vertex(0).unwrap();
    let second = view.quiver().vertex(1).unwrap();
    assert_eq!(first.label(), second.label());
    assert_ne!(first.index(), second.index());
    assert_eq!(view.quiver().incidences()[0].source(), first.index());
    assert_eq!(view.quiver().incidences()[1].source(), second.index());

    let finality = RecordingFinal::accepting(0);
    assert_eq!(
        view.terminal_at(first.index(), &finality),
        Some(Terminal::Live)
    );
    assert_eq!(
        view.terminal_at(second.index(), &finality),
        Some(Terminal::Live)
    );
    assert!(finality.calls.borrow().is_empty());
}

#[test]
fn path_refusals_preserve_complete_words_and_existing_interpretations() {
    let programs = independent_acquires();
    let view = ClosedView::new(
        &programs,
        diamond_states(&programs),
        DIAMOND,
        DIAMOND_SLOTS,
        3,
    )
    .unwrap();
    assert_eq!(
        view.path::<1>(0, &[0, 2]),
        Err(PathError::Capacity {
            needed: 2,
            capacity: 1
        })
    );
    assert_eq!(
        view.path::<2>(0, &[0, 3]),
        Err(PathError::Disconnected {
            position: 1,
            expected: 1,
            actual: 2
        })
    );
    assert_eq!(
        view.path::<1>(0, &[4]),
        Err(PathError::ArrowOutOfBounds {
            position: 0,
            arrow: 4,
            arrows: 4
        })
    );
    assert_eq!(
        view.path::<0>(4, &[]),
        Err(PathError::VertexOutOfBounds {
            vertex: 4,
            vertices: 4
        })
    );
    let first = view.path::<1>(0, &[0]).unwrap();
    let second = view.path::<1>(1, &[2]).unwrap();
    assert_eq!(
        first.then(&second),
        Err(PathError::Capacity {
            needed: 2,
            capacity: 1
        })
    );
    assert_eq!(first.arrow_indices(), &[0]);
    assert_eq!(second.arrow_indices(), &[2]);
    assert_eq!(view.interpret(first).unwrap().path(), first);
    assert_eq!(view.interpret(second).unwrap().path(), second);
    let joined = first.then_with_capacity::<2>(&second).unwrap();
    assert_eq!(
        view.interpret(joined).unwrap().path().arrow_indices(),
        &[0, 2]
    );
}

#[derive(Clone, Copy)]
enum LoopRow {
    Step,
    Disabled,
    End,
    WrongTarget,
    WrongAction,
    Failed,
}

/// Contract-breaking changes exercise interpretation's explicit refusal surface.
struct ChangingLoop {
    row: Cell<LoopRow>,
    initial_fails: bool,
}

impl Model for ChangingLoop {
    type State = u8;
    type Action = u8;
    type Error = &'static str;

    fn initial(&self, index: usize) -> Result<Option<u8>, &'static str> {
        if self.initial_fails {
            Err("initial refused")
        } else {
            Ok((index == 0).then_some(0))
        }
    }

    fn successor(&self, _: &u8, index: usize) -> Result<Successor<u8, u8>, &'static str> {
        if index != 0 {
            return Ok(Successor::End);
        }
        match self.row.get() {
            LoopRow::Step => Ok(Successor::Step {
                action: 11,
                state: 0,
            }),
            LoopRow::Disabled => Ok(Successor::Disabled),
            LoopRow::End => Ok(Successor::End),
            LoopRow::WrongTarget => Ok(Successor::Step {
                action: 11,
                state: 1,
            }),
            LoopRow::WrongAction => Ok(Successor::Step {
                action: 12,
                state: 0,
            }),
            LoopRow::Failed => Err("row refused"),
        }
    }
}

#[test]
fn row_and_initial_model_errors_retain_their_diagnostics() {
    let model = ChangingLoop {
        row: Cell::new(LoopRow::Failed),
        initial_fails: false,
    };
    assert_eq!(
        ClosedView::new(&model, [0], [], [], 1).err(),
        Some(AdmissionError::Model {
            vertex: 0,
            slot: 0,
            error: "row refused"
        })
    );
    let model = ChangingLoop {
        row: Cell::new(LoopRow::Step),
        initial_fails: true,
    };
    let view = ClosedView::new(&model, [0], [Incidence::new(0, 0)], [0], 2).unwrap();
    assert_eq!(
        view.root(0, 0, 1),
        Err(RootError::Model {
            slot: 0,
            error: "initial refused"
        })
    );
}

#[test]
fn interpretation_refuses_changed_occurrences_and_preserves_the_supplied_word() {
    let model = ChangingLoop {
        row: Cell::new(LoopRow::Step),
        initial_fails: false,
    };
    let view = ClosedView::new(&model, [0], [Incidence::new(0, 0)], [0], 2).unwrap();
    let path = view.path::<2>(0, &[0, 0]).unwrap();
    for row in [
        LoopRow::Disabled,
        LoopRow::End,
        LoopRow::WrongTarget,
        LoopRow::WrongAction,
    ] {
        model.row.set(row);
        assert_eq!(
            view.interpret(path).err(),
            Some(InterpretationError::ChangedOccurrence { arrow: 0 })
        );
    }
    model.row.set(LoopRow::Failed);
    assert_eq!(
        view.interpret(path).err(),
        Some(InterpretationError::Model {
            arrow: 0,
            error: "row refused"
        })
    );
    model.row.set(LoopRow::Step);
    let run = view.interpret(path).unwrap();
    assert_eq!(run.path(), path);
    assert_eq!(run.path().arrow_indices(), &[0, 0]);
    assert_eq!(run.actions(), &[11, 11]);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    #[test]
    fn initial_prefix_admission_matches_first_refusal_and_exact_inspections(
        entries in prop::collection::vec(prop_oneof![
            Just(Ok(None)),
            (0_u8..3).prop_map(|state| Ok(Some(state))),
            Just(Err("prefix refused")),
        ], 0..8),
        vertex in 0_usize..3,
        requested_slot in 0_usize..8,
        inspections in 0_usize..9,
    ) {
        let model = InitialPrefix::new(&entries);
        let view = ClosedView::new(&model, [0, 1, 2], [], [], 1).unwrap();
        let limit = inspections.min(requested_slot + 1);
        let first_refusal = (0..limit).find_map(|slot| {
            match entries.get(slot).copied().unwrap_or(Ok(None)) {
                Err(error) => Some((slot, RootError::Model { slot, error })),
                Ok(None) => Some((slot, RootError::MissingInitial { slot })),
                Ok(Some(_)) => None,
            }
        });
        let calls = first_refusal.as_ref().map_or(limit, |(slot, _)| slot + 1);
        let expected_error = if let Some((_, refusal)) = first_refusal {
            Some(refusal)
        } else if inspections <= requested_slot {
            Some(RootError::InspectionBudget { requested_slot, inspections })
        } else if entries[requested_slot] != Ok(Some(u8::try_from(vertex).unwrap())) {
            Some(RootError::WrongState { vertex, slot: requested_slot })
        } else {
            None
        };
        let result = view.root(vertex, requested_slot, inspections);
        if let Some(error) = expected_error {
            prop_assert_eq!(result, Err(error));
        } else {
            prop_assert_eq!(result.unwrap(), view.quiver().vertex(vertex).unwrap());
        }
        let expected_calls: Vec<_> = (0..calls).collect();
        let inspected = model.inspected.borrow();
        prop_assert_eq!(inspected.as_slice(), expected_calls.as_slice());
    }

    #[test]
    fn complete_finite_rows_retain_permuted_generator_words_and_action_splits(
        edges in prop::collection::vec((0_u8..3, 0_u8..3, 0_u8..3), 6),
        ordering in prop::collection::vec(any::<u8>(), 6),
        selectors in prop::collection::vec(0_usize..6, 0..=12),
        source in 0_usize..3,
        split in 0_usize..13,
    ) {
        let model = FiniteRows { roots: &[0], edges: &edges };
        let mut slots = [0, 1, 2, 3, 4, 5];
        slots.sort_by_key(|&slot| (ordering[slot], slot));
        let arrows = slots.map(|slot| {
            let (from, _, to) = edges[slot];
            Incidence::new(usize::from(from), usize::from(to))
        });
        let view = ClosedView::new(&model, [0, 1, 2], arrows, slots, 7).unwrap();
        let mut state = u8::try_from(source).unwrap();
        let mut word = Vec::new();
        let mut actions = Vec::new();
        for choice in selectors {
            let outgoing: Vec<_> = edges.iter().enumerate()
                .filter_map(|(slot, &(from, _, _))| (from == state).then_some(slot)).collect();
            if outgoing.is_empty() {
                break;
            }
            let slot = outgoing[choice % outgoing.len()];
            let arrow = slots.iter().position(|&candidate| candidate == slot).unwrap();
            word.push(arrow);
            let (_, action, target) = edges[slot];
            actions.push(action);
            state = target;
        }
        let path = view.path::<12>(source, &word).unwrap();
        let run = view.interpret(path).unwrap();
        let retained = run.path();
        prop_assert_eq!(retained, path);
        prop_assert_eq!(retained.arrow_indices(), word.as_slice());
        prop_assert_eq!(*retained.target().label(), state);
        prop_assert_eq!(run.actions(), actions.as_slice());
        let cut = split % (word.len() + 1);
        let prefix = path.subpath(0, cut).unwrap();
        let suffix = path.subpath(cut, word.len()).unwrap();
        prop_assert_eq!(prefix.then(&suffix), Ok(path));
        let prefix_run = view.interpret(prefix).unwrap();
        let suffix_run = view.interpret(suffix).unwrap();
        let combined: Vec<_> = prefix_run.actions().iter().chain(suffix_run.actions()).copied().collect();
        prop_assert_eq!(run.actions(), combined.as_slice());
        let expected = if edges.iter().any(|&(from, _, _)| from == state) {
            Terminal::Live
        } else {
            Terminal::Final
        };
        let guarded = view.terminal(path.target(), &AnyTerminal);
        let canonical = view.terminal_at(path.target().index(), &AnyTerminal);
        prop_assert_eq!(guarded.as_ref().ok(), canonical.as_ref());
        prop_assert_eq!(guarded.as_ref().ok(), Some(&expected));
        prop_assert_eq!(canonical.as_ref(), Some(&expected));
    }

    #[test]
    fn every_generated_enabled_occurrence_is_required_exactly_once(
        edges in prop::collection::vec((0_u8..3, 0_u8..3, 0_u8..3), 6),
        ordering in prop::collection::vec(any::<u8>(), 6),
    ) {
        let model = FiniteRows { roots: &[0], edges: &edges };
        let mut slots = [0, 1, 2, 3, 4, 5];
        slots.sort_by_key(|&slot| (ordering[slot], slot));
        let arrows = slots.map(|slot| {
            let (source, _, target) = edges[slot];
            Incidence::new(usize::from(source), usize::from(target))
        });
        let omitted_arrows: [Incidence; 5] = core::array::from_fn(|arrow| arrows[arrow]);
        let omitted_slots: [usize; 5] = core::array::from_fn(|arrow| slots[arrow]);
        let missing = slots[5];
        prop_assert_eq!(
            ClosedView::new(&model, [0, 1, 2], omitted_arrows, omitted_slots, 7).err(),
            Some(AdmissionError::MissingOccurrence { vertex: usize::from(edges[missing].0), slot: missing })
        );
        let repeated_arrows: [Incidence; 7] = core::array::from_fn(|arrow| arrows[arrow % 6]);
        let repeated_slots: [usize; 7] = core::array::from_fn(|arrow| slots[arrow % 6]);
        let repeated = slots[0];
        prop_assert_eq!(
            ClosedView::new(&model, [0, 1, 2], repeated_arrows, repeated_slots, 7).err(),
            Some(AdmissionError::RepeatedOccurrence { vertex: usize::from(edges[repeated].0), slot: repeated })
        );
    }
}
