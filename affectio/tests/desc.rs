//! The discriminating examples at the description interpreter.

use affectio::desc::{
    Event, Kind, Once, Program, Refusal, RunError, ScopeError, State, Step, Store, Tag, Term,
    TermError, evaluate,
};
use affectus::{Coordinate, CubeMap};

fn append(term: Term) -> Step {
    Step::append(term)
}

fn tagged(kind: Kind, term: Term, tag: bool) -> Step {
    Step { kind, term, tag }
}

fn program(arity: usize, steps: Vec<Step>) -> Program {
    Program::new(arity, steps).unwrap()
}

fn store() -> Store {
    Store::new().unwrap()
}

fn terms<const S: usize, const T: usize>(sigma: &CubeMap<S, T>) -> Vec<Term> {
    sigma
        .coordinates()
        .iter()
        .map(|term| match *term {
            Coordinate::Endpoint(value) => Term::Constant(value),
            Coordinate::Axis(axis) => Term::Axis(axis),
        })
        .collect()
}

fn write(key: usize, bit: bool) -> Event {
    Event::Write { key, bit }
}

/// E1: one reusable description, two separately supplied capabilities.
#[test]
fn reusable_description_runs_on_separately_supplied_handles() {
    let description = program(0, vec![append(Term::Constant(true))]);
    let mut store = store();
    let first = store.allocate(3);
    let second = store.allocate(3);
    let (left, first_renewed) = store.run(&description, first, &[]).unwrap();
    let (right, second_renewed) = store.run(&description, second, &[]).unwrap();
    assert_eq!(left.tag, Tag::Ok);
    assert_eq!(right.tag, Tag::Ok);
    assert_eq!(store.trace(), [write(0, true), write(1, true)]);
    // The consumed generation is refused: a handle is not a description.
    assert_eq!(store.run(&description, first, &[]), Err(Refusal::Stale));
    // Sequential reuse through the actual returned owner is legal.
    let (again, _) = store
        .run(&description, first_renewed.unwrap(), &[])
        .unwrap();
    assert_eq!(again.resource.unwrap().prefix, [true, true]);
    assert_eq!(store.view(second_renewed.unwrap()).unwrap().prefix, [true]);
}

/// Handles are bound to the store that minted them.
#[test]
fn handles_are_bound_to_their_store() {
    let description = program(0, vec![append(Term::Constant(true))]);
    let mut home = store();
    let mut other = store();
    let handle = home.allocate(3);
    let _ = other.allocate(3);
    assert_eq!(other.view(handle), Err(Refusal::Foreign));
    assert_eq!(other.run(&description, handle, &[]), Err(Refusal::Foreign));
    assert_eq!(other.close(handle), Err(Refusal::Foreign));
    assert!(matches!(
        Once::suspend(&mut other, description.clone(), handle, Vec::new()),
        Err(Refusal::Foreign)
    ));
    assert!(other.trace().is_empty());
    // A refused handle is not consumed: the minting store still accepts it.
    let (outcome, _) = home.run(&description, handle, &[]).unwrap();
    assert_eq!(outcome.tag, Tag::Ok);
    assert_eq!(home.trace(), [write(0, true)]);
}

/// A refused entry or discard hands the suspension back; the owner survives.
#[test]
fn refused_suspension_operations_keep_the_captured_owner() {
    let description = program(0, vec![append(Term::Constant(true))]);
    let mut home = store();
    let mut other = store();
    let handle = home.allocate(3);
    let suspension = Once::suspend(&mut home, description.clone(), handle, Vec::new()).unwrap();
    let suspension = match suspension.force(&mut other) {
        Err((Refusal::Foreign, kept)) => kept,
        other => panic!("foreign entry was not refused: {other:?}"),
    };
    let suspension = match suspension.discard(&mut other) {
        Err((Refusal::Foreign, kept)) => kept,
        other => panic!("foreign discard was not refused: {other:?}"),
    };
    assert!(other.trace().is_empty());
    let (outcome, renewed) = suspension.force(&mut home).unwrap();
    assert_eq!(outcome.trace, [write(0, true)]);
    assert_eq!(home.view(renewed.unwrap()).unwrap().prefix, [true]);
    let again = Once::suspend(&mut home, description, renewed.unwrap(), Vec::new()).unwrap();
    let again = match again.discard(&mut other) {
        Err((Refusal::Foreign, kept)) => kept,
        other => panic!("foreign discard was not refused: {other:?}"),
    };
    again.discard(&mut home).unwrap();
    assert_eq!(
        home.trace(),
        [write(0, true), Event::Close { key: 0, written: 1 }]
    );
}

#[test]
fn forcing_two_suspensions_returns_each_slots_own_allowance() {
    for left_allowance in [0, 1] {
        for right_allowance in [0, 1] {
            let mut home = store();
            let left = home.allocate(left_allowance);
            let right = home.allocate(right_allowance);
            let left = Once::suspend(&mut home, Program::empty(0), left, Vec::new()).unwrap();
            let right = Once::suspend(&mut home, Program::empty(0), right, Vec::new()).unwrap();

            let (left, left_next) = left.force(&mut home).unwrap();
            let (right, right_next) = right.force(&mut home).unwrap();
            let left = left.resource.unwrap();
            let right = right.resource.unwrap();
            assert_eq!((left.key, left.allowance), (0, left_allowance));
            assert_eq!((right.key, right.allowance), (1, right_allowance));
            assert_eq!(home.view(left_next.unwrap()), Ok(&left));
            assert_eq!(home.view(right_next.unwrap()), Ok(&right));
            assert!(home.trace().is_empty());
        }
    }
}

#[test]
fn foreign_refusal_then_discard_preserves_the_other_suspension() {
    let mut home = store();
    let left = home.allocate(1);
    let right = home.allocate(0);
    let left = Once::suspend(&mut home, Program::empty(0), left, Vec::new()).unwrap();
    let right = Once::suspend(&mut home, Program::empty(0), right, Vec::new()).unwrap();
    let mut foreign = store();
    let foreign_left = foreign.allocate(0);
    let foreign_right = foreign.allocate(1);

    let (reason, left) = left.force(&mut foreign).unwrap_err();
    assert_eq!(reason, Refusal::Foreign);
    let (reason, right) = right.discard(&mut foreign).unwrap_err();
    assert_eq!(reason, Refusal::Foreign);
    assert_eq!(foreign.view(foreign_left), Ok(&State::fresh(0, 0)));
    assert_eq!(foreign.view(foreign_right), Ok(&State::fresh(1, 1)));
    assert!(foreign.trace().is_empty());

    right.discard(&mut home).unwrap();
    let (left, left_next) = left.force(&mut home).unwrap();
    let left_state = State::fresh(0, 1);
    assert_eq!(left.resource.as_ref(), Some(&left_state));
    assert_eq!(home.view(left_next.unwrap()), Ok(&left_state));
    assert_eq!(home.trace(), [Event::Close { key: 1, written: 0 }]);
}

/// A suspension over a wrong environment is refused before the handle moves.
#[test]
fn suspend_refuses_a_wrong_environment_without_consuming() {
    let description = program(1, vec![append(Term::Axis(0))]);
    let mut store = store();
    let handle = store.allocate(3);
    assert!(matches!(
        Once::suspend(&mut store, description.clone(), handle, Vec::new()),
        Err(Refusal::Run(RunError::Scope(ScopeError::Environment)))
    ));
    assert!(store.view(handle).is_ok());
    let suspension = Once::suspend(&mut store, description, handle, vec![true]).unwrap();
    let (outcome, _) = suspension.force(&mut store).unwrap();
    assert_eq!(outcome.trace, [write(0, true)]);
}

/// E2: a captured owner is moved, and a suspension is entered once.
#[test]
fn captured_handle_is_moved_into_the_suspension() {
    let twice = program(
        0,
        vec![append(Term::Constant(true)), append(Term::Constant(false))],
    );
    let mut store = store();
    let original = store.allocate(3);
    let suspension = Once::suspend(&mut store, twice.clone(), original, Vec::new()).unwrap();
    assert_eq!(store.run(&twice, original, &[]), Err(Refusal::Stale));
    assert_eq!(store.view(original), Err(Refusal::Stale));
    let (outcome, renewed) = suspension.force(&mut store).unwrap();
    // One entry, two visible actions.
    assert_eq!(outcome.trace, [write(0, true), write(0, false)]);
    assert_eq!(store.view(renewed.unwrap()).unwrap().prefix, [true, false]);
}

/// E3: the returned witness selects the next write at the actual endpoint.
#[test]
fn returned_witness_selects_the_next_write() {
    for tag in [false, true] {
        let description = program(
            0,
            vec![
                tagged(Kind::Append, Term::Constant(true), tag),
                append(Term::Witness),
            ],
        );
        let outcome = evaluate(&description, &[], State::fresh(7, 3)).unwrap();
        // parity(tag, prefix length 1): the second bit flips with the tag.
        assert_eq!(outcome.resource.unwrap().prefix, [true, !tag]);
        assert_eq!(outcome.history[0].witness.tag, tag);
        assert_eq!(outcome.history[1].witness.before, 1);
        assert_eq!(outcome.history[1].witness.after, 2);
    }
}

/// E4: refusal after a visible write returns the written state; cleanup uses it.
#[test]
fn refusal_returns_the_actual_state_and_close_uses_it() {
    let description = program(
        0,
        vec![tagged(Kind::RefuseAfterAppend, Term::Constant(true), false)],
    );
    let mut store = store();
    let handle = store.allocate(2);
    let (outcome, renewed) = store.run(&description, handle, &[]).unwrap();
    assert_eq!(outcome.tag, Tag::Refusal);
    let returned = outcome.resource.unwrap();
    assert_eq!(returned.prefix, [true]);
    assert_eq!(returned.allowance, 1);
    assert_eq!(returned.epoch, 1);
    assert_eq!(store.close(handle), Err(Refusal::Stale));
    store.close(renewed.unwrap()).unwrap();
    assert_eq!(
        store.trace(),
        [
            write(0, true),
            Event::RefuseDomain,
            Event::Close { key: 0, written: 1 }
        ]
    );
}

/// E5: a fault keeps its visible write and returns no resource.
#[test]
fn fault_keeps_visible_writes_and_returns_no_resource() {
    let description = program(
        0,
        vec![
            append(Term::Constant(false)),
            tagged(Kind::FaultAfterAppend, Term::Constant(true), false),
            append(Term::Constant(false)),
        ],
    );
    let mut store = store();
    let handle = store.allocate(3);
    let (outcome, renewed) = store.run(&description, handle, &[]).unwrap();
    assert_eq!(outcome.tag, Tag::Fault);
    assert_eq!(renewed, None);
    assert_eq!(outcome.resource, None);
    assert_eq!(outcome.history.len(), 1);
    assert_eq!(
        outcome.trace,
        [write(0, false), write(0, true), Event::Fault]
    );
    assert_eq!(store.trace(), outcome.trace);
    assert_eq!(store.view(handle), Err(Refusal::Stale));
}

/// E6: discarding an unentered suspension closes visibly and writes nothing.
#[test]
fn discard_closes_without_entering() {
    let description = program(0, vec![append(Term::Constant(true))]);
    let mut store = store();
    let handle = store.allocate(3);
    let suspension = Once::suspend(&mut store, description, handle, Vec::new()).unwrap();
    suspension.discard(&mut store).unwrap();
    assert_eq!(store.trace(), [Event::Close { key: 0, written: 0 }]);
    assert_eq!(store.view(handle), Err(Refusal::Stale));
}

/// E7: a noninjective pure substitution duplicates coordinates, never handles.
#[test]
fn diagonal_duplicates_coordinates_not_handles() {
    let description = program(2, vec![append(Term::Axis(0)), append(Term::Axis(1))]);
    let diagonal = description
        .reindex(1, &[Term::Axis(0), Term::Axis(0)])
        .unwrap();
    assert_eq!(
        diagonal.steps(),
        [append(Term::Axis(0)), append(Term::Axis(0))]
    );
    let outcome = evaluate(&diagonal, &[true], State::fresh(7, 3)).unwrap();
    assert_eq!(outcome.resource.unwrap().prefix, [true, true]);
    let mut store = store();
    let handle = store.allocate(3);
    let (_, renewed) = store.run(&diagonal, handle, &[true]).unwrap();
    assert_eq!(store.view(renewed.unwrap()).unwrap().prefix, [true, true]);
    assert_eq!(store.view(handle), Err(Refusal::Stale));
}

fn templates() -> Vec<Program> {
    let mut programs = Vec::new();
    for axis in [Term::Axis(0), Term::Axis(1), Term::Constant(true)] {
        programs.push(program(2, vec![append(axis)]));
        for dependent in [Term::Last, Term::Witness, Term::Allowance] {
            for kind in [
                Kind::Append,
                Kind::RefuseAfterAppend,
                Kind::FaultAfterAppend,
            ] {
                programs.push(program(
                    2,
                    vec![
                        tagged(Kind::Append, axis, true),
                        tagged(kind, dependent, false),
                    ],
                ));
            }
        }
        programs.push(program(
            2,
            vec![append(axis), append(Term::Axis(1)), append(Term::Witness)],
        ));
    }
    programs
}

fn states() -> Vec<State> {
    let mut states = Vec::new();
    for allowance in 0..4 {
        for prefix in [vec![], vec![true], vec![false, true]] {
            let mut state = State::fresh(7, allowance);
            state.prefix = prefix;
            state.epoch = state.prefix.len() as u64;
            states.push(state);
        }
    }
    // An epoch about to be exhausted: the second append refuses.
    let mut nearly = State::fresh(7, 3);
    nearly.epoch = u64::MAX - 1;
    states.push(nearly);
    states
}

/// Pure substitution commutes with the reference semantics: run the reindexed
/// syntax at a vertex, or the original syntax at the image vertex. Admitted
/// programs at fitting environments never fail to start.
#[test]
fn reindexing_commutes_with_evaluation() {
    let atoms = [
        Coordinate::Endpoint(false),
        Coordinate::Endpoint(true),
        Coordinate::Axis(0),
    ];
    for x in atoms {
        for y in atoms {
            let sigma = CubeMap::<1, 2>::new([x, y]).unwrap();
            for description in templates() {
                let reindexed = description.reindex(1, &terms(&sigma)).unwrap();
                for vertex in [[false], [true]] {
                    for state in states() {
                        let left = evaluate(&reindexed, &vertex, state.clone()).unwrap();
                        let right = evaluate(&description, &sigma.apply(vertex), state).unwrap();
                        assert_eq!(left, right);
                    }
                }
            }
        }
    }
}

/// Reindexing is functorial: identity and composition on the syntax.
#[test]
fn reindexing_respects_identity_and_composition() {
    let atoms = [
        Coordinate::Endpoint(false),
        Coordinate::Endpoint(true),
        Coordinate::Axis(0),
    ];
    for description in templates() {
        let identity = terms(&CubeMap::<2, 2>::identity());
        assert_eq!(description.reindex(2, &identity).unwrap(), description);
        for x in atoms {
            for y in atoms {
                let sigma = CubeMap::<1, 2>::new([x, y]).unwrap();
                for term in [
                    Coordinate::Endpoint(false),
                    Coordinate::Endpoint(true),
                    Coordinate::Axis(0),
                    Coordinate::Axis(1),
                ] {
                    let tau = CubeMap::<2, 1>::new([term]).unwrap();
                    let stepwise = description
                        .reindex(1, &terms(&sigma))
                        .unwrap()
                        .reindex(2, &terms(&tau))
                        .unwrap();
                    let composite = description.reindex(2, &terms(&tau.then(sigma))).unwrap();
                    assert_eq!(stepwise, composite);
                }
            }
        }
    }
}

/// E8: one logical result, two resource histories.
#[test]
fn one_logical_result_two_resource_histories() {
    let description = program(
        0,
        vec![
            tagged(Kind::Append, Term::Constant(true), false),
            tagged(Kind::Append, Term::Constant(true), true),
        ],
    );
    let outcome = evaluate(&description, &[], State::fresh(7, 3)).unwrap();
    let values: Vec<bool> = outcome.history.iter().map(|packet| packet.value).collect();
    assert_eq!(values, [true, true]);
    let tags: Vec<bool> = outcome
        .history
        .iter()
        .map(|packet| packet.witness.tag)
        .collect();
    assert_eq!(tags, [false, true]);
    assert_eq!(outcome.trace, [write(7, true), write(7, true)]);
    assert_eq!(outcome.resource.unwrap().allowance, 1);
}

/// E10: a view of an earlier endpoint is data, not authority.
#[test]
fn stale_view_cannot_authorize_a_read() {
    let description = program(
        0,
        vec![append(Term::Constant(true)), append(Term::Constant(true))],
    );
    let outcome = evaluate(&description, &[], State::fresh(7, 3)).unwrap();
    let current = outcome.resource.unwrap();
    let first = &outcome.history[0];
    let last = &outcome.history[1];
    assert_eq!(
        Term::Witness.evaluate(&[], Some(first), &current),
        Err(TermError::StaleView)
    );
    // Tag `false` and an even prefix read `false` at the current endpoint.
    assert_eq!(Term::Witness.evaluate(&[], Some(last), &current), Ok(false));
    assert_eq!(
        Term::Last.evaluate(&[], None, &current),
        Err(TermError::Prior)
    );
    assert_eq!(
        Term::Axis(1).evaluate(&[true], None, &current),
        Err(TermError::Scope)
    );
}

/// An exhausted allowance refuses before writing and witnesses no transition.
#[test]
fn allowance_refusal_writes_nothing() {
    let description = program(0, vec![tagged(Kind::Append, Term::Constant(true), true)]);
    let refused = State::fresh(7, 0);
    let outcome = evaluate(&description, &[], refused.clone()).unwrap();
    assert_eq!(outcome.tag, Tag::Refusal);
    assert_eq!(outcome.trace, [Event::RefuseAllowance]);
    assert_eq!(outcome.resource, Some(refused.clone()));
    let packet = &outcome.history[0];
    assert_eq!(packet.view, refused);
    assert_eq!((packet.witness.before, packet.witness.after), (0, 0));
    assert!(packet.witness.tag);
    assert_eq!(
        Term::Witness.evaluate(&[], Some(packet), &refused),
        Ok(true)
    );
}

/// An exhausted epoch is a refusal after the earlier write, which is kept.
#[test]
fn epoch_exhaustion_is_a_refusal_that_keeps_earlier_writes() {
    let description = program(
        0,
        vec![append(Term::Constant(true)), append(Term::Constant(false))],
    );
    let mut state = State::fresh(7, 3);
    state.epoch = u64::MAX - 1;
    let outcome = evaluate(&description, &[], state).unwrap();
    assert_eq!(outcome.tag, Tag::Refusal);
    assert_eq!(outcome.trace, [write(7, true), Event::RefuseEpoch]);
    assert_eq!(outcome.history.len(), 2);
    assert_eq!(
        (
            outcome.history[1].witness.before,
            outcome.history[1].witness.after
        ),
        (u64::MAX, u64::MAX)
    );
    let returned = outcome.resource.unwrap();
    assert_eq!(returned.epoch, u64::MAX);
    assert_eq!(returned.prefix, [true]);
    assert_eq!(returned.allowance, 2);
    let mut exhausted = State::fresh(7, 3);
    exhausted.epoch = u64::MAX;
    let outcome = evaluate(&description, &[], exhausted.clone()).unwrap();
    assert_eq!(outcome.trace, [Event::RefuseEpoch]);
    assert_eq!(outcome.resource, Some(exhausted));
}

/// Sequencing is concatenation: associative, with the empty program as unit.
#[test]
fn sequencing_is_associative_with_the_empty_unit() {
    let first = program(1, vec![append(Term::Axis(0))]);
    let second = program(
        1,
        vec![append(Term::Constant(false)), append(Term::Witness)],
    );
    let third = program(
        1,
        vec![
            append(Term::Constant(true)),
            tagged(Kind::RefuseAfterAppend, Term::Last, true),
        ],
    );
    let left = first.clone().then(&second).unwrap().then(&third).unwrap();
    let right = first
        .clone()
        .then(&second.clone().then(&third).unwrap())
        .unwrap();
    assert_eq!(left, right);
    assert_eq!(left.steps().len(), 5);
    assert_eq!(Program::empty(1).then(&first).unwrap(), first);
    assert_eq!(first.clone().then(&Program::empty(1)).unwrap(), first);
    for vertex in [[false], [true]] {
        let outcome = evaluate(&left, &vertex, State::fresh(1, 5)).unwrap();
        assert_eq!(
            outcome,
            evaluate(&right, &vertex, State::fresh(1, 5)).unwrap()
        );
        // The later fragments read the packets the earlier ones returned.
        assert_eq!(outcome.tag, Tag::Refusal);
        assert_eq!(outcome.history.len(), 5);
        assert_eq!(outcome.resource.unwrap().prefix.len(), 5);
    }
    assert_eq!(first.then(&Program::empty(2)), Err(ScopeError::Axis));
}

/// Scope errors are refused at construction or before any step runs.
#[test]
fn scope_errors_are_refused_before_execution() {
    assert_eq!(
        Program::new(2, vec![append(Term::Axis(2))]),
        Err(ScopeError::Axis)
    );
    assert_eq!(
        Program::new(0, vec![append(Term::Last)]),
        Err(ScopeError::Dependent)
    );
    let description = program(2, vec![append(Term::Axis(1))]);
    assert_eq!(
        description.reindex(1, &[Term::Axis(0)]),
        Err(ScopeError::Substitution)
    );
    assert_eq!(
        description.reindex(1, &[Term::Axis(0), Term::Axis(1)]),
        Err(ScopeError::Substitution)
    );
    assert_eq!(
        description.reindex(1, &[Term::Axis(0), Term::Last]),
        Err(ScopeError::Substitution)
    );
    assert_eq!(
        evaluate(&description, &[true], State::fresh(0, 1)),
        Err(RunError::Scope(ScopeError::Environment))
    );
    let mut closed = State::fresh(0, 1);
    closed.live = false;
    assert_eq!(
        evaluate(&description, &[true, false], closed),
        Err(RunError::Closed)
    );
    let mut store = store();
    let handle = store.allocate(1);
    assert_eq!(
        store.run(&description, handle, &[true]),
        Err(Refusal::Run(RunError::Scope(ScopeError::Environment)))
    );
    // A refused environment consumes nothing: the handle is still current.
    assert!(store.view(handle).is_ok());
    assert!(store.trace().is_empty());
    let (outcome, _) = store.run(&description, handle, &[true, true]).unwrap();
    assert_eq!(outcome.trace, [write(0, true)]);
}

#[test]
fn copied_refusal_observation_survives_same_bank_reuse() {
    use affectio::desc::Witness;
    use affectio::desc::prepared::bank::{Bank, Buffers};
    use affectio::desc::prepared::{Limits, PrepareError};

    let description = program(0, vec![append(Term::Constant(true))]);
    let limits = Limits {
        prefix: 0,
        trace: 3,
    };
    let backing = || {
        Bank::new(Buffers {
            prefix: Vec::new(),
            trace: Vec::with_capacity(1),
            history: Vec::with_capacity(1),
            view: Vec::new(),
            resource: Vec::new(),
            cumulative: Vec::with_capacity(3),
        })
    };
    let mut store = store();
    let initial = store.allocate(0);

    // Install cumulative backing that the first monitored retirement can return.
    let mut priming_bank = backing();
    let primer = priming_bank
        .prepare(&mut store, &description, initial, &[], limits)
        .unwrap()
        .commit();
    let first_input = primer.owner().unwrap();
    primer.retire();

    let mut bank = backing();
    let first = bank
        .prepare(&mut store, &description, first_input, &[], limits)
        .unwrap()
        .commit();
    let second_input = first.owner().unwrap();
    let expected_outcome = first.outcome().clone();
    assert_eq!(expected_outcome.trace, [Event::RefuseAllowance]);
    let observation = (
        first.outcome().tag,
        first
            .outcome()
            .history
            .first()
            .map(|p| (p.value, p.witness)),
    );
    let archive = [(first_input, observation)];
    first.retire();

    let second = bank
        .prepare(&mut store, &description, second_input, &[], limits)
        .unwrap()
        .commit();
    assert_eq!(second.outcome(), &expected_outcome);
    let current = second.owner().unwrap();
    second.retire();

    let read = |handle| {
        archive
            .iter()
            .find(|(origin, _)| *origin == handle)
            .map(|(_, record)| *record)
    };
    let witness = Witness {
        before: 0,
        after: 0,
        bit: true,
        tag: false,
    };
    assert_eq!(
        read(first_input),
        Some((Tag::Refusal, Some((true, witness))))
    );
    assert_ne!(first_input, second_input);
    assert_eq!(read(second_input), None);
    assert_eq!(read(current), None);
    assert_eq!(store.view(first_input), Err(Refusal::Stale));
    assert_eq!(store.view(second_input), Err(Refusal::Stale));
    assert!(store.view(current).is_ok());

    assert!(matches!(
        bank.prepare(&mut store, &description, current, &[], limits),
        Err(PrepareError::TraceLimit)
    ));
    assert_eq!(store.trace(), [Event::RefuseAllowance; 3]);
    assert!(store.view(current).is_ok());
    assert!(bank.into_buffers().is_some());
}
