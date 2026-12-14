use intuit::{Error, LimitKind, Limits, Node, Refusal, Rejection, Truth};
use issy_lifecycle::bounds::{Bounds, BoundsRenewal};
use issy_lifecycle::bounds_intuit::{
    BoundsAnswer, ObserverError, evaluate_observed, observe_evaluate,
};
use issy_lifecycle::bounds_scope::with_expansion_scope;
use issy_lifecycle::release::borrowed::Borrowed;

const LIMITS: Limits = Limits {
    worlds: 2,
    atoms: 1,
    nodes: 16,
    cells: 32,
    work: 128,
};
const ATOM: [Node; 1] = [Node::Atom(0)];
const NEGATION: [Node; 3] = [Node::Atom(0), Node::Bottom, Node::Imp(0, 1)];
const DOUBLE_NEGATION: [Node; 4] = [
    Node::Atom(0),
    Node::Bottom,
    Node::Imp(0, 1),
    Node::Imp(2, 1),
];
const ATOM_TABLE: [bool; 2] = [false, true];
const NEGATION_TABLE: [bool; 6] = [false, true, false, false, false, false];
const DOUBLE_NEGATION_TABLE: [bool; 8] = [false, true, false, false, false, false, true, true];

enum Expected<'a> {
    Answer(Truth, usize, &'a [bool]),
    Frame(Error),
    Model(Error),
    Formula(Error),
    Evaluation(Refusal),
}

fn ordered(lower: u32, upper: u32) -> Bounds {
    Bounds::new(lower, upper).unwrap_or_else(|_| panic!("ordered bounds refused"))
}

fn renewal(result: &BoundsRenewal, before: (u32, u32), after: (u32, u32), accepted: bool) {
    assert_eq!((result.before.lower, result.before.upper), before);
    assert_eq!((result.after.lower, result.after.upper), after);
    match &result.outcome {
        Ok(previous_lower) => {
            assert!(accepted);
            assert_eq!(*previous_lower, before.0);
        }
        Err(refusal) => {
            assert!(!accepted);
            assert_eq!(refusal.previous_lower, before.0);
        }
    }
}

fn check_answer(
    answer: &BoundsAnswer<'_, '_, '_>,
    index: u32,
    nodes: &[Node],
    world: usize,
    scratch: &[bool],
    initial: &[bool],
    expected: Expected<'_>,
) -> Option<(usize, Truth)> {
    assert_eq!(answer.index(), index);
    match (answer.outcome(), expected) {
        (Ok(judgement), Expected::Answer(truth, work, table)) => {
            assert_eq!(judgement.truth(), truth);
            assert_eq!(judgement.work(), work);
            let query = judgement.query();
            assert_eq!(query.world(), world);
            assert_eq!(query.required_cells(), 2 * nodes.len());
            assert_eq!(query.model().frame().worlds(), 2);
            assert_eq!(
                query.model().frame().accessibility(),
                &[true, true, false, true]
            );
            assert_eq!(query.model().atoms(), 1);
            assert_eq!(query.model().valuation(), &[false, true]);
            assert_eq!(query.formula().atoms(), 1);
            assert_eq!(query.formula().nodes(), nodes);
            assert_eq!(&scratch[..table.len()], table);
            assert_eq!(scratch[table.len()..], initial[table.len()..]);
            Some((query.world(), judgement.truth()))
        }
        (Err(ObserverError::Frame(error)), Expected::Frame(expected)) => {
            assert_eq!(*error, expected);
            assert_eq!(scratch, initial);
            None
        }
        (Err(ObserverError::Model(error)), Expected::Model(expected)) => {
            assert_eq!(*error, expected);
            assert_eq!(scratch, initial);
            None
        }
        (Err(ObserverError::Formula(error)), Expected::Formula(expected)) => {
            assert_eq!(*error, expected);
            assert_eq!(scratch, initial);
            None
        }
        (Err(ObserverError::Evaluation(refusal)), Expected::Evaluation(expected)) => {
            assert_eq!(*refusal, expected);
            if expected == Refusal::Budget(LimitKind::Work) {
                assert_eq!(&scratch[..2], &ATOM_TABLE);
                assert_eq!(scratch[2..], initial[2..]);
            } else {
                assert_eq!(scratch, initial);
            }
            None
        }
        _ => panic!("wrong outcome stage or payload"),
    }
}

fn case(
    view: &Bounds,
    index: u32,
    nodes: &[Node],
    world: usize,
    construction_limits: Limits,
    evaluation_limits: Limits,
    scratch: &mut [bool],
    expected: Expected<'_>,
) -> Option<(usize, Truth)> {
    let pair = (view.lower(), view.upper());
    let initial = scratch.to_vec();
    let mut access = [false; 4];
    let mut values = [true; 2];
    let answer = evaluate_observed(
        view,
        index,
        &mut access,
        &mut values,
        nodes,
        scratch,
        construction_limits,
        evaluation_limits,
    );
    let result = check_answer(&answer, index, nodes, world, scratch, &initial, expected);
    // This later wrapper use retains the actual loan across every outcome.
    assert!(core::ptr::eq(answer.view(), view));
    assert_eq!((answer.view().lower(), answer.view().upper()), pair);
    // The helper initializes these buffers even when a constructor refuses.
    assert_eq!(access, [true, true, false, true]);
    assert_eq!(values, [false, true]);
    result
}

fn atom(view: &Bounds, index: u32, world: usize) -> (usize, Truth) {
    case(
        view,
        index,
        &ATOM,
        world,
        LIMITS,
        LIMITS,
        &mut [true, false, false, true],
        Expected::Answer(
            if world == 0 {
                Truth::Neither
            } else {
                Truth::Forced
            },
            if world == 0 { 5 } else { 3 },
            &ATOM_TABLE,
        ),
    )
    .expect("atom evaluation completes")
}

fn failures(view: &Bounds) {
    for (construction, expected) in [
        (
            Limits {
                worlds: 1,
                ..LIMITS
            },
            Expected::Frame(Error::Refused(Refusal::Budget(LimitKind::Worlds))),
        ),
        (
            Limits { cells: 3, ..LIMITS },
            Expected::Frame(Error::Refused(Refusal::Budget(LimitKind::Cells))),
        ),
        (
            Limits { work: 13, ..LIMITS },
            Expected::Frame(Error::Refused(Refusal::Budget(LimitKind::Work))),
        ),
        (
            Limits { atoms: 0, ..LIMITS },
            Expected::Model(Error::Refused(Refusal::Budget(LimitKind::Atoms))),
        ),
        (
            Limits { nodes: 0, ..LIMITS },
            Expected::Formula(Error::Refused(Refusal::Budget(LimitKind::Nodes))),
        ),
    ] {
        assert!(
            case(
                view,
                6,
                &ATOM,
                0,
                construction,
                LIMITS,
                &mut [true, false, false, true],
                expected,
            )
            .is_none()
        );
    }
    for (nodes, rejection) in [
        (&[][..], Rejection::EmptyFormula),
        (&[Node::Atom(1)][..], Rejection::Atom { node: 0, atom: 1 }),
        (
            &[Node::Imp(0, 0)][..],
            Rejection::Operand {
                node: 0,
                operand: 0,
            },
        ),
    ] {
        assert!(
            case(
                view,
                6,
                nodes,
                0,
                LIMITS,
                LIMITS,
                &mut [true, false, false, true],
                Expected::Formula(Error::Rejected(rejection)),
            )
            .is_none()
        );
    }
    // Frame and model each fit this independent construction work limit.
    // The longer formula exhausts its own counter before evaluation begins.
    assert!(
        case(
            view,
            6,
            &[Node::Top; 15],
            0,
            Limits { work: 14, ..LIMITS },
            LIMITS,
            &mut [true, false, false, true],
            Expected::Formula(Error::Refused(Refusal::Budget(LimitKind::Work))),
        )
        .is_none()
    );
    for (evaluation, kind) in [
        (
            Limits {
                worlds: 1,
                ..LIMITS
            },
            LimitKind::Worlds,
        ),
        (Limits { atoms: 0, ..LIMITS }, LimitKind::Atoms),
        (Limits { nodes: 0, ..LIMITS }, LimitKind::Nodes),
        (Limits { cells: 3, ..LIMITS }, LimitKind::Cells),
        (Limits { work: 4, ..LIMITS }, LimitKind::Work),
    ] {
        assert!(
            case(
                view,
                6,
                &ATOM,
                0,
                LIMITS,
                evaluation,
                &mut [true, false, false, true],
                Expected::Evaluation(Refusal::Budget(kind)),
            )
            .is_none()
        );
    }
    assert!(
        case(
            view,
            6,
            &ATOM,
            0,
            LIMITS,
            LIMITS,
            &mut [true],
            Expected::Evaluation(Refusal::Storage {
                required: 2,
                available: 1,
            }),
        )
        .is_none()
    );
}

fn main() {
    let mut resource = ordered(1, 5);
    let mut owner = Borrowed::new(&mut resource, ());
    with_expansion_scope(&mut owner, |mut scope| {
        let retained = scope.member(2).expect("entry member");
        let historical = atom(scope.observe(), 6, 0);
        assert_eq!(historical, (0, Truth::Neither));
        assert_eq!(atom(scope.observe(), 2, 1), (1, Truth::Forced));
        assert!(
            case(
                scope.observe(),
                6,
                &NEGATION,
                0,
                LIMITS,
                LIMITS,
                &mut [true, false, true, false, true, false, false, true],
                Expected::Answer(Truth::NegationForced, 15, &NEGATION_TABLE),
            )
            .is_some()
        );
        assert!(
            case(
                scope.observe(),
                6,
                &DOUBLE_NEGATION,
                0,
                LIMITS,
                LIMITS,
                &mut [
                    true, false, true, false, true, false, true, false, false, true
                ],
                Expected::Answer(Truth::Forced, 20, &DOUBLE_NEGATION_TABLE),
            )
            .is_some()
        );
        failures(scope.observe());

        let policy_refusal = scope.expand(0, 8, false);
        renewal(&policy_refusal, (1, 5), (1, 5), false);
        assert_eq!(atom(scope.observe(), 6, 0), historical);
        let shrink_refusal = scope.expand(2, 4, true);
        renewal(&shrink_refusal, (1, 5), (1, 5), false);
        assert_eq!(atom(scope.observe(), 6, 0), historical);

        let expanded = scope.expand(0, 8, true);
        renewal(&expanded, (1, 5), (0, 8), true);
        assert_eq!(atom(scope.observe(), 6, 1), (1, Truth::Forced));
        assert_eq!(historical, (0, Truth::Neither));
        assert!(scope.contains(retained));
        assert!(
            case(
                scope.observe(),
                6,
                &NEGATION,
                1,
                LIMITS,
                LIMITS,
                &mut [true, false, true, false, true, false, false, true],
                Expected::Answer(Truth::NegationForced, 15, &NEGATION_TABLE),
            )
            .is_some()
        );
        assert!(
            case(
                scope.observe(),
                6,
                &DOUBLE_NEGATION,
                1,
                LIMITS,
                LIMITS,
                &mut [
                    true, false, true, false, true, false, true, false, false, true
                ],
                Expected::Answer(Truth::Forced, 20, &DOUBLE_NEGATION_TABLE),
            )
            .is_some()
        );
        // Ending each answer's last use permits another actual expansion.
        let expanded_again = scope.expand(0, u32::MAX, true);
        renewal(&expanded_again, (0, 8), (0, u32::MAX), true);
        assert_eq!(atom(scope.observe(), u32::MAX, 1), (1, Truth::Forced));
    });

    let mut access = [false; 4];
    let mut values = [true; 2];
    let mut scratch = [true, false, false, true];
    let initial = scratch;
    let answer = observe_evaluate(
        &mut owner,
        0,
        &mut access,
        &mut values,
        &ATOM,
        &mut scratch,
        LIMITS,
        LIMITS,
    );
    assert_eq!(
        check_answer(
            &answer,
            0,
            &ATOM,
            1,
            &scratch,
            &initial,
            Expected::Answer(Truth::Forced, 3, &ATOM_TABLE),
        ),
        Some((1, Truth::Forced)),
    );
    assert_eq!(
        (answer.view().lower(), answer.view().upper()),
        (0, u32::MAX)
    );
    assert_eq!(access, [true, true, false, true]);
    assert_eq!(values, [false, true]);
    let equal = issy_lifecycle::bounds::expand_observe(&mut owner, 0, u32::MAX, true);
    renewal(&equal, (0, u32::MAX), (0, u32::MAX), true);
}
