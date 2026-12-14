#![allow(dead_code, unused_imports)]
#[path = "../bounds.rs"]
mod bounds;
#[path = "../../contract/try_bounds_u32.rs"]
mod bounds_contract;
#[path = "../protocol.rs"]
mod protocol;
#[path = "../release.rs"]
mod release;
#[path = "../shared_bounds.rs"]
mod shared_bounds;
#[path = "../shared_bounds_client.rs"]
mod shared_bounds_client;
#[path = "../shared_bounds_intuit.rs"]
mod shared_bounds_intuit;

use intuit::{Error, LimitKind, Limits, Node, Refusal, Rejection, Truth};
use shared_bounds::{
    Decision, HistoricalClass, Invocation, RefusalReason, Request, SharedBounds, Side,
};
use shared_bounds_intuit::{
    ObserverError, SharedBoundsAnswer, evaluate_observed, observe_evaluate,
};

const LIMITS: Limits = Limits {
    worlds: 8,
    atoms: 2,
    nodes: 16,
    cells: 128,
    work: 1024,
};
const P: [Node; 1] = [Node::Atom(0)];
const Q: [Node; 1] = [Node::Atom(1)];
const P_IMPLIES_NOT_Q: [Node; 5] = [
    Node::Atom(0),
    Node::Atom(1),
    Node::Bottom,
    Node::Imp(1, 2),
    Node::Imp(0, 3),
];
const P_TABLE: [bool; 8] = [false, false, false, true, true, false, false, true];
const Q_TABLE: [bool; 8] = [false, false, false, false, false, true, true, true];
const IMPLICATION_TABLE: [bool; 40] = [
    false, false, false, true, true, false, false, true, false, false, false, false, false, true,
    true, true, false, false, false, false, false, false, false, false, true, false, false, true,
    false, false, false, false, true, true, false, true, false, true, false, false,
];
const ROW_MASKS: [u8; 8] = [1, 43, 255, 8, 152, 32, 224, 128];

enum Expected<'a> {
    Answer(Truth, usize, &'a [bool]),
    Frame(Error),
    Model(Error),
    Formula(Error),
    Evaluation(Refusal),
}

fn world(class: HistoricalClass) -> usize {
    match class {
        HistoricalClass::Z0 => 0,
        HistoricalClass::Z1 => 1,
        HistoricalClass::Z2 => 2,
        HistoricalClass::L0 => 3,
        HistoricalClass::L1 => 4,
        HistoricalClass::R0 => 5,
        HistoricalClass::R1 => 6,
        HistoricalClass::B => 7,
    }
}

fn issue(left: (u32, u32), right: (u32, u32), credits: u32) -> SharedBounds {
    // This fixture is inside the existing designated crate-private client boundary.
    match shared_bounds_client::issue(left.0, left.1, right.0, right.1, credits) {
        Ok(owner) => owner,
        Err(_) => panic!("ordered fixture refused"),
    }
}

fn request(side: Side, lower: u32, upper: u32, payload: u32) -> Request {
    Request {
        side,
        lower,
        upper,
        payload,
    }
}

fn side(side: Side) -> u32 {
    match side {
        Side::Left => 0,
        Side::Right => 1,
    }
}

fn request_fields(request: Request) -> (u32, u32, u32, u32) {
    (
        side(request.side),
        request.lower,
        request.upper,
        request.payload,
    )
}

fn refusal(reason: RefusalReason) -> u32 {
    match reason {
        RefusalReason::Unordered => 0,
        RefusalReason::NonContaining => 1,
        RefusalReason::Exhausted => 2,
        RefusalReason::CanonicalRefusal => 3,
    }
}

fn exact(invocation: &Invocation, requested: Request, reason: Option<u32>, previous: u32) {
    assert_eq!(
        request_fields(invocation.request),
        request_fields(requested)
    );
    match (&invocation.decision, &invocation.canonical, reason) {
        (Decision::Accepted, Ok(actual), None) => assert_eq!(*actual, previous),
        (Decision::Refused(actual_reason), Err(actual), Some(expected)) => {
            assert_eq!(refusal(*actual_reason), expected);
            assert_eq!(actual.previous_lower, previous);
        }
        _ => panic!("wrong actual invocation decision or canonical payload"),
    }
}

fn check_answer(
    answer: &SharedBoundsAnswer<'_, '_, '_>,
    nodes: &[Node],
    selected: usize,
    scratch: &[bool],
    initial: &[bool],
    expected: Expected<'_>,
) -> Option<(usize, Truth)> {
    assert_eq!(world(answer.class()), selected);
    assert_eq!(world(answer.view().historical_class()), selected);
    assert_eq!(answer.view().left_membership(), P_TABLE[selected]);
    assert_eq!(answer.view().right_membership(), Q_TABLE[selected]);
    match (answer.outcome(), expected) {
        (Ok(judgement), Expected::Answer(truth, work, table)) => {
            assert_eq!(judgement.truth(), truth);
            assert_eq!(judgement.work(), work);
            assert_eq!(judgement.is_forced(), truth == Truth::Forced);
            assert_eq!(
                judgement.is_negation_forced(),
                truth == Truth::NegationForced
            );
            let query = judgement.query();
            assert_eq!(query.world(), selected);
            assert_eq!(query.required_cells(), 8 * nodes.len());
            assert_eq!(query.model().frame().worlds(), 8);
            for (source, mask) in ROW_MASKS.iter().enumerate() {
                for target in 0..8 {
                    assert_eq!(
                        query.model().frame().accessible(source, target),
                        Some(mask & (1 << target) != 0),
                    );
                }
                assert_eq!(query.model().atom(source, 0), Some(P_TABLE[source]));
                assert_eq!(query.model().atom(source, 1), Some(Q_TABLE[source]));
            }
            assert_eq!(query.model().frame().accessibility().len(), 64);
            assert_eq!(query.model().atoms(), 2);
            assert_eq!(query.model().valuation().len(), 16);
            assert_eq!(query.formula().atoms(), 2);
            assert_eq!(query.formula().nodes(), nodes);
            assert_eq!(&scratch[..table.len()], table);
            assert_eq!(scratch[table.len()..], initial[table.len()..]);
            Some((query.world(), judgement.truth()))
        }
        (Err(ObserverError::Frame(actual)), Expected::Frame(expected))
        | (Err(ObserverError::Model(actual)), Expected::Model(expected))
        | (Err(ObserverError::Formula(actual)), Expected::Formula(expected)) => {
            assert_eq!(*actual, expected);
            assert_eq!(scratch, initial);
            None
        }
        (Err(ObserverError::Evaluation(actual)), Expected::Evaluation(expected)) => {
            assert_eq!(*actual, expected);
            if expected == Refusal::Budget(LimitKind::Work) {
                // Nine work units write exactly the first atom row, then stop.
                assert_eq!(&scratch[..8], &P_TABLE);
                assert_eq!(scratch[8..], initial[8..]);
            } else {
                assert_eq!(scratch, initial);
            }
            None
        }
        _ => panic!("wrong observer outcome stage or payload"),
    }
}

fn case(
    owner: &SharedBounds,
    nodes: &[Node],
    selected: usize,
    construction: Limits,
    evaluation: Limits,
    scratch: &mut [bool],
    expected: Expected<'_>,
) -> Option<(usize, Truth)> {
    let initial = scratch.to_vec();
    let mut access = [false; 64];
    let mut values = [true; 16];
    let answer = evaluate_observed(
        owner.observe(),
        &mut access,
        &mut values,
        nodes,
        scratch,
        construction,
        evaluation,
    );
    let result = check_answer(&answer, nodes, selected, scratch, &initial, expected);
    // Last wrapper use keeps the whole-owner loan alive through every check.
    assert_eq!(world(answer.view().historical_class()), selected);
    // Buffers initialize even when construction or evaluation refuses.
    for (source, mask) in ROW_MASKS.iter().enumerate() {
        for target in 0..8 {
            assert_eq!(access[source * 8 + target], mask & (1 << target) != 0);
        }
        assert_eq!(
            (values[source * 2], values[source * 2 + 1]),
            (P_TABLE[source], Q_TABLE[source])
        );
    }
    result
}

fn implication(owner: &SharedBounds, selected: usize, truth: Truth) -> (usize, Truth) {
    case(
        owner,
        &P_IMPLIES_NOT_Q,
        selected,
        LIMITS,
        LIMITS,
        &mut [true; 43],
        Expected::Answer(
            truth,
            if truth == Truth::Forced { 173 } else { 181 },
            &IMPLICATION_TABLE,
        ),
    )
    .expect("implication evaluation completes")
}

fn second_request(first: &Invocation) -> Request {
    let next_side = match first.request.side {
        Side::Left => Side::Right,
        Side::Right => Side::Left,
    };
    // Branch on the actual first request, decision and canonical return.
    match (&first.decision, &first.canonical) {
        (Decision::Accepted, Ok(previous)) => request(
            next_side,
            first.request.lower,
            first.request.upper,
            first
                .request
                .payload
                .checked_add(*previous)
                .expect("bounded fixture payload"),
        ),
        (Decision::Refused(RefusalReason::NonContaining), Err(actual)) => request(
            next_side,
            actual.previous_lower,
            u32::MAX,
            first
                .request
                .payload
                .checked_add(actual.previous_lower)
                .expect("bounded fixture payload"),
        ),
        _ => panic!("unexpected actual first-return branch"),
    }
}

fn competing_updates(credits: u32) {
    let owner = issue((1, 2), (1, 2), credits);
    let historical = implication(
        &owner,
        if credits == 1 { 1 } else { 2 },
        if credits == 1 {
            Truth::Forced
        } else {
            Truth::Neither
        },
    );
    let requested = request(Side::Left, 0, u32::MAX, 71);
    let first = owner.invoke(requested);
    exact(&first.invocation, requested, None, 1);
    let continuation = second_request(&first.invocation);
    assert_eq!(request_fields(continuation), (1, 0, u32::MAX, 72));
    let owner = first.into_owner();
    assert_eq!(
        world(owner.observe().historical_class()),
        if credits == 1 { 3 } else { 4 }
    );
    let second = owner.invoke(continuation);
    exact(
        &second.invocation,
        continuation,
        if credits == 1 { Some(2) } else { None },
        1,
    );
    let owner = second.into_owner();
    let renewed = implication(
        &owner,
        if credits == 1 { 3 } else { 7 },
        if credits == 1 {
            Truth::Forced
        } else {
            Truth::NegationForced
        },
    );
    assert_eq!(
        historical,
        if credits == 1 {
            (1, Truth::Forced)
        } else {
            (2, Truth::Neither)
        }
    );
    assert_eq!(
        renewed,
        if credits == 1 {
            (3, Truth::Forced)
        } else {
            (7, Truth::NegationForced)
        }
    );
    owner.retire();
}

fn refused_then_accepted() {
    let owner = issue((1, 2), (1, 2), 1);
    let requested = request(Side::Left, 2, 2, 83);
    let first = owner.invoke(requested);
    exact(&first.invocation, requested, Some(1), 1);
    let continuation = second_request(&first.invocation);
    assert_eq!(request_fields(continuation), (1, 1, u32::MAX, 84));
    let owner = first.into_owner();
    assert_eq!(implication(&owner, 1, Truth::Forced), (1, Truth::Forced));
    let second = owner.invoke(continuation);
    exact(&second.invocation, continuation, None, 1);
    let owner = second.into_owner();
    assert_eq!(implication(&owner, 5, Truth::Forced), (5, Truth::Forced));
    owner.retire();
}

fn charged_identity_renewal() {
    let owner = issue((1, 2), (1, 2), 1);
    let mut access = [false; 64];
    let mut values = [true; 16];
    let mut scratch = [true; 11];
    let initial = scratch;
    let answer = observe_evaluate(
        &owner,
        &mut access,
        &mut values,
        &P,
        &mut scratch,
        LIMITS,
        LIMITS,
    );
    let historical = check_answer(
        &answer,
        &P,
        1,
        &scratch,
        &initial,
        Expected::Answer(Truth::Neither, 17, &P_TABLE),
    )
    .expect("atom evaluation completes");
    assert_eq!(world(answer.view().historical_class()), 1);
    // The last retained-answer use precedes consuming the actual owner.
    let identity = request(Side::Left, 1, 2, 97);
    let first = owner.invoke(identity);
    exact(&first.invocation, identity, None, 1);
    let owner = first.into_owner();
    let renewed = case(
        &owner,
        &P,
        0,
        LIMITS,
        LIMITS,
        &mut [true; 11],
        Expected::Answer(Truth::NegationForced, 17, &P_TABLE),
    )
    .expect("renewed atom evaluation completes");
    assert_eq!(historical, (1, Truth::Neither));
    assert_eq!(renewed, (0, Truth::NegationForced));
    let second = owner.invoke(request(Side::Left, 1, 2, 101));
    exact(
        &second.invocation,
        request(Side::Left, 1, 2, 101),
        Some(2),
        1,
    );
    second.into_owner().retire();
}

fn all_classes() {
    let cases = [
        ((1, 2), (1, 2), 0, 0),
        ((1, 2), (1, 2), 1, 1),
        ((1, 2), (1, 2), u32::MAX, 2),
        ((5, 5), (1, 2), 0, 3),
        ((5, 5), (1, 2), 9, 4),
        ((1, 2), (9, 9), 0, 5),
        ((1, 2), (9, 9), 1, 6),
        ((0, u32::MAX), (0, u32::MAX), 0, 7),
    ];
    for (left, right, credits, selected) in cases {
        let owner = issue(left, right, credits);
        for (nodes, table, present, impossible) in [
            (
                &P,
                &P_TABLE,
                P_TABLE[selected],
                selected == 0 || selected == 5,
            ),
            (
                &Q,
                &Q_TABLE,
                Q_TABLE[selected],
                selected == 0 || selected == 3,
            ),
        ] {
            let truth = if present {
                Truth::Forced
            } else if impossible {
                Truth::NegationForced
            } else {
                Truth::Neither
            };
            assert!(
                case(
                    &owner,
                    nodes,
                    selected,
                    LIMITS,
                    LIMITS,
                    &mut [true; 11],
                    Expected::Answer(truth, if present { 9 } else { 17 }, table),
                )
                .is_some()
            );
        }
        owner.retire();
    }
}

fn failures() {
    let owner = issue((1, 2), (1, 2), 2);
    for (construction, expected) in [
        (
            Limits {
                worlds: 7,
                ..LIMITS
            },
            Expected::Frame(Error::Refused(Refusal::Budget(LimitKind::Worlds))),
        ),
        (
            Limits {
                cells: 63,
                ..LIMITS
            },
            Expected::Frame(Error::Refused(Refusal::Budget(LimitKind::Cells))),
        ),
        (
            Limits {
                work: 583,
                ..LIMITS
            },
            Expected::Frame(Error::Refused(Refusal::Budget(LimitKind::Work))),
        ),
        (
            Limits { atoms: 1, ..LIMITS },
            Expected::Model(Error::Refused(Refusal::Budget(LimitKind::Atoms))),
        ),
        (
            Limits { nodes: 0, ..LIMITS },
            Expected::Formula(Error::Refused(Refusal::Budget(LimitKind::Nodes))),
        ),
    ] {
        assert!(
            case(
                &owner,
                &P,
                2,
                construction,
                LIMITS,
                &mut [true; 43],
                expected
            )
            .is_none()
        );
    }
    for (nodes, rejection) in [
        (&[][..], Rejection::EmptyFormula),
        (&[Node::Atom(2)][..], Rejection::Atom { node: 0, atom: 2 }),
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
                &owner,
                nodes,
                2,
                LIMITS,
                LIMITS,
                &mut [true; 43],
                Expected::Formula(Error::Rejected(rejection)),
            )
            .is_none()
        );
    }
    // Frame needs 584 work units; model and formula have independent counters.
    assert!(
        case(
            &owner,
            &P_IMPLIES_NOT_Q,
            2,
            Limits {
                work: 584,
                ..LIMITS
            },
            LIMITS,
            &mut [true; 43],
            Expected::Answer(Truth::Neither, 181, &IMPLICATION_TABLE),
        )
        .is_some()
    );
    assert!(
        case(
            &owner,
            &[Node::Top; 585],
            2,
            Limits {
                nodes: 585,
                work: 584,
                ..LIMITS
            },
            LIMITS,
            &mut [true; 43],
            Expected::Formula(Error::Refused(Refusal::Budget(LimitKind::Work))),
        )
        .is_none()
    );
    for (evaluation, kind) in [
        (
            Limits {
                worlds: 7,
                ..LIMITS
            },
            LimitKind::Worlds,
        ),
        (Limits { atoms: 1, ..LIMITS }, LimitKind::Atoms),
        (Limits { nodes: 4, ..LIMITS }, LimitKind::Nodes),
        (
            Limits {
                cells: 63,
                ..LIMITS
            },
            LimitKind::Cells,
        ),
        (Limits { work: 9, ..LIMITS }, LimitKind::Work),
    ] {
        assert!(
            case(
                &owner,
                &P_IMPLIES_NOT_Q,
                2,
                LIMITS,
                evaluation,
                &mut [true; 43],
                Expected::Evaluation(Refusal::Budget(kind)),
            )
            .is_none()
        );
    }
    assert!(
        case(
            &owner,
            &P_IMPLIES_NOT_Q,
            2,
            LIMITS,
            LIMITS,
            &mut [true; 39],
            Expected::Evaluation(Refusal::Storage {
                required: 40,
                available: 39
            }),
        )
        .is_none()
    );
    // None of the constructor/evaluator refusals consumed invocation credit.
    let identity = request(Side::Right, 1, 2, 107);
    let first = owner.invoke(identity);
    exact(&first.invocation, identity, None, 1);
    let owner = first.into_owner();
    assert_eq!(world(owner.observe().historical_class()), 1);
    let second = owner.invoke(identity);
    exact(&second.invocation, identity, None, 1);
    let owner = second.into_owner();
    assert_eq!(world(owner.observe().historical_class()), 0);
    owner.retire();
}

fn main() {
    competing_updates(1);
    competing_updates(2);
    refused_then_accepted();
    charged_identity_renewal();
    all_classes();
    failures();
}
