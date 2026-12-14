#![allow(dead_code)]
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

use intuit::{Judgement, Limits, Node, Refusal, Truth};
use shared_bounds::{
    Decision, HistoricalClass, Invocation, RefusalReason, Request, SharedBounds, Side,
};

const FORMULA: [Node; 5] = [
    Node::Atom(0),
    Node::Atom(1),
    Node::Bottom,
    Node::Imp(1, 2),
    Node::Imp(0, 3),
];
const CONJUNCTION: [Node; 3] = [Node::Atom(0), Node::Atom(1), Node::And(0, 1)];
const ATOM_P: [Node; 1] = [Node::Atom(0)];
const LIMITS: Limits = Limits {
    worlds: 8,
    atoms: 2,
    nodes: 5,
    cells: 128,
    work: 1024,
};

fn issue() -> SharedBounds {
    issue_with(2)
}

fn issue_with(credits: u32) -> SharedBounds {
    match shared_bounds_client::issue(1, 2, 1, 2, credits) {
        Ok(owner) => owner,
        Err(_) => panic!("ordered fixture refused"),
    }
}

fn fields(invocation: &Invocation) -> (u32, u32, u32, u32) {
    let request = invocation.request;
    let side = match request.side {
        Side::Left => 0,
        Side::Right => 1,
    };
    (side, request.lower, request.upper, request.payload)
}

fn truth(owner: &SharedBounds) -> Truth {
    let mut access = [false; 64];
    let mut values = [false; 16];
    let mut scratch = [false; 40];
    let answer = shared_bounds_intuit::observe_evaluate(
        owner,
        &mut access,
        &mut values,
        &FORMULA,
        &mut scratch,
        LIMITS,
        LIMITS,
    );
    match answer.outcome() {
        Ok(judgement) => judgement.truth(),
        Err(_) => panic!("bounded observation refused"),
    }
}

fn followup_full_left(
    owner: SharedBounds,
    payload: u32,
    expected: HistoricalClass,
) -> SharedBounds {
    let first = Request {
        side: Side::Left,
        lower: 0,
        upper: u32::MAX,
        payload,
    };
    let reply = owner.invoke_with_followup(first);
    assert_eq!(fields(&reply.first), (0, 0, u32::MAX, payload));
    assert_eq!(fields(&reply.second), (0, 1, u32::MAX, payload));
    match (
        &reply.first.decision,
        &reply.first.canonical,
        &reply.second.decision,
        &reply.second.canonical,
    ) {
        (
            Decision::Accepted,
            Ok(1),
            Decision::Refused(RefusalReason::NonContaining),
            Err(refusal),
        ) => assert_eq!(refusal.previous_lower, 0),
        _ => panic!("full-left followup must retain both actual outcomes"),
    }
    let owner = reply.into_owner();
    {
        let view = owner.observe();
        assert!(view.left_membership());
        assert!(!view.right_membership());
        assert!(matches!(
            (view.historical_class(), expected),
            (HistoricalClass::L0, HistoricalClass::L0) | (HistoricalClass::L1, HistoricalClass::L1)
        ));
    }
    owner
}

fn copy_judgement<'model, 'formula>(
    answer: &shared_bounds_intuit::SharedBoundsAnswer<'_, 'model, 'formula>,
) -> Judgement<'model, 'formula> {
    match answer.outcome() {
        Ok(judgement) => *judgement,
        Err(_) => panic!("expected a completed intuitionistic judgement"),
    }
}

fn assert_judgement(judgement: Judgement<'_, '_>, nodes: &[Node], world: usize, truth: Truth) {
    let query = judgement.query();
    assert_eq!(query.world(), world);
    assert_eq!(query.formula().nodes().len(), nodes.len());
    assert!(std::ptr::eq(
        query.formula().nodes().as_ptr(),
        nodes.as_ptr()
    ));
    assert_eq!(query.model().frame().worlds(), 8);
    assert_eq!(query.model().atoms(), 2);
    assert_eq!(judgement.truth(), truth);
}

fn forced_implication_transport_after_followup() {
    let owner = issue_with(1);
    let mut old_access = [false; 64];
    let mut old_values = [false; 16];
    let mut old_scratch = [false; 40];
    let old_answer = shared_bounds_intuit::observe_evaluate(
        &owner,
        &mut old_access,
        &mut old_values,
        &FORMULA,
        &mut old_scratch,
        LIMITS,
        LIMITS,
    );
    assert!(matches!(old_answer.class(), HistoricalClass::Z1));
    assert!(matches!(
        old_answer.view().historical_class(),
        HistoricalClass::Z1
    ));
    let old = copy_judgement(&old_answer);
    assert_judgement(old, &FORMULA, 1, Truth::Forced);
    assert_eq!(old.query().model().atom(1, 0), Some(false));
    assert_eq!(old.query().model().atom(1, 1), Some(false));
    drop(old_answer);

    let owner = followup_full_left(owner, 201, HistoricalClass::L0);
    let mut fresh_access = [false; 64];
    let mut fresh_values = [false; 16];
    let mut fresh_scratch = [false; 40];
    let fresh_answer = shared_bounds_intuit::observe_evaluate(
        &owner,
        &mut fresh_access,
        &mut fresh_values,
        &FORMULA,
        &mut fresh_scratch,
        LIMITS,
        LIMITS,
    );
    assert!(matches!(fresh_answer.class(), HistoricalClass::L0));
    assert!(fresh_answer.view().left_membership());
    assert!(!fresh_answer.view().right_membership());
    let fresh = copy_judgement(&fresh_answer);
    assert_judgement(fresh, &FORMULA, 3, Truth::Forced);
    assert_eq!(fresh.query().model().atom(3, 0), Some(true));
    assert_eq!(fresh.query().model().atom(3, 1), Some(false));
    drop(fresh_answer);

    // The copied judgement retains its original checked query. It carries no
    // owner and cannot refresh itself after the consuming followup.
    assert_judgement(old, &FORMULA, 1, Truth::Forced);
    assert_eq!(old.query().model().atom(1, 0), Some(false));
    assert_eq!(old.query().model().atom(1, 1), Some(false));

    // A current decisive judgement does not turn a later storage refusal into
    // a new answer, and the refusal leaves its caller scratch untouched.
    let mut refusal_access = [false; 64];
    let mut refusal_values = [false; 16];
    let mut refusal_scratch = [true; 39];
    let refusal_answer = shared_bounds_intuit::observe_evaluate(
        &owner,
        &mut refusal_access,
        &mut refusal_values,
        &FORMULA,
        &mut refusal_scratch,
        LIMITS,
        LIMITS,
    );
    assert!(matches!(refusal_answer.class(), HistoricalClass::L0));
    match refusal_answer.outcome() {
        Err(shared_bounds_intuit::ObserverError::Evaluation(Refusal::Storage {
            required: 40,
            available: 39,
        })) => {}
        _ => panic!("short scratch must retain the exact evaluator refusal"),
    }
    assert_eq!(refusal_scratch, [true; 39]);
    drop(refusal_answer);
    assert_judgement(old, &FORMULA, 1, Truth::Forced);
    assert_eq!(old.query().model().atom(1, 0), Some(false));
    owner.retire();
}

fn negation_forced_conjunction_transport_after_followup() {
    let owner = issue_with(1);
    let mut old_access = [false; 64];
    let mut old_values = [false; 16];
    let mut old_scratch = [false; 24];
    let old_answer = shared_bounds_intuit::observe_evaluate(
        &owner,
        &mut old_access,
        &mut old_values,
        &CONJUNCTION,
        &mut old_scratch,
        LIMITS,
        LIMITS,
    );
    assert!(matches!(old_answer.class(), HistoricalClass::Z1));
    let old = copy_judgement(&old_answer);
    assert_judgement(old, &CONJUNCTION, 1, Truth::NegationForced);
    assert_eq!(old.query().model().atom(1, 0), Some(false));
    assert_eq!(old.query().model().atom(1, 1), Some(false));
    drop(old_answer);

    let owner = followup_full_left(owner, 202, HistoricalClass::L0);
    let mut fresh_access = [false; 64];
    let mut fresh_values = [false; 16];
    let mut fresh_scratch = [false; 24];
    let fresh_answer = shared_bounds_intuit::observe_evaluate(
        &owner,
        &mut fresh_access,
        &mut fresh_values,
        &CONJUNCTION,
        &mut fresh_scratch,
        LIMITS,
        LIMITS,
    );
    assert!(matches!(fresh_answer.class(), HistoricalClass::L0));
    let fresh = copy_judgement(&fresh_answer);
    assert_judgement(fresh, &CONJUNCTION, 3, Truth::NegationForced);
    assert_eq!(fresh.query().model().atom(3, 0), Some(true));
    assert_eq!(fresh.query().model().atom(3, 1), Some(false));
    drop(fresh_answer);

    assert_judgement(old, &CONJUNCTION, 1, Truth::NegationForced);
    assert_eq!(old.query().model().atom(1, 0), Some(false));
    assert_eq!(old.query().model().atom(1, 1), Some(false));
    owner.retire();
}

fn two_credit_followup_resolves_neither_atom() {
    let owner = issue_with(2);
    let mut old_access = [false; 64];
    let mut old_values = [false; 16];
    let mut old_scratch = [false; 8];
    let old_answer = shared_bounds_intuit::observe_evaluate(
        &owner,
        &mut old_access,
        &mut old_values,
        &ATOM_P,
        &mut old_scratch,
        LIMITS,
        LIMITS,
    );
    assert!(matches!(old_answer.class(), HistoricalClass::Z2));
    let old = copy_judgement(&old_answer);
    assert_judgement(old, &ATOM_P, 2, Truth::Neither);
    assert_eq!(old.query().model().atom(2, 0), Some(false));
    assert_eq!(old.query().model().atom(2, 1), Some(false));
    drop(old_answer);

    let owner = followup_full_left(owner, 203, HistoricalClass::L1);
    let mut fresh_access = [false; 64];
    let mut fresh_values = [false; 16];
    let mut fresh_scratch = [false; 8];
    let fresh_answer = shared_bounds_intuit::observe_evaluate(
        &owner,
        &mut fresh_access,
        &mut fresh_values,
        &ATOM_P,
        &mut fresh_scratch,
        LIMITS,
        LIMITS,
    );
    assert!(matches!(fresh_answer.class(), HistoricalClass::L1));
    let fresh = copy_judgement(&fresh_answer);
    assert_judgement(fresh, &ATOM_P, 4, Truth::Forced);
    assert_eq!(fresh.query().model().atom(4, 0), Some(true));
    assert_eq!(fresh.query().model().atom(4, 1), Some(false));
    drop(fresh_answer);

    assert_judgement(old, &ATOM_P, 2, Truth::Neither);
    assert_eq!(old.query().model().atom(2, 0), Some(false));
    assert_eq!(old.query().model().atom(2, 1), Some(false));
    owner.retire();
}

fn identity_followups_preserve_historical_neither() {
    let owner = issue_with(2);
    let mut old_access = [false; 64];
    let mut old_values = [false; 16];
    let mut old_scratch = [false; 8];
    let old_answer = shared_bounds_intuit::observe_evaluate(
        &owner,
        &mut old_access,
        &mut old_values,
        &ATOM_P,
        &mut old_scratch,
        LIMITS,
        LIMITS,
    );
    assert!(matches!(old_answer.class(), HistoricalClass::Z2));
    let old = copy_judgement(&old_answer);
    assert_judgement(old, &ATOM_P, 2, Truth::Neither);
    drop(old_answer);

    let identity = Request {
        side: Side::Left,
        lower: 1,
        upper: 2,
        payload: 204,
    };
    let reply = owner.invoke_with_followup(identity);
    assert_eq!(fields(&reply.first), (0, 1, 2, 204));
    assert_eq!(fields(&reply.second), (0, 1, 2, 204));
    match (
        &reply.first.decision,
        &reply.first.canonical,
        &reply.second.decision,
        &reply.second.canonical,
    ) {
        (Decision::Accepted, Ok(1), Decision::Accepted, Ok(1)) => {}
        _ => panic!("both actual identity updates must be accepted"),
    }
    let owner = reply.into_owner();
    {
        let view = owner.observe();
        assert!(!view.left_membership());
        assert!(!view.right_membership());
        assert!(matches!(view.historical_class(), HistoricalClass::Z0));
    }

    let mut fresh_access = [false; 64];
    let mut fresh_values = [false; 16];
    let mut fresh_scratch = [false; 8];
    let fresh_answer = shared_bounds_intuit::observe_evaluate(
        &owner,
        &mut fresh_access,
        &mut fresh_values,
        &ATOM_P,
        &mut fresh_scratch,
        LIMITS,
        LIMITS,
    );
    assert!(matches!(fresh_answer.class(), HistoricalClass::Z0));
    let fresh = copy_judgement(&fresh_answer);
    assert_judgement(fresh, &ATOM_P, 0, Truth::NegationForced);
    assert_eq!(fresh.query().model().atom(0, 0), Some(false));
    assert_eq!(fresh.query().model().atom(0, 1), Some(false));
    drop(fresh_answer);

    assert_judgement(old, &ATOM_P, 2, Truth::Neither);
    assert_eq!(old.query().model().atom(2, 0), Some(false));
    owner.retire();
}

fn main() {
    let first = Request {
        side: Side::Left,
        lower: 0,
        upper: u32::MAX,
        payload: 107,
    };
    let reply = issue().invoke_with_followup(first);
    assert_eq!(fields(&reply.first), (0, 0, u32::MAX, 107));
    assert_eq!(fields(&reply.second), (0, 1, u32::MAX, 107));
    match (
        &reply.first.decision,
        &reply.first.canonical,
        &reply.second.decision,
        &reply.second.canonical,
    ) {
        (
            Decision::Accepted,
            Ok(1),
            Decision::Refused(RefusalReason::NonContaining),
            Err(refusal),
        ) => {
            assert_eq!(refusal.previous_lower, 0);
        }
        _ => panic!("actual success must select the refused followup"),
    }
    let owner = reply.into_owner();
    assert!(matches!(
        owner.observe().historical_class(),
        HistoricalClass::L1
    ));
    assert_eq!(truth(&owner), Truth::Neither);

    // The same membership mask with the last credit spent forces this formula.
    let identity = Request {
        side: Side::Left,
        lower: 0,
        upper: u32::MAX,
        payload: 107,
    };
    let reply = owner.invoke(identity);
    assert!(matches!(reply.invocation.decision, Decision::Accepted));
    let owner = reply.into_owner();
    let view = owner.observe();
    assert!(view.left_membership());
    assert!(!view.right_membership());
    assert!(matches!(view.historical_class(), HistoricalClass::L0));
    assert_eq!(truth(&owner), Truth::Forced);
    owner.retire();

    let first = Request {
        side: Side::Left,
        lower: 2,
        upper: 1,
        payload: 109,
    };
    let reply = issue().invoke_with_followup(first);
    assert_eq!(fields(&reply.first), (0, 2, 1, 109));
    assert_eq!(fields(&reply.second), (1, 0, u32::MAX, 1));
    match (
        &reply.first.decision,
        &reply.first.canonical,
        &reply.second.decision,
        &reply.second.canonical,
    ) {
        (Decision::Refused(RefusalReason::Unordered), Err(refusal), Decision::Accepted, Ok(1)) => {
            assert_eq!(refusal.previous_lower, 1);
        }
        _ => panic!("actual refusal must select the other owner's acquisition"),
    }
    let owner = reply.into_owner();
    assert!(matches!(
        owner.observe().historical_class(),
        HistoricalClass::R1
    ));
    assert_eq!(truth(&owner), Truth::Neither);
    owner.retire();

    forced_implication_transport_after_followup();
    negation_forced_conjunction_transport_after_followup();
    two_credit_followup_resolves_neither_atom();
    identity_followups_preserve_historical_neither();
}
