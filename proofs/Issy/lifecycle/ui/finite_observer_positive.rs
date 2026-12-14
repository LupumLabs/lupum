use intuit::{Formula, Frame, LimitKind, Limits, Model, Node, Refusal, Truth};
use issy_lifecycle::bounds::{Bounds, BoundsRenewal};
use issy_lifecycle::bounds_scope::{ExpansionScope, with_expansion_scope};
use issy_lifecycle::release::borrowed::Borrowed;

const INDEX: u32 = 6;
const ACCESS: [bool; 4] = [true, true, false, true];
const LIMITS: Limits = Limits {
    worlds: 2,
    atoms: 1,
    nodes: 4,
    cells: 8,
    work: 64,
};
const ATOM: [Node; 1] = [Node::Atom(0)];
const NEGATION: [Node; 3] = [Node::Atom(0), Node::Bottom, Node::Imp(0, 1)];
const DOUBLE_NEGATION: [Node; 4] = [
    Node::Atom(0),
    Node::Bottom,
    Node::Imp(0, 1),
    Node::Imp(2, 1),
];

fn ordered(lower: u32, upper: u32) -> Bounds {
    match Bounds::new(lower, upper) {
        Ok(bounds) => bounds,
        Err(_) => panic!("ordered bounds were refused"),
    }
}

fn membership(scope: &mut ExpansionScope<'_, '_, '_>, index: u32) -> bool {
    match scope.member(index) {
        Some(member) => scope.contains(member),
        None => false,
    }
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

fn current_view(view: &Bounds) {
    assert_eq!((view.lower(), view.upper()), (0, u32::MAX));
}

fn classify(
    view: &Bounds,
    model: Model<'_>,
    nodes: &[Node],
    world: usize,
    expected: Truth,
    work: usize,
) {
    let formula = Formula::new(1, nodes, LIMITS).unwrap();
    let query = model.query(formula, world).unwrap();
    let required = query.required_cells();
    assert_eq!(required, 2 * nodes.len());
    let mut scratch = [
        true, false, true, false, true, false, true, false, false, true,
    ];
    let initial = scratch;
    let answer = query
        .evaluate(&mut scratch, Limits { work, ..LIMITS })
        .unwrap();
    assert_eq!(answer.truth(), expected);
    assert_eq!(answer.work(), work);
    assert_eq!(answer.query().world(), world);
    assert_eq!(answer.query().model().valuation(), &[false, true]);
    assert_eq!(answer.query().formula().nodes(), nodes);
    assert_eq!(scratch[required..], initial[required..]);
    // This use keeps the actual whole-resource loan live across evaluation.
    current_view(view);

    scratch[..required].fill(false);
    assert_eq!(answer.truth(), expected);
    assert_eq!(scratch[required..], initial[required..]);
    current_view(view);
}

fn resource_refusals(view: &Bounds, model: Model<'_>, world: usize, work: usize) {
    let formula = Formula::new(1, &ATOM, LIMITS).unwrap();
    let query = model.query(formula, world).unwrap();
    assert_eq!(query.required_cells(), 2);

    let mut short = [false];
    let refused = query.evaluate(&mut short, LIMITS).unwrap_err();
    assert_eq!(
        refused,
        Refusal::Storage {
            required: 2,
            available: 1,
        }
    );
    assert_eq!(short, [false]);
    current_view(view);

    let mut scratch = [true, false, false, true];
    let initial = scratch;
    // The four-cell accessibility table is the exact preflight cell boundary.
    let refused = query
        .evaluate(&mut scratch, Limits { cells: 3, ..LIMITS })
        .unwrap_err();
    assert_eq!(refused, Refusal::Budget(LimitKind::Cells));
    assert_eq!(scratch, initial);
    current_view(view);

    let refused = query
        .evaluate(
            &mut scratch,
            Limits {
                work: work - 1,
                ..LIMITS
            },
        )
        .unwrap_err();
    assert_eq!(refused, Refusal::Budget(LimitKind::Work));
    assert_eq!(scratch[2..], initial[2..]);
    current_view(view);

    let answer = query
        .evaluate(
            &mut scratch,
            Limits {
                cells: 4,
                work,
                ..LIMITS
            },
        )
        .unwrap();
    assert_eq!(answer.work(), work);
    assert_eq!(
        answer.truth(),
        if world == 0 {
            Truth::Neither
        } else {
            Truth::Forced
        }
    );
    assert_eq!(scratch[2..], initial[2..]);
    // Each refusal returned only Refusal; this separate success returns a Truth.
    current_view(view);
}

fn main() {
    let mut resource = ordered(1, 5);
    let mut owner = Borrowed::new(&mut resource, ());
    with_expansion_scope(&mut owner, |mut scope| {
        let retained = scope.member(2).expect("index 2 belongs to the entry range");
        let historical_bit = membership(&mut scope, INDEX);
        assert!(!historical_bit);
        let historical_pair = {
            let view = scope.observe();
            (view.lower(), view.upper())
        };
        assert_eq!(historical_pair, (1, 5));

        let policy_refusal = scope.expand(0, u32::MAX, false);
        renewal(&policy_refusal, (1, 5), (1, 5), false);
        assert!(!membership(&mut scope, INDEX));
        let shrink_refusal = scope.expand(2, 4, true);
        renewal(&shrink_refusal, (1, 5), (1, 5), false);
        assert!(!membership(&mut scope, INDEX));
        assert!(scope.contains(retained));

        let expanded = scope.expand(0, u32::MAX, true);
        renewal(&expanded, (1, 5), (0, u32::MAX), true);
        let fresh_bit = membership(&mut scope, INDEX);
        assert!(fresh_bit);
        assert!(!historical_bit);
        assert!(scope.contains(retained));
        assert!(scope.member(0).is_some());
        assert!(scope.member(u32::MAX).is_some());

        // Both valuation entries were observed from this actual scope. World 0
        // describes the old state; world 1 describes the current returned state.
        // The supplied finite frame does not certify outgoing native coverage.
        let valuation = [historical_bit, fresh_bit];
        assert_eq!(valuation, [false, true]);
        let frame = Frame::new(2, &ACCESS, LIMITS).unwrap();
        let model = Model::new(frame, 1, &valuation, LIMITS).unwrap();
        let view = scope.observe();
        assert_ne!(historical_pair, (view.lower(), view.upper()));
        classify(view, model, &ATOM, 0, Truth::Neither, 5);
        classify(view, model, &ATOM, 1, Truth::Forced, 3);
        classify(view, model, &NEGATION, 0, Truth::NegationForced, 15);
        classify(view, model, &DOUBLE_NEGATION, 0, Truth::Forced, 20);
        resource_refusals(view, model, 0, 5);
        resource_refusals(view, model, 1, 3);
        current_view(view);
        // A finite logical result supplies no mutation or release authority.
    });
}
