//! Recover from pure selection and actual owner-capacity refusals.

#[path = "support/runtime.rs"]
mod runtime;

use intuit::{Error, Formula, LimitKind, Limits, Node, Refusal, RowPrefix, Rows, Truth};
use intuitif::{Catalog, CatalogLimits, Probe, SelectionError, StepOutcome};
use runtime::{Observation, Owner, RuntimeRefusal, Transition};

const LIMITS: Limits = Limits {
    worlds: 1,
    atoms: 2,
    nodes: 3,
    cells: 4,
    work: 64,
};

fn main() {
    let owner = Owner::new([true, true], true);
    let initial_values = owner.state().valuation();
    let prefixes = [RowPrefix {
        end: 0,
        exhausted: false,
    }];
    let rows = Rows::new(&prefixes, &[], LIMITS).expect("one pending observation row");
    let mut closure = [false];
    let observation = rows
        .reachability(&mut closure, LIMITS)
        .expect("recorded reachability")
        .with_valuation(2, &initial_values, LIMITS)
        .expect("actual initial observation");
    let nodes = [Node::Atom(0), Node::Atom(1), Node::Or(0, 1)];
    let formula = Formula::new(2, &nodes, LIMITS).expect("primary or replica availability");
    let subject = observation
        .frontier_query(formula, 0)
        .expect("observed root");
    let profiles = [true, false, false, true];
    let probes = [
        Probe {
            source: 0,
            offset: 0,
        },
        Probe {
            source: 0,
            offset: 2,
        },
    ];
    let actions = [Observation::Primary, Observation::Replica];
    let catalog = Catalog::new(
        subject,
        &probes,
        &profiles,
        CatalogLimits { probes: 2, work: 2 },
    )
    .expect("both offered observation headers are valid");

    let mut scratch = [false, true, false, true];
    let scratch_pointer = scratch.as_ptr();
    let refusal = catalog
        .search(Limits { work: 4, ..LIMITS }, 5)
        .step(&mut scratch)
        .expect_err("the checker cannot finish with four work units");
    let SelectionError::Checker {
        index,
        error,
        usage,
    } = refusal
    else {
        panic!("the first attempt was reserved and reached Intuit");
    };
    assert_eq!(index, 0);
    assert_eq!(error, Error::Refused(Refusal::Budget(LimitKind::Work)));
    assert_eq!((usage.attempts(), usage.reserved_work()), (1, 5));
    assert_eq!(scratch, [true, true, false, true]);
    println!("selection work refusal: one reserved attempt; partial scratch retained");

    // Retry uses the actual dirty scratch from the failed checker.
    let selected = catalog
        .search(Limits { work: 8, ..LIMITS }, 9)
        .step(&mut scratch)
        .expect("fresh selection and checker allowances");
    let StepOutcome::Selected(selected) = selected else {
        panic!("the primary profile supplies the first witness");
    };
    assert_eq!(scratch.as_ptr(), scratch_pointer);
    assert_eq!(selected.index(), 0);
    assert!(core::ptr::eq(selected.probe(), &probes[0]));
    assert_eq!(selected.witness().work(), 8);
    assert_eq!(selected.witness().subject().query().world(), 0);
    assert_eq!(selected.witness().values(), &profiles[..2]);
    assert!(scratch[3]);
    let initial = subject
        .query()
        .evaluate(&mut scratch, LIMITS)
        .expect("evaluate the actual initial finite model");
    assert_eq!(initial.truth(), Truth::NegationForced);

    let action = actions[selected.index()];
    let mut output = [false, false, true];
    let output_pointer = output.as_ptr();
    let Transition::Refused { owner, reason } = owner.observe(action, &mut output[..1]) else {
        panic!("primary needs two actual output cells");
    };
    assert_eq!(
        reason,
        RuntimeRefusal::Storage {
            required: 2,
            available: 1
        }
    );
    assert_eq!(output, [false, false, true]);
    println!("runtime capacity refusal: primary requires two cells; actual owner returned");

    // Retry consumes the returned owner and expands the view of the same buffer.
    let Transition::Observed { owner, receipt } = owner.observe(action, &mut output[..2]) else {
        panic!("the same buffer has room when two cells are offered");
    };
    assert_eq!(output.as_ptr(), output_pointer);
    assert_eq!(output, [true, true, true]);
    let returned_state = owner.state();
    assert!(receipt.validate(returned_state));

    // Construct evidence from the actual successor, not the catalog proposal.
    let returned_values = returned_state.valuation();
    let mut returned_closure = [false];
    let returned = rows
        .reachability(&mut returned_closure, LIMITS)
        .expect("actual returned row presentation")
        .with_valuation(2, &returned_values, LIMITS)
        .expect("actual returned valuation");
    let evidence = returned
        .model()
        .query(formula, 0)
        .expect("actual returned subject")
        .evaluate(&mut scratch, LIMITS)
        .expect("check actual returned state");
    assert!(evidence.is_forced());
    assert_eq!(evidence.query().model().valuation(), &returned_values);
    println!("retry: actual receipt validates at the returned state; p or r is forced there");
}

#[cfg(test)]
mod tests {
    use super::{
        Catalog, CatalogLimits, Formula, LIMITS, Node, Probe, RowPrefix, Rows, StepOutcome,
    };
    use crate::runtime::{Observation, Owner, Transition};

    #[test]
    fn optimistic_selection_does_not_forge_truth_at_the_actual_successor() {
        let owner = Owner::new([true, false], false);
        let initial_values = owner.state().valuation();
        let prefixes = [RowPrefix {
            end: 0,
            exhausted: false,
        }];
        let rows = Rows::new(&prefixes, &[], LIMITS).unwrap();
        let mut closure = [false];
        let observed = rows
            .reachability(&mut closure, LIMITS)
            .unwrap()
            .with_valuation(2, &initial_values, LIMITS)
            .unwrap();
        let nodes = [Node::Atom(0), Node::Atom(1), Node::Or(0, 1)];
        let formula = Formula::new(2, &nodes, LIMITS).unwrap();
        let probes = [Probe {
            source: 0,
            offset: 0,
        }];
        let optimistic = [true, false];
        let catalog = Catalog::new(
            observed.frontier_query(formula, 0).unwrap(),
            &probes,
            &optimistic,
            CatalogLimits { probes: 1, work: 1 },
        )
        .unwrap();
        let mut scratch = [false; 3];
        let StepOutcome::Selected(selected) = catalog
            .search(intuit::Limits { work: 8, ..LIMITS }, 9)
            .step(&mut scratch)
            .unwrap()
        else {
            panic!("optimistic primary profile is a compatible frontier proposal");
        };
        assert_eq!(selected.witness().values(), &optimistic);

        let Transition::Observed { owner, receipt } =
            owner.observe(Observation::Primary, &mut [false; 2])
        else {
            panic!("actual output capacity admits the observation");
        };
        let actual_state = owner.state();
        assert!(receipt.validate(actual_state));
        assert_eq!(actual_state.primary, Some(false));
        let actual_values = actual_state.valuation();
        assert_ne!(actual_values, optimistic);
        let mut returned_closure = [false];
        let returned = rows
            .reachability(&mut returned_closure, LIMITS)
            .unwrap()
            .with_valuation(2, &actual_values, LIMITS)
            .unwrap();
        let evidence = returned
            .model()
            .query(formula, 0)
            .unwrap()
            .evaluate(&mut scratch, LIMITS)
            .unwrap();
        assert_eq!(evidence.query().model().valuation(), &actual_values);
        assert!(!evidence.is_forced());
        assert_eq!(selected.witness().values(), &optimistic);
    }
}
