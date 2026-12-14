//! A selected Disabled observation retains a classification for static transport.
#[path = "support/recorded_rows.rs"]
pub mod recorded_rows;
#[path = "support/recorded_rows_runtime.rs"]
pub mod recorded_rows_runtime;

use intuit::{Limits, RowPrefix, Rows, TransportError, TransportRejection, Truth};
use intuitif::CatalogLimits;
use recorded_rows::{
    Continuation, ObservationOutcome, Plan, PreparationError, PrepareOutcome, ProbeOutcome,
    RoundLimits,
};
use recorded_rows_runtime::{Observation, Owner, Source};

const LIMITS: Limits = Limits {
    worlds: 3,
    atoms: 1,
    nodes: 1,
    cells: 9,
    work: 128,
};
const ROUND: RoundLimits = RoundLimits {
    construction: LIMITS,
    evaluation: LIMITS,
    closure: LIMITS,
    admission: CatalogLimits { probes: 3, work: 3 },
    checker: Limits { work: 8, ..LIMITS },
    search_work: 27,
};

fn trace() {
    let source = Source::new(
        [2, 0, 0],
        [Some(1), None, None, None, None, None],
        [false; 3],
    )
    .unwrap();
    let initial = Continuation::new(Owner::new(source));
    let first = initial.snapshot(Plan::optimistic());
    let mut first_closure = [false; 10];
    let mut scratch = [true; 4];
    let PrepareOutcome::Ready(prepared) =
        initial.prepare(&first, &mut first_closure, &mut scratch, ROUND)
    else {
        panic!("initial open root");
    };
    let ProbeOutcome::Selected(pending) = prepared.step(&mut scratch) else {
        panic!("first offered root inspection");
    };
    let mut output = [Observation::End; 2];
    let ObservationOutcome::Observed {
        continuation,
        receipt,
        ..
    } = pending.observe(&mut output, 1)
    else {
        panic!("actual enabled slot");
    };
    assert_eq!(receipt.observation(), Observation::Step { target: 1 });
    let before_disabled = continuation.snapshot(Plan::optimistic());
    let mut origin_closure = [false; 10];
    let PrepareOutcome::Ready(prepared) =
        continuation.prepare(&before_disabled, &mut origin_closure, &mut scratch, ROUND)
    else {
        panic!("all false reachable open rows");
    };
    assert_eq!(prepared.judgement().truth(), Truth::NegationForced);
    let ProbeOutcome::Selected(pending) = prepared.step(&mut scratch) else {
        panic!("first offered next root slot");
    };
    assert_eq!(pending.action().next_slot, 1);
    let ObservationOutcome::Observed {
        continuation,
        history,
        receipt,
    } = pending.observe(&mut output, 1)
    else {
        panic!("actual disabled slot");
    };
    assert_eq!(receipt.observation(), Observation::Disabled);
    assert_eq!(receipt.work(), 1);
    assert_eq!(continuation.record().cursors(), [2, 0, 0]);
    assert_eq!(continuation.record().exhausted(), [false; 3]);
    assert_eq!(output, [Observation::Disabled, Observation::End]);

    let prefixes = [RowPrefix {
        end: 1,
        exhausted: false,
    }; 2];
    let rows = Rows::new(&prefixes, &[Some(1)], LIMITS).unwrap();
    let mut target_closure = [false; 4];
    let reachability = rows.reachability(&mut target_closure, LIMITS).unwrap();
    let target = reachability
        .with_valuation(1, &[false; 2], LIMITS)
        .unwrap()
        .model();
    let mapping = [0, 1, 1];
    let transported = history
        .check_transport(target, 0, &mapping, LIMITS)
        .unwrap();
    assert_eq!(transported.truth(), Truth::NegationForced);
    assert_eq!(transported.origin().work(), 7);
    assert_eq!(transported.work(), 42);
    assert_eq!(transported.target().model().frame().worlds(), 2);
    assert_eq!(transported.origin().query().model().frame().worlds(), 3);
    assert!(matches!(
        history.check_transport(target, 0, &[0, 0, 1], LIMITS),
        Err(TransportError::Rejected(TransportRejection::FutureLift {
            source: 0,
            target: 1
        }))
    ));

    let current = continuation.snapshot(Plan::optimistic());
    assert_eq!(current.values(), before_disabled.values());
    assert_eq!(current.reachable(), before_disabled.reachable());
    let mut retry_closure = [true; 10];
    let scratch_before = scratch;
    let PrepareOutcome::Failed {
        continuation,
        error,
        usage,
    } = continuation.prepare(&before_disabled, &mut retry_closure, &mut scratch, ROUND)
    else {
        panic!("saved full record is stale despite equal atoms and reachability");
    };
    assert_eq!(error, PreparationError::StaleSnapshot);
    assert_eq!(usage.construction_calls(), 0);
    assert!(continuation.record().agrees(current.record()));
    assert_eq!(retry_closure, [true; 10]);
    assert_eq!(scratch, scratch_before);
    assert_eq!(transported.origin().work(), 7);
    assert!(history.receipt().validates(&continuation.into_owner()));
}

fn main() {
    trace();
    println!(
        "selected Disabled: historical NegationForced transports from three worlds to two; work 7 + 42"
    );
}

#[cfg(test)]
mod tests {
    #[test]
    fn selected_disabled_history_transports_and_saved_record_is_stale() {
        super::trace();
    }
}
