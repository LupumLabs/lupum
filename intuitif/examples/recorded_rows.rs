//! A selected future profile directs a real finite-row inspection.
#[path = "support/recorded_rows.rs"]
pub mod recorded_rows;
#[path = "support/recorded_rows_runtime.rs"]
pub mod recorded_rows_runtime;

use intuit::Limits;
use intuitif::CatalogLimits;
use recorded_rows::{
    Continuation, ObservationOutcome, Plan, PrepareOutcome, ProbeOutcome, RoundLimits,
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

fn main() {
    // The disabled first slot and false intermediate vertex cannot realize the
    // optimistic profile. Only the subsequently recorded edge reaches p=true.
    let source = Source::new(
        [2, 1, 0],
        [None, Some(1), Some(2), None, None, None],
        [false, false, true],
    )
    .expect("finite persistent source");
    let mut continuation = Continuation::new(Owner::new(source));
    let mut scratch = [true; 4];
    let mut output = [Observation::Disabled; 2];
    loop {
        let snapshot = continuation.snapshot(Plan::optimistic());
        let mut closure = [false; 10];
        match continuation.prepare(&snapshot, &mut closure, &mut scratch, ROUND) {
            PrepareOutcome::Ready(prepared) => {
                let ProbeOutcome::Selected(pending) = prepared.step(&mut scratch) else {
                    panic!("the first optimistic open-row proposal is compatible");
                };
                let action = pending.action();
                let ObservationOutcome::Observed {
                    continuation: returned,
                    receipt,
                    ..
                } = pending.observe(&mut output, 1)
                else {
                    panic!("one inspection unit and output cell");
                };
                println!(
                    "row {} slot {}: {:?}",
                    action.source,
                    action.next_slot,
                    receipt.observation()
                );
                continuation = returned;
            }
            PrepareOutcome::Reached(reached) => {
                println!(
                    "recorded root reaches vertex {}; p is forced there; p at the original root: {}",
                    reached.target_judgement().query().world(),
                    reached.snapshot().values()[0]
                );
                break;
            }
            PrepareOutcome::CompleteAbsent(absent) => {
                println!(
                    "actual End coverage closes root {}; p is absent in this finite source",
                    absent.cone().world()
                );
                break;
            }
            other => panic!("the concrete source and allowances support this round: {other:?}"),
        }
    }
}

#[cfg(test)]
#[path = "support/recorded_rows_tests.rs"]
mod tests;
