//! Retain an actual saturation receipt, recover from refusal, then recheck coverage.

use intuit::{
    DenseCaseOutcome, DenseClaim, DenseReason, DenseSaturation, Formula, LimitKind, Limits, Node,
    Refusal, RowPrefix, Rows,
};

const NODES: [Node; 2] = [Node::Top, Node::Imp(0, 0)];
const LIMITS: Limits = Limits {
    worlds: 1,
    atoms: 0,
    nodes: 2,
    cells: 8,
    work: 256,
};
// Stale output storage; production must overwrite each completed active reason.
const STALE: DenseReason = DenseReason::Excluded { world: usize::MAX };

fn with_saturation(check: impl FnOnce(DenseSaturation<'_, '_, '_, '_>)) {
    let prefixes = [RowPrefix {
        end: 0,
        exhausted: false,
    }];
    let entries = [];
    let rows = Rows::new(&prefixes, &entries, LIMITS).expect("one pending row");
    let mut accessibility = [false];
    let reachability = rows
        .reachability(&mut accessibility, LIMITS)
        .expect("recorded reflexive reachability");
    let valuation = [];
    let observation = reachability
        .with_valuation(0, &valuation, LIMITS)
        .expect("empty atomic vocabulary");
    let nodes = NODES;
    let formula = Formula::new(0, &nodes, LIMITS).expect("Top -> Top DAG");
    let subject = observation.frontier_query(formula, 0).expect("world zero");
    let layout = subject.dense_layout(LIMITS).expect("two dense slots");
    assert_eq!((layout.signatures(), layout.cases()), (2, 2));

    let mut exclusions = [None; 2];
    let mut decode = [false, false, true];
    let settled = layout
        .saturate(&mut exclusions, &mut decode, LIMITS)
        .expect("actual saturation receipt");
    assert_eq!(settled.work(), 37);
    assert!(decode[2]);
    decode[..2].fill(false);
    assert_eq!(settled.layout().subject().query().world(), 0);
    check(settled);
}

fn preflight_preserves_all_buffers(settled: DenseSaturation<'_, '_, '_, '_>) {
    let mut reasons = [STALE];
    let mut reconstruction = [true, false, true];
    let mut scratch = [false, true, false];
    let before = (reasons, reconstruction, scratch);
    let refusal = settled
        .produce_cases(
            DenseClaim::Forced,
            &mut reasons,
            &mut reconstruction,
            &mut scratch,
            Limits { work: 0, ..LIMITS },
        )
        .expect_err("short reason storage precedes exhausted work");
    assert_eq!(
        refusal,
        Refusal::Storage {
            required: 2,
            available: 1,
        }
    );
    assert_eq!((reasons, reconstruction, scratch), before);
    println!("preflight: Storage {{ required: 2, available: 1 }}; all buffers unchanged");
}

fn same_buffer_retry_rechecks_coverage(settled: DenseSaturation<'_, '_, '_, '_>) {
    let mut reasons = [STALE; 3];
    let reasons_pointer = reasons.as_ptr();
    let mut reconstruction = [true, false, true];
    let mut scratch = [false, true, false];
    let refusal = settled
        .produce_cases(
            DenseClaim::Forced,
            &mut reasons,
            &mut reconstruction,
            &mut scratch,
            Limits { work: 16, ..LIMITS },
        )
        .expect_err("sixteen work units cannot finish production");
    assert_eq!(refusal, Refusal::Budget(LimitKind::Work));
    assert_eq!(reasons[0], DenseReason::Excluded { world: 0 });
    assert_eq!(reasons[2], STALE);
    assert!(reconstruction[2]);
    assert!(!scratch[2]);
    println!("work refusal: 16; active reason prefix dirty, all three tails preserved");

    // Retry uses the same receipt and buffers, including their dirty prefixes.
    let outcome = settled
        .produce_cases(
            DenseClaim::Forced,
            &mut reasons,
            &mut reconstruction,
            &mut scratch,
            Limits { work: 17, ..LIMITS },
        )
        .expect("seventeen work units finish production");
    let DenseCaseOutcome::Covered(covered) = outcome else {
        panic!("this Forced request must return Covered");
    };
    assert_eq!(covered.work(), 17);
    assert_eq!(covered.claim(), DenseClaim::Forced);
    assert_eq!(
        covered.reasons(),
        [DenseReason::Excluded { world: 0 }, DenseReason::Conclusion]
    );
    assert_eq!(covered.reasons().as_ptr(), reasons_pointer);
    assert!(core::ptr::eq(
        covered.saturation().exclusions(),
        settled.exclusions()
    ));
    assert!(reconstruction[2]);
    assert!(!scratch[2]);

    // Coverage retains exclusions and reasons, so both scratch prefixes are reusable.
    reconstruction[..2].fill(false);
    scratch[..2].fill(false);
    let certificate = covered
        .saturation()
        .layout()
        .certificate(covered.saturation().exclusions(), covered.reasons(), LIMITS)
        .expect("admit the actual returned tables");
    let checked = certificate
        .validate_exclusions(&mut scratch, LIMITS)
        .expect("bounded exclusion check")
        .expect("returned exclusions satisfy their laws");
    let conclusion = checked
        .validate_cases(covered.claim(), &mut reconstruction, &mut scratch, LIMITS)
        .expect("bounded case check")
        .expect("actual returned reasons cover every assignment");
    assert_eq!(conclusion.claim(), covered.claim());
    let retained = conclusion.exclusions().certificate();
    assert_eq!(retained.exclusions(), covered.saturation().exclusions());
    assert_eq!(retained.reasons().as_ptr(), reasons_pointer);
    let retained_query = retained.layout().subject().query();
    assert_eq!(retained_query.world(), 0);
    let original_query = settled.layout().subject().query();
    assert!(core::ptr::eq(
        retained_query.formula().nodes(),
        original_query.formula().nodes()
    ));
    assert!(reconstruction[2]);
    assert!(!scratch[2]);
    println!(
        "same-buffer retry: Covered at work 17; returned tables rechecked as Forced (case work {})",
        conclusion.work()
    );
    assert_eq!(reasons[2], STALE);
}

fn returned_assignment_survives_buffer_reuse(settled: DenseSaturation<'_, '_, '_, '_>) {
    let mut reasons = [STALE; 3];
    let mut reconstruction = [false, false, true];
    let mut scratch = [false, false, true];
    let outcome = settled
        .produce_cases(
            DenseClaim::NotForced,
            &mut reasons,
            &mut reconstruction,
            &mut scratch,
            Limits { work: 17, ..LIMITS },
        )
        .expect("bounded NotForced production");
    let DenseCaseOutcome::Counterassignment(counter) = outcome else {
        panic!("this NotForced request must return Counterassignment");
    };
    assert_eq!(counter.claim(), DenseClaim::NotForced);
    assert_eq!(counter.work(), 17);
    assert_eq!(counter.assignment().index(), 1);
    assert!(core::ptr::eq(
        counter.saturation().exclusions(),
        settled.exclusions()
    ));
    assert_eq!(reasons, [DenseReason::Conclusion, STALE, STALE]);
    assert!(reconstruction[2] && scratch[2]);

    // Counterassignment retains none of these three buffers.
    reasons.fill(DenseReason::Conclusion);
    reconstruction[..2].fill(false);
    scratch[..2].fill(false);
    let rows = counter
        .assignment()
        .reconstruct(&mut reconstruction, LIMITS)
        .expect("reconstruct the actual returned assignment");
    assert_eq!(rows.value(0, 1), Some(true));
    assert_eq!(rows.assignment().index(), counter.assignment().index());
    assert!(reconstruction[2] && scratch[2]);
    println!(
        "NotForced: returned assignment {}, root row true after reason/scratch reuse; candidate only",
        counter.assignment().index()
    );
}

fn main() {
    with_saturation(|settled| {
        println!("subject: one pending world, zero atoms, [Top, Imp(0, 0)]; saturation work 37");
        preflight_preserves_all_buffers(settled);
        same_buffer_retry_rechecks_coverage(settled);
        returned_assignment_survives_buffer_reuse(settled);
    });
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn short_storage_preflight_preserves_every_buffer() {
        with_saturation(preflight_preserves_all_buffers);
    }

    #[test]
    fn work_refusal_retries_same_dirty_buffers_and_rechecks_actual_coverage() {
        with_saturation(same_buffer_retry_rechecks_coverage);
    }

    #[test]
    fn actual_counterassignment_reconstructs_after_reason_and_scratch_reuse() {
        with_saturation(returned_assignment_survives_buffer_reuse);
    }
}
