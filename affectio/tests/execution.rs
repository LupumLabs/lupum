//! Observable sequencing, cube substitution, and affine execution boundaries.

use std::{cell::Cell, rc::Rc};

use affectio::Computation;
use affectus::{Coordinate::*, CubeMap};

type Trace = Vec<(u8, [bool; 2])>;
type Plan = Computation<'static, [bool; 2], Trace, i32>;

fn diagonal() -> CubeMap<1, 2> {
    CubeMap::new([Axis(0), Axis(0)]).unwrap()
}

fn first() -> Plan {
    Computation::defer(|context: [bool; 2], trace: &mut Trace| {
        trace.push((0, context));
        i32::from(context[0])
    })
}

fn second(value: i32) -> Plan {
    Computation::defer(move |context: [bool; 2], trace: &mut Trace| {
        trace.push((1, context));
        value * 2 + i32::from(context[1])
    })
}

fn third(value: i32) -> Plan {
    Computation::defer(move |context: [bool; 2], trace: &mut Trace| {
        trace.push((2, context));
        value - 3
    })
}

fn observe<const N: usize>(
    plan: Computation<'_, [bool; N], Trace, i32>,
    context: [bool; N],
) -> (i32, Trace) {
    let mut trace = Vec::new();
    (plan.run(context, &mut trace), trace)
}

#[test]
fn monad_laws_preserve_result_order_and_occurrences() {
    for x in [false, true] {
        for y in [false, true] {
            let context = [x, y];
            assert_eq!(
                observe(Plan::pure(4).bind(second), context),
                observe(second(4), context)
            );
            assert_eq!(
                observe(first().bind(Plan::pure), context),
                observe(first(), context)
            );
            assert_eq!(
                observe(first().bind(second).bind(third), context),
                observe(first().bind(|value| second(value).bind(third)), context)
            );
            let (_, trace) = observe(first().bind(second).bind(third), context);
            assert_eq!(trace, vec![(0, context), (1, context), (2, context)]);
        }
    }
}

#[test]
fn reindexing_preserves_unit_bind_identity_and_composition() {
    // All maps I -> I²: constants, weakening, and contraction.
    for x in [Endpoint(false), Endpoint(true), Axis(0)] {
        for y in [Endpoint(false), Endpoint(true), Axis(0)] {
            let sigma = CubeMap::<1, 2>::new([x, y]).unwrap();
            for vertex in [[false], [true]] {
                assert_eq!(
                    observe(first().bind(second).reindex(sigma), vertex),
                    observe(
                        first()
                            .reindex(sigma)
                            .bind(move |value| second(value).reindex(sigma)),
                        vertex
                    )
                );
                assert_eq!(
                    observe(Plan::pure(5).reindex(sigma), vertex),
                    observe(Computation::pure(5), vertex)
                );
                assert_eq!(
                    observe(first().reindex(sigma), vertex),
                    observe(first(), sigma.apply(vertex))
                );
            }
            for term in [Endpoint(false), Endpoint(true), Axis(0), Axis(1)] {
                let tau = CubeMap::<2, 1>::new([term]).unwrap();
                for vertex in [[false, false], [false, true], [true, false], [true, true]] {
                    assert_eq!(
                        observe(first().reindex(sigma).reindex(tau), vertex),
                        observe(first().reindex(tau.then(sigma)), vertex)
                    );
                    assert_eq!(
                        observe(first().reindex(CubeMap::identity()), vertex),
                        observe(first(), vertex)
                    );
                }
            }
        }
    }
    let endpoint = CubeMap::<0, 2>::new([Endpoint(true), Endpoint(false)]).unwrap();
    assert_eq!(
        observe(first().reindex(endpoint), []),
        (1, vec![(0, [true, false])])
    );
}

#[test]
fn staging_does_not_call_actions_or_continuations() {
    let calls = Cell::new(0);
    // Borrowed captures need not be 'static and may be non-Send.
    let plan = Computation::defer(|context: [bool; 2], count: &mut usize| {
        calls.set(calls.get() + 1);
        *count += 1;
        context[0] == context[1]
    })
    .bind(|value| {
        calls.set(calls.get() + 1);
        Computation::pure(value)
    })
    .map(|value| {
        calls.set(calls.get() + 1);
        value
    })
    .reindex(diagonal());
    assert_eq!(calls.get(), 0);
    let mut count = 0;
    assert!(plan.run([true], &mut count));
    assert_eq!(calls.get(), 3);
    assert_eq!(count, 1);
}

#[test]
fn move_only_results_and_resources() {
    struct Resource {
        value: String,
    }
    struct Value(String);
    let mut resource = Resource {
        value: String::from("owned"),
    };
    let plan = Computation::<(), Resource, Value>::defer(|(), resource| {
        Value(core::mem::take(&mut resource.value))
    })
    .bind(|value| Computation::pure(value).map(|Value(text)| text));
    assert_eq!(plan.run((), &mut resource), "owned");
    assert!(resource.value.is_empty());
}

#[test]
fn dropping_a_plan_only_drops_captures() {
    struct OnDrop(Rc<Cell<usize>>);
    impl Drop for OnDrop {
        fn drop(&mut self) {
            self.0.set(self.0.get() + 1);
        }
    }
    let drops = Rc::new(Cell::new(0));
    let captured = OnDrop(drops.clone());
    let calls = Cell::new(0);
    let plan = Computation::<(), (), ()>::defer(|(), ()| {
        calls.set(calls.get() + 1);
        drop(captured);
    });
    drop(plan);
    assert_eq!(calls.get(), 0);
    assert_eq!(drops.get(), 1);
}

#[test]
fn a_panic_does_not_run_the_continuation_or_rollback() {
    let mut events = Vec::new();
    let plan = Computation::<(), Vec<u8>, ()>::defer(|(), events| {
        events.push(1);
        panic!("action failed")
    })
    .bind(|()| Computation::defer(|(), events: &mut Vec<u8>| events.push(2)));
    let result =
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| plan.run((), &mut events)));
    assert!(result.is_err());
    assert_eq!(events, vec![1]);
}
