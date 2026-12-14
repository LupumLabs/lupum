use crate::collection::{Input, Payload, Refusal, Trit};
use crate::continuation::{Advanced, Error, Quart};
use crate::{Packet, ReleaseOutcome, WriteOutcome, produce, value};

const ROWS: [Payload; 5] = [
    Payload::One(false),
    Payload::One(true),
    Payload::Two(Trit::Zero),
    Payload::Two(Trit::One),
    Payload::Two(Trit::Two),
];

fn packet_is(
    packet: &Packet,
    input: Input,
    index: usize,
    rows: &[Payload],
    selected: Payload,
    advanced: Advanced,
) {
    assert_eq!(packet.index(), index);
    assert_eq!(packet.completion().collection().input(), input);
    assert_eq!(packet.completion().collection().values(), rows);
    assert_eq!(packet.completion().selected(), selected);
    assert_eq!(rows[index], selected);
    assert_eq!(packet.completion().advanced(), advanced);
}

fn refusal<T>(result: Result<T, Error>) -> Error {
    match result {
        Err(error) => error,
        Ok(_) => panic!("expected producer refusal"),
    }
}

#[test]
fn every_fibre_retains_the_actual_packet_through_write_and_release() {
    let cases = [
        (
            Input::Zero,
            1,
            0,
            Payload::Zero,
            Advanced::Zero(true),
            1,
            4,
            2,
        ),
        (
            Input::One,
            5,
            0,
            Payload::One(false),
            Advanced::One(Trit::One),
            1,
            9,
            3,
        ),
        (
            Input::One,
            5,
            1,
            Payload::One(true),
            Advanced::One(Trit::Two),
            2,
            9,
            3,
        ),
        (
            Input::One,
            5,
            2,
            Payload::Two(Trit::Zero),
            Advanced::Two(Quart::One),
            1,
            9,
            3,
        ),
        (
            Input::One,
            5,
            3,
            Payload::Two(Trit::One),
            Advanced::Two(Quart::Two),
            2,
            9,
            3,
        ),
        (
            Input::One,
            5,
            4,
            Payload::Two(Trit::Two),
            Advanced::Two(Quart::Three),
            3,
            9,
            3,
        ),
        (
            Input::Two,
            5,
            0,
            Payload::One(false),
            Advanced::One(Trit::One),
            1,
            9,
            3,
        ),
        (
            Input::Two,
            5,
            1,
            Payload::One(true),
            Advanced::One(Trit::Two),
            2,
            9,
            3,
        ),
        (
            Input::Two,
            5,
            2,
            Payload::Two(Trit::Zero),
            Advanced::Two(Quart::One),
            1,
            9,
            3,
        ),
        (
            Input::Two,
            5,
            3,
            Payload::Two(Trit::One),
            Advanced::Two(Quart::Two),
            2,
            9,
            3,
        ),
        (
            Input::Two,
            5,
            4,
            Payload::Two(Trit::Two),
            Advanced::Two(Quart::Three),
            3,
            9,
            3,
        ),
    ];
    for (input, capacity, index, selected, advanced, numeral, allowance, expected_work) in cases {
        let rows: &[Payload] = if input == Input::Zero {
            &[Payload::Zero]
        } else {
            &ROWS
        };
        let mut store = 97;
        let mut work = allowance;
        let produced = produce(input, capacity, index, &mut work, &mut store).unwrap();
        packet_is(produced.packet(), input, index, rows, selected, advanced);
        assert_eq!(value(produced.packet().completion()), numeral);
        assert_eq!(work, expected_work);
        let written = match produced.write() {
            WriteOutcome::Written(written) => written,
            _ => panic!("the concrete pending writer must retain its ready owner"),
        };
        packet_is(written.packet(), input, index, rows, selected, advanced);
        assert_eq!(work, expected_work);
        let packet = match written.release() {
            ReleaseOutcome::Released(packet) => packet,
            _ => panic!("the concrete ready writer must release"),
        };
        packet_is(&packet, input, index, rows, selected, advanced);
        assert_eq!(store, numeral);
        assert_eq!(work, expected_work);
    }
}

#[test]
fn equal_dimension_selected_children_write_distinct_actual_values() {
    let mut false_store = 19;
    let mut true_store = 19;
    let mut false_work = 6;
    let mut true_work = 6;
    let first = produce(Input::One, 5, 0, &mut false_work, &mut false_store).unwrap();
    let second = produce(Input::One, 5, 1, &mut true_work, &mut true_store).unwrap();
    assert_eq!(first.packet().completion().selected(), Payload::One(false));
    assert_eq!(second.packet().completion().selected(), Payload::One(true));
    assert_eq!(first.packet().index(), 0);
    assert_eq!(second.packet().index(), 1);
    match first.write() {
        WriteOutcome::Written(owner) => drop(owner),
        _ => panic!("expected the ready owner"),
    }
    match second.write() {
        WriteOutcome::Written(owner) => drop(owner),
        _ => panic!("expected the ready owner"),
    }
    assert_eq!(false_store, 1);
    assert_eq!(true_store, 2);
    assert_eq!(false_work, 0);
    assert_eq!(true_work, 0);
}

#[test]
fn collection_refusals_bypass_the_writer_and_preserve_work() {
    for (input, capacity, allowance, expected) in [
        (Input::Zero, 0, 0, Refusal::Capacity),
        (Input::Zero, 0, 9, Refusal::Capacity),
        (Input::One, 4, 0, Refusal::Capacity),
        (Input::Two, 4, 9, Refusal::Capacity),
        (Input::Zero, 1, 0, Refusal::Work),
        (Input::One, 5, 4, Refusal::Work),
        (Input::Two, 5, 4, Refusal::Work),
    ] {
        let mut store = 73;
        let mut work = allowance;
        match refusal(produce(input, capacity, usize::MAX, &mut work, &mut store)) {
            Error::Collection(reason) => assert_eq!(reason, expected),
            _ => panic!("collection must refuse before selection"),
        }
        assert_eq!(store, 73);
        assert_eq!(work, allowance);
    }
}

#[test]
fn selection_refusal_retains_the_collection_and_committed_work_without_writing() {
    for (input, capacity, index, allowance, expected_work) in [
        (Input::Zero, 1, 1, 4, 3),
        (Input::One, 5, 5, 9, 4),
        (Input::Two, 5, usize::MAX, 5, 0),
    ] {
        let mut store = 61;
        let mut work = allowance;
        match refusal(produce(input, capacity, index, &mut work, &mut store)) {
            Error::Selection {
                collected,
                index: actual,
            } => {
                assert_eq!(actual, index);
                assert_eq!(collected.input(), input);
                if input == Input::Zero {
                    assert_eq!(collected.values(), [Payload::Zero]);
                } else {
                    assert_eq!(collected.values(), ROWS);
                }
            }
            _ => panic!("expected the complete collection at the missing slot"),
        }
        assert_eq!(store, 61);
        assert_eq!(work, expected_work);
    }
}

#[test]
fn tail_refusal_retains_every_selected_prefix_without_writing() {
    let cases = [
        (Input::Zero, 1, 0, Payload::Zero),
        (Input::One, 5, 0, Payload::One(false)),
        (Input::One, 5, 1, Payload::One(true)),
        (Input::Two, 5, 2, Payload::Two(Trit::Zero)),
        (Input::Two, 5, 3, Payload::Two(Trit::One)),
        (Input::Two, 5, 4, Payload::Two(Trit::Two)),
    ];
    for (input, allowance, index, expected) in cases {
        let mut store = 83;
        let mut work = allowance;
        match refusal(produce(input, allowance, index, &mut work, &mut store)) {
            Error::Tail {
                collected,
                selected,
            } => {
                assert_eq!(collected.input(), input);
                assert_eq!(selected, expected);
                assert_eq!(collected.values()[index], expected);
                if input == Input::Zero {
                    assert_eq!(collected.values(), [Payload::Zero]);
                } else {
                    assert_eq!(collected.values(), ROWS);
                }
            }
            _ => panic!("expected the selected prefix after collection spent all work"),
        }
        assert_eq!(store, 83);
        assert_eq!(work, 0);
    }
}

#[test]
fn dropping_an_unwritten_owner_does_not_write_or_claim_release() {
    let mut store = 43;
    let mut work = 6;
    let produced = produce(Input::One, 5, 1, &mut work, &mut store).unwrap();
    assert_eq!(
        produced.packet().completion().advanced(),
        Advanced::One(Trit::Two)
    );
    assert_eq!(work, 0);
    drop(produced);
    assert_eq!(store, 43);
    assert_eq!(work, 0);
}

#[test]
fn a_written_owner_retains_the_packet_before_release_without_more_work() {
    let mut store = 31;
    let mut work = 8;
    let produced = produce(Input::Two, 5, 4, &mut work, &mut store).unwrap();
    let written = match produced.write() {
        WriteOutcome::Written(written) => written,
        _ => panic!("expected the written phase"),
    };
    packet_is(
        written.packet(),
        Input::Two,
        4,
        &ROWS,
        Payload::Two(Trit::Two),
        Advanced::Two(Quart::Three),
    );
    assert_eq!(work, 2);
    drop(written);
    assert_eq!(store, 3);
    assert_eq!(work, 2);
}

#[test]
fn consuming_phases_preserve_a_disjoint_sibling_frame() {
    struct Pair {
        store: u32,
        sibling: u32,
    }
    for (initial, sibling) in [(41, 41), (41, 67), (2, 2)] {
        let mut pair = Pair {
            store: initial,
            sibling,
        };
        let mut work = 10;
        let produced = produce(Input::One, 5, 1, &mut work, &mut pair.store).unwrap();
        assert_eq!(pair.sibling, sibling);
        let written = match produced.write() {
            WriteOutcome::Written(written) => written,
            _ => panic!("expected the written phase"),
        };
        assert_eq!(pair.sibling, sibling);
        let packet = match written.release() {
            ReleaseOutcome::Released(packet) => packet,
            _ => panic!("expected release completion"),
        };
        assert_eq!(packet.index(), 1);
        assert_eq!(packet.completion().selected(), Payload::One(true));
        assert_eq!(packet.completion().advanced(), Advanced::One(Trit::Two));
        assert_eq!(pair.store, 2);
        assert_eq!(pair.sibling, sibling);
        assert_eq!(work, 4);
    }
}

struct RetainedCapability<'a>(&'a core::cell::Cell<bool>);

impl Drop for RetainedCapability<'_> {
    fn drop(&mut self) {
        self.0.set(true);
    }
}

#[test]
fn retiring_caller_writes_every_actual_packet_and_retains_the_parent() {
    use crate::{Borrowed, with_runtime, write_from_retiring};

    for input in [Input::Zero, Input::One, Input::Two] {
        let rows: &[Payload] = if input == Input::Zero {
            &[Payload::Zero]
        } else {
            &ROWS
        };
        for (index, selected) in rows.iter().copied().enumerate() {
            let (advanced, numeral) = match selected {
                Payload::Zero => (Advanced::Zero(true), 1),
                Payload::One(false) => (Advanced::One(Trit::One), 1),
                Payload::One(true) => (Advanced::One(Trit::Two), 2),
                Payload::Two(Trit::Zero) => (Advanced::Two(Quart::One), 1),
                Payload::Two(Trit::One) => (Advanced::Two(Quart::Two), 2),
                Payload::Two(Trit::Two) => (Advanced::Two(Quart::Three), 3),
            };
            let mut store = 97;
            let dropped = core::cell::Cell::new(false);
            let mut work = 9;
            with_runtime(|runtime| {
                let (_, mut parent) = runtime
                    .with_group(
                        [211, 307],
                        |_: &mut [u32; 2], _| {},
                        Borrowed::new(&mut store, RetainedCapability(&dropped)),
                        |_| (),
                    )
                    .unwrap_or_else(|_| panic!("the fresh runtime must admit its parent"));
                let written =
                    match write_from_retiring(input, rows.len(), index, &mut work, &mut parent)
                        .unwrap()
                    {
                        WriteOutcome::Written(written) => written,
                        _ => panic!("the actual pending writer must retain its ready child"),
                    };
                packet_is(written.packet(), input, index, rows, selected, advanced);
                assert_eq!(work, 9 - rows.len() - 1);
                assert!(!dropped.get());
                drop(written);
                assert_eq!(*parent.resource_mut(), numeral);
                assert_eq!(parent.state(), &[211, 307]);
                assert!(!dropped.get());
                // The caller writes only its child; the parent still reserves the slot.
                assert!(
                    runtime
                        .with_group((), |_: &mut (), _| {}, (), |_| ())
                        .is_err()
                );
                drop(parent);
                assert!(dropped.get());
            });
            assert_eq!(store, numeral);
            assert_eq!(work, 9 - rows.len() - 1);
        }
    }
}

#[test]
fn retiring_caller_distinguishes_equal_valued_resources() {
    use crate::{Borrowed, with_runtime, write_from_retiring};

    let mut left_store = 31;
    let mut right_store = 31;
    let mut left_work = 8;
    let mut right_work = 8;
    with_runtime(|left_runtime| {
        let (_, mut left) = left_runtime
            .with_group(
                17,
                |_: &mut u32, _| {},
                Borrowed::new(&mut left_store, ()),
                |_| (),
            )
            .unwrap_or_else(|_| panic!("fresh left runtime refused"));
        with_runtime(|right_runtime| {
            let (_, mut right) = right_runtime
                .with_group(
                    23,
                    |_: &mut u32, _| {},
                    Borrowed::new(&mut right_store, ()),
                    |_| (),
                )
                .unwrap_or_else(|_| panic!("fresh right runtime refused"));
            let left_written =
                match write_from_retiring(Input::One, 5, 1, &mut left_work, &mut left).unwrap() {
                    WriteOutcome::Written(written) => written,
                    _ => panic!("expected left child"),
                };
            packet_is(
                left_written.packet(),
                Input::One,
                1,
                &ROWS,
                Payload::One(true),
                Advanced::One(Trit::Two),
            );
            assert_eq!(*right.resource_mut(), 31);
            assert_eq!(right_work, 8);
            drop(left_written);
            let right_written =
                match write_from_retiring(Input::Two, 5, 0, &mut right_work, &mut right).unwrap() {
                    WriteOutcome::Written(written) => written,
                    _ => panic!("expected right child"),
                };
            packet_is(
                right_written.packet(),
                Input::Two,
                0,
                &ROWS,
                Payload::One(false),
                Advanced::One(Trit::One),
            );
            assert_eq!(*left.resource_mut(), 2);
            assert_eq!(left.state(), &17);
            drop(right_written);
            assert_eq!(*right.resource_mut(), 1);
            assert_eq!(right.state(), &23);
        });
    });
    assert_eq!((left_store, right_store), (2, 1));
    assert_eq!((left_work, right_work), (2, 2));
}

fn same_refusal(actual: Error, expected: Error) {
    match (actual, expected) {
        (Error::Collection(actual), Error::Collection(expected)) => assert_eq!(actual, expected),
        (
            Error::Selection {
                collected: actual,
                index: actual_index,
            },
            Error::Selection {
                collected: expected,
                index: expected_index,
            },
        ) => {
            assert_eq!(actual_index, expected_index);
            assert_eq!(actual.input(), expected.input());
            assert_eq!(actual.values(), expected.values());
        }
        (
            Error::Tail {
                collected: actual,
                selected: actual_selected,
            },
            Error::Tail {
                collected: expected,
                selected: expected_selected,
            },
        ) => {
            assert_eq!(actual_selected, expected_selected);
            assert_eq!(actual.input(), expected.input());
            assert_eq!(actual.values(), expected.values());
        }
        _ => panic!("the caller changed the actual producer refusal"),
    }
}

#[test]
fn retiring_caller_forwards_exact_refusals_without_writing() {
    use crate::{Borrowed, with_runtime, write_from_retiring};

    for (input, capacity, index, allowance) in [
        (Input::Zero, 0, usize::MAX, 0),
        (Input::Zero, 0, usize::MAX, 9),
        (Input::One, 4, usize::MAX, 0),
        (Input::Two, 4, usize::MAX, 9),
        (Input::Zero, 1, 0, 0),
        (Input::One, 5, 0, 4),
        (Input::Two, 5, 0, 4),
        (Input::Zero, 1, 1, 4),
        (Input::One, 5, 5, 9),
        (Input::Two, 5, usize::MAX, 5),
        (Input::Zero, 1, 0, 1),
        (Input::One, 5, 0, 5),
        (Input::One, 5, 1, 5),
        (Input::Two, 5, 2, 5),
        (Input::Two, 5, 3, 5),
        (Input::Two, 5, 4, 5),
    ] {
        let mut expected_work = allowance;
        let expected = crate::continuation::run(input, capacity, index, &mut expected_work)
            .expect_err("the reference producer must refuse");
        let mut store = 73;
        let mut work = allowance;
        let dropped = core::cell::Cell::new(false);
        with_runtime(|runtime| {
            let (_, mut parent) = runtime
                .with_group(
                    [211, 307],
                    |_: &mut [u32; 2], _| {},
                    Borrowed::new(&mut store, RetainedCapability(&dropped)),
                    |_| (),
                )
                .unwrap_or_else(|_| panic!("the fresh runtime must admit its parent"));
            same_refusal(
                refusal(write_from_retiring(
                    input,
                    capacity,
                    index,
                    &mut work,
                    &mut parent,
                )),
                expected,
            );
            assert_eq!(*parent.resource_mut(), 73);
            assert_eq!(parent.state(), &[211, 307]);
            assert!(!dropped.get());
            assert_eq!(work, expected_work);
            assert!(
                runtime
                    .with_group((), |_: &mut (), _| {}, (), |_| ())
                    .is_err()
            );
            drop(parent);
            assert!(dropped.get());
        });
        assert_eq!(store, 73);
        assert_eq!(work, expected_work);
    }
}
