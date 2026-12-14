use super::*;
use crate::collection::{Input, Payload, Refusal};
use crate::continuation::Error;

fn produced(scalar: &mut u32, index: usize) -> Produced<'_> {
    let mut work = 16;
    let owner = super::super::produce(Input::One, 5, index, &mut work, scalar).unwrap();
    assert_eq!(work, 10);
    owner
}

fn install<'a>(store: Store<'a>, epoch: u32, owner: Produced<'a>) -> (Store<'a>, Key, ReplyCode) {
    let result = store.install(epoch, owner);
    assert!(result.returned.is_none());
    match result.reply {
        InstallReply::Kept { code, key } => (result.store, key, code),
        reply => panic!("unexpected install result: {reply:?}"),
    }
}

fn entered(result: UseResult<'_>, expected: Key, code: ReplyCode) -> Store<'_> {
    assert_eq!(
        result.reply,
        UseReply::Entered {
            code,
            key: expected,
            event: protocol::Event {
                incarnation: expected.epoch,
                value: expected.occurrence
            },
        }
    );
    assert!(result.held.is_none());
    result.store
}

fn unavailable(result: UseResult<'_>, expected: Key) -> Store<'_> {
    assert_eq!(result.reply, UseReply::Unavailable(expected));
    assert!(result.held.is_none());
    result.store
}

fn packet_is(store: &Store<'_>, selected: bool, index: usize, payload: Payload) {
    let packet = store.packet(selected).expect("occupied packet");
    assert_eq!(packet.index(), index);
    assert_eq!(packet.completion().selected(), payload);
    assert_eq!(packet.completion().collection().values()[index], payload);
}

// Cancellation is an explicit caller choice after ownership has been returned;
// these tests do not count dropping a pending owner as write or release.
fn cancel(retired: Retired<'_>) {
    match retired.owner {
        RemovedOwner::Pending { owner, .. } => drop(owner),
        RemovedOwner::Written(owner) => drop(owner),
        RemovedOwner::Uncertain(owner) => drop(owner),
        RemovedOwner::Packet(packet) => drop(packet),
    }
}

fn cancel_all(mut store: Store<'_>) {
    while store.control() != Control::Empty {
        let result = store.retire_oldest();
        assert!(matches!(result.reply, RetireReply::Dropped(_)));
        cancel(result.removed.expect("complete removed owner"));
        store = result.store;
    }
}

#[test]
fn equal_valued_distinct_packets_select_the_original_whole_owner() {
    let (mut left, mut right) = (91, 92);
    let (store, first, keep0) = install(Store::new(), 7, produced(&mut left, 0));
    let (store, second, keep1) = install(store, 7, produced(&mut right, 2));
    assert_eq!((keep0, keep1), (ReplyCode::Keep0, ReplyCode::Keep1));
    assert_ne!(first, second);
    assert_eq!(
        super::super::value(store.packet(false).unwrap().completion()),
        1
    );
    assert_eq!(
        super::super::value(store.packet(true).unwrap().completion()),
        1
    );
    let store = entered(store.use_query(second), second, ReplyCode::Enter1);
    packet_is(&store, false, 0, Payload::One(false));
    packet_is(&store, true, 2, Payload::Two(crate::collection::Trit::Zero));
    assert!(matches!(
        store.cell0,
        Cell::Ready {
            queued: Some(_),
            ..
        }
    ));
    assert!(matches!(store.cell1, Cell::Spent { .. }));
    cancel_all(store);
    assert_eq!((left, right), (91, 1));
}

#[test]
fn both_fifo_orders_follow_source_prefixes_and_all_eight_codes() {
    let (mut a, mut b, mut c) = (90, 91, 92);
    let (store, first, keep0) = install(Store::new(), 1, produced(&mut a, 4));
    let (store, second, keep1) = install(store, 2, produced(&mut b, 1));
    let tick = store.maintain(false, false);
    assert_eq!(tick.store.control(), Control::Both01);
    let popped = tick.store.retire_oldest();
    assert_eq!(popped.reply, RetireReply::Dropped(ReplyCode::Drop0));
    let removed = popped.removed.unwrap();
    assert_eq!(removed.key, first);
    match &removed.owner {
        RemovedOwner::Pending {
            owner,
            slot,
            queued,
        } => {
            assert_eq!(owner.packet().index(), 4);
            assert_eq!(*slot, protocol::Slot::Retiring(1));
            assert_eq!(
                *queued,
                Some(protocol::Event {
                    incarnation: 1,
                    value: first.occurrence
                })
            );
        }
        _ => panic!("retirement must return the unwritten owner"),
    }
    cancel(removed);
    let (store, third, append0) = install(popped.store, 3, produced(&mut c, 3));
    assert_eq!(store.control(), Control::Both10);
    let store = entered(store.use_query(second), second, ReplyCode::Enter1);
    let store = unavailable(store.use_query(second), second);
    let store = entered(store.use_query(third), third, ReplyCode::Enter0);
    let popped = store.retire_oldest();
    assert_eq!(popped.reply, RetireReply::Dropped(ReplyCode::Drop1));
    assert_eq!(popped.removed.as_ref().unwrap().key, second);
    cancel(popped.removed.unwrap());
    let last = popped.store.retire_oldest();
    assert_eq!(last.reply, RetireReply::Dropped(ReplyCode::Drop0));
    assert_eq!(last.removed.as_ref().unwrap().key, third);
    cancel(last.removed.unwrap());
    assert_eq!(last.store.control(), Control::Empty);
    assert_eq!(
        [keep0, keep1, tick.code, append0],
        [
            ReplyCode::Keep0,
            ReplyCode::Keep1,
            ReplyCode::Tick,
            ReplyCode::Keep0
        ]
    );
    drop(last.store);
    assert_eq!((a, b, c), (90, 2, 2));
}

#[test]
fn current_readiness_after_revocation_is_used_in_later_rounds() {
    let (mut left, mut right) = (50, 60);
    let (store, first, _) = install(Store::new(), 8, produced(&mut left, 4));
    let (store, second, _) = install(store, 9, produced(&mut right, 1));
    assert_eq!(
        controller::choose(observe_use(&store, first).unwrap()),
        ReplyCode::Enter0
    );
    let maintained = store.maintain(true, false);
    assert_eq!(maintained.code, ReplyCode::Tick);
    let store = unavailable(maintained.store.use_query(first), first);
    assert_eq!(store.control(), Control::Both01);
    assert!(matches!(
        store.cell0,
        Cell::Ready {
            slot: protocol::Slot::Retiring(8),
            queued: None,
            ..
        }
    ));
    let store = entered(store.use_query(second), second, ReplyCode::Enter1);
    cancel_all(store);
    assert_eq!((left, right), (50, 2));
}

#[test]
fn retired_keys_and_old_epochs_cannot_select_a_new_packet_after_reuse() {
    let (mut first_scalar, mut replacement_scalar) = (10, 20);
    let (store, old, _) = install(Store::new(), 12, produced(&mut first_scalar, 0));
    let removed = store.retire_oldest();
    cancel(removed.removed.unwrap());
    let (store, fresh, code) = install(removed.store, 13, produced(&mut replacement_scalar, 4));
    assert_eq!(code, ReplyCode::Keep0);
    assert!(fresh.occurrence > old.occurrence);
    let store = unavailable(store.use_query(old), old);
    let wrong_epoch = Key {
        occurrence: fresh.occurrence,
        epoch: old.epoch,
    };
    let store = unavailable(store.use_query(wrong_epoch), wrong_epoch);
    let store = entered(store.use_query(fresh), fresh, ReplyCode::Enter0);
    cancel_all(store);
    assert_eq!((first_scalar, replacement_scalar), (10, 3));
}

#[test]
fn second_use_after_spending_preserves_packet_and_does_no_new_acquisition() {
    let mut scalar = 77;
    let (store, key, _) = install(Store::new(), 4, produced(&mut scalar, 3));
    let store = entered(store.use_query(key), key, ReplyCode::Enter0);
    let store = unavailable(store.use_query(key), key);
    packet_is(&store, false, 3, Payload::Two(crate::collection::Trit::One));
    assert!(matches!(store.cell0, Cell::Spent { .. }));
    cancel_all(store);
    assert_eq!(scalar, 2);
}

#[test]
fn take_faults_preserve_exact_exceptional_owner_and_queue_result() {
    for (slot, queued, expected, after) in [
        (
            protocol::Slot::Active(7),
            Some(protocol::Event {
                incarnation: 7,
                value: 2,
            }),
            protocol::Pending::NeedsOwner,
            Some(protocol::Event {
                incarnation: 7,
                value: 2,
            }),
        ),
        (
            protocol::Slot::Active(6),
            Some(protocol::Event {
                incarnation: 7,
                value: 2,
            }),
            protocol::Pending::DiscardedStale,
            None,
        ),
        (
            protocol::Slot::Active(6),
            None,
            protocol::Pending::Empty,
            None,
        ),
    ] {
        let mut scalar = 93;
        let key = Key {
            occurrence: 2,
            epoch: 6,
        };
        let owner = produced(&mut scalar, 4);
        let cell = Cell::Ready {
            key,
            slot,
            queued,
            owner,
        };
        match acquire(cell, false) {
            Acquired::Refused {
                cell:
                    Cell::Ready {
                        key: actual,
                        slot: actual_slot,
                        queued,
                        owner,
                    },
                reason,
            } => {
                assert_eq!(
                    (actual, actual_slot, reason, queued),
                    (key, slot, expected, after)
                );
                assert_eq!(owner.packet().index(), 4);
                drop(owner);
            }
            _ => panic!("exact canonical take refusal"),
        }
        assert_eq!(scalar, 93);
    }
}

#[test]
fn wrong_occurrence_and_late_acquire_fault_are_not_protocol_unavailable() {
    let mut scalar = 66;
    let key = Key {
        occurrence: 5,
        epoch: 2,
    };
    let event = protocol::Event {
        incarnation: 2,
        value: 9,
    };
    let store = Store {
        control: Control::Only0,
        next_occurrence: Some(6),
        cell1: Cell::Vacant,
        cell0: Cell::Ready {
            key,
            slot: protocol::Slot::Active(2),
            queued: Some(event),
            owner: produced(&mut scalar, 1),
        },
    };
    let result = enter(store, false, ReplyCode::Enter0);
    assert_eq!(
        result.reply,
        UseReply::Fault {
            code: ReplyCode::Enter0,
            fault: Fault::WrongOccurrence(event)
        }
    );
    assert!(matches!(
        result.store.cell0,
        Cell::Ready { queued: None, .. }
    ));
    cancel_all(result.store);
    assert_eq!(scalar, 66);

    let mut scalar = 67;
    let (mut store, key, _) = install(Store::new(), 3, produced(&mut scalar, 0));
    if let Cell::Ready { queued, .. } = &mut store.cell0 {
        *queued = None;
    }
    let result = enter(store, false, ReplyCode::Enter0);
    assert_eq!(
        result.reply,
        UseReply::Fault {
            code: ReplyCode::Enter0,
            fault: Fault::Acquire(protocol::Pending::Empty)
        }
    );
    assert_eq!(super::key(&result.store.cell0), Some(key));
    cancel_all(result.store);
    assert_eq!(scalar, 67);
}

#[test]
fn wrong_grant_slot_or_key_returns_whole_grant_without_consumption() {
    for (wrong_slot, wrong_key) in [(true, false), (false, true)] {
        let mut scalar = 83;
        let key = Key {
            occurrence: 3,
            epoch: 4,
        };
        let cell = Cell::Ready {
            key,
            slot: protocol::Slot::Active(4),
            queued: Some(protocol::Event {
                incarnation: 4,
                value: 3,
            }),
            owner: produced(&mut scalar, 4),
        };
        let grant = match acquire(cell, false) {
            Acquired::Granted(grant) => grant,
            _ => panic!("grant"),
        };
        let marker = if wrong_key {
            Key {
                occurrence: 4,
                ..key
            }
        } else {
            key
        };
        let store = Store {
            control: Control::Only0,
            next_occurrence: Some(5),
            cell0: Cell::Held { key: marker },
            cell1: Cell::Vacant,
        };
        let result = finish(store, wrong_slot, ReplyCode::Enter0, grant);
        assert_eq!(
            result.reply,
            UseReply::Fault {
                code: ReplyCode::Enter0,
                fault: Fault::WrongGrant
            }
        );
        let (actual, event, owner) = result.held.unwrap().return_owner();
        assert_eq!(
            (actual, event),
            (
                key,
                protocol::Event {
                    incarnation: 4,
                    value: 3
                }
            )
        );
        assert_eq!(owner.packet().index(), 4);
        drop(owner);
        drop(result.store);
        assert_eq!(scalar, 83);
    }
}

#[test]
fn full_and_exhausted_installation_return_exact_supplied_owner() {
    let (mut a, mut b, mut c) = (11, 12, 13);
    let (store, first, _) = install(Store::new(), 1, produced(&mut a, 0));
    let (store, second, _) = install(store, 2, produced(&mut b, 1));
    let result = store.install(3, produced(&mut c, 4));
    assert_eq!(
        result.reply,
        InstallReply::NotAdmitted(PreparationError::Full)
    );
    assert_eq!(
        (
            super::key(&result.store.cell0),
            super::key(&result.store.cell1)
        ),
        (Some(first), Some(second))
    );
    assert_eq!(result.store.next_occurrence(), Some(2));
    packet_is(&result.store, false, 0, Payload::One(false));
    packet_is(&result.store, true, 1, Payload::One(true));
    let owner = result.returned.unwrap();
    assert_eq!(owner.packet().index(), 4);
    drop(owner);
    cancel_all(result.store);
    assert_eq!((a, b, c), (11, 12, 13));

    let (mut a, mut b) = (21, 22);
    let mut store = Store::new();
    store.next_occurrence = Some(u32::MAX);
    let (store, last, _) = install(store, 8, produced(&mut a, 0));
    assert_eq!(last.occurrence, u32::MAX);
    assert_eq!(store.next_occurrence(), None);
    let result = store.install(9, produced(&mut b, 4));
    assert_eq!(
        result.reply,
        InstallReply::NotAdmitted(PreparationError::Exhausted)
    );
    assert_eq!(result.store.control(), Control::Only0);
    assert_eq!(super::key(&result.store.cell0), Some(last));
    let owner = result.returned.unwrap();
    assert_eq!(owner.packet().index(), 4);
    drop(owner);
    cancel_all(result.store);
    assert_eq!((a, b), (21, 22));
}

#[test]
fn preparation_exhaustion_precedes_producer_and_refusal_retains_store() {
    let mut scalar = 49;
    let mut work = 16;
    let mut store = Store::new();
    store.next_occurrence = None;
    let result = produce_install(store, 1, Input::One, 5, 4, &mut work, &mut scalar);
    match result {
        ProduceResult::NotAdmitted {
            store,
            error: PreparationError::Exhausted,
        } => {
            assert_eq!(store.control(), Control::Empty);
            drop(store);
        }
        _ => panic!("exhaustion is admission failure before Return or producer"),
    }
    assert_eq!((scalar, work), (49, 16));

    let (mut retained, mut refused) = (51, 52);
    let (store, key, _) = install(Store::new(), 5, produced(&mut retained, 3));
    let result = produce_install(store, 6, Input::One, 0, 4, &mut work, &mut refused);
    match result {
        ProduceResult::Refused {
            store,
            error: Error::Collection(Refusal::Capacity),
        } => {
            assert_eq!(store.control(), Control::Only0);
            assert_eq!(super::key(&store.cell0), Some(key));
            assert_eq!(store.next_occurrence(), Some(1));
            packet_is(&store, false, 3, Payload::Two(crate::collection::Trit::One));
            cancel_all(store);
        }
        _ => panic!("producer refusal remains distinct from protocol Unavailable"),
    }
    assert_eq!((retained, refused, work), (51, 52, 16));
}

#[test]
fn exceptional_release_phase_and_pending_retirement_retain_actual_owners() {
    let mut scalar = 64;
    let packet = produced(&mut scalar, 4).packet;
    let owner = Produced {
        packet,
        writer: super::super::Borrowed::new(&mut scalar, super::super::WriteOnce::Ready),
    };
    let (store, key, _) = install(Store::new(), 3, owner);
    let result = store.use_query(key);
    assert_eq!(
        result.reply,
        UseReply::Fault {
            code: ReplyCode::Enter0,
            fault: Fault::ReleasedEarly
        }
    );
    packet_is(
        &result.store,
        false,
        4,
        Payload::Two(crate::collection::Trit::Two),
    );
    cancel_all(result.store);
    assert_eq!(scalar, 64);

    let mut scalar = 65;
    let packet = produced(&mut scalar, 1).packet;
    let owner = Written {
        packet,
        writer: super::super::Borrowed::new(&mut scalar, super::super::WriteOnce::Pending(37)),
    };
    let key = Key {
        occurrence: 0,
        epoch: 2,
    };
    let store = Store {
        control: Control::Only0,
        next_occurrence: Some(1),
        cell0: Cell::Written { key, owner },
        cell1: Cell::Vacant,
    };
    let result = store.retire_oldest();
    let removed = result.removed.unwrap();
    assert_eq!(removed.key, key);
    let owner = match removed.owner {
        RemovedOwner::Written(owner) => owner,
        _ => panic!("exact written owner"),
    };
    assert_eq!(owner.packet().index(), 1);
    let owner = match owner.release() {
        ReleaseOutcome::Retryable(owner) => owner,
        _ => panic!("pending obligation survives retirement"),
    };
    let packet = match owner.release() {
        ReleaseOutcome::Released(packet) => packet,
        _ => panic!("original returned owner releases"),
    };
    assert_eq!(packet.index(), 1);
    drop(result.store);
    assert_eq!(scalar, 37);
}

#[test]
fn returned_pending_owner_can_be_consumed_explicitly_after_retirement() {
    let mut scalar = 95;
    let (store, key, _) = install(Store::new(), 6, produced(&mut scalar, 4));
    let result = store.retire_oldest();
    assert_eq!(result.reply, RetireReply::Dropped(ReplyCode::Drop0));
    let removed = result.removed.unwrap();
    assert_eq!(removed.key, key);
    let owner = match removed.owner {
        RemovedOwner::Pending {
            owner,
            slot: protocol::Slot::Retiring(6),
            ..
        } => owner,
        _ => panic!("complete pending writer returned with closed modeled phase"),
    };
    let written = match owner.write() {
        WriteOutcome::Written(owner) => owner,
        _ => panic!("write"),
    };
    let packet = match written.release() {
        ReleaseOutcome::Released(packet) => packet,
        _ => panic!("release"),
    };
    assert_eq!(packet.index(), 4);
    drop(result.store);
    assert_eq!(scalar, 3);
}

#[test]
fn successful_producer_install_use_prefix_preserves_allowance_and_other_owner() {
    let (mut left, mut right) = (81, 82);
    let mut work = 16;
    let first = produce_install(Store::new(), 2, Input::One, 5, 4, &mut work, &mut left);
    let first = match first {
        ProduceResult::Installed(result) => result,
        _ => panic!("prepared actual producer must install"),
    };
    assert!(first.returned.is_none());
    let first_key = match first.reply {
        InstallReply::Kept {
            code: ReplyCode::Keep0,
            key,
        } => key,
        reply => panic!("first Return: {reply:?}"),
    };
    assert_eq!(work, 10);
    let second = produce_install(first.store, 3, Input::Zero, 1, 0, &mut work, &mut right);
    let second = match second {
        ProduceResult::Installed(result) => result,
        _ => panic!("second actual producer must install"),
    };
    assert!(second.returned.is_none());
    let second_key = match second.reply {
        InstallReply::Kept {
            code: ReplyCode::Keep1,
            key,
        } => key,
        reply => panic!("second Return: {reply:?}"),
    };
    assert_eq!(work, 8);
    let packet = second.store.packet(true).unwrap();
    assert_eq!(packet.completion().collection().input(), Input::Zero);
    assert_eq!(packet.completion().selected(), Payload::Zero);
    let store = entered(
        second.store.use_query(second_key),
        second_key,
        ReplyCode::Enter1,
    );
    assert_eq!(work, 8);
    packet_is(&store, false, 4, Payload::Two(crate::collection::Trit::Two));
    let result = store.retire_oldest();
    let removed = result.removed.unwrap();
    assert_eq!(removed.key, first_key);
    assert!(matches!(removed.owner, RemovedOwner::Pending { .. }));
    cancel(removed);
    cancel_all(result.store);
    assert_eq!((left, right, work), (81, 1, 8));
}
