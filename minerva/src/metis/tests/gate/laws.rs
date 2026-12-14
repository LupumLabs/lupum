extern crate alloc;

use super::super::support::arb_vv;
use super::quorum::Quorum;
use crate::metis::{
    And, AndProgress, Causal, EpochAddress, EpochGate, Fifo, Gate, GateLawCheckError, GateLawPoint,
    VersionVector, check_gate_laws,
};
use alloc::vec::Vec;
use proptest::prelude::*;

fn epoch_address(generation: u64, station: u32, counter: u64) -> EpochAddress {
    EpochAddress::try_from_parts(generation, (station, counter))
        .expect("property strategy generates valid addresses")
}

#[derive(Clone, Copy, Debug)]
enum FifoAdvanceCase {
    ExistingIncrease,
    ExistingLower,
    ExistingEqual,
    AbsentZero,
    AbsentInsert,
    ExistingIncreaseToCeiling,
    ExistingCeiling,
    AbsentCeiling,
}

fn arb_fifo_advance_case() -> impl Strategy<Value = (VersionVector, u32, u64)> {
    let case = prop_oneof![
        Just(FifoAdvanceCase::ExistingIncrease),
        Just(FifoAdvanceCase::ExistingLower),
        Just(FifoAdvanceCase::ExistingEqual),
        Just(FifoAdvanceCase::AbsentZero),
        Just(FifoAdvanceCase::AbsentInsert),
        Just(FifoAdvanceCase::ExistingIncreaseToCeiling),
        Just(FifoAdvanceCase::ExistingCeiling),
        Just(FifoAdvanceCase::AbsentCeiling),
    ];

    (arb_vv(), any::<u32>(), any::<u64>(), case).prop_map(
        |(mut delivered, raw_sender, raw_seq, case)| {
            let existing_sender = raw_sender % 6;
            let absent_sender = raw_sender | (1 << 31);
            match case {
                FifoAdvanceCase::ExistingIncrease => {
                    let before = raw_seq.clamp(1, u64::MAX - 1);
                    delivered.observe(existing_sender, before);
                    (delivered, existing_sender, before + 1)
                }
                FifoAdvanceCase::ExistingLower => {
                    let before = raw_seq.max(1);
                    delivered.observe(existing_sender, before);
                    (delivered, existing_sender, before - 1)
                }
                FifoAdvanceCase::ExistingEqual => {
                    let before = raw_seq.max(1);
                    delivered.observe(existing_sender, before);
                    (delivered, existing_sender, before)
                }
                FifoAdvanceCase::AbsentZero => (delivered, absent_sender, 0),
                FifoAdvanceCase::AbsentInsert => (delivered, absent_sender, raw_seq.max(1)),
                FifoAdvanceCase::ExistingIncreaseToCeiling => {
                    delivered.observe(existing_sender, u64::MAX - 1);
                    (delivered, existing_sender, u64::MAX)
                }
                FifoAdvanceCase::ExistingCeiling => {
                    delivered.observe(existing_sender, u64::MAX);
                    (delivered, existing_sender, u64::MAX)
                }
                FifoAdvanceCase::AbsentCeiling => (delivered, absent_sender, u64::MAX),
            }
        },
    )
}

proptest! {
    /// The causal gate is terminal and disjoint over arbitrary comparable progresses.
    #[test]
    fn prop_causal_gate_is_terminal(
        low in arb_vv(), delta in arb_vv(), sender in 0u32..6, dep in arb_vv(),
    ) {
        let high = low.merge(&delta);
        prop_assert_eq!(check_gate_laws::<Causal>(&low, &high, sender, &dep), Ok(()));
    }

    /// The scalar FIFO gate satisfies the same laws.
    #[test]
    fn prop_fifo_gate_is_terminal(
        low in arb_vv(), delta in arb_vv(), sender in 0u32..6, seq in 0u64..16,
    ) {
        let high = low.merge(&delta);
        prop_assert_eq!(check_gate_laws::<Fifo>(&low, &high, sender, &seq), Ok(()));
    }

    /// FIFO advance changes exactly the sender entry to its pointwise maximum.
    #[test]
    fn prop_fifo_advance_is_one_sender_max(
        (mut delivered, sender, seq) in arb_fifo_advance_case(),
    ) {
        let mut expected: Vec<_> = delivered.iter().collect();
        if let Some((_, counter)) = expected.iter_mut().find(|(station, _)| *station == sender) {
            *counter = (*counter).max(seq);
        } else if seq > 0 {
            let position = expected
                .iter()
                .position(|(station, _)| *station > sender)
                .unwrap_or(expected.len());
            expected.insert(position, (sender, seq));
        }

        Fifo::advance(&mut delivered, sender, &seq);

        prop_assert_eq!(delivered.iter().collect::<Vec<_>>(), expected);
    }

    /// The non-causal Quorum gate proves the harness is not secretly causal-shaped.
    #[test]
    fn prop_quorum_gate_is_terminal(
        low in arb_vv(), delta in arb_vv(), sender in 0u32..6, required in 0u64..8,
    ) {
        let high = low.merge(&delta);
        prop_assert_eq!(check_gate_laws::<Quorum>(&low, &high, sender, &required), Ok(()));
    }

    /// The product gate satisfies the laws under its componentwise progress order.
    #[test]
    fn prop_and_gate_is_terminal(
        left in arb_vv(), right in arb_vv(),
        left_delta in arb_vv(), right_delta in arb_vv(),
        sender in 0u32..6, dep in arb_vv(), required in 0u64..8,
    ) {
        let low = AndProgress::new(left, right);
        let high = AndProgress::new(
            low.left().merge(&left_delta),
            low.right().merge(&right_delta),
        );
        prop_assert_eq!(
            check_gate_laws::<And<Causal, Quorum>>(
                &low,
                &high,
                sender,
                &(dep, required),
            ),
            Ok(()),
        );
    }

    /// The externally opened epoch gate satisfies the laws over its reachable states.
    #[test]
    fn prop_epoch_gate_is_terminal(
        generation in 1u64..32,
        station in any::<u32>(),
        counter in 1u64..32,
        dep_generation in 1u64..32,
        dep_station in any::<u32>(),
        dep_counter in 1u64..32,
    ) {
        let adopted = epoch_address(generation, station, counter);
        let dep = epoch_address(dep_generation, dep_station, dep_counter);
        let bottom = None;
        let latched = Some(adopted);

        prop_assert_eq!(check_gate_laws::<EpochGate>(&bottom, &bottom, station, &dep), Ok(()));
        prop_assert_eq!(check_gate_laws::<EpochGate>(&bottom, &latched, station, &dep), Ok(()));
        prop_assert_eq!(check_gate_laws::<EpochGate>(&latched, &latched, station, &dep), Ok(()));
    }
}

struct ProductOrderGate;

impl Gate for ProductOrderGate {
    type Dep = ();
    type Progress = AndProgress<u8, u8>;

    fn deliverable(_progress: &Self::Progress, _sender: u32, _dep: &Self::Dep) -> bool {
        false
    }

    fn advance(_progress: &mut Self::Progress, _sender: u32, _dep: &Self::Dep) {}

    fn stale(_progress: &Self::Progress, _sender: u32, _dep: &Self::Dep) -> bool {
        false
    }
}

#[derive(Clone, Copy)]
enum Fault {
    RegressLower,
    RegressUpper,
    OverlapLower,
    OverlapUpper,
    StaleReopens,
    StableReopens,
}

struct FaultyGate;

impl Gate for FaultyGate {
    type Dep = Fault;
    type Progress = u8;

    fn deliverable(progress: &Self::Progress, _sender: u32, fault: &Self::Dep) -> bool {
        matches!(
            (fault, progress),
            (Fault::OverlapLower | Fault::StableReopens, 1) | (Fault::OverlapUpper, 2)
        )
    }

    fn advance(progress: &mut Self::Progress, _sender: u32, fault: &Self::Dep) {
        match (fault, *progress) {
            (Fault::RegressLower, 1) => *progress = 0,
            (Fault::RegressUpper, 2) => *progress = 1,
            _ => {}
        }
    }

    fn stale(progress: &Self::Progress, _sender: u32, fault: &Self::Dep) -> bool {
        matches!(
            (fault, progress),
            (Fault::OverlapLower | Fault::StaleReopens, 1) | (Fault::OverlapUpper, 2)
        )
    }
}

#[test]
fn gate_law_checker_rejects_malformed_progress_pairs() {
    assert_eq!(
        check_gate_laws::<ProductOrderGate>(
            &AndProgress::new(2, 2),
            &AndProgress::new(1, 1),
            0,
            &(),
        ),
        Err(GateLawCheckError::ProgressDescends),
    );
    assert_eq!(
        check_gate_laws::<ProductOrderGate>(
            &AndProgress::new(1, 0),
            &AndProgress::new(0, 1),
            0,
            &(),
        ),
        Err(GateLawCheckError::ProgressIncomparable),
    );
}

#[test]
fn gate_law_checker_reports_each_observable_law() {
    let cases = [
        (
            Fault::RegressLower,
            GateLawCheckError::AdvanceNotMonotone {
                at: GateLawPoint::Lower,
            },
        ),
        (
            Fault::RegressUpper,
            GateLawCheckError::AdvanceNotMonotone {
                at: GateLawPoint::Upper,
            },
        ),
        (
            Fault::OverlapLower,
            GateLawCheckError::DeliverableAndStale {
                at: GateLawPoint::Lower,
            },
        ),
        (
            Fault::OverlapUpper,
            GateLawCheckError::DeliverableAndStale {
                at: GateLawPoint::Upper,
            },
        ),
        (Fault::StaleReopens, GateLawCheckError::StaleNotTerminal),
        (
            Fault::StableReopens,
            GateLawCheckError::StableNotUpwardClosed,
        ),
    ];

    for (fault, expected) in cases {
        assert_eq!(
            check_gate_laws::<FaultyGate>(&1, &2, 0, &fault),
            Err(expected),
        );
    }
}

#[test]
fn shipped_equality_gates_close_at_the_counter_ceiling() {
    let sender = 7;
    let mut delivered = crate::metis::VersionVector::new();
    delivered.observe(sender, u64::MAX);

    assert_eq!(
        check_gate_laws::<Fifo>(&delivered, &delivered, sender, &u64::MAX),
        Ok(())
    );

    let mut deps = crate::metis::VersionVector::new();
    deps.observe(sender, u64::MAX);
    assert_eq!(
        check_gate_laws::<Causal>(&delivered, &delivered, sender, &deps),
        Ok(())
    );
}
