//! Zero-allocation Charon/Aeneas extraction entrypoints for `loup`.
//!
//! Every function in this module compiles under `#![no_std]` with
//! `--no-default-features` (zero heap allocation, zero collections) and provides
//! pure transition predicates ready for Charon/Aeneas extraction.

use crate::credit::{CreditError, DeliveryMode, DualLaneCredits, HysteresisWatermarks, Lane};
use crate::ids::{Epoch, LeaseToken, Offset, SessionId, Tick, WorkspaceVersion};

#[cfg(feature = "campaign")]
pub use crate::campaign;

/// Typed refusal emitted by [`check_durable_append`] when `(S2)` or `(S3')` fails.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DurableAppendRefusal {
    /// Writer presented a stale epoch behind durable storage (`(S3')`).
    StaleEpoch {
        /// Epoch presented by the writer.
        presented: Epoch,
        /// Current durable epoch on storage.
        durable: Epoch,
    },
    /// Append targeted an offset other than the durable tail (`(S2)`).
    OffsetMismatch {
        /// Requested append offset.
        requested: Offset,
        /// Expected durable tail offset.
        expected: Offset,
    },
    /// Next tail offset would overflow `u64::MAX`.
    OffsetOverflow,
}

/// Pure hysteresis delivery-mode step preventing `LivePush <-> ColdReplay` oscillation.
pub const fn step_hysteresis(
    watermarks: HysteresisWatermarks,
    current: DeliveryMode,
    tail: Offset,
    next: Offset,
) -> DeliveryMode {
    let lag = tail.0.saturating_sub(next.0);
    watermarks.transition(current, lag)
}

/// Pure dual-lane credit consumption preserving control-lane non-starvation.
///
/// Consuming `Lane::Data` never modifies `control_credits`; consuming `Lane::Control`
/// never modifies `data_credits`.
pub fn step_dual_lane_consume(
    mut credits: DualLaneCredits,
    lane: Lane,
) -> Result<DualLaneCredits, CreditError> {
    credits.consume(lane)?;
    Ok(credits)
}

/// Typed refusal emitted by [`step_lease_verify`] when monotonic-tick lease verification fails.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LeaseVerifyRefusal {
    /// Supplied monotonic tick regressed below the greatest tick previously observed.
    TickRegression {
        /// Earlier tick sample presented by the caller.
        observed: Tick,
        /// Greatest monotonic tick already observed.
        high_water: Tick,
    },
    /// Lease was absent, mismatched (epoch, generation, holder, expiry), fenced, or expired.
    InvalidLease,
}

/// Pure zero-allocation monotonic-tick lease verification step shared by the runtime lease state
/// machine and Charon/Aeneas extraction.
///
/// Rejects regressing tick samples (`now_tick < high_water_tick`) without modifying
/// `high_water_tick`. Otherwise advances `high_water_tick` to `now_tick` EVEN when rejecting an
/// expired or mismatched lease, so a delayed earlier tick can never bypass an observed expiry.
pub const fn step_lease_verify(
    active: Option<LeaseToken>,
    high_water_tick: Tick,
    current_epoch: Epoch,
    writing_session: SessionId,
    presented: LeaseToken,
    now_tick: Tick,
) -> (Tick, Result<(), LeaseVerifyRefusal>) {
    if now_tick.0 < high_water_tick.0 {
        return (
            high_water_tick,
            Err(LeaseVerifyRefusal::TickRegression {
                observed: now_tick,
                high_water: high_water_tick,
            }),
        );
    }
    let next_high_water = now_tick;
    let valid = match active {
        Some(act) => {
            act.epoch.0 == presented.epoch.0
                && act.generation.0 == presented.generation.0
                && act.holder.0 == presented.holder.0
                && act.expires_at.0 == presented.expires_at.0
                && presented.holder.0 == writing_session.0
                && presented.is_valid_at(current_epoch, now_tick)
        }
        None => false,
    };
    if valid {
        (next_high_water, Ok(()))
    } else {
        (next_high_water, Err(LeaseVerifyRefusal::InvalidLease))
    }
}

/// Monotonic-tick session- and generation-bound lease fencing predicate carrying `high_water_tick`.
///
/// Delegates directly to [`step_lease_verify`] and returns `(next_high_water_tick, accepted)` so
/// callers persist the advanced high-water tick across expired checks.
pub const fn check_lease_fence(
    active: LeaseToken,
    presented: LeaseToken,
    writing_session: SessionId,
    current_epoch: Epoch,
    high_water_tick: Tick,
    now_tick: Tick,
) -> (Tick, bool) {
    let (next_hw, res) = step_lease_verify(
        Some(active),
        high_water_tick,
        current_epoch,
        writing_session,
        presented,
        now_tick,
    );
    (next_hw, res.is_ok())
}

/// Read-pin compaction safety predicate.
///
/// Returns `true` iff reclaiming offsets strictly below `up_to` leaves every pinned
/// segment floor intact.
pub const fn check_compaction_pin(up_to: Offset, pinned_floor: Option<Offset>) -> bool {
    match pinned_floor {
        Some(pin) => up_to.0 <= pin.0,
        None => true,
    }
}

/// Whole-workspace CAS transition preventing cross-file write skew.
///
/// Returns `Ok(current + 1)` iff `expected == current` without overflow, or `Err(current)`
/// on version conflict or overflow.
pub const fn check_workspace_cas(
    current: WorkspaceVersion,
    expected: WorkspaceVersion,
) -> Result<WorkspaceVersion, WorkspaceVersion> {
    if current.0 != expected.0 {
        return Err(current);
    }
    match current.checked_next() {
        Some(next) => Ok(next),
        None => Err(current),
    }
}

/// Atomic durable append admissibility check.
///
/// Upholds `(S2)` sequential tail monotonicity and `(S3')` durable epoch fencing.
pub const fn check_durable_append(
    durable_epoch: Epoch,
    durable_tail: Offset,
    expected_epoch: Epoch,
    record_offset: Offset,
) -> Result<Offset, DurableAppendRefusal> {
    if expected_epoch.0 != durable_epoch.0 {
        return Err(DurableAppendRefusal::StaleEpoch {
            presented: expected_epoch,
            durable: durable_epoch,
        });
    }
    if record_offset.0 != durable_tail.0 {
        return Err(DurableAppendRefusal::OffsetMismatch {
            requested: record_offset,
            expected: durable_tail,
        });
    }
    match durable_tail.checked_next() {
        Some(next_tail) => Ok(next_tail),
        None => Err(DurableAppendRefusal::OffsetOverflow),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ids::LeaseGeneration;

    #[test]
    fn extract_entrypoints_enforce_gateway_core_theorems() {
        let wm = HysteresisWatermarks::new(2, 6).unwrap();
        assert_eq!(
            step_hysteresis(wm, DeliveryMode::LivePush, Offset(10), Offset(4)),
            DeliveryMode::ColdReplay
        );
        assert_eq!(
            step_hysteresis(wm, DeliveryMode::ColdReplay, Offset(10), Offset(7)),
            DeliveryMode::ColdReplay
        );
        assert_eq!(
            step_hysteresis(wm, DeliveryMode::ColdReplay, Offset(10), Offset(8)),
            DeliveryMode::LivePush
        );

        let credits = DualLaneCredits::new(1, 1).unwrap();
        let after_data = step_dual_lane_consume(credits, Lane::Data).unwrap();
        assert_eq!(after_data.data_credits(), 0);
        assert_eq!(after_data.control_credits(), 1);
        assert!(step_dual_lane_consume(after_data, Lane::Control).is_ok());

        let tok = LeaseToken {
            epoch: Epoch(2),
            generation: LeaseGeneration(1),
            holder: SessionId(1),
            expires_at: Tick(20),
        };
        let stale_gen = LeaseToken {
            generation: LeaseGeneration(0),
            ..tok
        };
        assert_eq!(
            check_lease_fence(tok, tok, SessionId(1), Epoch(2), Tick(0), Tick(19)),
            (Tick(19), true)
        );
        assert_eq!(
            check_lease_fence(tok, stale_gen, SessionId(1), Epoch(2), Tick(0), Tick(19)),
            (Tick(19), false)
        );
        assert_eq!(
            check_lease_fence(tok, tok, SessionId(2), Epoch(2), Tick(0), Tick(19)),
            (Tick(19), false)
        );
        // Expiry at Tick(20) advances high_water_tick to 20; a subsequent out-of-order check at
        // Tick(19) MUST be rejected with TickRegression and must NOT accept the expired lease.
        let (hw_after_expiry, expiry_res) =
            step_lease_verify(Some(tok), Tick(19), Epoch(2), SessionId(1), tok, Tick(20));
        assert_eq!(hw_after_expiry, Tick(20));
        assert_eq!(expiry_res, Err(LeaseVerifyRefusal::InvalidLease));
        assert_eq!(
            step_lease_verify(
                Some(tok),
                hw_after_expiry,
                Epoch(2),
                SessionId(1),
                tok,
                Tick(19),
            ),
            (
                Tick(20),
                Err(LeaseVerifyRefusal::TickRegression {
                    observed: Tick(19),
                    high_water: Tick(20),
                })
            )
        );
        assert_eq!(
            check_lease_fence(tok, tok, SessionId(1), Epoch(2), hw_after_expiry, Tick(19),),
            (Tick(20), false)
        );
        assert_eq!(
            check_lease_fence(tok, tok, SessionId(1), Epoch(3), Tick(0), Tick(19)),
            (Tick(19), false)
        );

        assert!(check_compaction_pin(Offset(5), Some(Offset(5))));
        assert!(!check_compaction_pin(Offset(6), Some(Offset(5))));
        assert!(check_compaction_pin(Offset(100), None));

        assert_eq!(
            check_workspace_cas(WorkspaceVersion(3), WorkspaceVersion(3)),
            Ok(WorkspaceVersion(4))
        );
        assert_eq!(
            check_workspace_cas(WorkspaceVersion(3), WorkspaceVersion(2)),
            Err(WorkspaceVersion(3))
        );

        assert_eq!(
            check_durable_append(Epoch(2), Offset(7), Epoch(2), Offset(7)),
            Ok(Offset(8))
        );
        assert_eq!(
            check_durable_append(Epoch(2), Offset(7), Epoch(1), Offset(7)),
            Err(DurableAppendRefusal::StaleEpoch {
                presented: Epoch(1),
                durable: Epoch(2),
            })
        );
        assert_eq!(
            check_durable_append(Epoch(2), Offset(u64::MAX), Epoch(2), Offset(u64::MAX)),
            Err(DurableAppendRefusal::OffsetOverflow)
        );
    }

    #[cfg(feature = "alloc")]
    mod props {
        use super::*;
        use crate::partition::{LeaseState, PartitionError, WorkspaceCas};
        use proptest::prelude::*;

        #[test]
        fn expiry_then_regression_matches_between_extract_and_runtime_lease_state() {
            let mut state = LeaseState::default();
            let lease = state.acquire(Epoch(2), SessionId(1), Tick(10), 10).unwrap();
            assert_eq!(lease.expires_at, Tick(20));

            let mut extract_hw = state.high_water_tick();
            for tick in [Tick(19), Tick(20), Tick(19)] {
                let rt = state.verify(Epoch(2), SessionId(1), lease, tick);
                let (next_hw, ex) = step_lease_verify(
                    state.active(),
                    extract_hw,
                    Epoch(2),
                    SessionId(1),
                    lease,
                    tick,
                );
                extract_hw = next_hw;
                assert_eq!(state.high_water_tick(), extract_hw);
                match (rt, ex) {
                    (Ok(()), Ok(())) => {}
                    (
                        Err(PartitionError::InvalidLease { .. }),
                        Err(LeaseVerifyRefusal::InvalidLease),
                    ) => {}
                    (
                        Err(PartitionError::TickRegression {
                            observed: o1,
                            high_water: h1,
                        }),
                        Err(LeaseVerifyRefusal::TickRegression {
                            observed: o2,
                            high_water: h2,
                        }),
                    ) => {
                        assert_eq!(o1, o2);
                        assert_eq!(h1, h2);
                    }
                    other => panic!("runtime/extract lease divergence at {tick}: {other:?}"),
                }
            }
            assert_eq!(extract_hw, Tick(20));
        }

        proptest! {
            #[test]
            fn dual_lane_control_is_never_starved_by_data_drain(
                data_init in 0u32..=32,
                ctrl_init in 1u32..=16,
            ) {
                let mut credits = DualLaneCredits::new(data_init, ctrl_init).unwrap();
                for _ in 0..data_init {
                    credits = step_dual_lane_consume(credits, Lane::Data).unwrap();
                }
                prop_assert_eq!(credits.data_credits(), 0);
                prop_assert_eq!(credits.control_credits(), ctrl_init);
                prop_assert!(step_dual_lane_consume(credits, Lane::Data).is_err());
                let after_ctrl = step_dual_lane_consume(credits, Lane::Control).unwrap();
                prop_assert_eq!(after_ctrl.control_credits(), ctrl_init - 1);
            }

            #[test]
            fn workspace_cas_extract_matches_stateful_cas(
                cur in 0u64..=1_000,
                exp in 0u64..=1_000,
            ) {
                let mut stateful = WorkspaceCas::new(WorkspaceVersion(cur));
                let stateful_res = stateful.compare_and_advance(WorkspaceVersion(exp));
                let extract_res = check_workspace_cas(WorkspaceVersion(cur), WorkspaceVersion(exp));
                match (stateful_res, extract_res) {
                    (Ok(v1), Ok(v2)) => prop_assert_eq!(v1, v2),
                    (Err(_), Err(actual)) => prop_assert_eq!(actual, WorkspaceVersion(cur)),
                    other => prop_assert!(false, "divergence between stateful and extract CAS: {other:?}"),
                }
            }

            #[test]
            fn durable_append_accepts_iff_epoch_and_tail_match_without_overflow(
                durable_epoch in 1u64..=8,
                expected_epoch in 1u64..=8,
                tail in 0u64..=1_000,
                req_offset in 0u64..=1_000,
            ) {
                let res = check_durable_append(
                    Epoch(durable_epoch),
                    Offset(tail),
                    Epoch(expected_epoch),
                    Offset(req_offset),
                );
                if expected_epoch == durable_epoch && req_offset == tail {
                    prop_assert_eq!(res, Ok(Offset(tail + 1)));
                } else {
                    prop_assert!(res.is_err());
                }
            }
        }
    }
}
