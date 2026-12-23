//! Pure deterministic lease verification and whole-workspace CAS transitions shared by
//! both [`super::MemoryPartitionStorage`] and [`super::FilePartitionStorage`].

use loup::extract::{LeaseVerifyRefusal, step_lease_verify};
use loup::{
    DurableLogRecord, Epoch, LeaseGeneration, LeaseToken, StorageError, Tick,
    WorkspaceCasTransition, WorkspaceVersion,
};

pub(super) fn apply_install_lease(
    durable_epoch: Epoch,
    active_lease: &mut Option<LeaseToken>,
    highest_lease_generation: &mut LeaseGeneration,
    lease_high_water_tick: &mut Tick,
    expected_epoch: Epoch,
    lease: LeaseToken,
    now_tick: Tick,
) -> Result<(), StorageError> {
    if expected_epoch != durable_epoch || lease.epoch != expected_epoch {
        return Err(StorageError::StaleEpoch {
            presented: expected_epoch,
            durable: durable_epoch,
        });
    }
    if now_tick.get() < lease_high_water_tick.get() {
        return Err(StorageError::TickRegression {
            observed: now_tick,
            high_water: *lease_high_water_tick,
        });
    }
    *lease_high_water_tick = now_tick;
    if lease.expires_at.get() <= now_tick.get()
        || lease.generation.get() <= highest_lease_generation.get()
    {
        return Err(StorageError::LeaseRejected);
    }
    if let Some(existing) = *active_lease
        && existing.is_valid_at(durable_epoch, now_tick)
        && existing.holder != lease.holder
    {
        return Err(StorageError::LeaseRejected);
    }
    *highest_lease_generation = lease.generation;
    *active_lease = Some(lease);
    Ok(())
}

pub(super) fn apply_revoke_lease(
    durable_epoch: Epoch,
    active_lease: &mut Option<LeaseToken>,
    highest_lease_generation: &mut LeaseGeneration,
    expected_epoch: Epoch,
    lease: LeaseToken,
) -> Result<(), StorageError> {
    if expected_epoch != durable_epoch || lease.epoch != expected_epoch {
        return Err(StorageError::StaleEpoch {
            presented: expected_epoch,
            durable: durable_epoch,
        });
    }
    if lease.generation.get() > highest_lease_generation.get() {
        *highest_lease_generation = lease.generation;
    }
    if *active_lease == Some(lease) {
        *active_lease = None;
    }
    Ok(())
}

pub(super) fn check_append_lease(
    durable_epoch: Epoch,
    active_lease: Option<LeaseToken>,
    lease_high_water_tick: &mut Tick,
    required_lease: Option<LeaseToken>,
    commit_tick: Tick,
    record: &DurableLogRecord,
) -> Result<(), StorageError> {
    let needs_lease = record.kind.requires_lease() || record.workspace_cas.is_some();
    match required_lease {
        Some(presented) => {
            let (next_hw, outcome) = step_lease_verify(
                active_lease,
                *lease_high_water_tick,
                durable_epoch,
                record.session,
                presented,
                commit_tick,
            );
            *lease_high_water_tick = next_hw;
            match outcome {
                Ok(()) => Ok(()),
                Err(LeaseVerifyRefusal::TickRegression {
                    observed,
                    high_water,
                }) => Err(StorageError::TickRegression {
                    observed,
                    high_water,
                }),
                Err(LeaseVerifyRefusal::InvalidLease) => Err(StorageError::LeaseRejected),
            }
        }
        None if needs_lease => Err(StorageError::LeaseRejected),
        None => Ok(()),
    }
}

pub(super) fn check_workspace_cas(
    current: WorkspaceVersion,
    cas: Option<WorkspaceCasTransition>,
) -> Result<WorkspaceVersion, StorageError> {
    let Some(cas) = cas else {
        return Ok(current);
    };
    let Some(expected_next) = current.checked_next() else {
        return Err(StorageError::OffsetOverflow);
    };
    if cas.expected != current || cas.next != expected_next {
        return Err(StorageError::WorkspaceVersionConflict {
            expected: cas.expected,
            actual: current,
        });
    }
    Ok(cas.next)
}
