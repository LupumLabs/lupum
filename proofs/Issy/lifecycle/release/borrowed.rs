//! Resource-state contracts composed through an owner retaining the original borrow.

#[path = "borrowed/field.rs"]
pub mod field;

use super::protocol::{self, Slot};
use super::{Attempt, Finish, Quarantined, Stage, Then};

/// Completion and retry require the implementer's resource-specific interpretation.
/// Consuming the capability does not establish unique external authority.
/// Functional preconditions or eventual cleanup must not be required for memory safety.
pub trait ReleaseResource<R>: Sized {
    fn try_release(self, resource: &mut R) -> Attempt<Self>;
}

impl<A, B> Then<A, B> {
    fn release_second_resource<R>(second: B, resource: &mut R) -> Attempt<Self>
    where
        B: ReleaseResource<R>,
    {
        match second.try_release(resource) {
            Attempt::Released => Attempt::Released,
            Attempt::Retryable(second) => Attempt::Retryable(Self {
                stage: Stage::Second(second),
            }),
            Attempt::Uncertain(Quarantined(second)) => Attempt::uncertain(Self {
                stage: Stage::Second(second),
            }),
        }
    }
}

impl<R, A: ReleaseResource<R>, B: ReleaseResource<R>> ReleaseResource<R> for Then<A, B> {
    fn try_release(self, resource: &mut R) -> Attempt<Self> {
        match self.stage {
            Stage::First(first, second) => match first.try_release(resource) {
                Attempt::Released => Self::release_second_resource(second, resource),
                Attempt::Retryable(first) => Attempt::Retryable(Self::new(first, second)),
                Attempt::Uncertain(Quarantined(first)) => {
                    Attempt::uncertain(Self::new(first, second))
                }
            },
            Stage::Second(second) => Self::release_second_resource(second, resource),
        }
    }
}

/// A live owner retains the borrow. Dropping it does not establish release completion.
#[must_use = "the owner retains its resource borrow and unfinished capability"]
pub struct Borrowed<'a, R, X> {
    resource: &'a mut R,
    capability: X,
}

impl<'a, R, X> Borrowed<'a, R, X> {
    /// Capability-specific authority is a semantic caller obligation.
    pub fn new(resource: &'a mut R, capability: X) -> Self {
        Self {
            resource,
            capability,
        }
    }

    /// The retained capability must admit the replacement value.
    pub fn replace_resource(&mut self, replacement: R) -> R {
        core::mem::replace(self.resource, replacement)
    }

    /// Functional guarantees require updates to satisfy the capability's resource contract.
    pub fn resource_mut(&mut self) -> &mut R {
        self.resource
    }
}

impl<R, X: ReleaseResource<R>> Borrowed<'_, R, X> {
    pub fn try_release(self) -> Attempt<Self> {
        let Self {
            resource,
            capability,
        } = self;
        match capability.try_release(resource) {
            Attempt::Released => Attempt::Released,
            Attempt::Retryable(capability) => Attempt::Retryable(Self {
                resource,
                capability,
            }),
            Attempt::Uncertain(Quarantined(capability)) => Attempt::Uncertain(Quarantined(Self {
                resource,
                capability,
            })),
        }
    }
}

pub struct Readiness {
    pub ready: bool,
}

impl ReleaseResource<u32> for Readiness {
    fn try_release(mut self, resource: &mut u32) -> Attempt<Self> {
        if self.ready {
            *resource = 0;
            Attempt::Released
        } else {
            self.ready = true;
            Attempt::Retryable(self)
        }
    }
}

pub fn release_cell(target: &mut u32, ready: bool) -> bool {
    match Borrowed::new(target, Readiness { ready }).try_release() {
        Attempt::Released => true,
        Attempt::Retryable(remaining) => matches!(remaining.try_release(), Attempt::Released),
        Attempt::Uncertain(_) => false,
    }
}

pub fn finish<'a, S, R, X: ReleaseResource<R>>(
    slot: &mut Slot,
    owner: u32,
    state: S,
    resource: Borrowed<'a, R, X>,
) -> Finish<S, Borrowed<'a, R, X>> {
    if !super::reservation_matches(*slot, owner) {
        return Finish::ReservationMismatch(state, resource);
    }
    match resource.try_release() {
        Attempt::Released => {
            protocol::reclaim(slot, owner);
            Finish::Released(state)
        }
        Attempt::Retryable(remaining) => Finish::Retryable(state, remaining),
        Attempt::Uncertain(remaining) => Finish::Uncertain(state, remaining),
    }
}

pub fn finish_cell(slot: &mut Slot, owner: u32, target: &mut u32, ready: bool) -> bool {
    match finish(slot, owner, (), Borrowed::new(target, Readiness { ready })) {
        Finish::Released(()) => true,
        Finish::Retryable((), remaining) => {
            matches!(finish(slot, owner, (), remaining), Finish::Released(()))
        }
        Finish::Uncertain(_, _) | Finish::ReservationMismatch(_, _) => false,
    }
}
