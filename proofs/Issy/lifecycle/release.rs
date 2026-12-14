//! Release attempts return unfinished ownership; uncertainty grants no retry capability.

use super::protocol::{self, Slot};

#[path = "release/borrowed.rs"]
pub mod borrowed;

#[must_use = "uncertain release requires resource-specific reconciliation"]
pub struct Quarantined<X>(X);

#[must_use = "handle the remaining release ownership"]
pub enum Attempt<X> {
    Released,
    Retryable(X),
    Uncertain(Quarantined<X>),
}

impl<X> Attempt<X> {
    pub fn uncertain(remaining: X) -> Self {
        Self::Uncertain(Quarantined(remaining))
    }
}

/// `Released` discharges the obligation; retry returns its remaining ownership.
/// Implementers must supply unique authority or a contract for shared/repeated release.
/// Consuming `Self` does not establish uniqueness. External effects need their own interpretation.
pub trait Release: Sized {
    fn try_release(self) -> Attempt<Self>;
}

pub struct Then<A, B> {
    stage: Stage<A, B>,
}

enum Stage<A, B> {
    First(A, B),
    Second(B),
}

impl<A, B> Then<A, B> {
    pub fn new(first: A, second: B) -> Self {
        Self {
            stage: Stage::First(first, second),
        }
    }
}

impl<A, B: Release> Then<A, B> {
    fn release_second(second: B) -> Attempt<Self> {
        match second.try_release() {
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

impl<A: Release, B: Release> Release for Then<A, B> {
    fn try_release(self) -> Attempt<Self> {
        match self.stage {
            Stage::First(first, second) => match first.try_release() {
                Attempt::Released => Self::release_second(second),
                Attempt::Retryable(first) => Attempt::Retryable(Self::new(first, second)),
                Attempt::Uncertain(Quarantined(first)) => {
                    Attempt::uncertain(Self::new(first, second))
                }
            },
            Stage::Second(second) => Self::release_second(second),
        }
    }
}

#[must_use = "handle the remaining state and release ownership"]
pub enum Finish<S, X> {
    Released(S),
    Retryable(S, X),
    Uncertain(S, Quarantined<X>),
    ReservationMismatch(S, X),
}

fn reservation_matches(slot: Slot, owner: u32) -> bool {
    matches!(slot, Slot::Retiring(current) if current == owner)
}

pub fn finish<S, X: Release>(slot: &mut Slot, owner: u32, state: S, resource: X) -> Finish<S, X> {
    if !reservation_matches(*slot, owner) {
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
