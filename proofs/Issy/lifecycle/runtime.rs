//! Safe, allocation-free lifecycle candidate. Not a public Issy runtime API.

use core::marker::PhantomData;

use super::delivery::{self, Callback};
use super::protocol::{self, EnqueueRefusal, Event, Pending, Slot};
use super::release::borrowed::{self, Borrowed, ReleaseResource};
use super::release::{self, Quarantined, Release};

type Brand<'id> = PhantomData<fn(&'id ()) -> &'id ()>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Notification<'id> {
    incarnation: u32,
    value: u32,
    brand: Brand<'id>,
}

pub struct Runtime<'id> {
    slot: Slot,
    // The private queue belongs to this root; ingress retains the invariant brand.
    queued: Option<Event>,
    brand: Brand<'id>,
}

pub struct Session<'a, 'id, S, F> {
    runtime: &'a mut Runtime<'id>,
    incarnation: u32,
    state: &'a mut S,
    callback: &'a mut F,
}

impl<S, F> Drop for Session<'_, '_, S, F> {
    fn drop(&mut self) {
        // Gate closure precedes capture destruction, including unwinding.
        protocol::retire(&mut self.runtime.slot, self.incarnation);
    }
}

#[must_use = "retirement reserves the slot until release completes"]
pub struct Retiring<'id, S, X> {
    incarnation: u32,
    state: S,
    release: X,
    brand: Brand<'id>,
}

#[must_use = "uncertain release retains its resource and slot reservation"]
pub struct Uncertain<'id, S, X>(Retiring<'id, S, Quarantined<X>>);

#[must_use = "handle the remaining release ownership"]
pub enum Finish<'id, S, X> {
    Released(S),
    Retryable(Retiring<'id, S, X>),
    Uncertain(Uncertain<'id, S, X>),
    ReservationMismatch(Retiring<'id, S, X>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Poll {
    Empty,
    DiscardedStale,
    NeedsOwner,
    Delivered,
}

impl From<Pending> for Poll {
    fn from(pending: Pending) -> Self {
        match pending {
            Pending::Empty => Self::Empty,
            Pending::DiscardedStale => Self::DiscardedStale,
            Pending::NeedsOwner => Self::NeedsOwner,
        }
    }
}

pub enum AdmissionError<S, F, X> {
    Unavailable { state: S, callback: F, release: X },
}

pub type GroupResult<'id, R, S, F, X> = Result<(R, Retiring<'id, S, X>), AdmissionError<S, F, X>>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EnqueueError<'id> {
    Stale(Notification<'id>),
    Full(Notification<'id>),
}

pub fn with_runtime<R>(body: impl for<'id> FnOnce(&mut Runtime<'id>) -> R) -> R {
    body(&mut Runtime {
        slot: Slot::Free(0),
        queued: None,
        brand: PhantomData,
    })
}

impl<'id> Runtime<'id> {
    pub fn enqueue(&mut self, event: Notification<'id>) -> Result<(), EnqueueError<'id>> {
        let payload = Event {
            incarnation: event.incarnation,
            value: event.value,
        };
        match protocol::enqueue(self.slot, &mut self.queued, payload) {
            Ok(()) => Ok(()),
            Err(EnqueueRefusal::Stale) => Err(EnqueueError::Stale(event)),
            Err(EnqueueRefusal::Full) => Err(EnqueueError::Full(event)),
        }
    }

    pub fn poll(&mut self) -> Poll {
        protocol::poll(self.slot, &mut self.queued).into()
    }

    pub fn with_group<S, F, X, R>(
        &mut self,
        mut state: S,
        mut callback: F,
        release: X,
        body: impl FnOnce(&mut Session<'_, 'id, S, F>) -> R,
    ) -> GroupResult<'id, R, S, F, X>
    where
        F: Callback<S>,
    {
        let Slot::Free(incarnation) = self.slot else {
            return Err(AdmissionError::Unavailable {
                state,
                callback,
                release,
            });
        };
        self.slot = Slot::Active(incarnation);
        let result = {
            let mut session = Session {
                runtime: self,
                incarnation,
                state: &mut state,
                callback: &mut callback,
            };
            body(&mut session)
        };
        drop(callback);
        Ok((
            result,
            Retiring {
                incarnation,
                state,
                release,
                brand: PhantomData,
            },
        ))
    }
}

impl<'id, S, F: Callback<S>> Session<'_, 'id, S, F> {
    pub fn notification(&self, value: u32) -> Notification<'id> {
        Notification {
            incarnation: self.incarnation,
            value,
            brand: PhantomData,
        }
    }

    pub fn enqueue(&mut self, event: Notification<'id>) -> Result<(), EnqueueError<'id>> {
        self.runtime.enqueue(event)
    }

    pub fn dispatch(&mut self) -> Poll {
        match delivery::deliver(
            self.runtime.slot,
            &mut self.runtime.queued,
            self.incarnation,
            self.state,
            self.callback,
        ) {
            Err(pending) => pending.into(),
            Ok(()) => Poll::Delivered,
        }
    }
}

impl<'id, S, X> Retiring<'id, S, X> {
    pub fn state(&self) -> &S {
        &self.state
    }

    fn finish_result(
        incarnation: u32,
        brand: Brand<'id>,
        result: release::Finish<S, X>,
    ) -> Finish<'id, S, X> {
        match result {
            release::Finish::Released(state) => Finish::Released(state),
            release::Finish::Retryable(state, release) => Finish::Retryable(Self {
                incarnation,
                state,
                release,
                brand,
            }),
            release::Finish::Uncertain(state, release) => Finish::Uncertain(Uncertain(Retiring {
                incarnation,
                state,
                release,
                brand,
            })),
            release::Finish::ReservationMismatch(state, release) => {
                Finish::ReservationMismatch(Self {
                    incarnation,
                    state,
                    release,
                    brand,
                })
            }
        }
    }
}

impl<'id, S, X: Release> Retiring<'id, S, X> {
    pub fn try_finish(self, runtime: &mut Runtime<'id>) -> Finish<'id, S, X> {
        Self::finish_result(
            self.incarnation,
            self.brand,
            release::finish(
                &mut runtime.slot,
                self.incarnation,
                self.state,
                self.release,
            ),
        )
    }
}

impl<S, R, X> Retiring<'_, S, Borrowed<'_, R, X>> {
    /// The retained capability must admit the replacement value.
    pub fn replace_resource(&mut self, replacement: R) -> R {
        self.release.replace_resource(replacement)
    }

    /// Functional guarantees require updates to satisfy the capability's resource contract.
    pub fn resource_mut(&mut self) -> &mut R {
        self.release.resource_mut()
    }
}

impl<'a, 'id, S, R, X: ReleaseResource<R>> Retiring<'id, S, Borrowed<'a, R, X>> {
    pub fn try_finish_resource(
        self,
        runtime: &mut Runtime<'id>,
    ) -> Finish<'id, S, Borrowed<'a, R, X>> {
        Self::finish_result(
            self.incarnation,
            self.brand,
            borrowed::finish(
                &mut runtime.slot,
                self.incarnation,
                self.state,
                self.release,
            ),
        )
    }
}

impl<S, X> Uncertain<'_, S, X> {
    pub fn state(&self) -> &S {
        &self.0.state
    }
}
