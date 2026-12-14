//! An actual dependent completion feeds a consuming two-phase cell writer.

#![crate_name = "dependent_writer"]
#![allow(dead_code)]
#![cfg_attr(minerva_verify, feature(register_tool))]
#![cfg_attr(minerva_verify, register_tool(charon))]

#[path = "collection.rs"]
pub mod collection;
#[path = "continuation.rs"]
pub mod continuation;
#[path = "../../Issy/lifecycle/protocol.rs"]
mod protocol;
#[path = "../../Issy/lifecycle/release.rs"]
mod release;

use collection::{Input, Trit};
use continuation::{Advanced, Completion, Quart};
use release::borrowed::field::WriteOnce;
use release::{Attempt, Quarantined};

/// The requested slot and the completion returned by the actual producer.
pub struct Packet {
    index: usize,
    completion: Completion,
}

impl Packet {
    pub fn index(&self) -> usize {
        self.index
    }

    pub fn completion(&self) -> &Completion {
        &self.completion
    }
}

/// A produced packet retains its cell borrow until the writer is consumed or dropped.
#[must_use = "the produced packet retains an unwritten cell owner"]
pub struct Produced<'a> {
    packet: Packet,
    writer: Borrowed<'a, u32, WriteOnce>,
}

/// The write returned an owner whose remaining phase must still be handled.
#[must_use = "the written packet retains unfinished release ownership"]
pub struct Written<'a> {
    packet: Packet,
    writer: Borrowed<'a, u32, WriteOnce>,
}

/// Uncertainty retains the packet and quarantined owner without a retry operation.
#[must_use = "uncertain ownership requires resource-specific reconciliation"]
pub struct Uncertain<'a> {
    packet: Packet,
    writer: Quarantined<Borrowed<'a, u32, WriteOnce>>,
}

#[must_use = "handle the returned packet and remaining writer phase"]
pub enum WriteOutcome<'a> {
    Written(Written<'a>),
    ReleasedEarly(Packet),
    Uncertain(Uncertain<'a>),
}

#[must_use = "handle release completion or the retained owner"]
pub enum ReleaseOutcome<'a> {
    Released(Packet),
    Retryable(Written<'a>),
    Uncertain(Uncertain<'a>),
}

/// The numeral comes from the returned child, preserving its actual variant.
pub fn value(completion: &Completion) -> u32 {
    match completion.advanced() {
        Advanced::Zero(false) => 0,
        Advanced::Zero(true) => 1,
        Advanced::One(trit) => match trit {
            Trit::Zero => 0,
            Trit::One => 1,
            Trit::Two => 2,
        },
        Advanced::Two(quart) => match quart {
            Quart::Zero => 0,
            Quart::One => 1,
            Quart::Two => 2,
            Quart::Three => 3,
        },
    }
}

/// Producer refusal returns its existing prefix before any writer is constructed.
pub fn produce<'a>(
    input: Input,
    capacity: usize,
    index: usize,
    remaining: &mut usize,
    store: &'a mut u32,
) -> Result<Produced<'a>, continuation::Error> {
    let completion = match continuation::run(input, capacity, index, remaining) {
        Ok(completion) => completion,
        Err(error) => return Err(error),
    };
    let written_value = value(&completion);
    Ok(Produced {
        packet: Packet { index, completion },
        writer: Borrowed::new(store, WriteOnce::Pending(written_value)),
    })
}

impl<'a> Produced<'a> {
    pub fn packet(&self) -> &Packet {
        &self.packet
    }

    /// Consuming the first phase retains the exact packet in every returned outcome.
    #[cfg_attr(minerva_verify, charon::start_from)]
    pub fn write(self) -> WriteOutcome<'a> {
        let Self { packet, writer } = self;
        match writer.try_release() {
            Attempt::Released => WriteOutcome::ReleasedEarly(packet),
            Attempt::Retryable(writer) => WriteOutcome::Written(Written { packet, writer }),
            Attempt::Uncertain(writer) => WriteOutcome::Uncertain(Uncertain { packet, writer }),
        }
    }
}

impl<'a> Written<'a> {
    pub fn packet(&self) -> &Packet {
        &self.packet
    }

    /// Release consumes only the owner returned by the write phase.
    #[cfg_attr(minerva_verify, charon::start_from)]
    pub fn release(self) -> ReleaseOutcome<'a> {
        let Self { packet, writer } = self;
        match writer.try_release() {
            Attempt::Released => ReleaseOutcome::Released(packet),
            Attempt::Retryable(writer) => ReleaseOutcome::Retryable(Self { packet, writer }),
            Attempt::Uncertain(writer) => ReleaseOutcome::Uncertain(Uncertain { packet, writer }),
        }
    }
}

impl Uncertain<'_> {
    pub fn packet(&self) -> &Packet {
        &self.packet
    }
}

#[cfg(test)]
#[path = "writer_tests.rs"]
mod tests;

#[path = "../../Issy/lifecycle/delivery.rs"]
mod delivery;
#[path = "../../Issy/lifecycle/runtime.rs"]
mod runtime;

pub use release::borrowed::Borrowed;
pub use runtime::{Retiring, with_runtime};

/// Write through the retained parent's actual accessor; parent cleanup remains separate.
#[cfg_attr(minerva_verify, charon::start_from)]
pub fn write_from_retiring<'view, 'id, 'resource, S, X>(
    input: Input,
    capacity: usize,
    index: usize,
    remaining: &mut usize,
    owner: &'view mut Retiring<'id, S, Borrowed<'resource, u32, X>>,
) -> Result<WriteOutcome<'view>, continuation::Error> {
    let store = owner.resource_mut();
    match produce(input, capacity, index, remaining, store) {
        Ok(produced) => Ok(produced.write()),
        Err(error) => Err(error),
    }
}

#[path = "public_controller.rs"]
pub mod public_controller;
#[path = "public_writer.rs"]
pub mod public_writer;
